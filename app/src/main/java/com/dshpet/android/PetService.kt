package com.dshpet.android

import android.app.Notification
import android.app.NotificationChannel
import android.app.NotificationManager
import android.app.PendingIntent
import android.app.Service
import android.content.Context
import android.content.Intent
import android.content.pm.ServiceInfo
import android.content.res.Configuration
import android.graphics.Canvas
import android.graphics.Paint
import android.graphics.Path
import android.graphics.PixelFormat
import android.graphics.drawable.GradientDrawable
import android.graphics.drawable.Icon
import android.os.Build
import android.os.Handler
import android.os.IBinder
import android.os.Looper
import android.os.SystemClock
import android.provider.Settings
import android.util.Log
import android.view.Gravity
import android.view.View
import android.view.WindowManager
import android.widget.FrameLayout
import android.widget.LinearLayout
import android.widget.ScrollView
import android.widget.TextView
import java.util.Calendar
import kotlin.random.Random

/**
 * 桌宠前台服务：管住所有悬浮窗，并按帧驱动物理/动画。
 * 已改為支援 Keroro 小隊 5 位獨立角色 + Z Fold 8 內外螢幕切換自動歸位不變形。
 */
class PetService : Service() {

    companion object {
        private const val TAG = "DshPetSvc"
        private const val CHANNEL_ID = "dsh_pet_overlay"
        private const val NOTIF_ID = 0x5E70

        const val ACTION_START = "com.dshpet.android.action.START"
        const val ACTION_STOP = "com.dshpet.android.action.STOP"
        const val ACTION_RELOAD = "com.dshpet.android.action.RELOAD"
        const val ACTION_LINES = "com.dshpet.android.action.LINES"

        fun start(ctx: Context) {
            val i = Intent(ctx, PetService::class.java).setAction(ACTION_START)
            ctx.startForegroundService(i)
        }

        fun stop(ctx: Context) {
            ctx.startService(Intent(ctx, PetService::class.java).setAction(ACTION_STOP))
        }

        fun reload(ctx: Context) {
            ctx.startService(Intent(ctx, PetService::class.java).setAction(ACTION_RELOAD))
        }

        fun linesChanged(ctx: Context) {
            if (!Prefs.running(ctx)) return
            try {
                ctx.startService(Intent(ctx, PetService::class.java).setAction(ACTION_LINES))
            } catch (t: Throwable) {
                Diag.record(ctx, "台词刷新失败", t)
            }
        }
    }

    private class Held(val pet: Pet, val view: View, val params: WindowManager.LayoutParams)

    private var wm: WindowManager? = null
    private val handler = Handler(Looper.getMainLooper())
    private val held = ArrayList<Held>()
    private var cfg: PetConfig? = null
    private var menuView: View? = null
    private var lines: Lines? = null

    // ---- 台词气泡 ----
    private var bubbleRoot: View? = null
    private var bubbleParams: WindowManager.LayoutParams? = null
    private var bubblePet: Pet? = null
    private var bubbleUntilMs = 0L

    // ---- 碎碎念节奏 ----
    private var lastBubbleMs = 0L
    private var lastInteractMs = 0L
    private var lastSpeechCheck = 0L
    private var lastPeriod = ""
    private var tapCount = 0
    private var tapWindowMs = 0L

    override fun onBind(intent: Intent?): IBinder? = null

    override fun onCreate() {
        super.onCreate()
        try { Sfx.init(this) } catch (t: Throwable) { Diag.record(this, "onCreate: 音效初始化失败", t) }
        try { lines = Lines.get(this) } catch (t: Throwable) { Diag.record(this, "onCreate: 台词库加载失败", t) }
        try { wm = getSystemService(Context.WINDOW_SERVICE) as WindowManager } catch (t: Throwable) { Diag.record(this, "onCreate: 取 WindowManager 失败", t) }
        try { ensureChannel() } catch (t: Throwable) { Diag.record(this, "onCreate: 建通知渠道失败", t) }
        try { goForeground() } catch (t: Throwable) { Diag.record(this, "onCreate: startForeground 失败", t) }
    }

    /** 監聽 Galaxy Z Fold 8 摺疊機展開／收合或橫直屏旋轉 */
    override fun onConfigurationChanged(newConfig: Configuration) {
        super.onConfigurationChanged(newConfig)
        handler.post {
            for (h in held) {
                try {
                    h.pet.onScreenChanged(scaleOnFold = true)
                } catch (t: Throwable) {
                    Diag.record(this, "onConfigurationChanged 調整失敗", t)
                }
            }
            dismissBubble()
        }
    }

    override fun onStartCommand(intent: Intent?, flags: Int, startId: Int): Int {
        val action = intent?.action ?: "(null)"
        Diag.record(this, "onStartCommand action=$action sdk=${Build.VERSION.SDK_INT}")
        return try {
            when (intent?.action) {
                ACTION_STOP -> {
                    Prefs.setRunning(this, false)
                    stopSelf()
                    return START_NOT_STICKY
                }
                ACTION_RELOAD -> {
                    try {
                        Lines.reload()
                        lines = Lines.get(this)
                    } catch (t: Throwable) {
                        Diag.record(this, "重载台词库失败", t)
                    }
                    teardown()
                    spawnAll(Prefs.sizeDp(this))
                }
                ACTION_LINES -> {
                    try {
                        Lines.reload()
                        lines = Lines.get(this)
                        sayFrom("summon", force = true)
                    } catch (t: Throwable) {
                        Diag.record(this, "刷新台词失败", t)
                    }
                }
                else -> {
                    if (held.isEmpty()) spawnAll(Prefs.sizeDp(this))
                }
            }
            startTicker()
            if (Prefs.keepAlive(this)) START_STICKY else START_NOT_STICKY
        } catch (t: Throwable) {
            Diag.record(this, "onStartCommand 失败", t)
            Prefs.setRunning(this, false)
            stopSelf()
            START_NOT_STICKY
        }
    }

    // ------------------------------------------------------------ 前台通知

    private fun ensureChannel() {
        val nm = getSystemService(Context.NOTIFICATION_SERVICE) as NotificationManager
        if (nm.getNotificationChannel(CHANNEL_ID) == null) {
            nm.createNotificationChannel(
                NotificationChannel(CHANNEL_ID, getString(R.string.channel_name), NotificationManager.IMPORTANCE_LOW)
                    .apply { setShowBadge(false) }
            )
        }
    }

    private fun buildNotification(): Notification {
        val open = PendingIntent.getActivity(
            this, 0, Intent(this, MainActivity::class.java),
            PendingIntent.FLAG_UPDATE_CURRENT or PendingIntent.FLAG_IMMUTABLE,
        )
        val stop = PendingIntent.getService(
            this, 1,
            Intent(this, PetService::class.java).setAction(ACTION_STOP),
            PendingIntent.FLAG_UPDATE_CURRENT or PendingIntent.FLAG_IMMUTABLE,
        )
        val stopIcon = Icon.createWithResource(this, R.drawable.ic_launcher)
        return Notification.Builder(this, CHANNEL_ID)
