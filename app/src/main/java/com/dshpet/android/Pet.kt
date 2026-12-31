package com.dshpet.android

import android.content.Context
import android.graphics.Canvas
import android.graphics.drawable.AnimatedImageDrawable
import android.graphics.drawable.Drawable
import android.graphics.ImageDecoder
import android.os.SystemClock
import android.util.Log
import android.view.MotionEvent
import android.view.View
import java.util.concurrent.Executors
import kotlin.math.abs
import kotlin.math.max
import kotlin.random.Random

/**
 * 一隻桌寵的完整執行時：動畫鏈 + 觸控互動 + 拖拽/甩拋物理 + 螢幕漫遊 + 貼邊躲藏。
 */
class Pet(
    private val context: Context,
    val cfg: PetConfig,
    val spec: PetSpec,
    private val onMove: (x: Int, y: Int, w: Int, h: Int) -> Unit,
) {
    companion object {
        private const val TAG = "DshPet"
        /** 移動動畫名義時長（10s 片段減去兩端 lead/tail 約 2s+2s） */
        private const val MOVE_WINDOW_MS = 6000L
        /** 拖出這個距離才算拖拽（dp） */
        private const val DRAG_SLOP_DP = 5.0
        /** 鬆手時離邊緣多近就吸附過去（dp） */
        private const val SNAP_SLOP_DP = 30.0
        /** 吸附後閒置多久縮進去躲起來 */
        private const val HIDE_DELAY_MS = 12_000L
        /** 躲起來時藏掉多少比例的身子（0.55 = 只露 45%） */
        private const val HIDE_RATIO = 0.55
        /** 躲藏位移的每幀平滑係數 */
        private const val HIDE_LERP = 0.18
        /** 載入解壓/解碼動畫用的背景執行緒 */
        private val io = Executors.newSingleThreadExecutor()
    }

    private val density get() = context.resources.displayMetrics.density

    /** 寵物盒寬度（螢幕 px） */
    var sizePx: Int = 0
        private set
    var heightPx: Int = 0
        private set

    /** 記錄上一次螢幕尺寸，用於摺疊機切換時按比例映射座標 */
    private var lastScreenW = 0.0
    private var lastScreenH = 0.0

    /** 包圍盒左上角（螢幕 px，不含躲藏位移） */
    var x = 0.0
        private set
    var y = 0.0
        private set

    private var facing = 1                 // 1 = 朝右，-1 = 朝左
    private var forcedNoMirror = false      // 文字類動作不鏡像

    private var current: AnimatedImageDrawable? = null
    private var currentSlug: String? = null
    private var loadToken = 0

    private enum class Mode { IDLE, DRAG, THROW, MOVE }
    private var mode = Mode.IDLE

    // ---- 拖拽 ----
    private val trail = ArrayList<DragSample>(32)
    private var dragTargetX = 0.0
    private var dragTargetY = 0.0
    private var dragVX = 0.0
    private var dragVY = 0.0
    private var grabDX = 0.0
    private var grabDY = 0.0
    private var downRawX = 0.0
    private var downRawY = 0.0
    private var downAtMs = 0.0
    private var dragging = false

    // ---- 拋擲 ----
    private var body = Body(0.0, 0.0, 0.0, 0.0)

    // ---- 漫遊 ----
    private var moveFromX = 0.0
    private var moveToX = 0.0
    private var moveStartMs = 0L
    private var moveDurationMs = MOVE_WINDOW_MS

    // ---- 貼邊躲藏 ----
    var allowEdgeHide = true
    private var snapEdge = 0
    private var hideTargetPx = 0.0
    private var hideNowPx = 0.0
    private var hidden = false
    private var lastInteractMs = 0L

    // ---- Q 彈 ----
    private var squashAtMs = 0L
    private var squashAmount = Physics.SQ_SQUASH
    private var squashActive = false

    private val canvasView = PetCanvas(context)

    var onLongPress: (() -> Unit)? = null
    var onTap: (() -> Unit)? = null
    var onThrown: (() -> Unit)? = null
    var onSettled: (() -> Unit)? = null
    var onHiddenChange: ((Boolean) -> Unit)? = null

    private var pressed = false
    private var longPressFired = false
    private val longPressRunnable = object : Runnable {
        override fun run() {
            if (pressed && !dragging) {
                longPressFired = true
                onLongPress?.invoke()
            }
        }
    }

    init {
        val dm = context.resources.displayMetrics
        lastScreenW = dm.widthPixels.toDouble()
        lastScreenH = dm.heightPixels.toDouble()

        val (initW, initH) = calculatePetSize(dm.widthPixels)
        sizePx = initW
        heightPx = initH
        canvasView.updateLayoutSize(sizePx, heightPx)

        val (ax, ay) = anchorPixel()
        x = ax
        y = ay
    }

    val view: View get() = canvasView

    // ---------------------------------------------------------------- 尺寸/位置

    /** 針對 Galaxy Z Fold 8 內外屏自動計算 16:9 尺寸 */
    private fun calculatePetSize(screenW: Int): Pair<Int, Int> {
        val swDp = context.resources.configuration.smallestScreenWidthDp
        val isUnfoldedInnerScreen = swDp >= 600

        // 外屏佔寬度 27%；展開內屏改佔 18%（實際視覺約放大 1.25–1.35 倍，5 隻同屏不遮擋）
        val widthRatio = if (isUnfoldedInnerScreen) 0.18f else 0.27f
        val petWidth = (screenW * widthRatio).toInt().coerceAtLeast(180)
        val petHeight = (petWidth * 9 / 16).coerceAtLeast(101)
        return petWidth to petHeight
    }

    fun applyScale(sizeDp: Int) {
        sizePx = (sizeDp * density).toInt().coerceAtLeast(64)
        heightPx = (sizePx * 9 / 16).coerceAtLeast(36)
        canvasView.updateLayoutSize(sizePx, heightPx)
        push()
    }

    /** 摺疊機展開/收合或旋轉螢幕時呼叫：依內外屏狀態重算 16:9 尺寸，並按比例把角色拉回可視範圍 */
    fun onScreenChanged(scaleOnFold: Boolean = true) {
        val dm = context.resources.displayMetrics
        val newW = dm.widthPixels.toDouble()
        val newH = dm.heightPixels.toDouble()
        val oldW = if (lastScreenW > 0.0) lastScreenW else newW
        val oldH = if (lastScreenH > 0.0) lastScreenH else newH

        if (scaleOnFold) {
            val (newPetW, newPetH) = calculatePetSize(dm.widthPixels)
            sizePx = newPetW
            heightPx = newPetH
        } else {
            sizePx = (spec.size * density).toInt().coerceAtLeast(64)
            heightPx = (sizePx * 9 / 16).coerceAtLeast(36)
        }
        canvasView.updateLayoutSize(sizePx, heightPx)

        // 按比例映射位置，避免收合外屏時角色掉出畫面外或擠在一起
        val ratioX = (x / oldW).coerceIn(0.0, 1.0)
        val ratioY = (y / oldH).coerceIn(0.0, 1.0)
        x = (ratioX * newW).coerceIn(0.0, (newW - sizePx).coerceAtLeast(0.0))
        y = (ratioY * newH).coerceIn(0.0, (newH - heightPx).coerceAtLeast(0.0))

        lastScreenW = newW
        lastScreenH = newH
        hideNowPx = 0.0
        hideTargetPx = 0.0
        snapEdge = 0
        push()
        canvasView.invalidate()
    }

    private fun sideAllow(): Double = sizePx * 200.0 / 640.0

    private fun bounds(): Bounds {
        val dm = context.resources.displayMetrics
        return Physics.bounds(
            dm.widthPixels.toDouble(),
            dm.heightPixels.toDouble(),
            sizePx.toDouble(),
            sideAllow(),
        )
    }

    private fun anchorPixel(): Pair<Double, Double> {
        val dm = context.resources.displayMetrics
        val w = dm.widthPixels.toDouble()
        val h = dm.heightPixels.toDouble()
        val d = density.toDouble()
        val left = spec.marginX * d
        val top = spec.marginY * d
        val right = w - sizePx - spec.marginX * d
        val bottom = h - heightPx - spec.marginY * d
        return when (spec.corner) {
            "top-left" -> Pair(left, top)
            "bottom-left" -> Pair(left, bottom)
            "bottom-right" -> Pair(right, bottom)
            else -> Pair(right, top)
        }
    }

    private fun windowX(): Double = x + hideNowPx

    val windowLeftPx: Int get() = windowX().toInt()

    fun resetPosition() {
        mode = Mode.IDLE
        snapEdge = 0
        wake()
        body = Body(x, y, 0.0, 0.0)
        val (ax, ay) = anchorPixel()
        x = ax
        y = ay
        push()
        playIdle()
    }

    fun shiftBy(dx: Double, dy: Double) {
        x += dx
        y += dy
        clampToScreen()
        push()
    }

    fun shiftByVisible(dx: Double, dy: Double) {
        x += dx
        y += dy
        val dm = context.resources.displayMetrics
        x = x.coerceIn(0.0, (dm.widthPixels - sizePx).coerceAtLeast(0).toDouble())
        y = y.coerceIn(0.0, (dm.heightPixels - heightPx).coerceAtLeast(0).toDouble())
        push()
    }

    private fun push() {
        onMove(windowX().toInt(), y.toInt(), sizePx, heightPx)
    }

    fun refreshWindow() = push()

    private fun clampToScreen() {
        val b = bounds()
        x = x.coerceIn(b.minX, b.maxX)
        y = y.coerceIn(b.minY, b.maxY)
    }

    // ---------------------------------------------------------------- 貼邊躲藏

    private fun hideAmountPx(): Double = sizePx * HIDE_RATIO

    private fun wake() {
        lastInteractMs = SystemClock.uptimeMillis()
        if (hidden) setHidden(false)
    }

    private fun setHidden(on: Boolean) {
        val want = if (on && snapEdge != 0) snapEdge * hideAmountPx() else 0.0
        if (want == hideTargetPx) return
        hideTargetPx = want
        if (on != hidden) {
            hidden = on
            Log.i(TAG, "hide=$on offset=${want.toInt()}")
            onHiddenChange?.invoke(on)
        }
    }

    private fun snapIfNearEdge() {
        lastInteractMs = SystemClock.uptimeMillis()
        if (!allowEdgeHide) {
            snapEdge = 0
            setHidden(false)
            return
        }
        val dm = context.resources.displayMetrics
        val w = dm.widthPixels.toDouble()
        val slop = SNAP_SLOP_DP * density
        val leftGap = x
        val rightGap = w - (x + sizePx)
        val edge = when {
            leftGap <= slop -> -1
            rightGap <= slop -> 1
            else -> 0
        }
        if (edge == 0) {
            snapEdge = 0
            setHidden(false)
            return
        }
        snapEdge = edge
        x = if (edge < 0) 0.0 else w - sizePx
        facing = if (edge < 0) 1 else -1
        forcedNoMirror = false
        Log.i(TAG, "snap edge=$edge x=${x.toInt()}")
        push()
        canvasView.invalidate()
    }

    // ---------------------------------------------------------------- 動畫播放

    private fun isPlaying(): Boolean {
        val d = current ?: return false
        return d.isRunning
    }

    private fun play(slug: String, onEnd: (() -> Unit)? = null) {
        if (slug.isEmpty()) {
            onEnd?.invoke()
            return
        }
        loadToken++
        val token = loadToken
        io.execute {
            var d: AnimatedImageDrawable? = null
            try {
                // 依角色 id 讀取各自資料夾：assets/webp/keroro/a058.webp 等
                val src = ImageDecoder.createSource(context.assets, "webp/${spec.id}/$slug.webp")
                val decoded = ImageDecoder.decodeDrawable(src)
                if (decoded is AnimatedImageDrawable) d = decoded
            } catch (t: Throwable) {
                Log.w(TAG, "解碼失敗 ${spec.id}/$slug: ${t.message}")
            }
            canvasView.post {
                if (token != loadToken) return@post
                val dd = d ?: run { onEnd?.invoke(); return@post }
                dd.repeatCount = 1
                dd.callback = canvasView
                current?.stop()
                current = dd
                currentSlug = slug
                dd.start()
                canvasView.invalidate()
                Log.i(TAG, "play ${spec.id}/$slug ${cfg.durationOf(slug)}ms")
                scheduleClipEnd(slug, token, onEnd)
            }
        }
    }

    private fun scheduleClipEnd(slug: String, token: Int, onEnd: (() -> Unit)?) {
        val ms = cfg.durationOf(slug).coerceIn(500, 30_000).toLong()
        canvasView.postDelayed({
            if (token != loadToken) return@postDelayed
            Log.i(TAG, "end ${spec.id}/$slug token=$token cur=$loadToken")
            current?.stop()
            onEnd?.invoke()
        }, ms)
    }

    private fun pickByWeight(items: List<AnimCategory>): AnimCategory? {
        val total = items.sumOf { max(it.weight, 0) }
        if (total <= 0) return items.randomOrNull()
        var r = Random.nextInt(total)
        for (c in items) {
            if (c.weight <= 0) continue
            r -= c.weight
            if (r < 0) return c
        }
        return items.lastOrNull()
    }

    private fun scheduleNext() {
        val wIdle = max(cfg.weightIdle, 0)
        val wTurn = max(cfg.weightTurn, 0)
        val wMove = max(cfg.weightMove, 0)
        val wRandom = 80
        val total = wIdle + wTurn + wMove + wRandom
        var r = Random.nextInt(total.coerceAtLeast(1))
        if (r < wIdle) { playIdle(); return }
        r -= wIdle
        if (r < wTurn) { playTurn(); return }
        r -= wTurn
        if (r < wMove) { playMove(); return }
        playRandomAction()
    }

    private fun playIdle() {
        if (cfg.idle.isEmpty()) { playRandomAction(); return }
        mode = Mode.IDLE
        play(cfg.idle.random()) { scheduleNext() }
    }

    private fun playTurn() {
        if (cfg.turn.isEmpty()) { playIdle(); return }
        facing = if (facing == 1) -1 else 1
        forcedNoMirror = false
        mode = Mode.IDLE
        canvasView.invalidate()
        play(cfg.turn.random()) { scheduleNext() }
    }

    private fun playRandomAction() {
        val cat = pickByWeight(cfg.categories)
        if (cat == null || cat.actions.isEmpty()) { playIdle(); return }
        forcedNoMirror = cat.noMirror
        mode = Mode.IDLE
        play(cat.actions.random()) {
            forcedNoMirror = false
            scheduleNext()
        }
    }

    private fun playMove() {
        if (cfg.moves.isEmpty()) { playIdle(); return }
        if (hidden || hideTargetPx != 0.0) { playIdle(); return }
        val act = cfg.moves.random()
        val scale = sizePx / PetConfig.PET_REF_WIDTH
        val dist = Random.nextDouble(act.minDist, max(act.maxDist, act.minDist + 1.0)) * scale
        val halfW = sizePx / 2.0
        val margin = cfg.moveMargin * density
        val dm = context.resources.displayMetrics
        val centerX = x + halfW
        val targetCenter = centerX + facing * dist
        val minLeft = minOf(margin, (dm.widthPixels - sizePx) / 2.0).coerceAtLeast(0.0)
        val maxLeft = maxOf(minLeft, dm.widthPixels - sizePx - minLeft)
        val leftBound = minLeft + halfW
        val rightBound = maxLeft + halfW
        val clamped = targetCenter.coerceIn(leftBound, rightBound)
        if (abs(clamped - centerX) < 4.0) {
            facing = -facing
            canvasView.invalidate()
            playIdle()
            return
        }
        mode = Mode.MOVE
        moveFromX = x
        moveToX = (clamped - halfW).coerceIn(minLeft, maxLeft)
        moveStartMs = SystemClock.uptimeMillis()
        moveDurationMs = MOVE_WINDOW_MS
        play(act.slug) {
            x = moveToX
            push()
            mode = Mode.IDLE
            snapIfNearEdge()
            scheduleNext()
        }
    }

    // ---------------------------------------------------------------- 觸控

    private fun nowMs(): Double = SystemClock.uptimeMillis().toDouble()

    private fun startThrow(vx: Double, vy: Double) {
        body = Body(x, y, vx, vy)
        mode = Mode.THROW
        playDragIfAny()
    }

    private fun playDragIfAny() {
        if (cfg.drag.isEmpty()) return
        play(cfg.drag.random())
    }

    private fun squash(amount: Double = Physics.SQ_SQUASH) {
        squashAmount = amount
        squashAtMs = SystemClock.uptimeMillis()
        squashActive = true
        canvasView.invalidate()
    }

    private fun onTap() {
        wake()
        squash(Physics.SQ_SQUASH)
        onTap?.invoke()
        if (cfg.clicks.isEmpty()) { playIdle(); return }
        mode = Mode.IDLE
        forcedNoMirror = false
        play(cfg.clicks.random()) { scheduleNext() }
    }

    // ---------------------------------------------------------------- 每幀

    fun tick(): Boolean {
        val now = SystemClock.uptimeMillis()
        var active = false

        when (mode) {
            Mode.DRAG -> {
                val dt = 1.0 / 60.0
                dragVX = Physics.springStep(dragVX, x, dragTargetX, dt)
                dragVY = Physics.springStep(dragVY, y, dragTargetY, dt)
                x += dragVX * dt
                y += dragVY * dt
                clampToScreen()
                push()
                active = true
            }
            Mode.THROW -> {
                val b = bounds()
                val vyBefore = body.vy
                val r = Physics.throwStep(Body(x, y, body.vx, body.vy), 1.0 / 60.0, b, cfg.physics)
                x = r.body.x
                y = r.body.y
                body = r.body
                if (r.bounced && abs(r.body.y - b.maxY) < 1.5 && abs(vyBefore) > Physics.SQ_SOFT_SPEED) {
                    squash(Physics.landingSquash(vyBefore))
                }
                push()
                if (r.atRest) {
                    mode = Mode.IDLE
                    snapIfNearEdge()
                    playIdle()
                    onSettled?.invoke()
                } else {
                    active = true
                }
            }
            Mode.MOVE -> {
                val elapsed = now - moveStartMs
                val p = (elapsed.toDouble() / moveDurationMs).coerceIn(0.0, 1.0)
                val eased = if (p < 0.2) (p / 0.2).let { it * it * (3 - 2 * it) * 0.2 }
                else if (p > 0.8) 1.0 - ((1 - p) / 0.2).let { it * it * (3 - 2 * it) } * 0.2
                else p
                x = moveFromX + (moveToX - moveFromX) * eased
                push()
                active = p < 1.0
            }
            Mode.IDLE -> {}
        }

        if (!dragging) {
            val dm = context.resources.displayMetrics
            val slop = SNAP_SLOP_DP * density
            val near = when {
                x <= slop -> -1
                dm.widthPixels - (x + sizePx) <= slop -> 1
                else -> 0
            }
            if (near != snapEdge) {
                snapEdge = near
                if (near == 0 && hidden) setHidden(false)
            }
        }
        if (allowEdgeHide && !hidden && snapEdge != 0 && now - lastInteractMs > HIDE_DELAY_MS) {
            setHidden(true)
        }
        if (hideNowPx != hideTargetPx) {
            val diff = hideTargetPx - hideNowPx
            hideNowPx = if (abs(diff) < 1.0) hideTargetPx else hideNowPx + diff * HIDE_LERP
            push()
            active = true
        }

        if (squashActive) {
            val u = (now - squashAtMs).toDouble() / Physics.SQ_DURATION_MS
            if (u >= 1.0) {
                squashActive = false
            } else {
                active = true
            }
            canvasView.invalidate()
            active = true
        }

        return active
    }

    fun start() {
        val (ax, ay) = anchorPixel()
        x = ax
        y = ay
        lastInteractMs = SystemClock.uptimeMillis()
        push()
        playIdle()
    }

    fun release() {
        loadToken++
        current?.stop()
        current = null
    }

    fun playAction(slug: String) {
        wake()
        mode = Mode.IDLE
        dragging = false
        pressed = false
        forcedNoMirror = false
        play(slug) { scheduleNext() }
    }

    fun flip() {
        facing = if (facing == 1) -1 else 1
        forcedNoMirror = false
        canvasView.invalidate()
    }

    // ---------------------------------------------------------------- 畫布

    inner class PetCanvas(ctx: Context) : View(ctx), Drawable.Callback {
        init {
            setWillNotDraw(false)
        }

        fun updateLayoutSize(w: Int, h: Int) {
            val lp = layoutParams ?: return
            lp.width = w
            lp.height = h
            layoutParams = lp
        }

        override fun onDraw(canvas: Canvas) {
            super.onDraw(canvas)
            val d = current ?: return
            val w = width.toFloat()
            val h = height.toFloat()
            val mirror = !forcedNoMirror && facing < 0
            var sy = 1.0
            if (squashActive) {
                val u = ((SystemClock.uptimeMillis() - squashAtMs).toDouble() / Physics.SQ_DURATION_MS)
                    .coerceIn(0.0, 1.0)
                sy = Physics.squashScale(u, squashAmount)
            }
            canvas.save()
            canvas.translate(w / 2f, h)
            canvas.scale(if (mirror) -1f else 1f, sy.toFloat())
            canvas.translate(-w / 2f, -h)
            d.setBounds(0, 0, width, height)
            d.draw(canvas)
            canvas.restore()
        }

        override fun invalidateDrawable(who: Drawable) = invalidate()
        override fun scheduleDrawable(who: Drawable, what: Runnable, whenMs: Long) {
            postDelayed(what, whenMs)
        }

        override fun unscheduleDrawable(who: Drawable, what: Runnable) {
            removeCallbacks(what)
        }

        override fun onTouchEvent(event: MotionEvent): Boolean {
            val rawX = event.rawX.toDouble()
            val rawY = event.rawY.toDouble()
            when (event.actionMasked) {
                MotionEvent.ACTION_DOWN -> {
                    wake()
                    downRawX = rawX
                    downRawY = rawY
                    downAtMs = nowMs()
                    grabDX = rawX - windowX()
                    grabDY = rawY - this@Pet.y
                    dragging = false
                    pressed = true
                    Sfx.press()
                    longPressFired = false
                    canvasView.removeCallbacks(longPressRunnable)
                    canvasView.postDelayed(longPressRunnable, 450L)
                    mode = Mode.IDLE
                    trail.clear()
                    trail.add(DragSample(downAtMs, rawX, rawY))
                    body = Body(this@Pet.x, this@Pet.y, 0.0, 0.0)
                    return true
                }
                MotionEvent.ACTION_MOVE -> {
                    trail.add(DragSample(nowMs(), rawX, rawY))
                    if (trail.size > 64) trail.removeAt(0)
                    val dist = Math.hypot(rawX - downRawX, rawY - downRawY)
                    if (!dragging && dist > DRAG_SLOP_DP * density) {
                        dragging = true
                        pressed = false
                        canvasView.removeCallbacks(longPressRunnable)
                        playDragIfAny()
                    }
                    if (dragging) {
                        mode = Mode.DRAG
                        dragTargetX = rawX - grabDX - hideNowPx
                        dragTargetY = rawY - grabDY
                        dragVX = 0.0
                        dragVY = 0.0
                        val wx = windowX()
                        if (dragTargetX > wx + 2) { facing = 1; forcedNoMirror = false }
                        else if (dragTargetX < wx - 2) { facing = -1; forcedNoMirror = false }
                    }
                    return true
                }
                MotionEvent.ACTION_UP -> {
                    pressed = false
                    canvasView.removeCallbacks(longPressRunnable)
                    val now = nowMs()
                    if (longPressFired) {
                        longPressFired = false
                        dragging = false
                        return true
                    }
                    if (dragging && hideNowPx != 0.0) {
                        this@Pet.x += hideNowPx
                        hideNowPx = 0.0
                        hideTargetPx = 0.0
                    }
                    if (!dragging) {
                        Sfx.release()
                        onTap()
                    } else {
                        val trimmed = Physics.trimTrail(trail, now)
                        val v = Physics.estimateReleaseVelocity(trimmed, now, cfg.physics)
                        if (v == null) {
                            mode = Mode.IDLE
                            snapIfNearEdge()
                            playIdle()
                            onSettled?.invoke()
                        } else {
                            startThrow(v.first, v.second)
                            onThrown?.invoke()
                        }
                    }
                    dragging = false
                    return true
                }
                MotionEvent.ACTION_CANCEL -> {
                    pressed = false
                    canvasView.removeCallbacks(longPressRunnable)
                    dragging = false
                    mode = Mode.IDLE
                    return true
                }
            }
            return super.onTouchEvent(event)
        }
    }
}
