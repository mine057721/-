extends SceneTree
## 걷기 시험. 화면 없이 돈다: godot --headless --path . --script res://tools/walk_test.gd -- <길 가운데 점들.json> <지나간 자리.csv>

const DT := 1.0 / 30.0
var w: Walker
var bad := 0


func key(code: Key, down: bool) -> void:
	var e := InputEventKey.new()
	e.physical_keycode = code
	e.keycode = code
	e.pressed = down
	Input.parse_input_event(e)
	Input.flush_buffered_events()


func check(ok: bool, what: String) -> void:
	print("  ", "통과" if ok else "실패", "  ", what)
	if not ok:
		bad += 1


func _initialize() -> void:
	var a := OS.get_cmdline_user_args()
	var s: Node3D = load("res://mountain/mountain.tscn").instantiate()
	root.add_child(s)
	await process_frame
	w = s.get_node("Walker")
	w.set_process(false)
	var data := w.scatter.data
	var line: Array = JSON.parse_string(FileAccess.get_file_as_string(a[0]))
	var out := FileAccess.open(a[1], FileAccess.WRITE)

	# 1. 길을 따라 처음부터 끝까지, 그리고 되돌아오기
	for back in [false, true]:
		var pts := line.duplicate()
		if back: pts.reverse()
		w.position = Vector3(pts[0][0], 0, pts[0][1])
		w._ready()
		key(KEY_W, true)
		var i := 0
		var t := 0.0
		var stall := 0.0
		var jump := 0.0
		var low := 9.0
		while i < pts.size() - 1 and t < 400.0:
			var p := Vector2(w.position.x, w.position.z)
			while i < pts.size() - 1 and p.distance_to(Vector2(pts[i][0], pts[i][1])) < 1.5: i += 1
			var d := Vector2(pts[i][0], pts[i][1]) - p
			w.yaw = atan2(-d.x, -d.y)
			var y0 := w.position.y
			w._process(DT)
			t += DT
			var q := Vector2(w.position.x, w.position.z)
			stall = stall + DT if q.distance_to(p) < 0.004 else 0.0
			jump = maxf(jump, absf(w.position.y - y0))
			low = minf(low, w.cam.global_position.y - data.height(q.x, q.y))
			if stall > 1.0: break
		key(KEY_W, false)
		check(i >= pts.size() - 1, "%s 길을 끝까지 걸었다: %.0f초, 마지막 자리 (%.1f, %.1f), 한 번에 가장 크게 오르내린 높이 %.3fm, 눈높이 최소 %.2fm" % ["내려가는" if back else "올라가는", t, w.position.x, w.position.z, jump, low])
		check(jump < 0.12, "덜컥거리지 않는다")

	# 2. 아무 데서나 아무 쪽으로 걸어 보기. 지나간 자리는 파일로 남겨 물에 들어갔는지 따로 확인한다
	var r := RandomNumberGenerator.new()
	r.seed = 7
	var stuck := 0
	var inside := 0
	for n in 60:
		var c: Array = line[r.randi() % line.size()]
		w.position = Vector3(c[0], 0, c[1])
		w._vel = Vector2.ZERO
		w._ready()
		key(KEY_W, true)
		key(KEY_SHIFT, true)
		w.yaw = r.randf_range(-PI, PI)
		for k in 450:
			if k % 45 == 0: w.yaw += r.randf_range(-1.6, 1.6)
			w._process(DT)
			if k % 5 == 0: out.store_line("%.3f,%.3f,%.3f" % [w.position.x, w.position.z, w.position.y])
		key(KEY_SHIFT, false)
		var p := w.position
		for q: int in w.scatter._tree_grid.get(Vector2i((Vector2(p.x, p.z) / Scatter.CELL).floor()), PackedInt32Array()):
			if Vector2(p.x, p.z).distance_to(w.scatter._tree_pos[q]) < 0.3: inside += 1
		var free := 0.0
		for k in 8:
			w.position = p
			w._vel = Vector2.ZERO
			w.yaw = TAU * k / 8.0
			for m in 30: w._process(DT)
			free = maxf(free, Vector2(w.position.x - p.x, w.position.z - p.z).length())
		key(KEY_W, false)
		if free < 0.7: stuck += 1
	check(stuck == 0, "어디서도 갇히지 않는다 (갇힌 곳 %d / 60)" % stuck)
	check(inside == 0, "나무줄기 속에 서지 않는다 (%d)" % inside)

	# 3. 손가락: 왼쪽을 위로 끌면 앞으로 가고, 오른쪽을 끌면 고개가 돌아간다. 두 손가락 함께
	var size := root.get_visible_rect().size
	w.position = Vector3(line[8][0], 0, line[8][1])
	w._vel = Vector2.ZERO
	w.yaw = 0.0
	w.pitch = 0.0
	w._ready()
	var touch := func(id: int, p: Vector2, down: bool) -> void:
		var e := InputEventScreenTouch.new()
		e.index = id; e.position = p; e.pressed = down
		w._unhandled_input(e)
	var drag := func(id: int, p: Vector2, rel: Vector2) -> void:
		var e := InputEventScreenDrag.new()
		e.index = id; e.position = p; e.relative = rel
		w._unhandled_input(e)
	var z0 := w.position.z
	touch.call(0, size * Vector2(0.2, 0.7), true)
	drag.call(0, size * Vector2(0.2, 0.7) + Vector2(0, -60), Vector2(0, -60))
	touch.call(1, size * Vector2(0.8, 0.5), true)
	drag.call(1, size * Vector2(0.8, 0.5) + Vector2(50, 20), Vector2(50, 20))
	var yaw := w.yaw
	w.yaw = 0.0
	for k in 60: w._process(DT)
	check(w.position.z < z0 - 1.0, "왼쪽 끌기로 앞으로 간다 (%.2fm)" % (z0 - w.position.z))
	check(yaw < -0.05 and w.pitch < -0.02, "오른쪽 끌기로 오른쪽 아래를 본다 (%.2f, %.2f)" % [yaw, w.pitch])
	touch.call(0, Vector2.ZERO, false)
	touch.call(1, Vector2.ZERO, false)
	for k in 60: w._process(DT)
	check(w._vel.length() < 0.01, "손을 떼면 멈춘다")

	# 웹에서는 손가락이 둘일 때 relative 가 엉뚱하게 온다. 아이폰은 손가락 번호가 음수일 수도 있다
	w.yaw = 0.0
	touch.call(-700, size * Vector2(0.2, 0.7), true)
	touch.call(-701, size * Vector2(0.8, 0.5), true)
	var most := 0.0
	for k in range(1, 21):
		var was := w.yaw
		drag.call(-700, size * Vector2(0.2, 0.7) + Vector2(0, -k), size * Vector2(-0.6, 0.2))
		drag.call(-701, size * Vector2(0.8, 0.5) + Vector2(-4 * k, 0), size * Vector2(0.6, -0.2))
		most = maxf(most, absf(angle_difference(was, w.yaw)))
	var due := 3.4 / minf(size.x, size.y)
	check(absf(angle_difference(80.0 * due, w.yaw)) < 0.001 and most < 4.1 * due, "두 손가락을 같이 움직여도 화면이 튀지 않는다 (4px 끌 때마다 %.1fpx)" % (most / due))
	check(w.stick().y < -0.1, "번호가 음수인 손가락으로도 걷는다")
	touch.call(-700, Vector2.ZERO, false)
	touch.call(-701, Vector2.ZERO, false)

	# 4. 숲 목록을 새로 짜는 데 걸리는 시간
	var worst := 0
	var sum := 0
	var cnt := 0
	for c: Array in line:
		w.position = Vector3(c[0], data.height(c[0], c[1]), c[1])
		w.rotation.y = r.randf_range(-PI, PI)
		var t := Time.get_ticks_usec()
		w.scatter.refresh(w.cam)
		t = Time.get_ticks_usec() - t
		worst = maxi(worst, t)
		sum += t
		cnt += 1
	print("  숲 새로 짜기: 평균 %.2fms, 가장 길 때 %.2fms (%d번)" % [sum / 1000.0 / cnt, worst / 1000.0, cnt])
	print("실패 ", bad)
	quit(1 if bad else 0)
