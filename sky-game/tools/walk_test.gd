extends SceneTree
## 걷기 시험. 화면 없이 돈다: godot --headless --path . --script res://tools/walk_test.gd -- <지나간 자리.csv>
## 산을 저수지에서 정상까지 걸어 올라갔다가 뛰어 내려오고, 칸마다 아무 쪽으로나 뛰어다녀 본다. 칸을 올리고 내리는 것도 함께 본다.

const DT := 1.0 / 30.0
var w: Walker
var g: Segments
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


## 서 있는 곳 둘레의 칸을 다 올린다
func bring() -> void:
	g.locate(w.position)
	g.work(Time.get_ticks_usec() + 100_000_000)


func put(p: Vector3, yaw := 0.0) -> void:
	w.position = p
	bring()
	w.stand(p.x, p.z, yaw, 0.0)


func _initialize() -> void:
	var a := OS.get_cmdline_user_args()
	var s: Node3D = load("res://mountain/mountain.tscn").instantiate()
	w = s.get_node("Walker")
	w.frozen = true                                   # 시험이 직접 걷게 한다
	root.add_child(s)
	await process_frame
	g = s.get_node("Segments")
	for n in [w, g, s, s.get_node("Scatter")]: n.set_process(false)
	w.frozen = false
	var line := g.world.path
	put(line[2])
	while not g.can_stand(line[0].x, line[0].z): line.remove_at(0)      # 길의 맨 처음 몇 걸음은 갈 수 있는 땅의 바깥이다
	var out := FileAccess.open(a[0], FileAccess.WRITE)

	# 1. 저수지에서 정상까지 걸어 올라가고, 뛰어서 되돌아온다
	for back in [false, true]:
		var pts := line.duplicate()
		if back: pts.reverse()
		put(pts[0])
		key(KEY_W, true)
		if back: key(KEY_SHIFT, true)
		var i := 0
		var n := 0
		var stall := 0.0
		var jump := 0.0
		var at := Vector3.ZERO
		var low := 9.0
		var most := 0
		var seen := {}
		while i < pts.size() - 1 and n < 200000:
			var p := Vector2(w.position.x, w.position.z)
			while i < pts.size() - 1 and p.distance_to(Vector2(pts[i].x, pts[i].z)) < 1.2: i += 1
			var d := Vector2(pts[i].x, pts[i].z) - p
			w.yaw = atan2(-d.x, -d.y)
			var y0 := w.position.y
			w._process(DT)
			n += 1
			if n % 15 == 0:
				bring()
				seen[g.here] = true
				most = maxi(most, g._nodes.size())
			var q := Vector2(w.position.x, w.position.z)
			stall = stall + DT if q.distance_to(p) < 0.004 else 0.0
			if absf(w.position.y - y0) > jump:
				jump = absf(w.position.y - y0)
				at = w.position
			low = minf(low, w.cam.global_position.y - g.height(q.x, q.y))
			if stall > 1.0: break
		key(KEY_W, false)
		key(KEY_SHIFT, false)
		check(i >= pts.size() - 1, "%s 길을 끝까지 갔다: %.0f초, 마지막 자리 (%.1f, %.1f), 눈높이 최소 %.2fm" % ["뛰어 내려오는" if back else "걸어 올라가는", n * DT, w.position.x, w.position.z, low])
		check(jump < (0.32 if back else 0.14), "덜컥거리지 않는다 (한 번에 가장 크게 오르내린 높이 %.3fm, (%.1f, %.1f))" % [jump, at.x, at.z])
		check(seen.size() == 16 and most <= 6, "열여섯 칸을 모두 지났고, 한꺼번에 올라와 있던 칸은 많아야 %d개" % most)

	# 2. 칸마다 아무 데서나 아무 쪽으로 뛰어 보기. 지나간 자리는 파일로 남겨 물이나 낭떠러지에 들어갔는지 따로 확인한다
	var r := RandomNumberGenerator.new()
	r.seed = 7
	var stuck := 0
	var inside := 0
	var fell := 0
	var steep := 0.0
	var where := Vector3.ZERO
	const TRY := 192
	for n in TRY:
		var k0 := n * 16 / TRY
		var b := g.world.bounds
		put(line[r.randi_range(b[k0] + 1, b[k0 + 1] - 2)], r.randf_range(-PI, PI))
		key(KEY_W, true)
		key(KEY_SHIFT, true)
		for k in 450:
			if k % 45 == 0:
				w.yaw += r.randf_range(-1.6, 1.6)
				bring()
			var from := w.position
			w._process(DT)
			var h := absf(g.height(w.position.x, w.position.z) - g.height(from.x, from.z))
			var l := Vector2(from.x, from.z).distance_to(Vector2(w.position.x, w.position.z))
			if h > 0.6: fell += 1
			if l > 0.03 and h / l > steep:
				steep = h / l
				where = w.position
			if k % 5 == 0: out.store_line("%.3f,%.3f,%.3f" % [w.position.x, w.position.z, g.height(w.position.x, w.position.z)])
		key(KEY_SHIFT, false)
		var p := w.position
		for c: Array in w.scatter._tree_grid.get(Vector2i((Vector2(p.x, p.z) / Scatter.CELL).floor()), []):
			for q: Vector2 in c[1]:
				if Vector2(p.x, p.z).distance_to(q) < 0.3: inside += 1
		var free := 0.0
		for k in 8:
			w.stand(p.x, p.z, TAU * k / 8.0)
			for m in 30: w._process(DT)
			free = maxf(free, Vector2(w.position.x - p.x, w.position.z - p.z).length())
		key(KEY_W, false)
		if free < 0.7:
			stuck += 1
			print("    갇힌 곳 (%.1f, %.1f)" % [p.x, p.z])
	check(stuck == 0, "어디서도 갇히지 않는다 (갇힌 곳 %d / %d)" % [stuck, TRY])
	check(inside == 0, "나무줄기 속에 서지 않는다 (%d)" % inside)
	check(fell == 0, "낭떠러지로 떨어지지 않는다 (%d번, 가장 가파른 걸음 %.2f, (%.1f, %.1f))" % [fell, steep, where.x, where.z])

	# 3. 손가락: 왼쪽을 위로 끌면 앞으로 가고, 오른쪽을 끌면 고개가 돌아간다. 두 손가락 함께
	var size := root.get_visible_rect().size
	put(line[18])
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

	# 4. 지도로 옮겨 다니기: 어디로 가도 땅 위에 선다
	var ok := true
	for i in 16:
		await s.go(i, false)
		ok = ok and g.here == i + 1 and g.can_stand(w.position.x, w.position.z) and absf(w.position.y - g.height(w.position.x, w.position.z)) < 0.01
	check(ok, "지도의 열여섯 자리로 모두 옮겨 간다")

	# 5. 숲 목록을 새로 짜는 데 걸리는 시간
	var worst := 0
	var sum := 0
	var cnt := 0
	for i in range(4, line.size(), 5):
		put(line[i], r.randf_range(-PI, PI))
		for k in 3:                                   # 가까운 것, 그림 나무, 나무 떼를 한 번씩
			var t := Time.get_ticks_usec()
			w.scatter.refresh(w.cam)
			t = Time.get_ticks_usec() - t
			worst = maxi(worst, t)
			sum += t
			cnt += 1
	print("  숲 새로 짜기: 평균 %.2fms, 가장 길 때 %.2fms (%d번)" % [sum / 1000.0 / cnt, worst / 1000.0, cnt])
	print("실패 ", bad)
	quit(1 if bad else 0)
