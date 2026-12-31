extends Control
## 해/달 단추, 지도 단추와 펼친 지도, 조이스틱 자국. 지도는 둘러보기용이다: 열여섯 자리 가운데 하나를 누르면 그리로 옮긴다.

const NAMES := ["저수지와 개울", "참나무 숲", "소나무 숲", "돌무더기 비탈", "작은 동굴", "계곡 길", "암벽 아래", "암벽 옆 가파른 길", "꽃이 핀 평원", "평원 끝", "빽빽한 숲", "둥근 풀밭", "키 작은 나무숲", "바위 능선", "마지막 오르막", "정상"]
const MAP := Rect2(-260, -1520, 1200, 1680)      ## 지도 그림이 담은 땅 (tools/make_map.py 의 X0, Z0, 폭, 길이)
const INK := Color(0.24, 0.15, 0.10)
const RED := Color(0.62, 0.17, 0.11)
const PAPER := Color(0.95, 0.92, 0.82)

@export var walker: Walker
@export var mountain: Node3D
@export var paper: Texture2D
@export var font: Font

var shown := false                    # 지도를 펼쳤는지
var _open := 0.0                      # 펼쳐진 정도
var _r := 26.0
var _sheet := Rect2()
var _turn := false                    # 가로 화면에서는 지도를 눕힌다 (왼쪽이 산 아래)
var _marks := PackedVector2Array()
var _rects: Array[Rect2] = []
var _fs := 20
var _mr := 10.0
var _press := Vector2.INF
var _touched := -10000
var _grab := false                    # 지도를 펼치기 전에 마우스를 잡고 있었는지
var _wait := 0.0
var _got := 1.0                       # 기다리는 칸을 얼마나 받았는지
var _here := 0
var _said := 0.0                      # 새 칸에 들어선 뒤로 지난 시간


func _button(i: int) -> Vector2:
	return Vector2(size.x - _r * 1.9, _r * (1.9 + 2.6 * i))


func _process(dt: float) -> void:
	_r = minf(size.x, size.y) * (0.06 if DisplayServer.is_touchscreen_available() else 0.036)      # 손가락으로 누를 때는 크게
	_open = move_toward(_open, 1.0 if shown else 0.0, dt * 6.0)
	var s: Segments = mountain.segments
	s.short = maxf(s.short - dt, 0.0)
	_wait = _wait + dt if mountain.going() or s.short > 0.0 else 0.0
	if _wait > 0.0:
		_got = 1.0
		for k: int in s.wanted() if s.short > 0.0 else [s.here]: _got = minf(_got, s.arrived(k))
	_said += dt
	if mountain.segments.here != _here:
		_here = mountain.segments.here
		_said = 0.0
	queue_redraw()


func _input(e: InputEvent) -> void:
	if e is InputEventKey:
		if not e.pressed or e.echo:
			return
		if e.physical_keycode == KEY_M or (shown and e.keycode == KEY_ESCAPE):
			flip()
		elif e.physical_keycode == KEY_N:
			mountain.toggle()
		else:
			return
		get_viewport().set_input_as_handled()
		return
	var touch := e is InputEventScreenTouch
	if touch or e is InputEventScreenDrag:
		_touched = Time.get_ticks_msec()
	elif not e is InputEventMouse or Time.get_ticks_msec() - _touched < 1000:
		return
	if touch or (e is InputEventMouseButton and e.button_index == MOUSE_BUTTON_LEFT and Input.mouse_mode != Input.MOUSE_MODE_CAPTURED):
		var p: Vector2 = e.position
		if e.pressed:
			_press = Vector2.INF
			for i in 2:
				if p.distance_to(_button(i)) < _r * 1.35:
					if i == 0: mountain.toggle()
					else: flip()
					get_viewport().set_input_as_handled()
					return
			if shown: _press = p
		elif shown and _press.distance_to(p) < 16.0:
			_pick(p)
	if shown:
		get_viewport().set_input_as_handled()


func flip() -> void:
	if mountain.going():
		return
	shown = not shown
	walker.hold(shown)
	if shown:
		_grab = Input.mouse_mode == Input.MOUSE_MODE_CAPTURED
		Input.mouse_mode = Input.MOUSE_MODE_VISIBLE
	elif _grab:
		Input.mouse_mode = Input.MOUSE_MODE_CAPTURED


func _pick(p: Vector2) -> void:
	var best := 1e9
	var at := -1
	for i in _marks.size():
		var d := minf(_marks[i].distance_to(p) - _mr * 1.6, 0.0 if _rects[i].grow(3.0).has_point(p) else 1e9)
		if d < best:
			best = d
			at = i
	if at < 0 or best > 10.0:
		if not _sheet.has_point(p): flip()        # 종이 바깥을 누르면 접는다
		return
	flip()
	mountain.go(at)


# ---------------------------------------------- 그리기
func _draw() -> void:
	if walker._move_id != Walker.NONE and not shown:
		var q := walker.stick_center()
		var r := walker.stick_size()
		draw_arc(q, r, 0, TAU, 48, Color(1, 1, 1, 0.22), 2.0, true)
		draw_circle(q + walker.stick() * r, r * 0.34, Color(1, 1, 1, 0.24))
	if _here > 0 and _open < 0.01 and font:
		var a := smoothstep(0.2, 0.9, _said) * smoothstep(4.2, 3.0, _said)
		if a > 0.0:
			var fs := int(clampf(minf(size.x, size.y) * 0.052, 18.0, 44.0))
			var t := "%d. %s" % [_here, NAMES[_here - 1]]
			var p := Vector2(fs * 0.8, size.y - fs * 0.9)
			draw_string_outline(font, p, t, HORIZONTAL_ALIGNMENT_LEFT, -1, fs, maxi(fs / 6, 3), Color(0, 0, 0, 0.45 * a))
			draw_string(font, p, t, HORIZONTAL_ALIGNMENT_LEFT, -1, fs, Color(1, 1, 1, 0.92 * a))
	if _wait > 0.7:                                   # 옮겨 갈 곳을 불러오는 중
		var k := minf((_wait - 0.7) * 2.0, 1.0)
		var c := size / 2.0
		if _got < 1.0:                            # 내려받는 만큼 테두리가 찬다
			draw_arc(c, _r * 0.9, 0.0, TAU, 48, Color(1, 1, 1, 0.22 * k), 3.0, true)
			draw_arc(c, _r * 0.9, -PI / 2.0, -PI / 2.0 + TAU * maxf(_got, 0.02), 48, Color(1, 1, 1, 0.85 * k), 3.0, true)
		else:
			var a := fmod(_wait * 4.0, TAU)
			draw_arc(c, _r * 0.9, a, a + 4.4, 40, Color(1, 1, 1, 0.7 * k), 3.0, true)
	if _open > 0.0:
		_draw_map(_open * _open * (3.0 - 2.0 * _open))
	_draw_buttons()


func _draw_buttons() -> void:
	var ink := Color(1, 1, 1, 0.96)
	for i in 2:
		draw_circle(_button(i), _r, Color(0, 0, 0, 0.28 if _open < 0.5 else 0.5))
		draw_arc(_button(i), _r, 0, TAU, 40, Color(1, 1, 1, 0.45), 1.5, true)
	var c := _button(0)
	if mountain.night:                         # 밤: 해를 누르면 낮이 된다
		draw_circle(c, _r * 0.30, ink, true, -1, true)
		for i in 8:
			var d := Vector2.RIGHT.rotated(TAU * i / 8.0)
			draw_line(c + d * _r * 0.46, c + d * _r * 0.66, ink, 2.0, true)
	else:                                      # 낮: 달을 누르면 밤이 된다
		var pts := PackedVector2Array()
		var q := 1.05                              # 초승달: 바깥 호를 갔다가 안쪽 호로 돌아온다
		for i in 25: pts.append(c + Vector2.LEFT.rotated(-0.5 + lerpf(-PI + q, PI - q, i / 24.0)) * _r * 0.50)
		for i in range(1, 24): pts.append(c + _inner(q, 1.0 - i / 24.0) * _r)
		draw_colored_polygon(pts, ink)
		pts.append(pts[0])
		draw_polyline(pts, ink, 1.2, true)         # 가장자리를 매끈하게
	c = _button(1)
	if shown:
		for s: float in [-1.0, 1.0]: draw_line(c + Vector2(-0.34, -0.34 * s) * _r, c + Vector2(0.34, 0.34 * s) * _r, ink, 2.4, true)
	else:                                      # 세 겹으로 접은 지도
		var x := [-0.54, -0.18, 0.18, 0.54]
		var y := [0.10, -0.08, 0.10, -0.08]
		for i in 4: draw_line(c + Vector2(x[i], y[i] - 0.40) * _r, c + Vector2(x[i], y[i] + 0.36) * _r, ink, 1.8, true)
		for i in 3:
			for k: float in [-0.40, 0.36]: draw_line(c + Vector2(x[i], y[i] + k) * _r, c + Vector2(x[i + 1], y[i + 1] + k) * _r, ink, 1.8, true)


func _inner(q: float, k: float) -> Vector2:
	# 바깥 호의 두 끝을 지나면서 왼쪽으로 덜 부푼 호
	var a := Vector2.LEFT.rotated(-PI + q) * 0.50
	var y := lerpf(a.y, -a.y, k)
	return Vector2(a.x - 0.50 * 0.42 * (1.0 - pow(y / a.y, 2.0)) * 1.35, y).rotated(-0.5)


func _on_sheet(p: Vector3) -> Vector2:
	var q := (Vector2(p.x, p.z) - MAP.position) / MAP.size
	return _sheet.position + (Vector2(1.0 - q.y, q.x) if _turn else q) * _sheet.size


## 종이의 크기와, 이름이 서로 겹치지 않는 자리를 정한다
func _lay_out() -> void:
	_turn = size.x > size.y
	var side := MAP.size.x / MAP.size.y                 # 짧은 변 / 긴 변
	var room := size - Vector2(_r * 7.6 if _turn else _r * 0.6, _r * 0.8 if _turn else _r * 8.0)
	var s := Vector2(room.x, room.x * side) if _turn else Vector2(room.x, room.x / side)
	if s.y > room.y: s = Vector2(room.y / side, room.y) if _turn else Vector2(room.y * side, room.y)
	var sheet := Rect2((size - s) / 2.0, s)
	if sheet == _sheet and not _rects.is_empty():
		return
	_sheet = sheet
	_mr = maxf(minf(s.x, s.y) * 0.0175, 8.0)
	_fs = int(clampf(minf(s.x, s.y) * 0.044, 15.0, 40.0))
	_marks.clear()
	_rects.clear()
	var w: WorldData = mountain.segments.world
	var trail := PackedVector2Array()
	for i in range(0, w.path.size(), 3): trail.append(_on_sheet(w.path[i]))
	for i in 16: _marks.append(_on_sheet(w.path[w.spot_at[i]]))
	for i in 16:
		var t := font.get_string_size(NAMES[i], HORIZONTAL_ALIGNMENT_LEFT, -1, _fs)
		t.y = _fs * 0.98
		var best := 1e9
		var pick := Rect2()
		for k in 16:
			var d := Vector2.RIGHT.rotated(TAU * k / 16.0)
			var r := Rect2(_marks[i] + d * (_mr * 1.55) + Vector2((d.x - 1.0) * t.x, (d.y - 1.0) * t.y) / 2.0, t)
			var bad := 0.12 * absf(d.y) + (0.05 if d.x < 0.0 else 0.0)
			if not _sheet.grow(-4.0).encloses(r): bad += 20.0
			for q in trail: bad += 0.7 if r.has_point(q) else 0.0
			for j in 16: bad += 6.0 if j != i and r.grow(_mr * 1.1).has_point(_marks[j]) else 0.0
			for q in _rects: bad += 9.0 if r.grow(1.0).intersects(q) else 0.0
			if bad < best:
				best = bad
				pick = r
		_rects.append(pick)


func _draw_map(a: float) -> void:
	_lay_out()
	draw_rect(Rect2(Vector2.ZERO, size), Color(0.03, 0.025, 0.02, 0.72 * a))
	var slide := Vector2(0, (1.0 - a) * size.y * 0.05)
	draw_set_transform(slide)
	draw_rect(Rect2(_sheet.position + Vector2(5, 7), _sheet.size), Color(0, 0, 0, 0.35 * a))
	if _turn: draw_set_transform(Vector2(_sheet.end.x, _sheet.position.y) + slide, PI / 2.0)
	draw_texture_rect(paper, Rect2(Vector2.ZERO, Vector2(_sheet.size.y, _sheet.size.x)) if _turn else _sheet, false, Color(1, 1, 1, a))
	draw_set_transform(slide)
	for i in 16:
		var p := _marks[i]
		var on: bool = i + 1 == _here
		draw_circle(p, _mr + 1.6, Color(PAPER, a), true, -1, true)
		draw_circle(p, _mr, Color(RED if on else INK, a), true, -1, true)
		var n := str(i + 1)
		var ns := int(_mr * 1.75)
		var w := font.get_string_size(n, HORIZONTAL_ALIGNMENT_LEFT, -1, ns)
		draw_string(font, p + Vector2(-w.x / 2.0, ns * 0.31), n, HORIZONTAL_ALIGNMENT_LEFT, -1, ns, Color(PAPER, a))
		var q := _rects[i].position + Vector2(0, _fs * 0.78)
		draw_string_outline(font, q, NAMES[i], HORIZONTAL_ALIGNMENT_LEFT, -1, _fs, maxi(_fs / 4, 4), Color(PAPER, 0.85 * a))
		draw_string(font, q, NAMES[i], HORIZONTAL_ALIGNMENT_LEFT, -1, _fs, Color(RED if on else INK, a))
	# 지금 서 있는 곳과 보는 쪽
	var me := _on_sheet(walker.position)
	var d := (_on_sheet(walker.position - Basis(Vector3.UP, walker.yaw).z * 10.0) - me).normalized()
	var s := _mr * (1.0 + 0.12 * sin(Time.get_ticks_msec() * 0.005))
	draw_colored_polygon(PackedVector2Array([me + d * s * 2.3, me + d.orthogonal() * s * 0.75, me - d.orthogonal() * s * 0.75]), Color(RED, a))
	draw_circle(me, s * 0.80, Color(PAPER, a), true, -1, true)
	draw_circle(me, s * 0.55, Color(RED, a), true, -1, true)
	draw_set_transform(Vector2.ZERO)
