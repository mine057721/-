extends Control
## 해/달 단추와 조이스틱 자국. 글자 없이 그림만 쓴다.

@export var walker: Walker
@export var mountain: Node3D
var _r := 26.0


func _center() -> Vector2:
	return Vector2(size.x - _r * 1.9, _r * 1.9)


func _process(_d: float) -> void:
	_r = minf(size.x, size.y) * (0.06 if DisplayServer.is_touchscreen_available() else 0.036)      # 손가락으로 누를 때는 크게
	queue_redraw()


func _input(e: InputEvent) -> void:
	var hit: bool = (e is InputEventScreenTouch or (e is InputEventMouseButton and e.button_index == MOUSE_BUTTON_LEFT and Input.mouse_mode != Input.MOUSE_MODE_CAPTURED)) and e.pressed and e.position.distance_to(_center()) < _r * 1.5
	if hit or (e is InputEventKey and e.pressed and not e.echo and e.physical_keycode == KEY_N):
		mountain.toggle()
		get_viewport().set_input_as_handled()


func _inner(q: float, k: float) -> Vector2:
	# 바깥 호의 두 끝을 지나면서 왼쪽으로 덜 부푼 호
	var a := Vector2.LEFT.rotated(-PI + q) * 0.50
	var y := lerpf(a.y, -a.y, k)
	return Vector2(a.x - 0.50 * 0.42 * (1.0 - pow(y / a.y, 2.0)) * 1.35, y).rotated(-0.5)


func _draw() -> void:
	var c := _center()
	draw_circle(c, _r, Color(0, 0, 0, 0.28))
	draw_arc(c, _r, 0, TAU, 40, Color(1, 1, 1, 0.45), 1.5, true)
	var ink := Color(1, 1, 1, 0.96)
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
	var s := walker.stick()
	if walker._move_id != Walker.NONE:
		var q := walker.stick_center()
		var r := walker.stick_size()
		draw_arc(q, r, 0, TAU, 48, Color(1, 1, 1, 0.22), 2.0, true)
		draw_circle(q + s * r, r * 0.34, Color(1, 1, 1, 0.24))
