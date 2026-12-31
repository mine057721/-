class_name Walker
extends Node3D
## 걷기와 둘러보기. 휴대폰: 왼쪽 절반을 끌면 걷고 오른쪽 절반을 끌면 둘러본다. PC: WASD 와 마우스.

const NONE := -(1 << 40)          # 손가락 없음. 아이폰은 손가락 번호가 음수일 수도 있어서 -1 을 쓰지 않는다

@export var ground: Segments
@export var scatter: Scatter
@export var walk_speed := 1.7
@export var run_speed := 4.2
@export var eye := 1.58

var yaw := 0.0
var pitch := 0.03
var frozen := false
var held := false                 # 지도를 펼친 동안은 걷지 않는다
var _vel := Vector2.ZERO
var _stride := 0.0
var _y := 0.0
var _move_id := NONE              # 걷는 손가락, 둘러보는 손가락의 번호
var _look_id := NONE
var _look_at := Vector2.ZERO      # 둘러보는 손가락이 마지막으로 있던 자리
var _touched := -10000            # 마지막으로 손가락이 닿은 시각(ms)
var _move_from := Vector2.ZERO
var _move_at := Vector2.ZERO
var _grabbed := 0                 # 마우스를 고정한 시각(ms)
@onready var cam: Camera3D = $Camera


func _ready() -> void:
	_y = position.y
	_place(0.0)


## 그 자리에 세운다
func stand(x: float, z: float, to_yaw := yaw, to_pitch := 0.03) -> void:
	position = Vector3(x, position.y, z)
	yaw = to_yaw
	pitch = to_pitch
	_vel = Vector2.ZERO
	_place(0.0)


func hold(on: bool) -> void:
	held = on
	_move_id = NONE
	_look_id = NONE
	_vel = Vector2.ZERO


func look_by(d: Vector2, k: float) -> void:
	yaw = wrapf(yaw - d.x * k, -PI, PI)
	pitch = clampf(pitch - d.y * k, -1.35, 1.35)


func _unhandled_input(e: InputEvent) -> void:
	var size := get_viewport().get_visible_rect().size
	if e is InputEventScreenTouch:
		_touched = Time.get_ticks_msec()
		if e.pressed:
			if e.position.x < size.x * 0.45 and _move_id == NONE:
				_move_id = e.index
				_move_from = e.position
				_move_at = e.position
			else:      # 새로 닿은 손가락이 이어받는다. 떼었다는 신호를 놓쳐도 굳지 않는다
				_look_id = e.index
				_look_at = e.position
		else:
			if e.index == _move_id: _move_id = NONE
			if e.index == _look_id: _look_id = NONE
	elif e is InputEventScreenDrag:
		if e.index == _move_id: _move_at = e.position
		elif e.index == _look_id:
			# e.relative 는 쓰지 않는다. 웹에서는 손가락이 둘일 때 다른 손가락과 섞여 계산돼서 화면이 튄다
			look_by(e.position - _look_at, 3.4 / minf(size.x, size.y))
			_look_at = e.position
	elif e is InputEventMouse and Time.get_ticks_msec() - _touched < 1000:
		return      # 터치 뒤에 브라우저가 흉내 내어 보내는 마우스 신호
	elif e is InputEventMouseButton and e.button_index == MOUSE_BUTTON_LEFT and e.pressed:
		if Input.mouse_mode != Input.MOUSE_MODE_CAPTURED:
			_grabbed = Time.get_ticks_msec()
			Input.mouse_mode = Input.MOUSE_MODE_CAPTURED
	elif e is InputEventMouseMotion:
		# 마우스를 고정하는 순간 한 번 크게 튀는 브라우저가 있어서 그 움직임은 버린다
		if Time.get_ticks_msec() - _grabbed < 200 or e.screen_relative.length() > 400.0:
			return
		if Input.mouse_mode == Input.MOUSE_MODE_CAPTURED:
			look_by(e.screen_relative, 0.0022)
		elif e.button_mask & MOUSE_BUTTON_MASK_LEFT:       # 마우스를 가둘 수 없는 곳에서는 끌어서 둘러본다
			look_by(e.screen_relative, 0.0045)
	elif e is InputEventKey and e.pressed and e.keycode == KEY_ESCAPE:
		Input.mouse_mode = Input.MOUSE_MODE_VISIBLE


func _notification(what: int) -> void:
	if what == NOTIFICATION_WM_WINDOW_FOCUS_OUT or what == NOTIFICATION_APPLICATION_FOCUS_OUT:      # 알림창 따위로 화면을 벗어나면 손을 뗀 것으로 친다
		_move_id = NONE
		_look_id = NONE


func stick() -> Vector2:
	## 왼손 조이스틱 (-1..1). 화면에 그릴 때도 쓴다
	if _move_id == NONE:
		return Vector2.ZERO
	return ((_move_at - _move_from) / stick_size()).limit_length(1.0)


func stick_size() -> float:
	var s := get_viewport().get_visible_rect().size
	return minf(s.x, s.y) * 0.14


func stick_center() -> Vector2:
	return _move_from


func _process(dt: float) -> void:
	if frozen or held:
		return
	dt = minf(dt, 0.1)
	var vs := get_viewport().get_visible_rect().size
	cam.fov = lerpf(62.0, 80.0, clampf((1.25 - vs.x / vs.y) / 0.7, 0.0, 1.0))      # 세로로 든 휴대폰에서는 위아래를 넓게
	var w := stick()
	var run := w.length() > 0.96
	var key := Vector2(Input.is_physical_key_pressed(KEY_D) or Input.is_physical_key_pressed(KEY_RIGHT), Input.is_physical_key_pressed(KEY_S) or Input.is_physical_key_pressed(KEY_DOWN)) - Vector2(Input.is_physical_key_pressed(KEY_A) or Input.is_physical_key_pressed(KEY_LEFT), Input.is_physical_key_pressed(KEY_W) or Input.is_physical_key_pressed(KEY_UP))
	if key != Vector2.ZERO:
		w = key.normalized()
		run = Input.is_physical_key_pressed(KEY_SHIFT)
	var want := w.rotated(-yaw) * (run_speed if run else walk_speed)
	_vel = _vel.lerp(want, 1.0 - exp(-dt * 7.0))
	if _vel.length() > 0.02:
		_step(_vel * dt)
	_place(dt)


func _step(d: Vector2) -> void:
	# 비탈이 가파르면 느려진다
	var up := (ground.height(position.x + d.x * 8.0, position.z + d.y * 8.0) - ground.height(position.x, position.z)) / maxf(d.length() * 8.0, 0.001)
	if is_nan(up): up = 0.0
	d *= clampf(1.0 - maxf(up, 0.0) * 0.55, 0.45, 1.0)
	for t in [d, Vector2(d.x, 0), Vector2(0, d.y)]:
		var p := scatter.push_out(Vector2(position.x + t.x, position.z + t.y))
		if ground.can_stand(p.x, p.y):
			_stride += Vector2(position.x, position.z).distance_to(p)
			position.x = p.x
			position.z = p.y
			ground.short = 0.0
			return
	var ahead := Vector2(position.x, position.z) + d.normalized() * 1.5
	ground.short = 0.6 if is_nan(ground.height(ahead.x, ahead.y)) else 0.0      # 다음 칸을 아직 받는 중이다


func _place(dt: float) -> void:
	var h := ground.height(position.x, position.z)
	if is_nan(h): h = position.y                      # 땅이 아직 올라오지 않았다
	_y = h if dt == 0.0 else lerpf(_y, h, 1.0 - exp(-dt * 12.0))
	position.y = _y
	var k := clampf(_vel.length() / walk_speed, 0.0, 1.3)
	cam.position = Vector3(sin(_stride * 4.1) * 0.010 * k, eye + sin(_stride * 8.2) * 0.016 * k, 0)
	rotation.y = yaw
	cam.rotation.x = pitch
