extends Node3D
## 산 전체. 낮과 밤을 바꾸고, 지도에서 고른 자리로 옮겨 주고, 저수지에 비친 모습을 찍고, 느린 기기에서는 화면을 낮춘다.

var day := {
	sun = Color(1.0, 0.89, 0.72), sun_k = 1.8, sky = Color(0.46, 0.60, 0.86), sky_k = 1.5, gnd = Color(0.36, 0.29, 0.22), gnd_k = 1.1,
	fog = Color(0.60, 0.71, 0.86), fog_k = 0.78, air = 0.0040, glow = 0.55, exposure = 1.6}
var dark := {
	sun = Color(0.55, 0.68, 1.0), sun_k = 1.30, sky = Color(0.45, 0.60, 1.0), sky_k = 0.80, gnd = Color(0.40, 0.45, 0.60), gnd_k = 0.48,
	fog = Color(0.40, 0.54, 0.86), fog_k = 0.21, air = 0.0055, glow = 1.0, exposure = 1.6}

@export var night := false: set = set_night
@onready var walker: Walker = $Walker
@onready var segments: Segments = $Segments
@onready var scatter: Scatter = $Scatter
@onready var lights: LightTiles = $Light
@onready var env: Environment = $World.environment
@onready var mirror_view: SubViewport = $Mirror
@onready var mirror_cam: Camera3D = $Mirror/Camera
@onready var lake: MeshInstance3D = $Far/water_lake
@onready var veil: ColorRect = $UI/Veil
var _t := 0.0
var _mix := 0.0                    # 0 낮, 1 밤
var _slow := 0.0
var _fast := 0.0
var _warm := 0.0
var _best := 1.0                   # 3D 해상도의 윗선
var _going := false                # 다른 자리로 옮기는 중
var _eye := 1.0                    # 어두운 숲이나 굴에서는 눈이 익어 조금 밝게 보인다


func _ready() -> void:
	mirror_view.world_3d = get_world_3d()
	var me: Environment = env.duplicate()       # 비친 모습은 색 보정 없이 찍어 두고, 물을 그릴 때 한 번만 보정한다
	me.tonemap_mode = Environment.TONE_MAPPER_LINEAR
	mirror_cam.environment = me
	(lake.material_override as ShaderMaterial).set_shader_parameter("mirror", mirror_view.get_texture())
	if "night" in OS.get_cmdline_user_args():
		night = true
	_mix = 1.0 if night else 0.0
	_apply()
	if OS.has_feature("web"):
		# 휴대폰은 화면이 촘촘해서 그대로 그리면 느리다. 3D 는 적당한 크기로 그리기 시작한다
		var px := Vector2(DisplayServer.window_get_size())
		var budget := 0.9e6 if DisplayServer.is_touchscreen_available() else 2.2e6
		get_viewport().scaling_3d_scale = clampf(sqrt(budget / maxf(px.x * px.y, 1.0)), 0.4, 1.0)
		_best = minf(get_viewport().scaling_3d_scale * 1.25, 1.0)
	if walker.frozen: return                            # 사진 찍는 도구가 직접 다룬다
	await go(0, false)
	if OS.has_feature("web"):
		for i in 3:
			await RenderingServer.frame_post_draw
		JavaScriptBridge.get_interface("window").onMountainReady()      # 시작 화면을 걷는다 (web/index.html)


## 열여섯 자리 가운데 하나로 옮긴다. 그 둘레의 땅과 그늘이 다 올라올 때까지 화면을 가려 둔다
func go(i: int, fade := true) -> void:
	if _going:
		return
	_going = true
	walker.frozen = true
	veil.visible = true
	veil.color.a = 1.0
	if fade:
		veil.color.a = 0.0
		var tw := create_tween()
		tw.tween_property(veil, "color:a", 1.0, 0.25)
		await tw.finished
	var w := segments.world
	var v := w.spots[i]
	var p := w.path[w.spot_at[i]]
	walker.position = p                               # 땅이 올라오기 전에는 길의 높이에 둔다
	var vp := get_viewport()
	vp.disable_3d = true                              # 가려 둔 동안은 산을 그리지 않는다. 그만큼 빨리 올라온다
	while not segments.hurry(p, 24000 if fade else 120000):
		await get_tree().process_frame
	vp.disable_3d = false
	walker.stand(v.x, v.y, v.z, v.w)
	scatter.refresh(walker.cam, true)
	look(1e3)                                         # 눈은 이미 그곳의 밝기에 익어 있다
	walker.frozen = false
	_going = false
	if fade:
		for k in 2:
			await get_tree().process_frame
		var tw := create_tween()
		tw.tween_property(veil, "color:a", 0.0, 0.5)
		await tw.finished
	if not _going:
		veil.visible = false


func going() -> bool:
	return _going


func set_night(v: bool) -> void:
	night = v


func toggle() -> void:
	night = not night


func _lerp_color(k: String) -> Vector3:
	var a: Color = day[k]
	var b: Color = dark[k]
	var x: Vector3 = Vector3(a.r, a.g, a.b) * float(day[k + "_k"])
	var y: Vector3 = Vector3(b.r, b.g, b.b) * float(dark[k + "_k"])
	# 밝기 차이가 커서 곱으로 섞어야 자연스럽게 저문다
	return Vector3(pow(x.x, 1.0 - _mix) * pow(y.x, _mix), pow(x.y, 1.0 - _mix) * pow(y.y, _mix), pow(x.z, 1.0 - _mix) * pow(y.z, _mix))


func _apply() -> void:
	for k in ["sun", "sky", "gnd", "fog"]:
		RenderingServer.global_shader_parameter_set("g_" + k, _lerp_color(k))
	RenderingServer.global_shader_parameter_set("g_air", Vector4(lerpf(day.air, dark.air, _mix), lerpf(day.glow, dark.glow, _mix), _mix, _t))
	env.tonemap_exposure = lerpf(day.exposure, dark.exposure, _mix) * _eye
	mirror_cam.environment.tonemap_exposure = 0.5


## 둘레의 그늘을 읽어 눈이 어둠에 익는 만큼을 정한다
func look(dt: float) -> void:
	var c := walker.cam.global_position
	var f := -walker.cam.global_basis.z
	var p := Vector2(c.x, c.z)
	var d := Vector2(f.x, f.z).normalized()
	var l := lights.at(p)
	var out := smoothstep(0.02, 0.07, l.y)         # 굴 속(0)에서는 벽 너머 바깥의 밝기를 섞지 않는다
	l = l.lerp(l * 0.5 + lights.at(p + d * 2.5) * 0.3 + lights.at(p + d * 6.0) * 0.2, out)
	var b := l.x * 0.95 + (0.16 + 0.84 * l.y) * 0.90
	var x := 0.62 / b                              # 보통 숲 그늘은 조금만, 빽빽한 숲과 굴에서는 훨씬 더 눈이 익는다
	var want := clampf(pow(x, 1.1) * (1.0 + 2.1 * smoothstep(1.3, 2.9, x)), 0.95, lerpf(lerpf(4.0, 5.5, _mix), lerpf(10.0, 12.0, _mix), out))
	_eye = lerpf(want, _eye, exp(-dt * 1.4))


func _process(dt: float) -> void:
	_t = fmod(_t + minf(dt, 0.1), 3600.0)
	_mix = move_toward(_mix, 1.0 if night else 0.0, dt / 1.6)
	look(dt)
	_apply()
	_mirror()
	_adapt(dt)


func _mirror() -> void:
	# 저수지가 가까이 있을 때만 비친 모습을 찍는다
	var c := walker.cam.global_transform
	var on := c.origin.z > -72.0 and lake.visible
	mirror_view.render_target_update_mode = SubViewport.UPDATE_ALWAYS if on else SubViewport.UPDATE_DISABLED
	(lake.material_override as ShaderMaterial).set_shader_parameter("has_mirror", clampf((c.origin.z + 72.0) / 8.0, 0.0, 1.0) if on else 0.0)
	if not on:
		return
	var s := Vector2i(get_viewport().get_visible_rect().size * 0.5)
	if mirror_view.size != s:
		mirror_view.size = s
	var m := func(v: Vector3) -> Vector3: return Vector3(v.x, -v.y, v.z)
	mirror_cam.fov = walker.cam.fov
	mirror_cam.global_transform = Transform3D(Basis(-m.call(c.basis.x), m.call(c.basis.y), m.call(c.basis.z)), m.call(c.origin))


func _adapt(dt: float) -> void:
	# 느리면 3D 해상도를 낮추고, 넉넉하면 되돌린다
	_warm += dt
	if _warm < 3.0 or OS.has_feature("editor") or not OS.has_feature("web"):
		return
	var vp := get_viewport()
	_slow = _slow + dt if dt > 1.0 / 34.0 else maxf(_slow - dt * 1.5, 0.0)
	_fast = _fast + dt if dt < 1.0 / 55.0 else 0.0
	if _slow > 0.9:
		_slow = 0.0
		if vp.scaling_3d_scale > 0.42:
			vp.scaling_3d_scale = maxf(vp.scaling_3d_scale * 0.86, 0.38)
		elif scatter.quality > 0.65:
			scatter.quality -= 0.15
		RenderingServer.global_shader_parameter_set("g_relief", 1.0 if vp.scaling_3d_scale > 0.62 else 0.0)
	elif _fast > 6.0 and vp.scaling_3d_scale < _best:
		_fast = 0.0
		vp.scaling_3d_scale = minf(vp.scaling_3d_scale * 1.1, _best)
		if vp.scaling_3d_scale > 0.75:
			RenderingServer.global_shader_parameter_set("g_relief", 1.0)
