@tool
class_name Segments
extends Node3D
## 산을 열여섯 칸으로 나눠, 서 있는 칸과 그 앞뒤 칸의 자세한 땅만 올려 둔다. 나머지는 성긴 땅이 대신 보인다.
## 한 장면에 하나씩 조금씩 올려서 걷는 동안 멈칫하지 않는다.

const DIR := "res://mountain/seg/%02d/"
const PACK := "/seg%02d.pck"                       ## 웹: 페이지가 내려받아 놓아 주는 칸 묶음
const COUNT := 16
const TILE := 12.8
const ALSO := {7: [9], 9: [7]}                    ## 절벽 아래와 위는 서로 보인다
const SLICE := 3500                               ## 한 장면에 쓸 시간 (백만분의 1초)

@export var world: WorldData
@export var scatter: Scatter
@export var light: LightTiles
@export var coarse: Node3D                        ## c01 .. c16

var here := 0
var at_path := 0                                  # 서 있는 곳에서 가장 가까운 길의 번호
var _nodes := {}                                  # 다 올라온 칸 -> Node3D
var _data := {}                                   # 칸 -> SegmentData
var _job := 0                                     # 올리는 중인 칸
var _job_at := 0
var _walk := {}                                   # Vector2i -> [SegmentData, 몇째 네모]
var _asked := {}
var short := 0.0                                  ## 아직 올라오지 않은 땅 앞에서 기다린 시간 (화면에 알려 줄 때 쓴다)
var _clock := 0.0


func _process(dt: float) -> void:
	if world == null or scatter == null:
		return
	var cam := view_camera()
	if cam == null:
		return
	_clock -= dt
	if _clock <= 0.0:
		_clock = 0.25
		locate(cam.global_position)
	if not work(Time.get_ticks_usec() + SLICE):
		return                                        # 땅을 올린 장면에서는 그늘까지 하지 않는다
	light.step(Vector2(cam.global_position.x, cam.global_position.z))


func view_camera() -> Camera3D:
	if Engine.is_editor_hint():
		return Engine.get_singleton("EditorInterface").get_editor_viewport_3d(0).get_camera_3d()
	return get_viewport().get_camera_3d()


## 어느 칸에 있는지 보고, 보일 칸과 내릴 칸을 정한다
func locate(p: Vector3) -> void:
	_detail(p)
	at_path = world.nearest(p)
	var s := world.segment_of(at_path)
	if s == here:
		return
	here = s
	var w := wanted()
	for k: int in _nodes.keys():
		var show: bool = w.has(k)
		_nodes[k].visible = show
		coarse.get_child(k - 1).visible = not show
		if absi(k - here) > 2 and not show:
			_drop(k)
	for k: int in _asked.keys():                      # 받아 달라고 했던 칸이 필요 없어졌다
		if absi(k - here) > 2 and not w.has(k):
			_asked.erase(k)
			JavaScriptBridge.get_interface("window").mountainDrop(k)
			DirAccess.remove_absolute(PACK % k)


## 엔진은 네모의 모서리까지의 거리로 얼마나 성긴 모양을 쓸지 고른다. 땅 네모는 커서, 그대로 두면 발밑까지 성겨진다.
## 가장 가까운 점까지의 거리로 고르게 바로잡는다
func _detail(p: Vector3) -> void:
	for n: Node3D in _nodes.values():
		for m: MeshInstance3D in n.get_children():
			var b: AABB = m.get_aabb()
			var far := (p - b.position).abs().max((p - b.end).abs()).length()
			m.lod_bias = far / maxf(p.distance_to(p.clamp(b.position, b.end)), 0.5)


func wanted() -> Array:
	var w := [here]
	if here < COUNT: w.append(here + 1)
	if here > 1: w.append(here - 1)
	w.append_array(ALSO.get(here, []))
	return w


## 서 있는 칸이 다 올라왔는지
func settled() -> bool:
	return here > 0 and _nodes.has(here)


func all_settled() -> bool:
	return _job == 0 and wanted().all(func(k: int) -> bool: return _nodes.has(k))


## 정해진 시각까지 일한다. 할 일이 없으면 true
func work(until: int) -> bool:
	while true:
		if _job == 0:
			for k: int in wanted():
				if k > 0 and not _nodes.has(k) and _have(k):
					_job = k
					_job_at = 0
					break
			if _job == 0:
				return true
		if _step():
			_job = 0
		if Time.get_ticks_usec() > until:
			return false
	return true


## 칸의 파일이 있는지. 웹에서는 없으면 페이지에 받아 달라고 한다 (web/index.html 의 mountainWant)
func _have(k: int) -> bool:
	if not OS.has_feature("web"):
		return ResourceLoader.exists(DIR % k + "data.res")
	var f := PACK % k
	if FileAccess.file_exists(f):
		_asked.erase(k)
		ProjectSettings.load_resource_pack(f, false)
		return true
	if not _asked.has(k):
		_asked[k] = true
		JavaScriptBridge.get_interface("window").mountainWant(k, k == here)
	return false


## 받는 중인 칸이 얼마나 왔는지 (0..1). 웹이 아니면 1
func arrived(k: int) -> float:
	return JavaScriptBridge.get_interface("window").mountainGot(k) if OS.has_feature("web") and _asked.has(k) else 1.0


func _step() -> bool:
	var dir := DIR % _job
	if _job_at == 0:
		var d: SegmentData = load(dir + "data.res")
		_data[_job] = d
		for i in range(0, d.walk_at.size(), 2): _walk[Vector2i(d.walk_at[i], d.walk_at[i + 1])] = [d, i / 2]
		light.add(dir, d.near, d.mid)
		var n := Node3D.new()
		n.name = "S%02d" % _job
		n.visible = false
		n.set_meta("seg", _job)
		add_child(n, false, Node.INTERNAL_MODE_BACK)
		_job_at = 1
		return false
	var data: SegmentData = _data[_job]
	var node := _node_of(_job)
	if _job_at <= data.meshes.size():
		var m := MeshInstance3D.new()
		m.mesh = load(dir + data.meshes[_job_at - 1] + ".res")
		m.cast_shadow = GeometryInstance3D.SHADOW_CASTING_SETTING_OFF
		node.add_child(m)
		_job_at += 1
		if _job_at > data.meshes.size():
			scatter.begin(_job, data)
		return false
	if not scatter.plant_some():
		return false
	_nodes[_job] = node
	var show := wanted().has(_job)
	node.visible = show
	coarse.get_child(_job - 1).visible = not show
	return true


func _node_of(k: int) -> Node3D:
	for c in get_children(true):
		if c.get_meta("seg", 0) == k and not c.is_queued_for_deletion():
			return c
	return null


func _drop(k: int) -> void:
	_nodes[k].queue_free()
	_nodes.erase(k)
	var d: SegmentData = _data[k]
	for i in range(0, d.walk_at.size(), 2): _walk.erase(Vector2i(d.walk_at[i], d.walk_at[i + 1]))
	_data.erase(k)
	scatter.remove(k)
	light.forget(DIR % k)
	if OS.has_feature("web"):
		DirAccess.remove_absolute(PACK % k)       # 메모리를 돌려준다. 다시 가까워지면 페이지가 또 넣어 준다
	coarse.get_child(k - 1).visible = true


## 이 자리 둘레를 한꺼번에 올린다 (처음 켤 때와 지도에서 건너뛸 때). 받을 것이 남았으면 false
func hurry(p: Vector3, usec := 12000) -> bool:
	locate(p)
	var until := Time.get_ticks_usec() + usec
	var done := work(until)
	if not settled():
		return false
	if done: _detail(p)
	while Time.get_ticks_usec() < until:
		if light.step(Vector2(p.x, p.z), true):
			return done and (all_settled() or OS.has_feature("web"))
	return false


# ---------------------------------------------- 발밑
## 높이. 아직 올라오지 않은 땅이면 NAN
func height(x: float, z: float) -> float:
	var c := Vector2i(floori(x / TILE), floori(z / TILE))
	var e: Array = _walk.get(c, [])
	if e.is_empty():
		return NAN
	var d: SegmentData = e[0]
	var fx := clampf((x / TILE - c.x) * 32.0, 0.0, 31.999)
	var fz := clampf((z / TILE - c.y) * 32.0, 0.0, 31.999)
	var i := int(fx)
	var j := int(fz)
	fx -= i
	fz -= j
	var k := (int(e[1]) * 1089 + j * 33 + i) * 2
	var h := d.walk_h
	return d.walk_base[e[1]] + 0.001 * lerpf(lerpf(h.decode_u16(k), h.decode_u16(k + 2), fx), lerpf(h.decode_u16(k + 66), h.decode_u16(k + 68), fx), fz)


func can_stand(x: float, z: float) -> bool:
	var c := Vector2i(floori(x / TILE), floori(z / TILE))
	var e: Array = _walk.get(c, [])
	if e.is_empty():
		return false
	var i := roundi((x / TILE - c.x) * 32.0)
	var j := roundi((z / TILE - c.y) * 32.0)
	return (e[0] as SegmentData).walk_ok[int(e[1]) * 1089 + j * 33 + i] != 0
