@tool
class_name Scatter
extends Node3D
## 숲을 그린다. 카메라에 보이는 것만 골라, 가까우면 자세한 나무, 조금 멀면 간단한 나무,
## 더 멀면 그림 나무로 바꿔 가며 놓는다. 카메라가 조금 움직일 때마다 목록을 새로 짠다.

const CELL := 8.0
const FAR_CELL := 12.0
const DIRS := 16
const S := 20                                     ## 하나마다 숫자 20개
const TREES := ["oak0", "oak1", "oak2", "oak3", "pine0", "pine1", "pine2"]
const WORLD := AABB(Vector3(-450, -60, -550), Vector3(900, 420, 950))

@export var data: ScatterData
@export var meshes: Dictionary = {}               ## 이름 -> Mesh
@export var far_material: ShaderMaterial
@export var mirror_material: ShaderMaterial
## 작은 것들이 보이는 거리(m)
@export var reach := {"grass": 26.0, "reed": 48.0, "leaf": 13.0, "stone": 24.0, "rock": 70.0, "shrub": 34.0, "branch": 22.0, "deadfall": 42.0, "sapling": 40.0}
@export var near_dist := 12.0                     ## 이 안쪽은 자세한 나무
@export var mid_dist := 34.0                      ## 이 안쪽은 간단한 나무
@export var quality := 1.0                        ## 느린 기기에서 줄인다

var stats := {}
var _sets: Array[MultiMesh] = []                  # 그릴 묶음들
var _names: PackedStringArray
var _reach: PackedFloat32Array                    # 작은 것 이름 번호 -> 거리
var _rock_far: PackedInt32Array                   # 바위 -> 멀리서 쓸 간단한 바위의 번호 (-1 은 없음)
var _tree_set := 0                                # 나무 묶음이 시작하는 번호
var _grid := {}                                   # 칸 -> [이름 번호들, 묶음들]
var _tree_grid := {}                              # 칸 -> 나무 번호들
var _tree_pos: PackedVector2Array
var _tree_kind: PackedInt32Array
var _tree_buf: Array[PackedFloat32Array] = []
var _far_at: PackedVector2Array
var _far_buf: Array[PackedFloat32Array] = []
var _far: MultiMesh
var _last := Transform3D(Basis(), Vector3(1e6, 0, 0))
var _far_from := Vector2(1e6, 0)
var _far_dir := -1


func _ready() -> void:
	if data:
		_prepare()


func _batch(label: String, capacity: int) -> int:
	var m := MultiMesh.new()
	m.transform_format = MultiMesh.TRANSFORM_3D
	m.use_colors = true
	m.use_custom_data = true
	m.mesh = meshes[label]
	m.instance_count = capacity
	m.visible_instance_count = 0
	m.custom_aabb = WORLD
	var n := MultiMeshInstance3D.new()
	n.multimesh = m
	n.cast_shadow = GeometryInstance3D.SHADOW_CASTING_SETTING_OFF
	add_child(n, false, Node.INTERNAL_MODE_BACK)
	_sets.append(m)
	_names.append(label)
	return _sets.size() - 1


func _prepare() -> void:
	for c in get_children(true):
		c.queue_free()
	_sets.clear(); _names.clear(); _reach.clear(); _rock_far.clear(); _grid.clear(); _tree_grid.clear()
	_tree_pos.clear(); _tree_kind.clear(); _tree_buf.clear(); _far_at.clear(); _far_buf.clear()
	for k in data.names:
		_batch(k, 48)
		_reach.append(reach[k.rstrip("0123456789")])
		_rock_far.append(-1)
	for i in data.names.size():
		if data.names[i].begins_with("rock"):
			_rock_far[i] = _batch(data.names[i].replace("rock", "rockfar"), 48)
	_tree_set = _sets.size()
	for k in TREES:
		_batch(k + "_0", 16)
		_batch(k + "_1", 24)
	var g := data.small_groups
	for i in range(0, g.size(), 5):
		var c := Vector2i(g[i], g[i + 1])
		if not _grid.has(c):
			_grid[c] = [PackedInt32Array(), []]
		_grid[c][0].append(g[i + 2])
		_grid[c][1].append(data.small.slice(g[i + 3] * S, (g[i + 3] + g[i + 4]) * S))
	g = data.tree_groups
	var t := data.trees
	for i in range(0, g.size(), 5):
		var ids := PackedInt32Array()
		for q in range(g[i + 3], g[i + 3] + g[i + 4]):
			var o := q * S
			if t[o + 19] < 28.0:                      # 길에서 아주 먼 나무는 늘 그림으로 그린다
				ids.append(_tree_pos.size())
				_tree_pos.append(Vector2(t[o + 3], t[o + 11]))
				_tree_kind.append(int(t[o + 18] + 0.5))
				_tree_buf.append(t.slice(o, o + S))
		_tree_grid[Vector2i(g[i], g[i + 1])] = ids
	g = data.far_groups
	for i in range(0, g.size(), 5):
		_far_at.append((Vector2(g[i], g[i + 1]) + Vector2(0.5, 0.5)) * FAR_CELL)
		_far_buf.append(data.far.slice(g[i + 3] * S, (g[i + 3] + g[i + 4]) * S))
	_far = MultiMesh.new()
	_far.transform_format = MultiMesh.TRANSFORM_3D
	_far.use_colors = true
	_far.use_custom_data = true
	_far.mesh = _quad()
	_far.custom_aabb = WORLD
	_far.instance_count = data.far.size() / S
	_far.visible_instance_count = 0
	for m: ShaderMaterial in [far_material, mirror_material]:
		var n := MultiMeshInstance3D.new()
		n.multimesh = _far
		n.material_override = m
		n.cast_shadow = GeometryInstance3D.SHADOW_CASTING_SETTING_OFF
		n.layers = 1 if m == far_material else 2      # 2번 층은 저수지에 비칠 때만 보인다
		add_child(n, false, Node.INTERNAL_MODE_BACK)
	_last.origin.x = 1e6
	_far_dir = -1


func _quad() -> ArrayMesh:
	var a := []
	a.resize(Mesh.ARRAY_MAX)
	a[Mesh.ARRAY_VERTEX] = PackedVector3Array([Vector3(-0.5, 0, 0), Vector3(0.5, 0, 0), Vector3(-0.5, 0.5, 0), Vector3(0.5, 0.5, 0), Vector3(-0.5, 1, 0), Vector3(0.5, 1, 0)])
	a[Mesh.ARRAY_INDEX] = PackedInt32Array([0, 2, 1, 1, 2, 3, 2, 4, 3, 3, 4, 5])
	var m := ArrayMesh.new()
	m.add_surface_from_arrays(Mesh.PRIMITIVE_TRIANGLES, a)
	return m


func _process(_dt: float) -> void:
	if data == null or _sets.is_empty():
		return
	var cam := get_viewport().get_camera_3d()
	if Engine.is_editor_hint():
		cam = Engine.get_singleton("EditorInterface").get_editor_viewport_3d(0).get_camera_3d()
	if cam:
		refresh(cam)


func refresh(cam: Camera3D, force := false) -> void:
	var t := cam.global_transform
	if not force and t.origin.distance_squared_to(_last.origin) < 0.8 and t.basis.z.dot(_last.basis.z) > 0.9962:
		return
	_last = t
	var here := Vector2(t.origin.x, t.origin.z)
	var f := Vector2(-t.basis.z.x, -t.basis.z.z)
	f = f.normalized() if f.length() > 0.001 else Vector2(0, -1)
	# 화면 옆 끝까지의 각도 + 여유. 위아래로 많이 기울이면 뒤쪽도 보인다
	var vs := cam.get_viewport().get_visible_rect().size
	var half := atan(tan(deg_to_rad(cam.fov) * 0.5) * vs.x / maxf(vs.y, 1.0))
	half = minf(half + 0.20 + t.basis.z.y * t.basis.z.y * 1.6, PI)
	_refresh_far(here, f, half, force)

	var ch := cos(half)
	var out: Array[PackedFloat32Array] = []
	for i in _sets.size():
		out.append(PackedFloat32Array())
	# 작은 것들: 칸 단위로 고른다
	var n := ceili(70.0 * quality / CELL)
	var c0 := Vector2i((here / CELL).floor())
	for i in range(-n, n + 1):
		for j in range(-n, n + 1):
			var c := c0 + Vector2i(i, j)
			if not _grid.has(c):
				continue
			var to := (Vector2(c) + Vector2(0.5, 0.5)) * CELL - here
			var l := to.length()
			if l > 7.0 and to.dot(f) + 6.0 < (l + 6.0) * ch:
				continue
			var g: Array = _grid[c]
			var ids: PackedInt32Array = g[0]
			for q in ids.size():
				var k := ids[q]
				if l < _reach[k] * quality + 5.7:
					out[_rock_far[k] if l > 20.0 and _rock_far[k] >= 0 else k].append_array(g[1][q])
	# 나무: 한 그루씩 고른다
	var near := near_dist * quality
	var mid := mid_dist * lerpf(1.0, quality, 0.6)
	n = ceili(mid / CELL)
	var count := 0
	for i in range(-n, n + 1):
		for j in range(-n, n + 1):
			var c := c0 + Vector2i(i, j)
			if not _tree_grid.has(c):
				continue
			for q: int in _tree_grid[c]:
				var to := _tree_pos[q] - here
				var l := to.length()
				if l < mid and (l < 5.0 or to.dot(f) + 4.0 > (l + 4.0) * ch):
					out[_tree_set + _tree_kind[q] * 2 + (0 if l < near else 1)].append_array(_tree_buf[q])
					count += 1
	for k in _sets.size():
		_fill(_sets[k], out[k])
		stats[_names[k]] = _sets[k].visible_instance_count
	stats["trees"] = count


func _fill(m: MultiMesh, b: PackedFloat32Array) -> void:
	var n := b.size() / S
	if n > m.instance_count:
		m.instance_count = n + n / 2 + 8
	if n > 0:
		b.resize(m.instance_count * S)
		m.buffer = b
	m.visible_instance_count = n


## 그림 나무는 반투명이라 먼 것부터 그려야 한다. 보는 방향이 바뀌면 칸 단위로 순서를 다시 정한다.
func _refresh_far(here: Vector2, f: Vector2, half: float, force: bool) -> void:
	var d := posmod(roundi(atan2(f.x, -f.y) / TAU * DIRS), DIRS)
	if not force and d == _far_dir and here.distance_squared_to(_far_from) < 36.0:
		return
	_far_dir = d
	_far_from = here
	var a := TAU * d / DIRS
	var u := Vector2(sin(a), -cos(a))
	var ch := cos(minf(half + PI / DIRS, PI))
	var keys := PackedInt64Array()
	for i in _far_at.size():
		var to := _far_at[i] - here
		var l := to.length()
		var x := to.dot(u)
		if x + 16.0 > (l + 16.0) * ch:
			keys.append((int((4000.0 - x) * 16.0) << 20) | i)
	keys.sort()
	var b := PackedFloat32Array()
	for k in keys:
		b.append_array(_far_buf[k & 0xFFFFF])
	_fill(_far, b)
	stats["far"] = _far.visible_instance_count


## 걸어가다 나무줄기에 부딪히면 밀어낸다
func push_out(p: Vector2, r := 0.42) -> Vector2:
	var c0 := Vector2i((p / CELL).floor())
	for i in range(-1, 2):
		for j in range(-1, 2):
			for q: int in _tree_grid.get(c0 + Vector2i(i, j), PackedInt32Array()):
				var d := p - _tree_pos[q]
				var l := d.length()
				if l < r and l > 0.001:
					p = _tree_pos[q] + d * (r / l)
	return p
