@tool
class_name Scatter
extends Node3D
## 숲을 그린다. 카메라에 보이는 것만 골라, 가까우면 자세한 나무, 조금 멀면 간단한 나무,
## 더 멀면 그림 나무, 아주 멀면 나무 떼 그림으로 바꿔 가며 놓는다. 카메라가 조금 움직일 때마다 목록을 새로 짠다.

const CELL := 8.0
const FAR_CELL := 12.0
const FAR_BLOCK := 96.0
const CLUMP_CELL := 48.0
const DIRS := 16
const S := 20                                     ## 하나마다 숫자 20개
const WORLD := AABB(Vector3(-2000, -200, -3400), Vector3(4800, 1200, 5400))

@export var world: WorldData
@export var meshes: Dictionary = {}               ## 이름 -> Mesh
@export var far_material: ShaderMaterial
@export var mirror_material: ShaderMaterial
@export var clump_material: ShaderMaterial
@export var near_dist := 12.0                     ## 이 안쪽은 자세한 나무
@export var mid_dist := 34.0                      ## 이 안쪽은 간단한 나무
@export var far_dist := 232.0                     ## 이 안쪽은 그림 나무, 그 너머는 나무 떼
@export var clump_dist := 1500.0
@export var quality := 1.0                        ## 느린 기기에서 줄인다

var stats := {}
var _sets: Array[MultiMesh] = []                  # 그릴 묶음들
var _names: PackedStringArray
var _simple: PackedInt32Array                     # 작은 것 -> 멀리서 쓸 간단한 모양의 묶음 (-1 은 없음)
var _tree_set := 0                                # 나무 묶음이 시작하는 번호
var _grid := {}                                   # 칸 -> [[산의 칸, 이름 번호들, 묶음들], ...]
var _tree_grid := {}                              # 칸 -> [[산의 칸, 자리들, 종류들, 묶음들], ...]
var _far: MultiMesh
var _clump: MultiMesh
var _todo := {}                                   # 심는 중인 칸
var _last := Transform3D(Basis(), Vector3(1e6, 0, 0))
var _far_from := Vector2(1e6, 0)
var _far_dir := -1
var _clump_from := Vector2(1e6, 0)
var _clump_dir := -1
var _clump_order := {}                            # 방향 -> 먼 것부터 줄 세운 칸 번호


func _ready() -> void:
	if world:
		_prepare()


func _multi(mesh: Mesh, capacity: int) -> MultiMesh:
	var m := MultiMesh.new()
	m.transform_format = MultiMesh.TRANSFORM_3D
	m.use_colors = true
	m.use_custom_data = true
	m.mesh = mesh
	m.instance_count = capacity
	m.visible_instance_count = 0
	m.custom_aabb = WORLD
	return m


func _show(m: MultiMesh, material: Material = null, layers := 1) -> void:
	var n := MultiMeshInstance3D.new()
	n.multimesh = m
	n.material_override = material
	n.cast_shadow = GeometryInstance3D.SHADOW_CASTING_SETTING_OFF
	n.layers = layers
	add_child(n, false, Node.INTERNAL_MODE_BACK)


func _batch(label: String, capacity: int) -> int:
	var m := _multi(meshes[label], capacity)
	_show(m)
	_sets.append(m)
	_names.append(label)
	return _sets.size() - 1


func _prepare() -> void:
	for c in get_children(true):
		c.queue_free()
	_sets.clear(); _names.clear(); _simple.clear(); _grid.clear(); _tree_grid.clear()
	for k in world.small_names: _batch(k, 32)
	for i in world.small_names.size(): _simple.append(_batch(world.small_simple[i], 32) if world.small_simple[i] != "" else -1)
	_tree_set = _sets.size()
	for k in world.tree_names:
		_batch(k + "_0", 16)
		_batch(k + "_1", 24)
	_far = _multi(_quad(), 256)
	_show(_far, far_material, 1)
	_show(_far, mirror_material, 2)                   # 2번 층은 저수지에 비칠 때만 보인다
	_clump = _multi(_quad(), 256)
	_show(_clump, clump_material, 3)
	_last.origin.x = 1e6
	_far_dir = -1
	_clump_dir = -1


func _quad() -> ArrayMesh:
	var a := []
	a.resize(Mesh.ARRAY_MAX)
	a[Mesh.ARRAY_VERTEX] = PackedVector3Array([Vector3(-0.5, 0, 0), Vector3(0.5, 0, 0), Vector3(-0.5, 0.5, 0), Vector3(0.5, 0.5, 0), Vector3(-0.5, 1, 0), Vector3(0.5, 1, 0)])
	a[Mesh.ARRAY_INDEX] = PackedInt32Array([0, 2, 1, 1, 2, 3, 2, 4, 3, 3, 4, 5])
	var m := ArrayMesh.new()
	m.add_surface_from_arrays(Mesh.PRIMITIVE_TRIANGLES, a)
	return m


# ---------------------------------------------- 산의 칸을 심고 뽑기
func begin(seg: int, d: SegmentData) -> void:
	_todo = {"seg": seg, "d": d, "i": 0, "t": 0}


## 조금 심는다. 다 심었으면 true
func plant_some(count := 220) -> bool:
	var d: SegmentData = _todo.d
	var seg: int = _todo.seg
	var g := d.small_groups
	var i: int = _todo.i
	while i < g.size() and count > 0:
		var c := Vector2i(g[i], g[i + 1])
		var ids := PackedInt32Array()
		var bufs := []
		while i < g.size() and g[i] == c.x and g[i + 1] == c.y:
			ids.append(g[i + 2])
			bufs.append(d.small.slice(g[i + 3] * S, (g[i + 3] + g[i + 4]) * S))
			i += 5
			count -= 1
		if not _grid.has(c): _grid[c] = []
		_grid[c].append([seg, ids, bufs])
	_todo.i = i
	if i < g.size():
		return false
	g = d.tree_groups
	i = _todo.t
	while i < g.size() and count > 0:
		var at := PackedVector2Array()
		var kinds := PackedInt32Array()
		var bufs := []
		for q in range(g[i + 3], g[i + 3] + g[i + 4]):
			var b := d.trees.slice(q * S, q * S + S)
			at.append(Vector2(b[3], b[11]))
			kinds.append(int(b[18] + 0.5))
			bufs.append(b)
			count -= 1
		var c := Vector2i(g[i], g[i + 1])
		if not _tree_grid.has(c): _tree_grid[c] = []
		_tree_grid[c].append([seg, at, kinds, bufs])
		i += 5
	_todo.t = i
	if i < g.size():
		return false
	_todo = {}
	_last.origin.x = 1e6                              # 목록을 새로 짜게 한다
	return true


func remove(seg: int) -> void:
	for grid: Dictionary in [_grid, _tree_grid]:
		for c: Vector2i in grid.keys():
			var l: Array = grid[c]
			for i in range(l.size() - 1, -1, -1):
				if l[i][0] == seg: l.remove_at(i)
			if l.is_empty(): grid.erase(c)
	_last.origin.x = 1e6


# ---------------------------------------------- 보이는 것 고르기
func _process(_dt: float) -> void:
	if world == null or _sets.is_empty():
		return
	var cam := get_viewport().get_camera_3d()
	if Engine.is_editor_hint():
		cam = Engine.get_singleton("EditorInterface").get_editor_viewport_3d(0).get_camera_3d()
	if cam:
		refresh(cam)


## 한 번에 한 가지만 새로 짠다: 가까운 것, 그림 나무, 나무 떼
func refresh(cam: Camera3D, force := false) -> void:
	var t := cam.global_transform
	var here := Vector2(t.origin.x, t.origin.z)
	var f := Vector2(-t.basis.z.x, -t.basis.z.z)
	f = f.normalized() if f.length() > 0.001 else Vector2(0, -1)
	# 화면 옆 끝까지의 각도 + 여유. 위아래로 많이 기울이면 뒤쪽도 보인다
	var vs := cam.get_viewport().get_visible_rect().size
	var half := atan(tan(deg_to_rad(cam.fov) * 0.5) * vs.x / maxf(vs.y, 1.0))
	half = minf(half + 0.20 + t.basis.z.y * t.basis.z.y * 1.6, PI)
	if force or t.origin.distance_squared_to(_last.origin) > 0.8 or t.basis.z.dot(_last.basis.z) < 0.9962:
		_last = t
		_refresh_near(here, f, half)
		if not force: return
	var d := posmod(roundi(atan2(f.x, -f.y) / TAU * DIRS), DIRS)
	if force or d != _far_dir or here.distance_squared_to(_far_from) > 36.0:
		_far_dir = d
		_far_from = here
		_refresh_far(here, d, half)
		if not force: return
	if force or d != _clump_dir or here.distance_squared_to(_clump_from) > 600.0:
		_clump_dir = d
		_clump_from = here
		_refresh_clumps(here, d, half)


func _refresh_near(here: Vector2, f: Vector2, half: float) -> void:
	var ch := cos(half)
	var out: Array[PackedFloat32Array] = []
	for i in _sets.size():
		out.append(PackedFloat32Array())
	# 작은 것들: 칸 단위로 고른다. 이름은 멀리까지 보이는 것부터 줄 서 있다
	var reach := world.small_reach
	var simple_at := world.small_simple_at
	var n := ceili(reach[0] * quality / CELL) if reach.size() else 0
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
			for g: Array in _grid[c]:
				var ids: PackedInt32Array = g[1]
				for q in ids.size():
					var k := ids[q]
					if l > reach[k] * quality + 5.7:
						break
					out[_simple[k] if l > simple_at[k] and _simple[k] >= 0 else k].append_array(g[2][q])
	# 나무: 한 그루씩 고른다
	var near := near_dist * quality
	var mid := mid_dist * lerpf(1.0, quality, 0.6)
	n = ceili(mid / CELL)
	var count := 0
	for i in range(-n, n + 1):
		for j in range(-n, n + 1):
			for g: Array in _tree_grid.get(c0 + Vector2i(i, j), []):
				var at: PackedVector2Array = g[1]
				for q in at.size():
					var to := at[q] - here
					var l := to.length()
					if l < mid and (l < 5.0 or to.dot(f) + 4.0 > (l + 4.0) * ch):
						out[_tree_set + g[2][q] * 2 + (0 if l < near else 1)].append_array(g[3][q])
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


static func _toward(d: int) -> Vector2:
	var a := TAU * d / DIRS
	return Vector2(sin(a), -cos(a))


## 그림 나무는 반투명이라 먼 것부터 그려야 한다. 보는 방향이 바뀌면 칸 단위로 순서를 다시 정한다.
func _refresh_far(here: Vector2, d: int, half: float) -> void:
	var u := _toward(d)
	var ch := cos(minf(half + PI / DIRS, PI))
	var keys := PackedInt64Array()
	var bl := world.far_blocks
	var ce := world.far_cells
	for i in range(0, bl.size(), 4):
		var to := (Vector2(bl[i], bl[i + 1]) + Vector2(0.5, 0.5)) * FAR_BLOCK - here
		var l := to.length()
		if l > far_dist + 68.0 or to.dot(u) + 90.0 < (l + 90.0) * ch:
			continue
		for q in range(bl[i + 2], bl[i + 2] + bl[i + 3]):
			to = (Vector2(ce[q * 4], ce[q * 4 + 1]) + Vector2(0.5, 0.5)) * FAR_CELL - here
			l = to.length()
			var x := to.dot(u)
			if l < far_dist + 8.0 and x + 16.0 > (l + 16.0) * ch:
				keys.append((int((4000.0 - x) * 16.0) << 20) | q)
	keys.sort()
	var b := PackedFloat32Array()
	for k in keys:
		var q := (k & 0xFFFFF) * 4
		b.append_array(world.far.slice(ce[q + 2] * S, (ce[q + 2] + ce[q + 3]) * S))
	_fill(_far, b)
	stats["far"] = _far.visible_instance_count


func _refresh_clumps(here: Vector2, d: int, half: float) -> void:
	var u := _toward(d)
	var ce := world.clump_cells
	if not _clump_order.has(d):                       # 먼 것부터 줄 세우는 순서는 방향만으로 정해진다
		var keys := PackedInt64Array()
		for i in range(0, ce.size(), 4): keys.append((int((9000.0 - Vector2(ce[i], ce[i + 1]).dot(u) * CLUMP_CELL) * 16.0) << 20) | i)
		keys.sort()
		var o := PackedInt32Array()
		for k in keys: o.append(k & 0xFFFFF)
		_clump_order[d] = o
	var ch := cos(minf(half + PI / DIRS, PI))
	var b := PackedFloat32Array()
	for i: int in _clump_order[d]:
		var to := (Vector2(ce[i], ce[i + 1]) + Vector2(0.5, 0.5)) * CLUMP_CELL - here
		var l := to.length()
		if l > 125.0 and l < clump_dist + 34.0 and to.dot(u) + 60.0 > (l + 60.0) * ch:
			b.append_array(world.clumps.slice(ce[i + 2] * S, (ce[i + 2] + ce[i + 3]) * S))
	_fill(_clump, b)
	stats["clumps"] = _clump.visible_instance_count


## 걸어가다 나무줄기에 부딪히면 밀어낸다
func push_out(p: Vector2, r := 0.42) -> Vector2:
	var c0 := Vector2i((p / CELL).floor())
	for i in range(-1, 2):
		for j in range(-1, 2):
			for g: Array in _tree_grid.get(c0 + Vector2i(i, j), []):
				for q: Vector2 in g[1]:
					var d := p - q
					var l := d.length()
					if l < r and l > 0.001:
						p = q + d * (r / l)
	return p
