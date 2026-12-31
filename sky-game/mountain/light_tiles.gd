@tool
class_name LightTiles
extends Node
## 미리 셈해 둔 그늘 조각을 걷는 사람 둘레만 올려 둔다. 셰이더(common.gdshaderinc)의 light_near, light_mid, light_ix 와 짝.
## 조각 파일(.light)은 webp 그림이다: 가까운 것은 25.6m 네모에 512점, 넓은 것은 102.4m 네모에 512점.

const SIZE := [25.6, 102.4]
const COUNT := [20, 14]                          ## 한꺼번에 올려 둘 조각 수
const PX := 512

@export var materials: Array[ShaderMaterial] = []

var _arrays: Array[Texture2DArray] = []
var _ix: ImageTexture
var _map: Image
var _files := {}                                  # Vector3i(0 가까움 / 1 넓음, x, z) -> 그 조각이 든 칸 폴더들 (넓은 조각은 이웃한 칸마다 들어 있다)
var _slot := {}                                   # Vector3i -> 층
var _spare := [PackedInt32Array(), PackedInt32Array()]
var _want: Array[Vector3i] = []
var _from := Vector2(1e9, 0)
var _stale := true
var _task := -1                                   # 뒤에서 그림을 푸는 일
var _task_key := Vector3i.ZERO
var _task_image: Image
var _dim := {}                                    # Vector3i -> 16x16 로 줄인 그늘. 눈이 어둠에 익는 정도를 정할 때 읽는다


func _ready() -> void:
	setup()


func setup() -> void:
	if not _arrays.is_empty():
		return
	for k in 2:
		var im: Array[Image] = []
		for i in COUNT[k]:
			im.append(Image.create_empty(PX, PX, true, Image.FORMAT_RGB8))
			_spare[k].append(COUNT[k] - 1 - i)
		var a := Texture2DArray.new()
		a.create_from_images(im)
		_arrays.append(a)
	_map = Image.create_empty(64, 64, false, Image.FORMAT_RGBA8)
	_ix = ImageTexture.create_from_image(_map)
	for m in materials:
		m.set_shader_parameter("light_near", _arrays[0])
		m.set_shader_parameter("light_mid", _arrays[1])
		m.set_shader_parameter("light_ix", _ix)


func add(folder: String, near: PackedInt32Array, mid: PackedInt32Array) -> void:
	for w in 2:
		var at: PackedInt32Array = [near, mid][w]
		for i in range(0, at.size(), 2):
			var k := Vector3i(w, at[i], at[i + 1])
			_files[k] = _files.get(k, []) + [folder]
	_stale = true


## 내린 칸의 조각은 더 찾지 않는다
func forget(folder: String) -> void:
	for k: Vector3i in _files.keys():
		_files[k].erase(folder)
		if _files[k].is_empty(): _files.erase(k)
	_stale = true


func _path(k: Vector3i) -> String:
	return "%s%s_%d_%d.light" % [_files[k][0], ["near", "mid"][k.x], k.y, k.z]


## 조각까지의 거리
func _gap(k: Vector3i, p: Vector2) -> float:
	var s: float = SIZE[k.x]
	var o := Vector2(k.y, k.z) * s
	return (p - p.clamp(o, o + Vector2(s, s))).length()


func _choose(p: Vector2) -> void:
	_from = p
	_stale = false
	_want.clear()
	for w: int in [1, 0]:                         # 넓은 것부터
		var l := []
		for k: Vector3i in _files:
			if k.x == w:
				var d := _gap(k, p)
				if d < [75.0, 420.0][w]:
					l.append([d, k])
		l.sort_custom(func(a: Array, b: Array) -> bool: return a[0] < b[0])
		for i in mini(l.size(), COUNT[w]): _want.append(l[i][1])


## 필요한 조각을 하나 올린다. 다 올라와 있으면 true
func step(p: Vector2, wait := false) -> bool:
	if _stale or p.distance_squared_to(_from) > 25.0:
		_choose(p)
	if _task >= 0:
		if not wait and not WorkerThreadPool.is_task_completed(_task):
			return false
		WorkerThreadPool.wait_for_task_completion(_task)
		_task = -1
		if _task_image:
			_put(_task_key, _task_image)
			_task_image = null
		return false
	for k in _want:
		if _slot.has(k):
			continue
		if OS.has_feature("threads") and not wait:
			_task_key = k
			var f := _path(k)
			_task = WorkerThreadPool.add_task(func() -> void: _task_image = _read(f))
		else:
			_put(k, _read(_path(k)))
		return false
	return true


static func _read(f: String) -> Image:
	var im := Image.new()
	if im.load_webp_from_buffer(FileAccess.get_file_as_bytes(f)) != OK:
		push_error("그늘 조각을 못 읽음: " + f)
		im = Image.create_empty(PX, PX, false, Image.FORMAT_RGB8)
	im.convert(Image.FORMAT_RGB8)
	im.generate_mipmaps()
	return im


func _put(k: Vector3i, im: Image) -> void:
	var spare: PackedInt32Array = _spare[k.x]
	if spare.is_empty():                              # 가장 멀어진 조각의 자리를 쓴다
		var far := -1.0
		var out := k
		for q: Vector3i in _slot:
			if q.x == k.x and not _want.has(q):
				var d := _gap(q, _from)
				if d > far:
					far = d
					out = q
		if out == k:
			return
		spare.append(_slot[out])
		_slot.erase(out)
		_dim.erase(out)
	var layer := spare[spare.size() - 1]
	spare.resize(spare.size() - 1)
	_spare[k.x] = spare
	_arrays[k.x].update_layer(im, layer)
	_slot[k] = layer
	var o := im.get_mipmap_offset(5)
	_dim[k] = im.get_data().slice(o, o + 768)
	_index()


## 그 자리의 (해가 닿는 정도, 하늘이 보이는 정도). 셰이더의 light_unpack 과 같은 셈
func at(p: Vector2) -> Vector2:
	for w in 2:
		var s: float = SIZE[w]
		var k := Vector3i(w, floori(p.x / s), floori(p.y / s))
		if not _dim.has(k):
			continue
		var i := (floori(fposmod(p.y, s) / s * 16.0) * 16 + floori(fposmod(p.x, s) / s * 16.0)) * 3
		var c := Vector3(_dim[k][i], _dim[k][i + 1], _dim[k][i + 2]) / 255.0
		var y := c.dot(Vector3(0.299, 0.587, 0.114))
		return Vector2(clampf((y - 0.25) * 2.0, 0.0, 1.0), clampf((c.x - y) * 2.02632 + 0.5, 0.0, 1.0))
	return Vector2(0.5, 0.6)


func _index() -> void:
	_map.fill(Color(0, 0, 0, 0))
	for k: Vector3i in _slot:
		if k.x == 1:
			var c := Color8(0, _slot[k] + 1, 0, 0)
			for i in 4:
				for j in 4: _map.set_pixel((k.y * 4 + i) & 63, (k.z * 4 + j) & 63, c)
	for k: Vector3i in _slot:
		if k.x == 0:
			var e := 0                                # 이웃 조각이 없는 쪽
			if not _slot.has(k + Vector3i(0, -1, 0)): e |= 1
			if not _slot.has(k + Vector3i(0, 1, 0)): e |= 2
			if not _slot.has(k + Vector3i(0, 0, -1)): e |= 4
			if not _slot.has(k + Vector3i(0, 0, 1)): e |= 8
			var c := _map.get_pixel(k.y & 63, k.z & 63)
			_map.set_pixel(k.y & 63, k.z & 63, Color8(_slot[k] + 1, c.g8, e, 0))
	_ix.update(_map)
