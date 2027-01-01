extends SceneTree
## geo.bin 을 읽어 메시, 재질, 장면 파일을 만든다.
## 실행: xvfb-run godot --path sky-game --rendering-driver opengl3 --script res://tools/make_scene.gd -- <geo.bin 이 있는 폴더> [plants world segs scene 가운데 만들 것만]

const OUT := "res://mountain/"
var bin: FileAccess
var idx: Dictionary
var tex := {}
var mats := {}
var lit: Array[ShaderMaterial] = []               # 그늘 조각을 읽는 재질들


func by(r: Array) -> PackedByteArray:
	bin.seek(int(r[0]))
	return bin.get_buffer(int(r[1]))


func surface(out: ArrayMesh, p: Dictionary, m: Material) -> void:
	var a := []
	a.resize(Mesh.ARRAY_MAX)
	a[Mesh.ARRAY_VERTEX] = by(p.v).to_vector3_array()
	a[Mesh.ARRAY_NORMAL] = by(p.n).to_vector3_array()
	a[Mesh.ARRAY_INDEX] = by(p.i).to_int32_array()
	if p.has("uv"): a[Mesh.ARRAY_TEX_UV] = by(p.uv).to_vector2_array()
	if p.has("uv2"): a[Mesh.ARRAY_TEX_UV2] = by(p.uv2).to_vector2_array()
	if p.has("c"): a[Mesh.ARRAY_COLOR] = by(p.c).to_color_array()
	var flag := Mesh.ARRAY_FLAG_COMPRESS_ATTRIBUTES
	if p.has("tail"):
		a[Mesh.ARRAY_CUSTOM0] = by(p.tail).to_float32_array()
		flag |= Mesh.ARRAY_CUSTOM_RGB_FLOAT << Mesh.ARRAY_FORMAT_CUSTOM0_SHIFT
	var lods := {}                                    # 멀어지면 삼각형이 적은 모양으로 저절로 바뀐다: 어긋난 크기(m) -> 삼각형
	for q: Array in p.get("lods", []): lods[q[0]] = by(q[1]).to_int32_array()
	out.add_surface_from_arrays(Mesh.PRIMITIVE_TRIANGLES, a, [], lods, flag)
	out.surface_set_material(out.get_surface_count() - 1, m)


func keep(r: Resource, path: String) -> Resource:
	var e := ResourceSaver.save(r, OUT + path, ResourceSaver.FLAG_COMPRESS)
	if e != OK: push_error("저장 실패 " + path)
	return load(OUT + path)


func material(name: String, shader: String, params := {}, order := 0, next: Material = null) -> ShaderMaterial:
	var m := ShaderMaterial.new()
	m.render_priority = order
	m.next_pass = next
	m.shader = load(OUT + "shaders/" + shader + ".gdshader")
	var uses_light := false
	for u in m.shader.get_shader_uniform_list():      # 이름이 같은 그림은 저절로 물린다
		var n: String = u.name
		if tex.has(n): m.set_shader_parameter(n, tex[n])
		if n == "light_ix": uses_light = true
	for k in params: m.set_shader_parameter(k, params[k])
	var p := OUT + "materials/" + name + ".tres"
	ResourceSaver.save(m, p)
	mats[name] = load(p)
	if uses_light: lit.append(mats[name])
	return mats[name]


## 보이는 거리에 맞춰 서서히 사라지게
func fade(k: String, from := 0.72) -> Dictionary:
	return {fade_from = float(idx.world.reach[k]) * from, fade_to = float(idx.world.reach[k]) * 0.97}


func materials() -> void:
	material("ground", "ground")
	material("wood", "wood", {tint = Color(1.16, 1.12, 1.05)})
	material("log", "wood", {tint = Color(0.86, 0.74, 0.62), gray = 0.25})
	material("step", "step", {kind = 0})
	material("rope", "step", {kind = 1})
	material("root", "step", {kind = 2})
	material("rockface", "rockface")
	material("stream", "stream", {}, -19)
	material("pool", "stream", {speed = 0.16}, -19)
	material("lake", "lake", {}, -20)
	material("hills", "hills")
	# 나무
	material("oak", "bark", {bark_a = tex.oak_a, bark_n = tex.oak_n, pine = 0.0})
	material("fir_bark", "bark", {bark_a = tex.oak_a, bark_n = tex.oak_n, pine = 0.0, tint = Vector3(0.56, 0.46, 0.38)})      # 전나무 껍질은 어둡고 갈색이 돈다
	material("pine", "bark", {bark_a = tex.pine_a, bark_n = tex.pine_n, pine = 1.0})
	material("twig", "ribbon", {thick = 0.0010, fade_from = 29.0, fade_to = 34.0})
	var pair := func(name: String, p: Dictionary) -> void:
		material(name + "_edge", "card_edge", p, 5)
		material(name, "card", p, 0, mats[name + "_edge"])
	pair.call("needle", {tex = tex.needles_a, cut = 0.60, through = 0.22, sway = 0.0006, edge = 1.0, tint = Vector3(1.14, 1.14, 1.00)})
	pair.call("fir", {tex = tex.fir_a, cut = 0.55, through = 0.16, sway = 0.0004, edge = 1.0, open = Vector4(6.0, 18.0, 11.0, 19.0)})
	pair.call("young", {tex = tex.young_a, cut = 0.45, through = 0.46, sway = 0.0010, bud = 1.0, edge = 1.0, tint = Vector3(0.70, 0.80, 0.50)})
	pair.call("bloom", {tex = tex.bloom_a, cut = 0.45, through = 0.40, sway = 0.0010, edge = 1.0, tint = Vector3(0.90, 0.88, 0.86)})
	# 덤불과 풀, 꽃
	var i := idx.world.reach as Dictionary
	for k: String in ["grass", "reed"]: material(k, "ribbon", fade(k).merged({sway = 0.035 if k == "reed" else 0.05, soft = 0.6, ground = 1.0, min_px = 1.1}))
	for k: String in ["turf", "hay", "sod", "goldlawn"]:       # 빽빽한 풀 (turf 는 mead 와, goldlawn 은 다른 꽃밭과 같이 쓴다)
		material(k + "_edge", "lawn_edge", fade(k, 0.74).merged({tex = tex.lawn_a, masks = tex.masks}), 4)
		material(k, "lawn", fade(k, 0.74).merged({tex = tex.lawn_a, masks = tex.masks}), 0, mats[k + "_edge"])
		material(k + "_far", "lawn", fade(k, 0.74).merged({tex = tex.lawn_a, masks = tex.masks, cut = 0.34, foot = 0.5}))
	material("shrub", "ribbon", fade("shrub").merged({ground = 1.0, thick = 0.0008}))
	material("bush", "ribbon", fade("azalea", 0.80).merged({ground = 1.0, thick = 0.0006}))
	for k: String in ["gold", "erythro", "sprout"]:       # 키 작은 꽃: 보이는 거리가 셋이다
		material("stem_" + k, "ribbon", fade(k).merged({ground = 1.0, soft = 0.5, sway = 0.05}))
		material("flower_" + k, "card", fade(k).merged({tex = tex.bloom_a, cut = 0.45, through = 0.50, ground = 1.0, sway = 0.05}))
	material("frond", "ribbon", fade("fern").merged({ground = 1.0, soft = 0.5}))
	material("shrub_leaf", "card", fade("shrub").merged({tex = tex.young_a, cut = 0.45, through = 0.46, bud = 1.0, ground = 1.0, edge = 1.0, tint = Vector3(0.70, 0.80, 0.50)}))
	material("bush_flower", "card", fade("azalea", 0.80).merged({tex = tex.bloom_a, cut = 0.45, through = 0.50, ground = 1.0, sway = 0.004, edge = 1.0, tint = Vector3(0.98, 0.78, 0.82)}))
	material("spring_flower", "card", fade("azalea", 0.80).merged({tex = tex.bloom_a, cut = 0.45, through = 0.50, ground = 1.0, sway = 0.004, edge = 1.0}))
	material("fern_leaf", "card", fade("fern").merged({tex = tex.bloom_a, cut = 0.45, through = 0.50, ground = 1.0}))
	material("fallen", "card", fade("leaf").merged({tex = tex.leaves_a, cut = 0.45, through = 0.1, fallen = 1.0, tint = Vector3(0.86, 0.79, 0.69)}))
	material("litter", "card", fade("litter").merged({tex = tex.leaves_a, cut = 0.45, through = 0.1, fallen = 2.0, tint = Vector3(0.86, 0.79, 0.69)}))
	material("rock", "rock", fade("rock", 0.85).merged({crag = 0.5}))
	material("block", "rock", fade("block", 0.85).merged({crag = 0.85}))
	material("chip", "rock", fade("chip", 0.75).merged({crag = 0.6}))
	material("stone", "rock", fade("stone", 0.75))
	# 먼 숲
	var sz := PackedVector2Array()
	for s in idx.world.tree_size: sz.append(Vector2(s[0], s[1]))
	material("far_tree", "far_tree", {size = sz}, -10)
	material("far_tree_mirror", "far_tree", {size = sz, near_from = -2.0, near_to = -1.0}, -10)
	material("clump", "clump", {}, -12)


## 식물 이름 -> 면(t 줄기나 돌, r 띠, k 잎과 꽃)마다의 재질
func dress(k: String) -> Dictionary:
	var b := k.split("_")[0].rstrip("0123456789")
	match b:
		"oak", "dwarf": return {t = "oak", r = "twig", k = "young"}
		"pine", "rpine": return {t = "pine", r = "twig", k = "needle"}
		"fir": return {t = "fir_bark", r = "twig", k = "fir"}
		"cherry": return {t = "oak", r = "twig", k = "bloom"}
		"snag": return {t = "oak", r = "twig"}
		"sapling", "saplingfar", "shrub", "shrubfar": return {t = "oak", r = "shrub", k = "shrub_leaf"}
		"branch", "deadfall": return {t = "oak", r = "shrub"}
		"azalea", "azfar": return {r = "bush", k = "bush_flower"}
		"spice", "spirea": return {r = "bush", k = "spring_flower"}
		"grass", "grassfar": return {r = "grass"}
		"turf", "mead": return {k = "turf"}
		"turffar", "meadfar": return {k = "turf_far"}
		"goldlawn", "starlawn", "violawn", "erylawn", "mixlawn": return {k = "goldlawn"}
		"goldlawnfar", "starlawnfar", "violawnfar", "erylawnfar", "mixlawnfar": return {k = "goldlawn_far"}
		"hay", "sod": return {k = b}
		"hayfar", "sodfar": return {k = b.trim_suffix("far") + "_far"}
		"reed", "reedfar": return {r = "reed"}
		"fern": return {r = "frond", k = "fern_leaf"}
		"rock", "rockfar": return {t = "rock"}
		"block", "blockfar": return {t = "block"}
		"chip": return {t = "chip"}
		"stone", "stonefar": return {t = "stone"}
		"leaf": return {k = "fallen"}
		"litter": return {k = "litter"}
		"erythro", "erythrofar": return {r = "stem_erythro", k = "flower_erythro"}
		"sprout": return {r = "stem_sprout", k = "flower_sprout"}
	return {r = "stem_gold", k = "flower_gold"}       # 작은 꽃과 새싹


func _init() -> void:
	var args := OS.get_cmdline_user_args()
	var geo: String = args[0]
	var only := args.slice(1)
	var want := func(k: String) -> bool: return only.is_empty() or only.has(k)
	bin = FileAccess.open(geo + "/geo.bin", FileAccess.READ)
	idx = JSON.parse_string(FileAccess.get_file_as_string(geo + "/geo.json"))
	for d in ["materials", "plants", "world", "seg"]: DirAccess.make_dir_recursive_absolute(OUT + d)
	for f in DirAccess.get_files_at(OUT + "tex"):
		if f.ends_with(".png"): tex[f.get_basename()] = load(OUT + "tex/" + f)
	materials()

	var lib := {}
	for k: String in idx.plants:
		if want.call("plants"):
			var m := ArrayMesh.new()
			var d := dress(k)
			for s: String in idx.plants[k]: surface(m, idx.plants[k][s], mats[d[s]])
			keep(m, "plants/" + k + ".res")
		lib[k] = load(OUT + "plants/" + k + ".res")

	var w: Dictionary = idx.world
	if want.call("world"):
		for k: String in w.meshes:
			var m := ArrayMesh.new()
			surface(m, w.meshes[k], mats.lake if k == "water_lake" else mats.hills)
			keep(m, "world/" + k + ".res")
		var d := WorldData.new()
		d.small_names = PackedStringArray(w.small_names)
		d.small_reach = PackedFloat32Array(w.small_reach)
		d.small_simple = PackedStringArray(w.small_simple)
		d.small_simple_at = PackedFloat32Array(w.small_simple_at)
		d.tree_names = PackedStringArray(w.tree_names)
		d.far = by(w.far).to_float32_array()
		d.far_cells = by(w.far_cells).to_int32_array()
		d.far_blocks = by(w.far_blocks).to_int32_array()
		d.clumps = by(w.clumps).to_float32_array()
		d.clump_cells = by(w.clump_cells).to_int32_array()
		d.path = by(w.path).to_vector3_array()
		d.bounds = PackedInt32Array(w.bounds)
		d.spot_at = PackedInt32Array(w.spot_at)
		for s: Array in w.spots: d.spots.append(Vector4(s[0], s[1], s[2], s[3]))
		keep(d, "world/world.res")

	if want.call("segs"):
		for g: String in idx.segs:
			var q: Dictionary = idx.segs[g]
			var dir := "seg/%02d/" % int(g)
			DirAccess.make_dir_recursive_absolute(OUT + dir)
			for f in DirAccess.get_files_at(OUT + dir):
				if f.ends_with(".res"): DirAccess.remove_absolute(OUT + dir + f)
			var d := SegmentData.new()
			for k: String in q.meshes:
				var m := ArrayMesh.new()
				surface(m, q.meshes[k].s, mats[q.meshes[k].mat])
				keep(m, dir + k + ".res")
				d.meshes.append(k)
			d.small = by(q.small).to_float32_array()
			d.small_groups = by(q.small_groups).to_int32_array()
			d.trees = by(q.trees).to_float32_array()
			d.tree_groups = by(q.tree_groups).to_int32_array()
			d.walk_at = by(q.walk_at).to_int32_array()
			d.walk_base = by(q.walk_base).to_float32_array()
			d.walk_h = by(q.walk_h)
			d.walk_ok = by(q.walk_ok)
			d.near = PackedInt32Array(q.near)
			d.mid = PackedInt32Array(q.mid)
			keep(d, dir + "data.res")

	if want.call("scene"): scene(lib)
	quit()


func scene(lib: Dictionary) -> void:
	var root := Node3D.new()
	root.name = "Mountain"
	root.set_script(load(OUT + "mountain.gd"))
	var world: WorldData = load(OUT + "world/world.res")

	var far := Node3D.new()
	far.name = "Far"
	add(root, root, far)
	var coarse := Node3D.new()
	coarse.name = "Coarse"
	add(root, root, coarse)
	for k: String in idx.world.meshes:
		var n := MeshInstance3D.new()
		n.name = k
		n.mesh = load(OUT + "world/" + k + ".res")
		n.cast_shadow = GeometryInstance3D.SHADOW_CASTING_SETTING_OFF
		if k == "mirror_ground": n.layers = 2          # 저수지에 비칠 때만 보이는 층
		elif k == "water_lake": n.material_override = mats.lake
		else: n.layers = 3
		add(root, coarse if k[0] == "c" else far, n)

	var light := LightTiles.new()
	light.name = "Light"
	light.materials = lit
	add(root, root, light)
	var sc := Scatter.new()
	sc.name = "Scatter"
	sc.world = world
	sc.meshes = lib
	sc.far_material = mats.far_tree
	sc.mirror_material = mats.far_tree_mirror
	sc.clump_material = mats.clump
	add(root, root, sc)
	var sg := Segments.new()
	sg.name = "Segments"
	sg.world = world
	sg.scatter = sc
	sg.light = light
	sg.coarse = coarse
	add(root, root, sg)

	var we := WorldEnvironment.new()
	we.name = "World"
	var e := Environment.new()
	e.background_mode = Environment.BG_SKY
	e.sky = Sky.new()
	e.sky.sky_material = material("sky", "sky")
	e.sky.radiance_size = Sky.RADIANCE_SIZE_32
	e.sky.process_mode = Sky.PROCESS_MODE_QUALITY
	e.ambient_light_source = Environment.AMBIENT_SOURCE_DISABLED
	e.reflected_light_source = Environment.REFLECTION_SOURCE_DISABLED
	e.tonemap_mode = Environment.TONE_MAPPER_AGX
	e.tonemap_white = 6.0
	we.environment = e
	add(root, root, we)

	var w := Walker.new()
	w.name = "Walker"
	w.position = world.path[world.spot_at[0]]
	w.ground = sg
	w.scatter = sc
	add(root, root, w)
	var cam := Camera3D.new()
	cam.name = "Camera"
	cam.fov = 62
	cam.near = 0.10
	cam.far = 9500
	cam.cull_mask = 1
	cam.position.y = 1.58
	add(root, w, cam)

	var sv := SubViewport.new()
	sv.name = "Mirror"
	sv.size = Vector2i(640, 360)
	sv.msaa_3d = Viewport.MSAA_DISABLED
	add(root, root, sv)
	var mc := Camera3D.new()
	mc.name = "Camera"
	mc.near = 0.1
	mc.far = 9500
	mc.cull_mask = 2
	add(root, sv, mc)

	var ui := CanvasLayer.new()
	ui.name = "UI"
	add(root, root, ui)
	var veil := ColorRect.new()                       # 자리를 옮기는 동안 화면을 가린다
	veil.name = "Veil"
	veil.color = Color(0.02, 0.025, 0.03, 1.0)
	veil.set_anchors_preset(Control.PRESET_FULL_RECT)
	veil.mouse_filter = Control.MOUSE_FILTER_IGNORE
	add(root, ui, veil)
	var h := Control.new()
	h.name = "Hud"
	h.set_script(load(OUT + "hud.gd"))
	h.set_anchors_preset(Control.PRESET_FULL_RECT)
	h.mouse_filter = Control.MOUSE_FILTER_IGNORE
	h.set("walker", w)
	h.set("mountain", root)
	h.set("paper", tex.paper_map)
	h.set("font", load(OUT + "fonts/map.ttf"))
	h.texture_filter = CanvasItem.TEXTURE_FILTER_LINEAR_WITH_MIPMAPS
	add(root, ui, h)

	var ps := PackedScene.new()
	print("pack ", ps.pack(root), " save ", ResourceSaver.save(ps, OUT + "mountain.tscn"))


func add(root: Node, parent: Node, n: Node) -> void:
	parent.add_child(n)
	n.owner = root
