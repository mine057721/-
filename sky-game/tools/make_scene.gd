extends SceneTree
## geo.bin 을 읽어 메시, 재질, 장면 파일을 만든다.
## 실행: xvfb-run godot --path sky-game --rendering-driver opengl3 --script res://tools/make_scene.gd -- <geo 폴더>

const OUT := "res://mountain/"
var blob: PackedByteArray
var idx: Dictionary
var tex := {}
var mats := {}


func fl(r: Array) -> PackedFloat32Array:
	return blob.slice(int(r[0]), int(r[0] + r[1])).to_float32_array()


func v3(r: Array) -> PackedVector3Array:
	var f := fl(r)
	var o := PackedVector3Array()
	o.resize(f.size() / 3)
	for i in o.size(): o[i] = Vector3(f[i * 3], f[i * 3 + 1], f[i * 3 + 2])
	return o


func v2(r: Array) -> PackedVector2Array:
	var f := fl(r)
	var o := PackedVector2Array()
	o.resize(f.size() / 2)
	for i in o.size(): o[i] = Vector2(f[i * 2], f[i * 2 + 1])
	return o


func col(r: Array) -> PackedColorArray:
	var f := fl(r)
	var o := PackedColorArray()
	o.resize(f.size() / 4)
	for i in o.size(): o[i] = Color(f[i * 4], f[i * 4 + 1], f[i * 4 + 2], f[i * 4 + 3])
	return o


func mesh(parts: Dictionary, m: Dictionary) -> ArrayMesh:
	var out := ArrayMesh.new()
	for k: String in parts:
		var p: Dictionary = parts[k]
		var a := []
		a.resize(Mesh.ARRAY_MAX)
		a[Mesh.ARRAY_VERTEX] = v3(p.v)
		a[Mesh.ARRAY_NORMAL] = v3(p.n)
		a[Mesh.ARRAY_TEX_UV] = v2(p.uv)
		a[Mesh.ARRAY_COLOR] = col(p.c)
		a[Mesh.ARRAY_INDEX] = blob.slice(int(p.i[0]), int(p.i[0] + p.i[1])).to_int32_array()
		if p.has("uv2"): a[Mesh.ARRAY_TEX_UV2] = v2(p.uv2)
		out.add_surface_from_arrays(Mesh.PRIMITIVE_TRIANGLES, a, [], {}, Mesh.ARRAY_FLAG_COMPRESS_ATTRIBUTES)
		out.surface_set_material(out.get_surface_count() - 1, m[k])
	return out


func material(name: String, shader: String, params := {}, order := 0, next: Material = null) -> ShaderMaterial:
	var m := ShaderMaterial.new()
	m.render_priority = order
	m.next_pass = next
	m.shader = load(OUT + "shaders/" + shader + ".gdshader")
	for u in m.shader.get_shader_uniform_list():      # 이름이 같은 그림은 저절로 물린다
		var n: String = u.name
		if tex.has(n): m.set_shader_parameter(n, tex[n])
	for k in params: m.set_shader_parameter(k, params[k])
	var p := OUT + "materials/" + name + ".tres"
	ResourceSaver.save(m, p)
	mats[name] = load(p)
	return mats[name]


func _init() -> void:
	var geo: String = OS.get_cmdline_user_args()[0]
	blob = FileAccess.get_file_as_bytes(geo + "/geo.bin")
	idx = JSON.parse_string(FileAccess.get_file_as_string(geo + "/geo.json"))
	for d in ["materials", "geo"]: DirAccess.make_dir_recursive_absolute(OUT + d)
	for f in DirAccess.get_files_at(OUT + "tex"):
		if f.ends_with(".png"): tex[f.get_basename()] = load(OUT + "tex/" + f)
	material("ground", "ground")
	material("wood", "wood", {tint = Color(1.16, 1.12, 1.05)})
	material("log", "wood", {tint = Color(0.86, 0.74, 0.62), gray = 0.25})
	material("oak", "bark", {bark_a = tex.oak_a, bark_n = tex.oak_n, pine = 0.0})
	material("pine", "bark", {bark_a = tex.pine_a, bark_n = tex.pine_n, pine = 1.0})
	material("twig", "ribbon", {thick = 0.0010, fade_from = 29.0, fade_to = 34.0})
	material("grass", "ribbon", {fade_from = 19.0, fade_to = 26.0, sway = 0.05, soft = 0.6, ground = 1.0, min_px = 1.1})
	material("reed", "ribbon", {fade_from = 38.0, fade_to = 48.0, sway = 0.035, soft = 0.6, ground = 1.0, min_px = 1.1})
	material("shrub", "ribbon", {fade_from = 26.0, fade_to = 34.0, ground = 1.0, thick = 0.0008})
	var np := {tex = tex.needles_a, cut = 0.60, through = 0.22, sway = 0.0006, tint = Vector3(1.12, 1.14, 1.26)}
	material("needle_edge", "card_edge", np, 5)
	material("needle", "card", np, 0, mats.needle_edge)
	material("dry_leaf", "card", {tex = tex.leaves_a, cut = 0.45, through = 0.35, tint = Vector3(1.0, 0.90, 0.76), fade_from = 30.0, fade_to = 40.0})
	material("fallen", "card", {tex = tex.leaves_a, cut = 0.45, through = 0.1, fallen = 1.0, tint = Vector3(1.15, 1.05, 0.92), fade_from = 9.0, fade_to = 13.0})
	material("rock", "rock", {fade_from = 60.0, fade_to = 70.0})
	material("stone", "rock", {fade_from = 18.0, fade_to = 24.0})
	var sz := PackedVector2Array()
	for s in idx.tree_size: sz.append(Vector2(s[0], s[1]))
	material("far_tree", "far_tree", {size = sz, near_from = 27.0, near_to = 34.0}, -10)
	material("far_tree_mirror", "far_tree", {size = sz, near_from = -2.0, near_to = -1.0}, -10)
	material("hills", "hills")
	material("stream", "stream", {}, -19)
	material("pool", "stream", {speed = 0.16, }, -19)
	material("lake", "lake", {}, -20)

	var root := Node3D.new()
	root.name = "Mountain"
	root.set_script(load(OUT + "mountain.gd"))
	var groups := {}
	for g in ["Terrain", "Path", "Water", "Mirrored"]:
		var n := Node3D.new()
		n.name = g
		add(root, root, n)
		groups[g] = n
	var lib := {}
	for k: String in idx.meshes:
		var ma := {}
		var into := ""
		if k.begins_with("terrain"): ma = {m = mats.ground}; into = "Terrain"
		elif k.begins_with("wood_b"): ma = {m = mats.wood}; into = "Path"
		elif k.begins_with("wood_l"): ma = {m = mats.log}; into = "Path"
		elif k == "water_stream": ma = {m = mats.stream}; into = "Water"
		elif k == "water_pool": ma = {m = mats.pool}; into = "Water"
		elif k == "water_lake": ma = {m = mats.lake}; into = "Water"
		elif k == "hills": ma = {m = mats.hills}; into = "Terrain"
		elif k == "mirror_ground": ma = {m = mats.hills}; into = "Mirrored"
		elif k.begins_with("oak"): ma = {t = mats.oak, r = mats.twig}
		elif k.begins_with("pine"): ma = {t = mats.pine, r = mats.twig, k = mats.needle}
		elif k.begins_with("sapling"): ma = {t = mats.oak, r = mats.shrub, k = mats.dry_leaf}
		elif k.begins_with("shrub") or k.begins_with("branch"): ma = {r = mats.shrub}
		elif k.begins_with("deadfall"): ma = {t = mats.oak, r = mats.shrub}
		elif k.begins_with("grass"): ma = {r = mats.grass}
		elif k.begins_with("reed"): ma = {r = mats.reed}
		elif k.begins_with("rock"): ma = {t = mats.rock}
		elif k.begins_with("stone"): ma = {t = mats.stone}
		elif k.begins_with("leaf"): ma = {k = mats.fallen}
		var path := OUT + "geo/" + k + ".res"
		ResourceSaver.save(mesh(idx.meshes[k], ma), path, ResourceSaver.FLAG_COMPRESS)
		var r: Mesh = load(path)
		if into == "":
			lib[k] = r
			continue
		var n := MeshInstance3D.new()
		n.name = k.trim_prefix("terrain_").trim_prefix("water_")
		n.mesh = r
		n.cast_shadow = GeometryInstance3D.SHADOW_CASTING_SETTING_OFF
		if into == "Mirrored": n.layers = 2
		if k == "hills": n.layers = 3
		if into == "Water": n.material_override = ma.m
		add(root, groups[into], n)

	var data := ScatterData.new()
	data.names = PackedStringArray(idx.names)
	for k: String in idx.data:
		var r: Array = idx.data[k]
		if k == "walk_ok": data.walk_ok = blob.slice(int(r[0]), int(r[0] + r[1]))
		elif k.ends_with("_groups"): data.set(k, blob.slice(int(r[0]), int(r[0] + r[1])).to_int32_array())
		else: data.set(k, fl(r))
	data.walk_rect = PackedFloat32Array(idx.walk_rect)
	ResourceSaver.save(data, OUT + "geo/scatter.res", ResourceSaver.FLAG_COMPRESS)
	var sc := Scatter.new()
	sc.name = "Scatter"
	sc.data = load(OUT + "geo/scatter.res")
	sc.meshes = lib
	sc.far_material = mats.far_tree
	sc.mirror_material = mats.far_tree_mirror
	add(root, root, sc)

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
	w.position = Vector3(0, 0, 3)
	w.scatter = sc
	add(root, root, w)
	var cam := Camera3D.new()
	cam.name = "Camera"
	cam.fov = 62
	cam.near = 0.08
	cam.far = 1600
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
	mc.far = 1600
	mc.cull_mask = 2
	add(root, sv, mc)

	var ui := CanvasLayer.new()
	ui.name = "UI"
	add(root, root, ui)
	var h := Control.new()
	h.name = "Hud"
	h.set_script(load(OUT + "hud.gd"))
	h.set_anchors_preset(Control.PRESET_FULL_RECT)
	h.mouse_filter = Control.MOUSE_FILTER_IGNORE
	h.set("walker", w)
	h.set("mountain", root)
	add(root, ui, h)

	var ps := PackedScene.new()
	print("pack ", ps.pack(root), " save ", ResourceSaver.save(ps, OUT + "mountain.tscn"))
	quit()


func add(root: Node, parent: Node, n: Node) -> void:
	parent.add_child(n)
	n.owner = root
