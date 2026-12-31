extends SceneTree
## 자세한 땅을 위에서 내려다보고 찍는다. 나무도 빛도 없이 땅의 색만. far.py 가 이 사진으로 먼 땅의 색 그림(map_g)을 만든다
## 실행: godot --path . --rendering-driver opengl3 --script res://tools/photo_ground.gd -- <저장할 그림.png>

const AREA := Rect2(-700, -2100, 2200, 2700)     ## 산의 그림이 덮는 넓이 (common.gdshaderinc 의 MAP_RECT)
const SIDE := 100.0                              ## 한 번에 찍는 넓이(m)
const PX := 400                                  ## 그 사진의 크기. 한 점이 25cm


func _initialize() -> void:
	var view := SubViewport.new()
	view.size = Vector2i(PX, PX)
	view.own_world_3d = true
	view.transparent_bg = true
	view.mesh_lod_threshold = 0.0
	view.render_target_update_mode = SubViewport.UPDATE_ALWAYS
	root.add_child(view)
	var env := Environment.new()
	env.background_mode = Environment.BG_CLEAR_COLOR
	env.tonemap_mode = Environment.TONE_MAPPER_LINEAR
	var cam := Camera3D.new()
	cam.environment = env
	cam.projection = Camera3D.PROJECTION_ORTHOGONAL
	cam.size = SIDE
	cam.near = 1.0
	cam.far = 3000.0
	cam.rotation_degrees.x = -90
	view.add_child(cam)
	# 땅의 재질에서 빛을 셈하는 마지막 줄만 바꾼다
	var m: ShaderMaterial = load("res://mountain/materials/ground.tres").duplicate()
	var code: String = m.shader.code.replace('#include "common', '#include "res://mountain/shaders/common')
	var last := "ALBEDO = fogged(o, wp, CAMERA_POSITION_WORLD);"
	assert(code.contains(last))
	m.shader = Shader.new()
	m.shader.code = code.replace(last, "ALBEDO = c.rgb;")
	var there := {}
	for g in range(1, 17):
		var dir := "res://mountain/seg/%02d/" % g
		for f in DirAccess.get_files_at(dir):
			if f.ends_with(".res") and f[0] in "gp" and f.substr(1, 2) == "%02d" % g:
				var n := MeshInstance3D.new()
				n.mesh = load(dir + f)
				n.material_override = m
				view.add_child(n)
				var b := n.mesh.get_aabb()
				for i in range(floori((b.position.x - AREA.position.x) / SIDE), floori((b.end.x - AREA.position.x) / SIDE) + 1):
					for j in range(floori((b.position.z - AREA.position.y) / SIDE), floori((b.end.z - AREA.position.y) / SIDE) + 1):
						there[Vector2i(i, j)] = true
	var all := Image.create_empty(int(AREA.size.x / SIDE * PX / 2), int(AREA.size.y / SIDE * PX / 2), false, Image.FORMAT_RGBA8)
	for c: Vector2i in there:
		cam.position = Vector3(AREA.position.x + (c.x + 0.5) * SIDE, 1500, AREA.position.y + (c.y + 0.5) * SIDE)
		await process_frame
		await RenderingServer.frame_post_draw
		var im := view.get_texture().get_image()
		im.convert(Image.FORMAT_RGBA8)
		im.resize(PX / 2, PX / 2, Image.INTERPOLATE_BILINEAR)
		all.blit_rect(im, Rect2i(0, 0, PX / 2, PX / 2), c * (PX / 2))
	all.save_png(OS.get_cmdline_user_args()[0])
	print("땅 사진 ", there.size(), "장, ", all.get_size())
	quit()
