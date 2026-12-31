extends SceneTree
## 정해 둔 자리에서 사진을 찍는다. -- <저장할 앞이름> <이름,x,z,yaw,pitch[,night]> ...
## x 에 p 를 쓰면 길 한가운데(p 는 옆으로 떨어진 거리: p-0.5)


func _initialize() -> void:
	var a := OS.get_cmdline_user_args()
	var s: Node3D = load("res://mountain/mountain.tscn").instantiate()
	root.add_child(s)
	await process_frame
	var w: Walker = s.get_node("Walker")
	w.frozen = true
	s.get_node("UI").visible = false
	var tag := ""
	for q in a.slice(1):
		if q.begins_with("env:"):                 # env:속성=값 으로 색감을 바꿔 가며 찍는다
			var e := q.trim_prefix("env:").split("=")
			s.env.set(e[0], str_to_var(e[1]))
			continue
		if q.begins_with("tag:"):
			tag = q.trim_prefix("tag:")
			continue
		if q.begins_with("day:"):
			var e := q.trim_prefix("day:").split("=")
			s.day[e[0]] = str_to_var(e[1])
			continue
		if q.begins_with("nig:"):
			var e := q.trim_prefix("nig:").split("=")
			s.dark[e[0]] = str_to_var(e[1])
			continue
		var p := q.split(",")
		var x := p[1].to_float()
		w.position = Vector3(x, 0, p[2].to_float())
		w.position.y = w.scatter.data.height(w.position.x, w.position.z)
		w.rotation.y = deg_to_rad(p[3].to_float())
		w.cam.rotation.x = deg_to_rad(p[4].to_float())
		w.cam.position = Vector3(0, p[6].to_float() if p.size() > 6 else 1.58, 0)
		s.night = p.size() > 5 and p[5] == "night"
		s._mix = 1.0 if s.night else 0.0
		w.scatter.refresh(w.cam, true)
		for i in 2: await process_frame
		var t := Time.get_ticks_msec()
		await RenderingServer.frame_post_draw
		root.get_texture().get_image().save_png(a[0] + p[0] + tag + ".png")
		var tri := {}
		for k: String in w.scatter.stats:
			if k == "trees" or k == "far": continue
			var me: Mesh = w.scatter.meshes[k]
			var c := 0
			for i in me.get_surface_count(): c += me.surface_get_array_index_len(i) / 3
			var g := k.rstrip("0123456789").trim_suffix("_") + ("_" + k[-1] if k.contains("_") else "")
			g = g.rstrip("0123456789") if not k.contains("_") else k.left(3) + k[-1]
			tri[g] = tri.get(g, 0) + c * int(w.scatter.stats[k]) / 1000
		print("   천 삼각형: ", tri)
		print(p[0], " ", w.scatter.stats.trees, " trees, far ", w.scatter.stats.far, ", draw calls ", RenderingServer.get_rendering_info(RenderingServer.RENDERING_INFO_TOTAL_DRAW_CALLS_IN_FRAME), " tris ", RenderingServer.get_rendering_info(RenderingServer.RENDERING_INFO_TOTAL_PRIMITIVES_IN_FRAME))
	quit()
