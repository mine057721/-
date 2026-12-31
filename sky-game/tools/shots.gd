extends SceneTree
## 정해 둔 자리에서 사진을 찍는다. -- <저장할 앞이름> <이름,x,z,yaw,pitch[,night]> ...
## <이름,@칸[,돌릴 각,고개[,night]]> 로 쓰면 지도의 그 칸 자리에서 찍는다. show:3,4 처럼 쓰면 그 칸들만 자세히 보인다


func _initialize() -> void:
	var a := OS.get_cmdline_user_args()
	var s: Node3D = load("res://mountain/mountain.tscn").instantiate()
	var w: Walker = s.get_node("Walker")
	w.frozen = true
	root.add_child(s)
	await process_frame
	var seg: Segments = s.get_node("Segments")
	seg.set_process(false)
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
		if q == "map":                            # 지도를 펼친 모습
			s.get_node("UI").visible = true
			s.get_node("UI/Veil").visible = false
			var h: Control = s.get_node("UI/Hud")
			h.shown = true
			for i in 20: await process_frame
			await RenderingServer.frame_post_draw
			root.get_texture().get_image().save_png(a[0] + "map" + tag + ".png")
			h.shown = false
			h._open = 0.0
			s.get_node("UI").visible = false
			continue
		var p := q.split(",")
		var x := 0.0
		var z := 0.0
		var up := 0.0
		if p[1].begins_with("@"):
			var g := p[1].substr(1).to_int() - 1
			var v: Vector4 = seg.world.spots[g]
			x = v.x
			z = v.y
			up = seg.world.path[seg.world.spot_at[g]].y
			w.rotation.y = v.z + deg_to_rad(p[2].to_float() if p.size() > 2 else 0.0)
			w.cam.rotation.x = v.w + deg_to_rad(p[3].to_float() if p.size() > 3 else 0.0)
			s.night = p.size() > 4 and p[4] == "night"
		else:
			x = p[1].to_float()
			z = p[2].to_float()
			w.rotation.y = deg_to_rad(p[3].to_float())
			w.cam.rotation.x = deg_to_rad(p[4].to_float())
			s.night = p.size() > 5 and p[5] == "night"
			up = p[7].to_float() if p.size() > 7 else seg.world.path[near(seg.world, x, z)].y      # 절벽 위아래처럼 헷갈리는 곳은 높이를 적는다
		var c0 := Time.get_ticks_msec()
		w.cam.position = Vector3(0, p[6].to_float() if p.size() > 6 else 1.58, 0)
		while not seg.hurry(Vector3(x, up, z), 200000): await process_frame
		var h := seg.height(x, z)
		w.position = Vector3(x, h if not is_nan(h) else up, z)
		var ms := Time.get_ticks_msec() - c0
		s._mix = 1.0 if s.night else 0.0
		w.scatter.refresh(w.cam, true)
		s.look(1e3)
		for i in 2: await process_frame
		var t := Time.get_ticks_msec()
		await RenderingServer.frame_post_draw
		root.get_texture().get_image().save_png(a[0] + p[0] + tag + ".png")
		var tri := {}
		for k: String in w.scatter.stats:
			if k in ["trees", "far", "clumps"]: continue
			var me: Mesh = w.scatter.meshes[k]
			var c := 0
			for i in me.get_surface_count(): c += me.surface_get_array_index_len(i) / 3
			var g := k.rstrip("0123456789").trim_suffix("_") + ("_" + k[-1] if k.contains("_") else "")
			g = g.rstrip("0123456789") if not k.contains("_") else k.left(3) + k[-1]
			tri[g] = tri.get(g, 0) + c * int(w.scatter.stats[k]) / 1000
		print("   천 삼각형: ", tri)
		print(p[0], " ", w.scatter.stats.trees, " trees, far ", w.scatter.stats.far, ", clumps ", w.scatter.stats.clumps, ", 눈 ", snappedf(s._eye, 0.01), ", 칸 ", seg.here, ", 올리는 데 ", ms, "ms, draw calls ", RenderingServer.get_rendering_info(RenderingServer.RENDERING_INFO_TOTAL_DRAW_CALLS_IN_FRAME), " tris ", RenderingServer.get_rendering_info(RenderingServer.RENDERING_INFO_TOTAL_PRIMITIVES_IN_FRAME))
	quit()


func near(w: WorldData, x: float, z: float) -> int:
	var best := 1e12
	var at := 0
	for i in w.path.size():
		var d := Vector2(w.path[i].x - x, w.path[i].z - z).length_squared()
		if d < best:
			best = d
			at = i
	return at
