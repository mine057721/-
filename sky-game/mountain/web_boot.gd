extends Node
## 웹에서만 쓰는 첫 장면. 페이지(web/index.html)가 /tex 에 넣어 준 그림을 읽어 제자리에 놓고 산을 연다.
## 웹에서는 그림을 게임 묶음에 넣지 않고 그림 파일 그대로 올리기 때문이다.

const PLACE := "res://mountain/tex/"
const LAYERS := {"ground_a": Vector2i(4, 2), "ground_n": Vector2i(4, 2)}      ## 여러 겹을 한 장에 붙여 둔 그림 (tools/set_import.py 와 같게)
const HALF := ["trees_a", "trees_n", "ground_n", "cliff_n", "paper_map"]          ## 휴대폰에서는 반으로 줄여 메모리를 아낄 그림
static var keep: Array[Texture] = []


func _ready() -> void:
	var ids: Dictionary = JSON.parse_string(FileAccess.get_file_as_string("/tex/ids.json"))
	var phone := DisplayServer.is_touchscreen_available()
	for f in DirAccess.get_files_at("/tex"):
		if f.get_extension() != "webp":
			continue
		var img := Image.new()
		if img.load_webp_from_buffer(FileAccess.get_file_as_bytes("/tex/" + f)) != OK:
			push_error("그림을 못 읽음: " + f)
			continue
		DirAccess.remove_absolute("/tex/" + f)
		var n := f.get_basename()
		if phone and n in HALF:
			img.shrink_x2()
		var t: Texture
		if LAYERS.has(n):
			t = _layers(img, LAYERS[n])
		else:
			img.generate_mipmaps()
			t = ImageTexture.create_from_image(img)
		var path := PLACE + n + ".png"
		t.take_over_path(path)      # 재질들이 이 그림을 찾아 쓴다
		var id := ResourceUID.text_to_id(ids.get(n, ""))      # 고유 번호로도 찾으니 번호도 알려 준다
		if id != ResourceUID.INVALID_ID and not ResourceUID.has_id(id):
			ResourceUID.add_id(id, path)
		keep.append(t)
	get_tree().change_scene_to_file.call_deferred("res://mountain/mountain.tscn")


func _layers(img: Image, n: Vector2i) -> Texture2DArray:
	var s := img.get_size() / n
	var cut: Array[Image] = []
	for y in n.y:
		for x in n.x:
			var one := img.get_region(Rect2i(Vector2i(x, y) * s, s))
			one.generate_mipmaps()
			cut.append(one)
	var t := Texture2DArray.new()
	t.create_from_images(cut)
	return t
