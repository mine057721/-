extends Node
## 웹에서만 쓰는 첫 장면. 페이지(web/index.html)가 /tex 에 넣어 준 그림을 읽어 제자리에 놓고 산을 연다.
## 웹에서는 그림을 게임 묶음에 넣지 않고 그림 파일 그대로 올리기 때문이다.

const PLACE := "res://mountain/tex/"
static var keep: Array[Texture2D] = []


func _ready() -> void:
	var ids: Dictionary = JSON.parse_string(FileAccess.get_file_as_string("/tex/ids.json"))
	for f in DirAccess.get_files_at("/tex"):
		if f.get_extension() != "webp":
			continue
		var img := Image.new()
		if img.load_webp_from_buffer(FileAccess.get_file_as_bytes("/tex/" + f)) != OK:
			push_error("그림을 못 읽음: " + f)
			continue
		img.generate_mipmaps()
		var t := ImageTexture.create_from_image(img)
		var path := PLACE + f.get_basename() + ".png"
		t.take_over_path(path)      # 재질들이 이 그림을 찾아 쓴다
		var id := ResourceUID.text_to_id(ids.get(f.get_basename(), ""))      # 고유 번호로도 찾으니 번호도 알려 준다
		if id != ResourceUID.INVALID_ID and not ResourceUID.has_id(id):
			ResourceUID.add_id(id, path)
		keep.append(t)
		DirAccess.remove_absolute("/tex/" + f)
	get_tree().change_scene_to_file.call_deferred("res://mountain/mountain.tscn")
