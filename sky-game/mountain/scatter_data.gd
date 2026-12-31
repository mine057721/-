class_name ScatterData
extends Resource
## 나무, 풀, 돌을 놓을 자리와 걸을 수 있는 땅의 높이표. tools/make_scene.gd 가 만든다.
## 하나마다 숫자 20개: 3x4 변환 행렬 + 색(안 씀) + (난수, 밝기, 종류, 길에서의 거리)
## 묶음(groups)은 (칸 x, 칸 z, 이름 번호, 시작, 개수) 다섯 개씩. 같은 칸끼리 붙어 있다.

@export var names: PackedStringArray             ## 작은 것들의 이름
@export var small: PackedFloat32Array
@export var small_groups: PackedInt32Array       ## 8m 칸
@export var trees: PackedFloat32Array
@export var tree_groups: PackedInt32Array        ## 8m 칸
@export var far: PackedFloat32Array              ## 그림 나무 전부 (trees 포함)
@export var far_groups: PackedInt32Array         ## 12m 칸
@export var walk_rect: PackedFloat32Array        ## x0, z0, 간격, 가로 칸, 세로 칸
@export var walk_h: PackedFloat32Array
@export var walk_ok: PackedByteArray


func height(x: float, z: float) -> float:
	var w := int(walk_rect[3])
	var fx := clampf((x - walk_rect[0]) / walk_rect[2], 0.0, walk_rect[3] - 1.001)
	var fz := clampf((walk_rect[1] - z) / walk_rect[2], 0.0, walk_rect[4] - 1.001)
	var i := int(fx)
	var j := int(fz)
	fx -= i
	fz -= j
	var k := j * w + i
	return lerpf(lerpf(walk_h[k], walk_h[k + 1], fx), lerpf(walk_h[k + w], walk_h[k + w + 1], fx), fz)


func can_stand(x: float, z: float) -> bool:
	var i := roundi((x - walk_rect[0]) / walk_rect[2])
	var j := roundi((walk_rect[1] - z) / walk_rect[2])
	if i < 0 or j < 0 or i >= int(walk_rect[3]) or j >= int(walk_rect[4]):
		return false
	return walk_ok[j * int(walk_rect[3]) + i] != 0
