class_name WorldData
extends Resource
## 늘 떠 있는 것: 산 전체의 그림 나무와 나무 떼, 길, 지도에서 갈 수 있는 자리. tools/make_scene.gd 가 만든다.

@export var small_names: PackedStringArray       ## 작은 것들의 이름. 멀리까지 보이는 것부터
@export var small_reach: PackedFloat32Array      ## 보이는 거리(m)
@export var small_simple: PackedStringArray      ## 멀리서 대신 그릴 간단한 모양 (없으면 빈 글)
@export var small_simple_at: PackedFloat32Array  ## 그 모양으로 바꾸는 거리(m)
@export var tree_names: PackedStringArray
@export var far: PackedFloat32Array              ## 그림 나무 (하나마다 숫자 20개)
@export var far_cells: PackedInt32Array          ## 12m 칸마다 (x, z, 시작, 개수)
@export var far_blocks: PackedInt32Array         ## 96m 묶음마다 (x, z, 첫 칸, 칸 수)
@export var clumps: PackedFloat32Array           ## 아주 먼 숲의 나무 떼 그림
@export var clump_cells: PackedInt32Array        ## 48m 칸마다 (x, z, 시작, 개수)
@export var path: PackedVector3Array             ## 길 한가운데, 4m 마다
@export var bounds: PackedInt32Array             ## 칸마다 path 의 첫 번호 (끝까지 17개)
@export var spots: PackedVector4Array            ## 지도에서 누르면 서는 자리 (x, z, 보는 쪽, 고개)
@export var spot_at: PackedInt32Array            ## 그 자리의 path 번호


## 가장 가까운 길의 번호. 절벽 위와 아래를 헷갈리지 않게 높이도 본다
func nearest(p: Vector3) -> int:
	var best := 1e12
	var at := 0
	for i in path.size():
		var d := path[i].distance_squared_to(p)
		if d < best:
			best = d
			at = i
	return at


func segment_of(i: int) -> int:
	return clampi(bounds.bsearch(i, false), 1, 16)
