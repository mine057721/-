class_name SegmentData
extends Resource
## 산의 한 칸: 심은 것의 자리와 걸을 수 있는 땅의 높이표. tools/make_scene.gd 가 만든다.
## 심은 것은 하나마다 숫자 20개: 3x4 변환 행렬 + 색(안 씀) + (난수, 밝기, 종류나 젖음, 잎이 자란 정도)
## 묶음(groups)은 (칸 x, 칸 z, 이름 번호, 시작, 개수) 다섯 개씩. 같은 8m 칸끼리 붙어 있다.

@export var meshes: PackedStringArray            ## 이 칸의 땅과 구조물 파일 이름
@export var small: PackedFloat32Array
@export var small_groups: PackedInt32Array
@export var trees: PackedFloat32Array            ## 가까이 가면 진짜 나무로 그릴 것들
@export var tree_groups: PackedInt32Array
@export var walk_at: PackedInt32Array            ## 12.8m 네모의 (x, z)
@export var walk_base: PackedFloat32Array        ## 네모마다 바닥 높이
@export var walk_h: PackedByteArray              ## 네모마다 33 x 33, 바닥에서의 높이(mm, 16비트)
@export var walk_ok: PackedByteArray             ## 설 수 있으면 1
@export var near: PackedInt32Array               ## 빛 조각 (x, z): 25.6m 짜리
@export var mid: PackedInt32Array                ## 102.4m 짜리
