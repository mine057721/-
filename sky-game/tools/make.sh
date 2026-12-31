#!/bin/bash
# 산을 다시 만드는 순서를 한곳에 모았다.  실행: tools/make.sh <할 일> [인자]
#
#   tex                       재질 그림: 낙엽, 흙, 자갈, 나무껍질, 바위, 판자, 물결 (Blender, 몇 분)
#   plants                    나무, 덤불, 풀, 바위의 모양
#   land                      layout.py 의 지형부터 장면까지. 길이나 물, 심는 자리를 고치면 이것을 돌린다 (20초쯤)
#   trees                     멀리 있는 나무에 쓸 그림 (Blender)
#   bake  [가까이] [멀리]      나무 그늘 전부 (Blender, 12분쯤). 숫자는 선명도 배율
#   patch x0,z0,x1,z1         그 네모 안의 그늘만 다시 (30초쯤). 땅을 조금 고쳤을 때
#   walk                      길을 끝까지 걸어 보는 시험
#   shot  <앞이름> <이름,x,z,yaw,pitch[,night]>...   정해 둔 자리에서 사진 찍기
#   web                       웹에 올릴 파일을 build/web 에 만든다
#
# 처음부터 전부 만들 때는 tex, plants, trees, land, bake 순서로. 중간 결과는 build/work 에 쌓인다.
# 필요한 것: Godot 4.7 (웹 내보내기 틀 포함), Blender 5.2, python (numpy scipy pillow), 화면 없는 컴퓨터라면 xvfb
set -e
T=$(cd "$(dirname "$0")" && pwd); GAME=$(dirname "$T")
GODOT=${GODOT:-godot}; BLENDER=${BLENDER:-blender}; PY=${PY:-python3}; WORK=${WORK:-$GAME/build/work}; TEX=${TEX:-$GAME/mountain/tex}
export PYTHONDONTWRITEBYTECODE=1; mkdir -p "$WORK/geo" "$WORK/tex" "$WORK/log" "$GAME/build"; touch "$GAME/build/.gdignore"

screen() { if [ -n "$DISPLAY" ]; then "$@"; else xvfb-run -a -s "-screen 0 1920x1080x24" "$@"; fi; }
quiet() { grep -vE "[Ll]eaked|~Dependency|never freed|still in use|cleanup \(|clear \(|PagedAllocator|Utilities|shader_gles3|V-Sync|Godot Engine|OpenGL API|^ *$" || true; }
blend() { local log="$WORK/log/$1.txt"; shift; "$BLENDER" -b "$@" > "$log" 2>&1 || true; ! grep -A6 "Traceback" "$log"; }      # Blender 는 오류가 나도 조용히 끝난다
import() { "$PY" "$T/set_import.py" "$TEX"; "$GODOT" --headless --path "$GAME" --import 2>&1 | grep -E "ERROR|WARN" || true; }
bake() { blend "bake_$1_$2" -t "$4" --python "$T/bake_light.py" -- "$WORK/geo" "$WORK/tex" "$1" "$2" "$3" $5; }
shot() { screen "$GODOT" --path "$GAME" --rendering-driver opengl3 --audio-driver Dummy --resolution "${RES:-1280x720}" --script res://tools/shots.gd -- "$@" 2>&1 | quiet; }

main() {      # 함수에 담아 두면, 오래 도는 동안 이 파일을 고쳐도 탈이 없다
local what=$1; shift || true
[ -z "$what" ] || [ -d "$GAME/.godot" ] || import      # 막 내려받은 폴더면 Godot 이 먼저 한 번 훑어야 한다
case $what in
tex)
  for w in litter soil pebble leaves needles; do blend "ground_$w" -t 2 --python "$T/render_ground.py" -- "$WORK/tex" $w 1024 & done
  "$PY" "$T/make_textures.py" "$WORK/tex"; wait
  "$PY" "$T/pack_textures.py" "$WORK/tex" "$TEX" ground cards; import ;;
plants) "$PY" "$T/plants.py" "$WORK/geo" ;;
land)
  rm -f "$WORK"/geo/{terrain,wood}_*.npz
  "$PY" "$T/build.py" "$WORK/geo"; "$PY" "$T/to_godot.py" "$WORK/geo" "$WORK/tex"
  screen "$GODOT" --path "$GAME" --rendering-driver opengl3 --audio-driver Dummy --script res://tools/make_scene.gd -- "$WORK/geo" 2>&1 | quiet ;;
trees)
  for w in a n; do blend "trees_$w" -t 2 --python "$T/render_trees.py" -- "$WORK/geo" "$WORK/tex" $w & done; wait
  "$PY" "$T/pack_textures.py" "$WORK/tex" "$TEX" cards; import ;;
bake)
  n=${1:-1}; f=${2:-1}; rm -f "$WORK"/tex/light_*_at_*.png
  (bake near sun $n 2; bake far sun $f 2; bake far crown $f 2) & (bake near crown $n 2; bake far sky $f 2) & wait
  bake near sky "$("$PY" -c "print($n * .5)")" 4
  "$PY" "$T/pack_textures.py" "$WORK/tex" "$TEX" light; import ;;
patch)
  rm -f "$WORK"/tex/light_*_at_*.png
  for w in sun crown sky; do bake near $w 1 1 "$1" & done; (for w in sun crown sky; do bake far $w 1 1 "$1"; done) & wait
  "$PY" "$T/pack_textures.py" "$WORK/tex" "$TEX" light; import ;;
walk)
  "$PY" -c "import sys, json; sys.path.insert(0, '$T'); import numpy as np, layout as L; z = np.arange(12, -197.5, -1.); json.dump(np.stack([L.path_x(z), z], 1).tolist(), open('$WORK/line.json', 'w'))"
  "$GODOT" --headless --path "$GAME" --script res://tools/walk_test.gd -- "$WORK/line.json" "$WORK/walked.csv" 2>&1 | quiet ;;
shot) shot "$@" ;;
web)
  mkdir -p "$WORK/export"; "$GODOT" --headless --path "$GAME" --export-release Web "$WORK/export/index.html" 2>&1 | grep -E "ERROR|WARNING" || true
  RES=1280x900 shot "$WORK/start_" day,0,3,0,1 night,0,3,0,3,night
  "$PY" "$T/pack_web.py" "$WORK/export" "$GAME/build/web" "$WORK/start_day.png" "$WORK/start_night.png" ;;
*) sed -n '2,16s/^# \{0,1\}//p' "$0" ;;
esac
}
main "$@"; exit
