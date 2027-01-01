#!/bin/bash
# 산을 다시 만드는 순서를 한곳에 모았다.  실행: tools/make.sh <할 일> [인자]
#
#   prog                      셈하는 프로그램 둘을 짓는다: terrain.cpp (물이 산을 깎는 셈), bake.cpp (그늘 셈, Embree 4 가 필요하다)
#   tex                       재질 그림: 낙엽, 흙, 자갈, 이끼, 나무껍질, 바위, 새잎, 꽃, 잔디 (Blender, 한 시간쯤)
#   plants                    나무, 덤불, 풀, 바위의 모양과, 멀리 있는 나무에 쓸 그림 (Blender, 10분쯤)
#   world                     산의 큰 모양: 열여섯 칸의 길과 물길, 깎인 골짜기 (3분쯤)
#   land                      땅의 삼각형, 동굴과 절벽 같은 특별한 자리, 심기, 걸을 수 있는 곳, 먼 산, 종이 지도 (10분쯤)
#   light [빠르기] [칸...]     그늘 굽기. 1 이 완성(컴퓨터에 따라 한 시간쯤), 8 은 시험(6분쯤). 칸 번호를 주면 그 칸만
#   scene [plants world segs scene]     위의 결과를 Godot 파일로 옮긴다 (1분 안쪽). 재질이나 장면만 고쳤으면 scene 만
#   distant                   가까운 땅을 위에서 찍고 구운 빛을 보태어, 먼 땅과 지도의 색을 가까운 땅에 맞춘다 (2분쯤). light 와 scene 다음에
#   walk                      산을 처음부터 끝까지 걸어 보는 시험
#   shot  <앞이름> <이름,@칸[,돌림,고개[,night]]>...     사진 찍기 (자세한 것은 shots.gd)
#   web                       웹에 올릴 파일을 build/web 에 만든다
#
# 처음부터 전부 만들 때는 위에 적힌 순서대로. 중간 결과는 build/work 에 쌓인다.
# 필요한 것: Godot 4.7 (웹 내보내기 틀 포함), Blender 5.2, g++, Embree 4, python (numpy scipy pillow meshoptimizer), 화면 없는 컴퓨터라면 xvfb
set -e
T=$(cd "$(dirname "$0")" && pwd); GAME=$(dirname "$T"); cd "$T"
GODOT=${GODOT:-godot}; BLENDER=${BLENDER:-blender}; PY=${PY:-python3}; EMBREE=${EMBREE:-/usr}; TEX=$GAME/mountain/tex
export WORK=${WORK:-$GAME/build/work}; export TERRAIN=${TERRAIN:-$WORK/terrain} BAKE=${BAKE:-$WORK/bake} TEXOUT=${TEXOUT:-$WORK/tex} PYTHONDONTWRITEBYTECODE=1
GEO=$WORK/geo; PLANT=$WORK/plants; ONE=$WORK/first; LIGHT=${LIGHT:-$WORK/light}; mkdir -p "$GEO" "$PLANT" "$ONE" "$TEXOUT" "$WORK/log" "$WORK/out" "$GAME/build"; touch "$GAME/build/.gdignore"

screen() { if [ -n "$DISPLAY" ]; then "$@"; else xvfb-run -a -s "-screen 0 1920x1080x24" "$@"; fi; }
quiet() { grep -vE "[Ll]eaked|~Dependency|never freed|still in use|cleanup \(|clear \(|PagedAllocator|Utilities|shader_gles3|V-Sync|_free_rids|Godot Engine|OpenGL API|^ *$" || true; }
blend() { local log="$WORK/log/$1.txt"; shift; "$BLENDER" -b "$@" > "$log" 2>&1 || true; ! grep -A6 "Traceback" "$log"; }      # Blender 는 오류가 나도 조용히 끝난다
import() { "$GODOT" --headless --path "$GAME" --import 2>&1 | grep -E "ERROR|WARN" || true; "$PY" set_import.py "$TEX"; "$GODOT" --headless --path "$GAME" --import 2>&1 | grep -E "ERROR|WARN" || true; }
shot() { screen "$GODOT" --path "$GAME" --rendering-driver opengl3 --audio-driver Dummy --resolution "${RES:-1280x720}" --script res://tools/shots.gd -- "$@" 2>&1 | quiet; }

main() {      # 함수에 담아 두면, 오래 도는 동안 이 파일을 고쳐도 탈이 없다
local what=$1; shift || true
[ -z "$what" ] || [ "$what" = prog ] || [ -d "$GAME/.godot" ] || import      # 막 내려받은 폴더면 Godot 이 먼저 한 번 훑어야 한다
case $what in
prog)
  g++ -O3 -march=native -std=c++17 terrain.cpp -o "$TERRAIN"
  g++ -O3 -march=native -std=c++17 bake.cpp "-I$EMBREE/include" "-L$EMBREE/lib" "-Wl,-rpath,$EMBREE/lib" -lembree4 -ltbb -lpthread -o "$BAKE" ;;
tex)
  "$PY" make_textures.py "$TEXOUT"
  for w in litter soil pebble needle turf gravel moss leaves needles young bloom fir; do blend "ground_$w" --python render_ground.py -- "$TEXOUT" $w 1024; done
  for i in 0 1; do blend "lawn_$i" --python render_lawn.py -- "$TEXOUT" $i/2 & done; wait
  "$PY" pack_textures.py "$TEXOUT" "$TEX" ground barks cards lawn; import ;;
plants)
  "$PY" plants.py "$PLANT"; "$PY" plants.py "$ONE" > /dev/null
  for w in a n; do for i in 0 1; do blend "trees_$w$i" -t 2 --python render_trees.py -- "$PLANT" "$TEXOUT" $w $i/2 & done; wait; done
  "$PY" pack_textures.py "$TEXOUT" "$TEX" trees clumps; import ;;
world) "$PY" world.py build ;;
land)
  rm -f "$GEO"/*.npz "$ONE"/{terrain,wood}_*.npz
  "$PY" build.py "$ONE"; "$PY" first.py "$ONE" "$GEO"      # 첫 칸의 다리와 저수지
  "$PY" ground.py "$GEO"; "$PY" places.py "$GEO"
  "$PY" far.py "$GEO" "$TEXOUT" & "$PY" forest.py "$GEO" "$ONE/instances.npz"; wait
  "$PY" walk.py "$GEO" "$ONE/walk.npz"; "$PY" make_map.py "$TEXOUT" "$TEXOUT/paper_map.png"
  cp "$TEXOUT"/{cliff_n,map_a,map_b,map_g,paper_map}.png "$TEX"; import ;;
light) "$PY" light.py "$GEO" "$PLANT" "$TEXOUT" "$LIGHT" "$@" ;;
scene)
  "$PY" to_godot.py "$GEO" "$PLANT" "$TEXOUT" "$LIGHT" "$WORK/out" "$GAME/mountain/seg"
  screen "$GODOT" --path "$GAME" --rendering-driver opengl3 --audio-driver Dummy --script res://tools/make_scene.gd -- "$WORK/out" "$@" 2>&1 | quiet ;;
distant)
  screen "$GODOT" --path "$GAME" --rendering-driver opengl3 --audio-driver Dummy --resolution 320x180 --script res://tools/photo_ground.gd -- "$TEXOUT/ground_photo.png" 2>&1 | quiet
  "$PY" far.py "$GEO" "$TEXOUT" "$LIGHT"; "$PY" make_map.py "$TEXOUT" "$TEXOUT/paper_map.png"
  cp "$TEXOUT"/{map_a,map_b,map_g,paper_map}.png "$TEX"; import; main scene world scene ;;
walk) "$GODOT" --headless --path "$GAME" --script res://tools/walk_test.gd -- "$WORK/walked.csv" 2>&1 | quiet ;;
shot) shot "$@" ;;
web)
  mkdir -p "$WORK/export"; "$GODOT" --headless --path "$GAME" --export-release Web "$WORK/export/index.html" 2>&1 | grep -E "ERROR|WARNING" || true
  RES=1280x900 shot "$WORK/start_" day,@1 night,@1,0,0,night
  "$PY" pack_web.py "$WORK/export" "$GAME/build/web" "$WORK/start_day.png" "$WORK/start_night.png" ;;
*) sed -n '2,20s/^# \{0,1\}//p' "$T/make.sh" ;;
esac
}
main "$@"; exit
