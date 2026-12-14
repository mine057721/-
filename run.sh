#!/bin/bash
# 사용법:  bash run.sh [목표단계] [폴더] [시작선분수] [대칭수]
#   bash run.sh                      -> + 시작, 1000단계까지 (runs/cross 에서 이어서)
#   bash run.sh 500 runs/tri 3 6     -> 60도 3개 시작, 500단계까지
STEPS=${1:-1000}; DIR=${2:-runs/cross}
cd "$(dirname "$0")"
echo "코어 $(nproc)개로 컴파일 중..."
gcc -O3 -march=native -fopenmp -ffp-contract=off -DNT=$(nproc) -o seg seg_rule.c -lm 2>/dev/null || { echo "컴파일 실패"; exit 1; }
mkdir -p "$DIR"; cd "$DIR"
[ -n "$3" ] && export START=$3
[ -n "$4" ] && export SYMM=$4
echo "$DIR 에서 ${STEPS}단계까지 계산 시작 (멈추려면 Ctrl+C, 다시 실행하면 이어서 계산)"
../../seg "$STEPS" 1e9 0
