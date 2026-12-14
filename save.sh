#!/bin/bash
# 계산 결과(runs 폴더)를 GitHub에 올린다
cd "$(dirname "$0")"
git add runs/*/segs.txt runs/*/log.txt
git commit -m "결과 저장: $(date '+%Y-%m-%d %H:%M')" && git push
