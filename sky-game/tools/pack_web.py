"""Godot 이 내보낸 파일을 웹에 올릴 모양으로 정리한다. 실행: python pack_web.py <내보낸 폴더> <올릴 폴더> <낮 사진> <밤 사진>
 engine-1.wasm, engine-2.wasm : 엔진. 한 파일 한도 32MB 를 넘어서 둘로 나눈다
 tex/*.webp                   : 그림. 게임 묶음에 넣지 않고 그림 파일 그대로 둔다
 seg/NN.json                  : 산의 한 칸(땅, 심은 것, 그늘). 걷다가 그 칸이 가까워지면 페이지가 받는다
 game.json                    : 나머지 전부(장면, 코드, 셰이더, 나무 모양, 먼 산). 글은 글 그대로, 숫자 덩어리는 base64 로. 페이지가 다시 이어 붙인다"""
import sys, os, re, json, glob, shutil, struct, base64, hashlib
from concurrent.futures import ThreadPoolExecutor
from PIL import Image
from set_import import Q

Image.MAX_IMAGE_PIXELS = None; src, out, day, night = sys.argv[1:5]; here = os.path.dirname(os.path.abspath(__file__)); os.makedirs(out + "/tex", exist_ok=True); os.makedirs(out + "/seg", exist_ok=True)
open(os.path.join(os.path.dirname(os.path.abspath(out)), ".gdignore"), "a").close()      # Godot 이 올릴 사진까지 게임 재료로 읽지 않게
shutil.copy(f"{src}/index.js", f"{out}/engine.js")
w = open(f"{src}/index.wasm", "rb").read(); h = len(w) // 2; open(f"{out}/engine-1.wasm", "wb").write(w[:h]); open(f"{out}/engine-2.wasm", "wb").write(w[h:])
for n, p in (("day", day), ("night", night)): Image.open(p).convert("RGB").save(f"{out}/{n}.jpg", quality=82, optimize=True, progressive=True)


def webp(f):                                         # 바뀐 그림만 새로 만든다
    n = os.path.basename(f)[:-4]; o = f"{out}/tex/{n}.webp"; q = Q.get(n, .82 if n.endswith("_a") else .86)
    if os.path.exists(o) and os.path.getmtime(o) > os.path.getmtime(f): return
    Image.open(f).save(o, exact=True, **(dict(quality=int(q * 100), method=6) if q else dict(lossless=True, quality=60, method=4)))


pics = sorted(glob.glob(f"{here}/../mountain/tex/*.png")); keep = {os.path.basename(f)[:-4] for f in pics}
for f in glob.glob(f"{out}/tex/*.webp"):
    if os.path.basename(f)[:-5] not in keep: os.remove(f)
with ThreadPoolExecutor(4) as pool: list(pool.map(webp, pics))

b = open(f"{src}/index.pck", "rb").read(); ver = struct.unpack("<5I", b[4:24]); base, dr = struct.unpack("<2Q", b[24:40]); assert b[:4] == b"GDPC" and ver[4] == 2 and not any(b[40:base])
n = struct.unpack("<I", b[dr:dr + 4])[0]; p = dr + 4; packs = {}
for i in range(n):
    l = struct.unpack("<I", b[p:p + 4])[0]; name = b[p + 4:p + 4 + l].rstrip(b"\0").decode(); p += 4 + l; at, size = struct.unpack("<2Q", b[p:p + 16]); d = b[base + at:base + at + size]; md5 = b[p + 16:p + 32]; assert hashlib.md5(d).digest() == md5 and b[p + 32:p + 36] == bytes(4); p += 36
    r = {"path": name, "order": i, "md5": md5.hex()}; m = re.search(r"mountain/seg/(\d\d)/", name)
    try: t = d.decode("utf-8"); assert "\0" not in t; r["text"] = t
    except (UnicodeDecodeError, AssertionError): r["base64"] = base64.b64encode(d).decode()
    packs.setdefault(f"seg/{m[1]}.json" if m else "game.json", []).append((at, r))
assert len(packs) == 17, sorted(packs)
ids = {os.path.basename(f)[:-11]: re.search(r'uid="(uid://\w+)"', open(f).read())[1] for f in sorted(glob.glob(f"{here}/../mountain/tex/*.png.import"))}
for k, rows in packs.items():
    head = {"version": ver, "base": base, "align": 16, **({"ids": ids} if k == "game.json" else {})}; rows.sort(key=lambda r: r[0])
    with open(f"{out}/{k}", "w", encoding="utf-8") as f: f.write(json.dumps(head)[:-1] + ', "files": [\n' + ",\n".join(json.dumps(r, ensure_ascii=False) for _, r in rows) + "\n]}\n")

names = [f"engine-{i}.wasm" for i in (1, 2)] + ["game.json"] + sorted("tex/" + os.path.basename(f) for f in glob.glob(f"{out}/tex/*")) + [f"seg/{i:02d}.json" for i in range(1, 17)]; size = {k: os.path.getsize(f"{out}/{k}") for k in names}
s = open(f"{here}/../web/index.html", encoding="utf-8").read(); assert "/*SIZES*/{}" in s; open(f"{out}/index.html", "w", encoding="utf-8").write(s.replace("/*SIZES*/{}", json.dumps(size)))
for k, v in size.items():
    if v > 3e5: print(f"{v / 1048576:7.2f} MB  {k}")
first = sum(v for k, v in size.items() if k[:4] != "seg/" or k == "seg/01.json"); print(f"처음에 받는 것 {first / 1048576:.1f} MB, 모두 {sum(size.values()) / 1048576:.1f} MB")
