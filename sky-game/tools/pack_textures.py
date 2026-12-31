"""만들어 둔 그림을 게임에 넣을 모양으로 묶는다. 실행: python pack_textures.py <tex 폴더> <프로젝트 tex 폴더> [ground cards light]"""
import glob
import sys, os
import numpy as np
from PIL import Image
from scipy.ndimage import gaussian_filter, zoom

T, OUT = sys.argv[1:3]; os.makedirs(OUT, exist_ok=True)


def rd(n): return np.asarray(Image.open(f"{T}/{n}.png").convert("RGBA")).astype("f4") / 255
def wr(n, a, size=None):
    im = Image.fromarray((np.clip(a, 0, 1) * 255 + .5).astype("uint8"))
    if size: im = im.resize(size, Image.LANCZOS)
    im.save(f"{OUT}/{n}.png")
def bleed(rgb, a):
    """투명한 곳의 색을 가까운 색으로 채워, 작게 줄여도 가장자리가 검어지지 않게 한다 (반씩 줄였다가 되돌리며 채운다)"""
    lv = [(rgb * a[..., None], a)]
    while min(lv[-1][1].shape) > 2:
        c, w = lv[-1]; f = lambda x: (x[::2, ::2] + x[1::2, ::2] + x[::2, 1::2] + x[1::2, 1::2]) / 4
        lv.append((f(c), f(w)))
    c, w = lv[-1]; out = c / np.maximum(w, 1e-6)[..., None]
    for c, w in lv[-2::-1]:
        up = out.repeat(2, 0).repeat(2, 1); k = np.clip(w * 1.02, 0, 1)[..., None]; out = np.where(w[..., None] > 1e-3, c / np.maximum(w, 1e-3)[..., None], up) * k + up * (1 - k)
    return out


def ground():
    for n in ("litter", "soil", "pebble"):           # 색 + 높이
        a, h = rd(n + "_a")[..., :3], rd(n + "_h")[..., 0]
        if n == "soil":                              # 큰 얼룩을 눌러 반복이 티 나지 않게
            low = gaussian_filter(a, (70, 70, 0), mode="wrap"); a = a * (low.mean((0, 1)) / low) ** .75
        lo, hi = np.percentile(h, [1, 99]); wr(n + "_a", np.concatenate([a, np.clip((h - lo) / (hi - lo), 0, 1)[..., None]], -1)); wr(n + "_n", rd(n + "_n")[..., :3], (768, 768))
    for n in ("oak", "pine", "rock", "wood"):
        a = rd(n + "_a")[..., :3]
        if n == "pine": a = a * .62 + gaussian_filter(a, (5, 5, 0), mode="wrap") * .38      # 껍질 틈이 새까맣지 않게
        wr(n + "_a", a); wr(n + "_n", rd(n + "_n")[..., :3], (512, 512))
    wr("water_n", rd("water_n")[..., :3]); wr("masks", rd("masks")[..., :3])


def cards():
    for n in ("leaves", "needles"): a = rd(n + "_a"); wr(n + "_a", np.concatenate([bleed(a[..., :3], a[..., 3]), a[..., 3:]], -1))
    if os.path.exists(f"{T}/trees_raw_n.npy"):
        a, n = np.load(f"{T}/trees_raw_a.npy"), np.load(f"{T}/trees_raw_n.npy"); A = a[..., 3]
        wr("trees_a", np.concatenate([bleed(a[..., :3], A), A[..., None]], -1)); m = bleed(n[..., :3], n[..., 3]); wr("trees_n", m, (1024, 1024))


def lightmap(w, k):
    """구운 그림에, 나중에 그 부분만 다시 구운 조각(_at_x_y)을 가장자리를 부드럽게 이어 끼워 넣는다"""
    f = f"{T}/light_{w}_{k}.png"; a = np.asarray(Image.open(f).convert("L")).astype("f4") / 255
    for p in sorted(glob.glob(f"{T}/light_{w}_{k}_at_*.png"), key=os.path.getmtime):
        if os.path.getmtime(p) < os.path.getmtime(f): continue
        x, y = map(int, p[:-4].split("_at_")[1].split("_")); b = np.asarray(Image.open(p).convert("L")).astype("f4") / 255; h, v = b.shape; b = b[:a.shape[0] - y, :a.shape[1] - x]; h, v = b.shape
        q = lambda n, lo, hi: np.minimum(np.where(lo, np.arange(n) / 10, 1), np.where(hi, np.arange(n)[::-1] / 10, 1)).clip(0, 1)
        m = q(h, y > 0, y + h < a.shape[0])[:, None] * q(v, x > 0, x + v < a.shape[1])[None]; a[y:y + h, x:x + v] = a[y:y + h, x:x + v] * (1 - m) + b * m; print("   조각", os.path.basename(p), b.shape)
    return a


def light():
    for w in ("near", "far"):
        try: R, G, B = [lightmap(w, k) for k in ("sun", "sky", "crown")]
        except FileNotFoundError as e: print("no", e.filename); continue
        if G.shape != R.shape: G = zoom(G, (R.shape[0] / G.shape[0], R.shape[1] / G.shape[1]), order=1)
        if B.shape != R.shape: B = zoom(B, (R.shape[0] / B.shape[0], R.shape[1] / B.shape[1]), order=1)
        print(w, R.shape, "sun", R.mean(), "sky", G.mean(), "crown", B.mean()); wr("light_" + w, np.stack([R, G, B], -1))


for f in sys.argv[3:] or ("ground", "cards", "light"): globals()[f]()
