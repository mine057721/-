"""만들어 둔 그림을 게임에 넣을 모양으로 묶는다. 실행: python pack_textures.py <tex 폴더> <프로젝트 tex 폴더> [ground barks cards trees clumps maps]"""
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
    H, W = a.shape; m = 256; pad = lambda x: np.pad(x, ((0, -H % m), (0, -W % m)) + ((0, 0),) * (x.ndim - 2)); rgb, a = pad(rgb), pad(a)
    lv = [(rgb * a[..., None], a)]
    while min(lv[-1][1].shape) > 2 and not (lv[-1][1].shape[0] | lv[-1][1].shape[1]) & 1:
        c, w = lv[-1]; f = lambda x: (x[::2, ::2] + x[1::2, ::2] + x[::2, 1::2] + x[1::2, 1::2]) / 4
        lv.append((f(c), f(w)))
    c, w = lv[-1]; out = c / np.maximum(w, 1e-6)[..., None]
    for c, w in lv[-2::-1]:
        up = out.repeat(2, 0).repeat(2, 1); k = np.clip(w * 1.02, 0, 1)[..., None]; out = np.where(w[..., None] > 1e-3, c / np.maximum(w, 1e-3)[..., None], up) * k + up * (1 - k)
    return out[:H, :W]


def sheet(ims, cols):
    """여러 장을 바둑판으로 붙인다"""
    h, w = ims[0].shape[:2]; rows = -(-len(ims) // cols); o = np.zeros((rows * h, cols * w) + ims[0].shape[2:], "f4")
    for i, a in enumerate(ims): o[i // cols * h:(i // cols + 1) * h, i % cols * w:(i % cols + 1) * w] = a
    return o
def small(a, n): return np.asarray(Image.fromarray((np.clip(a, 0, 1) * 255 + .5).astype("uint8")).resize((n, n), Image.LANCZOS)).astype("f4") / 255


def ground():
    """땅의 재질 여덟 장 (낙엽, 흙, 자갈, 솔잎, 풀, 암반, 마사토, 이끼). 색 + 높이"""
    A, N = [], []
    for n in ("litter", "soil", "pebble", "needle", "turf", "rock", "gravel", "moss"):
        a = rd(n + "_a")[..., :3]; h = rd(n + "_h")[..., 0] if n != "rock" else gaussian_filter(a.mean(-1), 2, mode="wrap")
        if n in ("soil", "gravel", "needle", "turf", "moss"):      # 큰 얼룩을 눌러 반복이 티 나지 않게
            low = gaussian_filter(a, (70, 70, 0), mode="wrap"); a = a * (low.mean((0, 1)) / low) ** .75
        lo, hi = np.percentile(h, [1, 99]); q = np.concatenate([a, np.clip((h - lo) / (hi - lo), 0, 1)[..., None]], -1); A.append(q if len(q) == 1024 else small(q, 1024)); N.append(small(rd(n + "_n")[..., :3], 512))
    wr("ground_a", sheet(A, 4)); wr("ground_n", sheet(N, 4))


def barks():
    for n in ("oak", "pine", "rock", "wood"):
        a = rd(n + "_a")[..., :3]
        if n == "pine": a = a * .62 + gaussian_filter(a, (5, 5, 0), mode="wrap") * .38      # 껍질 틈이 새까맣지 않게
        wr(n + "_a", a); wr(n + "_n", rd(n + "_n")[..., :3], (512, 512))
    wr("water_n", rd("water_n")[..., :3]); wr("masks", rd("masks")[..., :3]); wr("crag_n", rd("crag_n")[..., :3])


def cliff(): wr("cliff_n", rd("cliff_n"))
def cards():
    for n in ("leaves", "needles", "young", "bloom", "fir"): a = rd(n + "_a"); wr(n + "_a", np.concatenate([bleed(a[..., :3], a[..., 3]), a[..., 3:]], -1))
def lawn(): a = sum(np.load(f).astype("f4") for f in sorted(glob.glob(f"{T}/lawn_raw[0-9].npy"))); wr("lawn_a", np.concatenate([bleed(a[..., :3], a[..., 3]), a[..., 3:]], -1))
def raw(w): return sum(np.load(f).astype("f4") for f in sorted(glob.glob(f"{T}/trees_raw_{w}[0-9].npy")))


def trees():
    a, n = raw("a"), raw("n"); A = a[..., 3]; wr("trees_a", np.concatenate([bleed(a[..., :3], A), A[..., None]], -1)); m = bleed(n[..., :3], n[..., 3]); wr("trees_n", m, (1024, 2048))


def clumps():
    """아주 먼 숲에 쓸 나무 떼 그림: 새잎 숲, 잎눈 숲, 소나무 숲, 전나무 숲, 키 작은 숲 x 두 가지. 한 칸이 20 x 20m"""
    import json; size = json.load(open(f"{T}/trees_size.json")); a, n = raw("a"), raw("n"); r = np.random.default_rng(8); W_, H_ = 320, 320; px = W_ / 20.; out = []
    sets = [([0, 1, 2, 3, 0, 1, 2, 7], 0), ([0, 1, 2, 3, 0, 1, 2, 3], 2), ([4, 5, 6, 4, 6, 4, 1, 6], 0), ([8, 9, 8, 8, 9, 8, 9, 8], 0), ([10, 11, 12, 10, 11, 13, 10, 11], 1)]
    for ks, q in sets:
        for v in range(2):
            c, m, al = np.zeros((H_, W_, 3), "f4"), np.zeros((H_, W_, 3), "f4"), np.zeros((H_, W_), "f4"); order = r.permutation(8); low = ks[0] == 10; N_ = 24 if low else 17
            for j in range(N_):                      # 뒤에서 앞으로. 뒤쪽 나무는 조금 높게(비탈이라) 놓는다
                k = ks[order[j % 8]]; w, h = size[k]; s = r.uniform(.85, 1.2) * (1.0 if not low else 1.15); cell = k * 4 + (q + (j % 2) if k in (0, 1, 2, 3, 10, 11) else r.integers(4)); y0, x0 = cell // 8 * 512, cell % 8 * 256; s = min(s, (H_ - 4 - (1 - j / (N_ - 1)) * (4.6 if not low else 3.0) * px) / (h * px)) * (1 if s < 1.02 else r.uniform(.9, 1)); tw, th = max(int(w * s * px), 4), max(int(h * s * px), 4)
                g = lambda t: np.stack([np.asarray(Image.fromarray(t[y0:y0 + 512, x0:x0 + 256, i]).resize((tw, th), Image.BOX)) for i in range(4)], -1)
                ca, cn = g(a * np.concatenate([a[..., 3:]] * 3 + [np.ones_like(a[..., 3:])], -1)), g(n * np.concatenate([n[..., 3:]] * 3 + [np.ones_like(n[..., 3:])], -1)); f = j / (N_ - 1); cx = int(np.clip((j * .618 + v * .3) % 1, 0, 1) * max(W_ - tw - 4, 1)) + 2; by = int(H_ - 1 - (1 - f) * (4.6 if not low else 3.0) * px); y1, x1 = by - th, cx; ys, xs = max(0, -y1), max(0, -x1); ye, xe = min(th, H_ - y1), min(tw, W_ - x1)
                if ye <= ys or xe <= xs: continue
                ca, cn = ca[ys:ye, xs:xe], cn[ys:ye, xs:xe]; sl = (slice(y1 + ys, y1 + ye), slice(x1 + xs, x1 + xe)); A = np.clip(ca[..., 3:] * 1.25, 0, 1); k_ = np.where(ca[..., 3:] > 1e-4, A / np.maximum(ca[..., 3:], 1e-4), 0); dark = (.62 + .38 * f) * (.60 + .40 * np.clip((np.arange(th)[::-1][ys:ye] / th - .15) / .5, 0, 1))[:, None, None]
                c[sl] = c[sl] * (1 - A) + ca[..., :3] * k_ * dark; m[sl] = m[sl] * (1 - A) + cn[..., :3] * k_; al[sl] = al[sl] * (1 - A[..., 0]) + A[..., 0]
            e = np.clip(np.arange(H_)[::-1] / (1.2 * px), 0, 1); al = al * e[:, None] ** .7; out.append((np.where(al[..., None] > 1e-3, c / np.maximum(np.maximum(al / np.maximum(e[:, None] ** .7, 1e-3), 1e-3)[..., None], 1e-3), 0), m, al))
    C = sheet([np.concatenate([c, al[..., None]], -1) for c, _, al in out], 5); M = sheet([np.concatenate([m / np.maximum(al, 1e-3)[..., None], al[..., None]], -1) for _, m, al in out], 5); wr("clumps_a", np.concatenate([bleed(C[..., :3], C[..., 3]), C[..., 3:]], -1)); wr("clumps_n", bleed(M[..., :3], np.clip(M[..., 3], 0, 1)), (800, 320))


def maps():
    for n in ("map_a", "map_b", "map_g"): Image.open(f"{T}/{n}.png").save(f"{OUT}/{n}.png")


for f in sys.argv[3:]: globals()[f]()
