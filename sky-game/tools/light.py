"""산 전체의 그늘을 미리 셈한다. 실행: python light.py <땅 폴더> <식물 폴더> <그림 폴더> <출력 폴더> [빠르기: 1 이 완성, 8 은 시험] [칸 번호 ...]
 near_<x>_<z>.webp : 길 둘레 25.6m 네모(한 점이 5cm).  mid_<x>_<z>.webp : 102.4m 네모(20cm)
 그림 한 장에 셋을 담는다: 밝기 = 해가 닿는 정도, 붉은 쪽 = 하늘이 보이는 정도, 푸른 쪽 = 윗가지만의 그늘 (셰이더의 light_unpack 과 짝)
 face_<이름>.npz   : 동굴과 절벽의 꼭짓점마다 (해, 하늘, 되튄 빛)"""
import glob, os, re, sys, time
import numpy as np
from concurrent.futures import ThreadPoolExecutor
from PIL import Image
from scipy.spatial import cKDTree
import baker, world as W, layout as L
from baker import GROUND, TRUNK, CROWN, SHELL, LEDGE
from plants import KINDS, LOOK

GEO, PLANT, TEX, OUT = sys.argv[1:5]; FAST = float((sys.argv[5:6] or ["1"])[0]); ONLY = [int(a) for a in sys.argv[6:]]; os.makedirs(OUT, exist_ok=True)
SUN = (.77, .62, .20); NEAR, MID, PX, EDGE = 25.6, 102.4, 512, 4


def pack(sun, sky, crown):
    """셋을 밝기와 두 색차에 나눠 담는다. 눈으로 보는 그림처럼 작게 눌러 담을 수 있다"""
    y, cr, cb = .25 + .5 * sun, (sky - .5) * .352, (crown - .5) * .282; return np.stack([y + 1.402 * cr, y - .344136 * cb - .714136 * cr, y + 1.772 * cb], -1)


def tiles():
    """{(종류, x, z): 가장 가까운 칸}. 걸을 수 있는 곳 둘레"""
    s = np.arange(-24, W._smax, 1.); p = W.path_at(s); sg = W.seg_of(s); tr = cKDTree(p); out = {}; mr = W.MEADOW
    for i in range(-5, 34):
        for j in range(-58, 4):
            q = np.stack(np.meshgrid(np.linspace(i, i + 1, 9) * NEAR, np.linspace(j, j + 1, 9) * NEAR), -1).reshape(-1, 2); d, k = tr.query(q); a = d.argmin(); r = 27 if W.S9 + 25 < s[k[a]] < W.S10 + 90 else 15
            if d[a] < r or np.hypot(*(q - mr).T).min() < 33: out[("near", i, j)] = int(sg[k[a]])
            elif np.hypot(q[:, 0] - 10, q[:, 1] + 20).min() < 6: out[("near", i, j)] = 1
    from ground import BL
    for (a, b), g in BL.items():
        key = ("mid", a // 2, b // 2); q = np.array([a * 51.2 + 25.6, b * 51.2 + 25.6]); out[key] = min(out.get(key, 99), g)
    return out


def scene():
    sc = baker.Scene(SUN, .45); t = time.time(); faces = []
    for f in sorted(glob.glob(GEO + "/*.npz")):
        k = os.path.basename(f)[:-4]
        if re.match(r"[gp]\d\d_", k) or k[:4] in ("wood", "step", "root", "terr"): d = np.load(f); sc.put(sc.add(d["v"], d["i"], GROUND))
        elif k[:4] == "rope": d = np.load(f); sc.put(sc.add(d["v"], d["i"], CROWN))
        elif k[:8] == "rockface":
            d = np.load(f); v, n, i = d["v"], d["n"], d["i"]; faces.append((k, v, n)); fl = (d["c"][i][:, :, 2].min(1) > .5) & (n[i][:, :, 1].min(1) > .55) if "cave" in k else np.zeros(len(i), bool)
            for m, a in ((fl, GROUND), (~fl, SHELL if "cave" in k else LEDGE)):
                if m.any(): sc.put(sc.add(v, i[m], a))
    far = np.load(GEO + "/coarse.npz") if os.path.exists(GEO + "/coarse.npz") else None      # 멀리서 그늘을 던지는 산등성이
    if far is not None:                              # 자세한 땅이 있는 자리의 성긴 땅은 뺀다 (절벽이나 골짜기 앞을 가로막는다)
        from ground import BL
        q = np.floor(far["v"][far["i"]].mean(1)[:, [0, 2]] / 51.2).astype(int); out = np.array([(a, b) not in BL for a, b in q.tolist()]); sc.put(sc.add(far["v"] - np.array([0, 1.5, 0]), far["i"][out], SHELL))
    S = [np.load(f) for f in sorted(glob.glob(GEO + "/scatter_*.npz"))]; get = lambda n: [z[n] for z in S if n in z.files]; T = np.concatenate(get("trees")); tex = lambda k: None if LOOK[k][1] is None else f"{TEX}/{LOOK[k][1]}.png"
    F = np.load(GEO + "/far_trees.npz")["a"]; c = np.cos(F[:, 6] * 6.283) * F[:, 3]; s = np.sin(F[:, 6] * 6.283) * F[:, 3]; z = np.zeros(len(F)); FX = np.stack([c, z, s, F[:, 0], z, F[:, 3], z, F[:, 1], -s, z, c, F[:, 2]], 1); n = 0
    for i, k in enumerate(KINDS[:-1]):
        base = k.rstrip("0123456789"); leafy = base in ("oak", "dwarf"); grow = T[:, 15] % 10; m = T[:, 14].astype(int) == i; far_ = T[:, 15] > 5
        for lod, A, G in ((0, T[m & ~far_], grow[m & ~far_]), (1, T[m & far_], grow[m & far_]), (1, FX[F[:, 4].astype(int) == i], F[F[:, 4].astype(int) == i, 5])):
            for lo, hi, g in (((-1, .52, .40), (.52, .80, .66), (.80, 9, .95)) if leafy else ((-1, 99, 1.),)):
                q = (G >= lo) & (G < hi)
                if not q.any(): continue
                d = dict(np.load(f"{PLANT}/{k}_{lod}.npz"))
                if "k_v" in d: d["k_v"] = (d["k_v"] - d["k_b"] * (1 - g)).astype("f4")
                for a in sc.plant(d, tex(base), .32 if leafy or base == "cherry" else .06): sc.put(a, A[q, :12])
                n += q.sum()
    m = sc.plant(np.load(f"{PLANT}/azalea0.npz"), f"{TEX}/bloom_a.png", .3); [sc.put(a, np.concatenate([T[T[:, 14] == 15, :12], FX[F[:, 4] == 15]])) for a in m]      # 늘 그림으로 그리는 먼 비탈의 진달래
    for k in sorted({n_ for z_ in S for n_ in z_.files}):
        b = k.rstrip("0123456789")
        if b in ("rock", "stone", "block", "chip"): d = np.load(f"{PLANT}/{k}.npz"); m = sc.add(d["t_v"], d["t_i"], GROUND); [sc.put(m, a[:, :12]) for a in get(k)]
        elif b in ("sapling", "shrub", "azalea", "spice", "spirea", "deadfall", "fern"):
            for m in sc.plant(np.load(f"{PLANT}/{k}.npz"), None if b in ("deadfall",) else f"{TEX}/{'young_a' if b in ('sapling', 'shrub') else 'bloom_a'}.png", .3): [sc.put(m, a[:, :12]) for a in get(k)]
    print("장면", round(time.time() - t, 1), "초, 나무", n, "놓은 것", sum(map(len, sc.im)), "모양", len(sc.mesh), flush=True); return sc, faces


if __name__ == "__main__":
    t = time.time(); sc, faces = scene(); TI = tiles(); todo = [k for k, g in sorted(TI.items(), key=lambda q: (q[1], q[0])) if not ONLY or g in ONLY]; q = lambda n: max(4, int(n / FAST))
    print("near", sum(k[0] == "near" for k in todo), "mid", sum(k[0] == "mid" for k in todo), flush=True)
    for w, i, j in todo:
        size = NEAR if w == "near" else MID; px = size / (PX - 2 * EDGE); a = (i * size - EDGE * px, j * size - EDGE * px, PX * px, PX * px, PX, PX); sc.rect(*a, *((q(36), q(16), q(81), 2) if w == "near" else (q(25), q(12), q(49), 2)))
    fs = [f for f in faces if not ONLY or int(f[0][-2:]) in ONLY]
    for _, v, n in fs: sc.points(v, n, q(64), q(169))
    R, P = sc.run()
    def out(a):
        (w, i, j), (s, c, g) = a; g = np.asarray(Image.fromarray(g).resize((PX, PX), Image.BICUBIC)); im = pack(*[x.astype("f4") / 255 for x in (s, g, c)]); Image.fromarray((np.clip(im, 0, 1) * 255 + .5).astype("u1")).save(f"{OUT}/{w}_{i}_{j}.webp", quality=88, method=6); return s.mean() / 255, g.mean() / 255, c.mean() / 255
    with ThreadPoolExecutor(4) as pool: m = np.array(list(pool.map(out, zip(todo, R))))
    for (k, _, _), p in zip(fs, P): np.savez(f"{OUT}/face_{k}.npz", l=p.astype("f4"))
    print("평균 해, 하늘, 윗가지", m.mean(0).round(3), "파일", round(sum(os.path.getsize(f) for f in glob.glob(OUT + "/*.webp")) / 1e6, 1), "MB", round(time.time() - t, 1), "초")
