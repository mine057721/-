"""멀리서 보이는 산. 실행: python far.py <출력 폴더> <그림 폴더>
 c<칸>.npz   : 자세한 땅이 아직 없을 때 대신 보이는 성긴 땅      far0.npz .. : 길에서 먼 산비탈과 지평선까지의 산줄기
 coarse.npz  : 위의 것을 모두 합친 것 (그늘 구울 때 쓴다)
 map_a.png   : 위에서 본 산의 색 + 숲의 높이(알파, /20m), 2m 에 한 점      map_b.png : (산그늘, 하늘이 트인 정도, 숲이 빽빽한 정도)"""
import os, sys, time
import numpy as np
from multiprocessing import Pool
from PIL import Image
from scipy.ndimage import gaussian_filter, map_coordinates
from scipy.spatial import Delaunay, cKDTree
import world as W, layout as L
from world import smooth, gnoise, B
from ground import BL, cover, norm
from forest import species, KINDS, K

OUT, TEX = sys.argv[1:3]; X0, Z0, STEP, NX, NZ = -700., -2100., 2., 1100, 1350


def save(name, **k): np.savez(os.path.join(OUT, name + ".npz"), **{a: np.asarray(b, "i4" if a.endswith("i") else "f4") for a, b in k.items()})
def _h(a): return W.height(a[0], a[1])
def _full(a): return W.height(a[0], a[1], True)
def par(pool, f, x, z, n=20000): k = max(1, len(x) // n); return pool.map(f, list(zip(np.array_split(x, k), np.array_split(z, k))))
def normals(v, f): a = np.cross(v[f[:, 1]] - v[f[:, 0]], v[f[:, 2]] - v[f[:, 0]]); a = a * np.sign(a[:, 1:2] + 1e-9); n = np.zeros_like(v); [np.add.at(n, f[:, k], a) for k in range(3)]; return norm(n)
def cw(v, f): a = np.cross(v[f[:, 1]] - v[f[:, 0]], v[f[:, 2]] - v[f[:, 0]])[:, 1] > 0; f = f.copy(); f[a] = f[a][:, ::-1]; return f


def meshes(pool):
    t = time.time(); m = 8; q = np.linspace(0, B, m + 1); parts = {}; allv, alli, n = [], [], 0
    # 길 둘레의 네모들: 6.4m 격자. 절벽 턱은 가까운 격자점에 맞춘다
    keys = list(BL); X = np.array([[i * B + a for a in q] for i, _ in keys]); Z = np.array([[j * B + b for b in q] for _, j in keys]); gx = np.repeat(X[:, None, :], m + 1, 1); gz = np.repeat(Z[:, :, None], m + 1, 2); y = np.concatenate(par(pool, _h, gx.ravel(), gz.ravel())).reshape(gx.shape) - .35
    i = np.arange((m + 1) ** 2).reshape(m + 1, m + 1); a, b, c, d = i[:-1, :-1], i[:-1, 1:], i[1:, 1:], i[1:, :-1]; f0 = np.stack([a, b, c, a, c, d], -1).reshape(-1, 3); ring = np.concatenate([i[0], i[1:, -1], i[-1, -2::-1], i[-2:0:-1, 0]]); k = len(ring)
    for e, key in enumerate(keys):
        v = np.stack([gx[e], y[e], gz[e]], -1).reshape(-1, 3); f = cw(v, f0); s = np.concatenate([v, v[ring] - [0, 9, 0]]); r = np.arange(k); r2 = (r + 1) % k; o = len(v); sk = np.concatenate([np.stack([ring[r], ring[r2], o + r2], 1), np.stack([ring[r], o + r2, o + r], 1)]); sk = np.concatenate([sk, sk[:, ::-1]]); nn = normals(v, f); parts.setdefault(BL[key], []).append((s, np.concatenate([f, sk]), np.concatenate([nn, nn[ring]]))); allv.append(v); alli.append(f + n); n += len(v)
    for g, p in parts.items(): o = np.cumsum([0] + [len(v) for v, _, _ in p]); save(f"c{g:02d}", v=np.concatenate([v for v, _, _ in p]), n=np.concatenate([q_ for _, _, q_ in p]), i=np.concatenate([f + a for (_, f, _), a in zip(p, o)]))
    # 그 밖: 길에서 멀수록 성긴 점
    g = np.random.default_rng(3); S = np.arange(-60, W._smax, 4.); tr = cKDTree(W.path_at(S)); P = []
    inb = lambda p: np.array([(a, b) in BL for a, b in np.floor(p / B).astype(int).tolist()])
    x0, x1, z0, z1 = -1500., 2300., -2900., 1400.
    for lv, h in enumerate((7., 14., 28., 56.)): x = np.arange(x0, x1, h); z = np.arange(z0, z1, h * .866); X, Z = np.meshgrid(x, z); X = X + (np.arange(len(z))[:, None] % 2) * h / 2; p = np.stack([X.ravel(), Z.ravel()], 1) + g.normal(0, .12 * h, (X.size, 2)); d, _ = tr.query(p); want = np.interp(d, [60, 160, 420, 900, 1600], [9.5, 13, 26, 48, 70]); k = np.clip(np.round(np.log2(want / 7.)), 0, 3); P.append(p[k == lv])
    P = np.concatenate(P); E = []; e = np.linspace(0, B, m + 1)
    for (a, b) in BL:
        for da, db in ((-1, 0), (1, 0), (0, -1), (0, 1)):
            if (a + da, b + db) not in BL: E.append(np.stack([np.full(m + 1, (a + (da > 0)) * B), b * B + e], 1) if da else np.stack([a * B + e, np.full(m + 1, (b + (db > 0)) * B)], 1))
    E = np.unique(np.round(np.concatenate(E), 3), axis=0); P = P[~inb(P)]; P = P[cKDTree(E).query(P)[0] > 4.2]; rim = []; r_ = np.linspace(0, 1, 61)
    for a, b in (((x0, z0), (x1, z0)), ((x1, z0), (x1, z1)), ((x1, z1), (x0, z1)), ((x0, z1), (x0, z0))): rim.append(np.array(a) + (np.array(b) - np.array(a)) * r_[:-1, None])
    rim = np.concatenate(rim); P = P[(P[:, 0] > x0 + 20) & (P[:, 0] < x1 - 20) & (P[:, 1] > z0 + 20) & (P[:, 1] < z1 - 20)]; P = np.concatenate([E, rim, P]); T = Delaunay(P).simplices; T = T[~inb(P[T].mean(1))]; ok = (P[:, 0] > X0 + 4) & (P[:, 0] < X0 + NX * STEP - 4) & (P[:, 1] > Z0 + 4) & (P[:, 1] < Z0 + NZ * STEP - 4); y = np.zeros(len(P)); y[ok] = np.concatenate(par(pool, _h, P[ok, 0], P[ok, 1])); y[~ok] = W.natural(P[~ok, 0], P[~ok, 1])
    lk = (np.abs(P[:, 0] - 28) < 60) & (np.abs(P[:, 1] + 14) < 70); y[len(E):] -= .4; V = np.stack([P[:, 0], y, P[:, 1]], 1); F = cw(V, T); N = normals(V, F); c = np.floor((P[F].mean(1) - [x0, z0]) / [1267, 1434]).astype(int); c = c[:, 0] * 3 + c[:, 1]
    for q_ in np.unique(c): u, f = np.unique(F[c == q_], return_inverse=True); save(f"far{q_}", v=V[u], n=N[u], i=f.reshape(-1, 3))
    allv.append(V); alli.append(F + n); n += len(V)
    # 지평선까지: 네모 테두리에서 바깥으로 퍼지는 고리
    c0 = np.array([(x0 + x1) / 2, (z0 + z1) / 2]); R = np.array([1, 1.06, 1.14, 1.24, 1.36, 1.5, 1.66, 1.85, 2.05, 2.3, 2.6, 2.95, 3.3]); ring = rim; p = c0 + (ring - c0) * R[:, None, None]; p[1:] += g.normal(0, 1, p[1:].shape) * (R[1:] * 9)[:, None, None]; p[..., 0] = p[..., 0].clip(-7500, 8600); p[..., 1] = p[..., 1].clip(-8800, 7300); y = W.outer(p[..., 0].ravel(), p[..., 1].ravel()).reshape(p.shape[:2]); y[0] = W.natural(ring[:, 0], ring[:, 1]) - .4; k = len(ring); v = np.stack([p[..., 0], y, p[..., 1]], -1).reshape(-1, 3); i = np.arange(len(R) * k).reshape(len(R), k); i = np.concatenate([i, i[:, :1]], 1); a, b, c, d = i[:-1, :-1], i[:-1, 1:], i[1:, 1:], i[1:, :-1]; f = cw(v, np.stack([a, b, c, a, c, d], -1).reshape(-1, 3)); save("far9", v=v, n=normals(v, f), i=f)
    V = np.concatenate(allv); F = np.concatenate(alli); save("coarse", v=V, i=F); print("성긴 땅", len(keys) * 128, "먼 비탈", len(T), "지평선", len(f), round(time.time() - t, 1), "초", flush=True)


def maps(pool):
    """위에서 내려다본 산. 나무 색은 그림 나무의 색에서 가져온다"""
    t = time.time(); X, Z = np.meshgrid(X0 + (np.arange(NX) + .5) * STEP, Z0 + (np.arange(NZ) + .5) * STEP); x, z = X.ravel(), Z.ravel(); R = par(pool, _full, x, z); y = np.concatenate([r[0] for r in R]); o = {k: np.concatenate([r[1][k] for r in R]) for k in R[0][1]}; Y = y.reshape(X.shape); gy, gx = np.gradient(Y, STEP); N = norm(np.stack([-gx, np.ones_like(gx), -gy], -1)).reshape(-1, 3)
    # 산그늘: 해 쪽으로 걸어가며 땅에 가리는지 본다
    sun = np.array([.77, .62, .20]); sun = sun / np.linalg.norm(sun); big = 4.; YY = W.raster(*np.meshgrid(X0 + np.arange(550) * big + 2, Z0 + np.arange(675) * big + 2)); vis = np.ones(X.shape, "f4"); d = 5.
    while d < 520:
        h = map_coordinates(YY, [((Z + sun[2] * d) - Z0 - 2) / big, ((X + sun[0] * d) - X0 - 2) / big], order=1, mode="nearest"); vis = np.minimum(vis, smooth(-.6 - d * .012, .6 + d * .012, Y + sun[1] * d - h)); d *= 1.09; d += 1
    op = np.clip(1 - (gaussian_filter(Y, 22) - Y) / 26, .35, 1.05) * (.55 + .45 * N[:, 1].reshape(X.shape))
    # 숲이 있는 곳
    au = np.abs(o["u"]); s = o["s"]; pk = W.plain_k(x, z, o["cd"]); mr = o["mr"]; lk = np.full(len(x), 99.); m = (np.abs(x - 28) < 70) & (np.abs(z + 14) < 80); lk[m] = L.lake_d(x[m], z[m]); cl = smooth(-3, 1, o["cd"]) * smooth(13, 9, o["cd"]) * smooth(5, 9, o["ch"]); bare = smooth(W.S15 + 40, W.S16, s) * smooth(48, 18, au); ta = o["talus"]
    D = (1 - pk) * smooth(1, 6, lk) * (1 - cl) * (1 - .85 * bare) * (1 - .9 * ta) * smooth(33, 36, mr); D *= 1 - .35 * smooth(W.S14, W.S14 + 40, s) * smooth(40, 15, au); r = np.random.default_rng(5); kind, _, grow = species(x, z, y, r); kind = np.where((kind == K["cherry0"]) & (r.random(len(x)) < .6), 0, kind)
    ra = np.load(TEX + "/trees_raw_a0.npy").astype("f4") + np.load(TEX + "/trees_raw_a1.npy").astype("f4"); lin = lambda c: np.where(c <= .04045, c / 12.92, ((c + .055) / 1.055) ** 2.4); srgb = lambda c: np.where(c <= .0031308, c * 12.92, 1.055 * np.maximum(c, 1e-9) ** (1 / 2.4) - .055); col = []
    for i in range(len(KINDS)):
        for q in (0, 2): c = ra[(i * 4 + q) // 8 * 512:, (i * 4 + q) % 8 * 256:][:330, :256]; w = c[..., 3:] > .5; w &= (c[..., 1:2] > c[..., :1] * 1.02) | (KINDS[i][:3] in ("che", "sna", "aza")); col.append((lin(c[..., :3]) * w).sum((0, 1)) / max(w.sum(), 1))
    col = np.array(col).reshape(-1, 2, 3); np.save(TEX + "/kind_colors.npy", col); leafy = np.isin(kind, [K[k] for k in ("oak0", "oak1", "oak2", "oak3", "dwarf0", "dwarf1")]); g = smooth(.35, .85, grow)[:, None]; tw = np.array([.105, .085, .066]); C = np.where(leafy[:, None], (col[kind, 1] * .45 + tw * .55) * (1 - g) + (col[kind, 0] * .82 + tw * .18) * g, col[kind, 0]); C = C * np.where(leafy[:, None], np.array([.66, .74, .52]), .80) * r.uniform(.72, 1.15, len(x))[:, None]
    # 숲이 아닌 곳: 낙엽, 풀, 바위, 진달래
    c1, c2 = cover(x, z, y, N, o); lit = np.array([.115, .078, .050]); G = np.tile(lit, (len(x), 1)); mix = lambda G, c, k: G * (1 - k[:, None]) + np.array(c) * k[:, None]
    G = mix(G, (.080, .058, .042), c2[:, 0]); G = mix(G, (.120, .140, .040), np.maximum(c2[:, 1], pk * .8)); G = mix(G, (.20, .165, .125), np.maximum(c1[:, 0] * .8, c2[:, 3] * .8)); G = mix(G, (.165, .150, .128), np.clip(c2[:, 2] + ta * .85 + cl, 0, 1)); az = pk * smooth(.06, .34, gnoise(x, z, 21, 62) + .3 * gnoise(x, z, 7, 63)) * smooth(2, 5, au + gnoise(x, z, 6, 64)); az = np.maximum(az, .5 * smooth(W.S13 + 20, W.S14, s) * smooth(W.S17, W.S16, s) * smooth(.0, .38, gnoise(x, z, 13, 60) + .35 * gnoise(x, z, 5, 61)) * smooth(60, 30, au)); G = mix(G, (.35, .10, .22), az * .62); G = mix(G, (.012, .018, .016), smooth(.4, -.4, lk)); G *= (.9 + .25 * gnoise(x, z, 9, 90))[:, None]
    A = (C * D[:, None] + G * (1 - D[:, None])).reshape(NZ, NX, 3); A = gaussian_filter(A, (.55, .55, 0)); H = np.where(np.isin(kind, [K["fir0"], K["fir1"]]), 11.5, np.where(np.isin(kind, [K["dwarf0"], K["dwarf1"], K["rpine0"], K["rpine1"]]), 2.6, 7.6)); H = gaussian_filter((H * D).reshape(X.shape), 1.2)
    im = np.concatenate([srgb(np.clip(A, 0, 1)), (H / 20)[..., None]], -1); Image.fromarray((np.clip(im, 0, 1) * 255 + .5).astype("u1")).save(TEX + "/map_a.png"); Image.fromarray((np.clip(np.stack([gaussian_filter(vis, .7), op, D.reshape(X.shape)], -1), 0, 1) * 255 + .5).astype("u1")).save(TEX + "/map_b.png"); print("위에서 본 그림", round(time.time() - t, 1), "초")


if __name__ == "__main__":
    for f in os.listdir(OUT):
        if f[:3] == "far" and f[3:4].isdigit() or (f[0] == "c" and f[1:3].isdigit()): os.remove(os.path.join(OUT, f))
    with Pool(4) as pool: meshes(pool); maps(pool)
