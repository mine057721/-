"""멀리서 보이는 산. 실행: python far.py <출력 폴더> <그림 폴더> [구운 그늘 폴더]
 c<칸>.npz   : 자세한 땅이 아직 없을 때 대신 보이는 성긴 땅      far0.npz .. : 길에서 먼 산비탈과 지평선까지의 산줄기
 coarse.npz  : 위의 것을 모두 합친 것 (그늘 구울 때 쓴다)
 map_a.png   : 위에서 본 산의 색 + 숲의 높이(알파, /20m), 2m 에 한 점      map_b.png : (산그늘, 하늘이 트인 정도, 나무가 땅에 드리운 그늘)
 map_g.png   : 나무를 걷어 낸 땅의 색"""
import glob, json, os, re, sys, time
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
def lean(pool, x, z, e=2.6):
    """진짜 땅의 기울기. 조각마다 제 삼각형으로 셈하면 맞닿는 자리에서 밝기가 끊긴다"""
    h = lambda a, b: np.concatenate(par(pool, _h, x + a, z + b)); return norm(np.stack([(h(-e, 0) - h(e, 0)) / (2 * e), np.ones(len(x)), (h(0, -e) - h(0, e)) / (2 * e)], 1))
def cw(v, f): a = np.cross(v[f[:, 1]] - v[f[:, 0]], v[f[:, 2]] - v[f[:, 0]])[:, 1] > 0; f = f.copy(); f[a] = f[a][:, ::-1]; return f


def meshes(pool):
    t = time.time(); m = 8; q = np.linspace(0, B, m + 1); parts = {}; allv, alli, n = [], [], 0
    # 길 둘레의 네모들: 6.4m 격자. 절벽 턱은 가까운 격자점에 맞춘다
    keys = list(BL); X = np.array([[i * B + a for a in q] for i, _ in keys]); Z = np.array([[j * B + b for b in q] for _, j in keys]); gx = np.repeat(X[:, None, :], m + 1, 1); gz = np.repeat(Z[:, :, None], m + 1, 2); y = np.concatenate(par(pool, _h, gx.ravel(), gz.ravel())).reshape(gx.shape) - .35
    NN = lean(pool, gx.ravel(), gz.ravel()).reshape(*gx.shape, 3); i = np.arange((m + 1) ** 2).reshape(m + 1, m + 1); a, b, c, d = i[:-1, :-1], i[:-1, 1:], i[1:, 1:], i[1:, :-1]; f0 = np.stack([a, b, c, a, c, d], -1).reshape(-1, 3); ring = np.concatenate([i[0], i[1:, -1], i[-1, -2::-1], i[-2:0:-1, 0]]); k = len(ring)
    for e, key in enumerate(keys):
        v = np.stack([gx[e], y[e], gz[e]], -1).reshape(-1, 3); f = cw(v, f0); s = np.concatenate([v, v[ring] - [0, 9, 0]]); r = np.arange(k); r2 = (r + 1) % k; o = len(v); sk = np.concatenate([np.stack([ring[r], ring[r2], o + r2], 1), np.stack([ring[r], o + r2, o + r], 1)]); sk = np.concatenate([sk, sk[:, ::-1]]); nn = NN[e].reshape(-1, 3); parts.setdefault(BL[key], []).append((s, np.concatenate([f, sk]), np.concatenate([nn, nn[ring]]))); allv.append(v); alli.append(f + n); n += len(v)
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
    lk = (np.abs(P[:, 0] - 28) < 60) & (np.abs(P[:, 1] + 14) < 70); y[len(E):] -= .4; V = np.stack([P[:, 0], y, P[:, 1]], 1); F = cw(V, T); N = normals(V, F); near = np.where(ok & (tr.query(P)[0] < 420))[0]; N[near] = lean(pool, P[near, 0], P[near, 1]); c = np.floor((P[F].mean(1) - [x0, z0]) / [1267, 1434]).astype(int); c = c[:, 0] * 3 + c[:, 1]
    for q_ in np.unique(c): u, f = np.unique(F[c == q_], return_inverse=True); save(f"far{q_}", v=V[u], n=N[u], i=f.reshape(-1, 3))
    allv.append(V); alli.append(F + n); n += len(V)
    # 지평선까지: 네모 테두리에서 바깥으로 퍼지는 고리
    c0 = np.array([(x0 + x1) / 2, (z0 + z1) / 2]); R = np.array([1, 1.06, 1.14, 1.24, 1.36, 1.5, 1.66, 1.85, 2.05, 2.3, 2.6, 2.95, 3.3]); ring = rim; p = c0 + (ring - c0) * R[:, None, None]; p[1:] += g.normal(0, 1, p[1:].shape) * (R[1:] * 9)[:, None, None]; p[..., 0] = p[..., 0].clip(-7500, 8600); p[..., 1] = p[..., 1].clip(-8800, 7300); y = W.outer(p[..., 0].ravel(), p[..., 1].ravel()).reshape(p.shape[:2]); y[0] = W.natural(ring[:, 0], ring[:, 1]) - .4; k = len(ring); v = np.stack([p[..., 0], y, p[..., 1]], -1).reshape(-1, 3); i = np.arange(len(R) * k).reshape(len(R), k); i = np.concatenate([i, i[:, :1]], 1); a, b, c, d = i[:-1, :-1], i[:-1, 1:], i[1:, 1:], i[1:, :-1]; f = cw(v, np.stack([a, b, c, a, c, d], -1).reshape(-1, 3)); save("far9", v=v, n=normals(v, f), i=f)
    V = np.concatenate(allv); F = np.concatenate(alli); save("coarse", v=V, i=F); print("성긴 땅", len(keys) * 128, "먼 비탈", len(T), "지평선", len(f), round(time.time() - t, 1), "초", flush=True)


def crowns():
    """심어 둔 나무들이 위에서 볼 때 땅을 덮는 정도 (2m 에 한 점)"""
    sz = np.array(json.load(open(TEX + "/trees_size.json"))); T = np.concatenate([np.load(f)["trees"] for f in sorted(glob.glob(OUT + "/scatter_*.npz"))]); F = np.load(OUT + "/far_trees.npz")["a"]
    x, z, s, k = np.concatenate([np.stack([T[:, 3], T[:, 11], np.linalg.norm(T[:, [1, 5, 9]], axis=1), T[:, 14]], 1), F[:, [0, 2, 3, 4]]]).T; C = np.zeros((NZ * 2, NX * 2), bool)
    for a, b, q in zip((x - X0).astype(int), (z - Z0).astype(int), sz[k.astype(int), 0] * .4 * s):
        n = int(q + 1); i, j = np.ogrid[-n:n + 1, -n:n + 1]
        if n < a < NX * 2 - n - 1 and n < b < NZ * 2 - n - 1: C[b - n:b + n + 1, a - n:a + n + 1] |= i * i + j * j <= q * q
    return C.reshape(NZ, 2, NX, 2).mean((1, 3)).astype("f4")


def floor_color(c1, c2, ny):
    """나무를 걷어 낸 땅의 색. 자세한 땅이 있는 곳은 위에서 찍은 사진(photo_ground.gd)을 쓰고, 그 밖은 재질마다의 색을 사진에서 배워서 칠한다"""
    n = len(ny); W_ = np.zeros((n, 11), "f4"); W_[:, 0] = 1
    def lay(k, a): W_[:] *= 1 - a[:, None]; W_[:, k] += a
    lay(3, smooth(.30, .70, c2[:, 0])); lay(4, smooth(-.2, .2, c2[:, 1] * 1.3 - .57)); lay(1, smooth(-.2, .2, c1[:, 0] * 1.35 - .60)); lay(6, smooth(-.25, .25, c2[:, 3] * 1.4 - .55)); lay(2, smooth(-.2, .2, c1[:, 1] * 1.3 - .50)); k = smooth(-.28, .28, c2[:, 2] * 1.25 - .55); lay(5, k); st = smooth(.81, .63, ny); lay(8, st * (1 - k)); lay(9, st * k / np.maximum(1 - st * (1 - k), 1e-3)); lay(7, smooth(.30, .62, c1[:, 3] * .84) * .85); wet = 1 - .58 * c1[:, 2]
    f = TEX + "/ground_photo.png"
    if not os.path.exists(f): print("땅 사진이 아직 없다: 어림한 색"); return W_ @ np.array([[.095, .058, .026], [.115, .078, .048], [.13, .105, .078], [.098, .054, .026], [.08, .096, .02], [.12, .11, .09], [.195, .148, .096], [.04, .055, .01], [.115, .074, .044], [.13, .118, .097], [0, 0, 0]]) * wet[:, None]
    p = np.asarray(Image.open(f)).astype("f4") / 255; a = p[..., 3:]; p = np.where(p <= .04045, p / 12.92, ((p + .055) / 1.055) ** 2.4)[..., :3] * a; sq = lambda q: q.reshape(NZ, 4, NX, 4, -1).mean((1, 3)); a = sq(a)[..., 0]; p = sq(p) / np.maximum(a, 1e-3)[..., None]; ok = a > .98; m = ok.ravel() & (wet > .97)
    C = np.linalg.lstsq(np.concatenate([W_[m], np.eye(11) * 3]), np.concatenate([p.reshape(-1, 3)[m], np.tile(p.reshape(-1, 3)[m].mean(0) * 3, (11, 1))]), rcond=None)[0].clip(.004, 1); print("재질마다의 색", C[:10].round(3).tolist()); G = (W_ @ C * wet[:, None]).reshape(NZ, NX, 3)
    d = (p - G) * ok[..., None]; w = gaussian_filter(ok.astype("f4"), 7); G = G + np.where(ok[..., None], p - G, gaussian_filter(d, (7, 7, 0)) / np.maximum(w, .02)[..., None] * smooth(.0, .45, w)[..., None]); return G.reshape(-1, 3).clip(.002, 1)      # 사진이 끝나는 자리는 부드럽게 잇는다


def shade(D, vis, op):
    """나무가 땅에 드리운 그늘과 하늘이 트인 정도. 그늘을 구운 곳은 구운 것의 평균을, 그 밖은 거기서 배운 셈을 쓴다 (common.gdshaderinc 의 light_map_at 과 짝)"""
    S = .50 * D ** 1.5
    if len(sys.argv) < 4: return S, op
    L = np.zeros((NZ, NX, 2)); n = np.zeros((NZ, NX)); q = (np.arange(504) + .5) / 504 * 102.4
    for f in glob.glob(sys.argv[3] + "/mid_*.webp"):
        i, j = map(int, re.findall(r"-?\d+", os.path.basename(f))); c = np.asarray(Image.open(f).convert("RGB")).astype("f4")[4:508, 4:508] / 255; y = c @ np.array([.299, .587, .114], "f4"); t = np.clip(np.stack([(y - .25) * 2, (c[..., 0] - y) * 2.02632 + .5], -1), 0, 1); x, z = ((i * 102.4 + q - X0) / STEP).astype(int), ((j * 102.4 + q - Z0) / STEP).astype(int)
        a, b = np.floor((i * 102.4 + q) / B).astype(int).tolist(), np.floor((j * 102.4 + q) / B).astype(int).tolist(); has = {(p, r): (p, r) in BL for p in set(a) for r in set(b)}; ok = np.array([[has[p, r] for p in a] for r in b]); xx, zz = np.meshgrid(x, z); np.add.at(L, (zz[ok], xx[ok]), t[ok]); np.add.at(n, (zz[ok], xx[ok]), 1)
    ok = (n > 40) & (vis > .4); L = L / np.maximum(n, 1)[..., None]; s = np.clip(1 - L[..., 0] / np.maximum(vis, .4), 0, .95); o = np.clip(L[..., 1] / (1 - .85 * s), 0, 1.05); w = gaussian_filter(ok.astype("f4"), 7); k = smooth(.0, .45, w) / np.maximum(w, .02); far_ = lambda a, b: np.where(ok, a, b + gaussian_filter((a - b) * ok, 7) * k); return far_(s, S).clip(0, 1), far_(o, op)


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
    # 능선의 키 작은 나무는 드문드문해서 땅이 반쯤 드러난다. 심어 둔 나무로 셈하고, 나무를 심지 않은 먼 곳은 비슷하게 어림한다
    hi = smooth(345, 385, y + 14 * gnoise(x, z, 60, 31)); cov = crowns(); has = gaussian_filter((cov > 0).astype("f4"), 12).ravel(); cov = gaussian_filter(cov, 3).ravel() * 1.15; D *= 1 - hi * (1 - np.clip(np.where(has > .12, cov, .48), .08, .85))
    # 숲이 아닌 곳: 낙엽, 풀, 바위, 진달래
    c1, c2 = cover(x, z, y, N, o); mix = lambda G, c, k: G * (1 - k[:, None]) + np.array(c) * k[:, None]; G = floor_color(c1, c2, N[:, 1])
    G = mix(G, (.121, .109, .089), np.clip(ta * .85 + cl, 0, 1)); G = mix(G, (.012, .018, .016), smooth(.4, -.4, lk)); Image.fromarray((np.clip(srgb(gaussian_filter(G.reshape(NZ, NX, 3), (.5, .5, 0))), 0, 1) * 255 + .5).astype("u1")).save(TEX + "/map_g.png"); az = pk * smooth(.06, .34, gnoise(x, z, 21, 62) + .3 * gnoise(x, z, 7, 63)) * smooth(2, 5, au + gnoise(x, z, 6, 64)); az = np.maximum(az, .5 * smooth(W.S13 + 20, W.S14, s) * smooth(W.S17, W.S16, s) * smooth(.0, .38, gnoise(x, z, 13, 60) + .35 * gnoise(x, z, 5, 61)) * smooth(60, 30, au)); G = mix(G, (.35, .10, .22), az * .62); G *= (.9 + .25 * gnoise(x, z, 9, 90))[:, None]
    A = (C * D[:, None] + G * (1 - D[:, None])).reshape(NZ, NX, 3); A = gaussian_filter(A, (.55, .55, 0)); H = np.where(np.isin(kind, [K["fir0"], K["fir1"]]), 11.5, np.where(np.isin(kind, [K["dwarf0"], K["dwarf1"], K["rpine0"], K["rpine1"]]), 2.6, 7.6)); H = gaussian_filter((H * D).reshape(X.shape), 1.2)
    im = np.concatenate([srgb(np.clip(A, 0, 1)), (H / 20)[..., None]], -1); Image.fromarray((np.clip(im, 0, 1) * 255 + .5).astype("u1")).save(TEX + "/map_a.png"); Image.fromarray((np.clip(np.stack([(vis := gaussian_filter(vis, .7)), *shade(D.reshape(X.shape), vis, op)[::-1]], -1), 0, 1) * 255 + .5).astype("u1")).save(TEX + "/map_b.png"); np.save(TEX + "/forest.npy", D.reshape(X.shape).astype("f4")); print("위에서 본 그림", round(time.time() - t, 1), "초")


if __name__ == "__main__":
    for f in os.listdir(OUT):
        if f[:3] == "far" and f[3:4].isdigit() or (f[0] == "c" and f[1:3].isdigit()): os.remove(os.path.join(OUT, f))
    with Pool(4) as pool: meshes(pool); maps(pool)
