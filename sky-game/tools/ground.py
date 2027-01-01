"""땅을 삼각형으로 만든다. 길 옆은 촘촘하고 멀어질수록 성기다. 실행: python ground.py <출력 폴더>
결과: 칸마다 g<칸>_<x>_<z>.npz (51.2m 네모 하나), 길 한가운데 띠 p<칸>_<번호>.npz, 먼 땅 far.npz 와 coarse<칸>.npz"""
import os, sys, time
import numpy as np
from multiprocessing import Pool
from scipy.spatial import Delaunay, cKDTree
import world as W, layout as L
from world import smooth, gnoise, noise2, B

OUT = sys.argv[1] if len(sys.argv) > 1 else "."


def norm(v): return v / (np.linalg.norm(v, axis=-1, keepdims=True) + 1e-12)
def _h(a): return W.height(a[0], a[1])
def _hf(a): return W.height(a[0], a[1], True)
def split(fn, x, z, pool, n=20000):
    k = max(1, len(x) // n); return pool.map(fn, list(zip(np.array_split(x, k), np.array_split(z, k))))


def save(name, **k): np.savez(os.path.join(OUT, name + ".npz"), **{a: np.asarray(b, "i4" if a.endswith("i") else "f4") for a, b in k.items()})


# ------------------------------------------------ 어느 네모 칸을 자세히 만들까
def blocks():
    """{(bx, bz): 칸 번호}"""
    s = np.arange(-60, W._smax, 1.0); p = W.path_at(s); out = {}; tr = cKDTree(p)
    i0, i1 = int(p[:, 0].min() // B) - 2, int(p[:, 0].max() // B) + 2; j0, j1 = int(p[:, 1].min() // B) - 2, int(p[:, 1].max() // B) + 2
    for i in range(i0, i1 + 1):
        for j in range(j0, j1 + 1):
            q = np.stack(np.meshgrid(np.linspace(i * B, (i + 1) * B, 9), np.linspace(j * B, (j + 1) * B, 9)), -1).reshape(-1, 2); d, k = tr.query(q)
            if d.min() < 52: out[(i, j)] = int(W.seg_of(np.median(s[k[d < d.min() + 12]])))
    return out


BL = blocks()


# ------------------------------------------------ 점 찍기
def spacing(x, z):
    """그 자리에서 바라는 점 간격"""
    u, s = W.path_uv(x, z); d = np.abs(u); db, tb = W.BROOK.d(x, z); d = np.minimum(d, np.where(d < 45, db * 1.15, 99)); dt, tt = W.TRICKLE.d(x, z); d = np.where(tt > 1, np.minimum(d, dt * 2 + 2), d)
    a, b = W.cave_ab(x, z); d = np.minimum(d, np.maximum(np.hypot(a, b - 4) - 9, 0) + 3); mr = W.meadow_r(x, z); pk = W.plain_k(x, z)
    near = W.first(x, z) > .02; ds = np.full(x.shape, 99.); dl = ds.copy()
    if near.any(): ds[near] = L.stream_d(x[near], z[near])[0]; dl[near] = np.abs(L.lake_d(x[near], z[near]))
    d = np.minimum(d, np.minimum(ds * 1.3, dl * 1.3 + 1)); h = np.interp(d, [0, 7, 12, 22, 40, 66, 90], [.40, .42, .62, 1.05, 1.9, 3.2, 4.2])
    flat = np.maximum(pk, smooth(33, 31, mr)); h = np.where(np.abs(u) > 2.4, np.maximum(h, .42 + .5 * flat), h); cd = W.cliff_d(x, z)[0]; return np.where((cd > -3) & (cd < 11), np.minimum(h, 1.3), h)


def points():
    keys = np.array(list(BL)); g = np.random.default_rng(5); P = []
    for lv in range(4):
        h = .42 * 2 ** lv; ref = W.path_at(np.array([0.]))
        for (i, j) in BL:
            nx, nz = int(np.ceil(B / h)), int(np.ceil(B / (h * .866))); x = (np.arange(nx) + .5) / nx * B; z = (np.arange(nz) + .5) / nz * B; X, Z = np.meshgrid(x, z); X = X + (np.arange(nz)[:, None] % 2 - .5) * h * .5
            X = (X + g.normal(0, .10 * h, X.shape)).clip(.02, B - .02) + i * B; Z = (Z + g.normal(0, .10 * h, Z.shape)).clip(.02, B - .02) + j * B; P.append(np.stack([X.ravel(), Z.ravel(), np.full(X.size, lv)], 1))
    return np.concatenate(P)


def _sp(a): return spacing(a[0], a[1])


def mesh():
    t = time.time()
    with Pool(4) as pool:
        P = points(); lv = P[:, 2]
        # 성긴 격자에서 먼저 간격을 셈하고, 필요한 단계의 점만 남긴다
        x0, z0 = P[:, 0].min() - 2, P[:, 1].min() - 2; w, h = int((P[:, 0].max() - x0) / 1.6) + 3, int((P[:, 1].max() - z0) / 1.6) + 3; X, Z = np.meshgrid(x0 + np.arange(w) * 1.6, z0 + np.arange(h) * 1.6); use = np.zeros(X.shape, bool)
        for (i, j) in BL: use |= (X > i * B - 3) & (X < (i + 1) * B + 3) & (Z > j * B - 3) & (Z < (j + 1) * B + 3)
        S = np.full(X.shape, 5.0); S[use] = np.concatenate(split(_sp, X[use], Z[use], pool)); from scipy.ndimage import map_coordinates
        want = map_coordinates(S, [(P[:, 1] - z0) / 1.6, (P[:, 0] - x0) / 1.6], order=1); k = np.clip(np.floor(np.log2(want / .42) + .35), 0, 3); P = P[lv == k]; hh = .42 * 2 ** P[:, 2]
        # 단계가 바뀌는 곳에서 너무 붙은 점은 성긴 쪽을 뺀다
        tr = cKDTree(P[:, :2]); d, i = tr.query(P[:, :2], k=2); bad = (d[:, 1] < .52 * hh) & (P[i[:, 1], 2] < P[:, 2]); P = P[~bad]
        # 바깥 테두리는 곧은 선으로: 3.2m 마다 점을 찍고 그 둘레 1.7m 안의 다른 점은 치운다
        E = []; e = np.linspace(0, B, 17); near = np.zeros(len(P), bool)
        for (a, b) in BL:
            for da, db in ((-1, 0), (1, 0), (0, -1), (0, 1)):
                if (a + da, b + db) in BL: continue
                if da: X_ = (a + (da > 0)) * B; E.append(np.stack([np.full(17, X_), b * B + e], 1)); near |= (np.abs(P[:, 0] - X_) < 1.7) & (P[:, 1] > b * B - 1.7) & (P[:, 1] < (b + 1) * B + 1.7)
                else: Z_ = (b + (db > 0)) * B; E.append(np.stack([a * B + e, np.full(17, Z_)], 1)); near |= (np.abs(P[:, 1] - Z_) < 1.7) & (P[:, 0] > a * B - 1.7) & (P[:, 0] < (a + 1) * B + 1.7)
        E = np.unique(np.round(np.concatenate(E), 4), axis=0); P = np.concatenate([E, P[~near, :2]]); nE = len(E); print("점", len(P), "테두리", nE, round(time.time() - t, 1), flush=True)
        T = Delaunay(P).simplices; c = P[T].mean(1); key = np.floor(c / B).astype(int); ok = np.array([(a, b) in BL for a, b in key.tolist()]); T, key = T[ok], key[ok]; a, b, c_ = P[T[:, 0]], P[T[:, 1]], P[T[:, 2]]; ar = np.abs((b - a)[:, 0] * (c_ - a)[:, 1] - (b - a)[:, 1] * (c_ - a)[:, 0]) / 2; T, key = T[ar > 1e-3], key[ar > 1e-3]
        x, z = P.T; R = split(_hf, x, z, pool); y = np.concatenate([r[0] for r in R]); o = {k: np.concatenate([r[1][k] for r in R]) for k in R[0][1]}; q = .22
        hx = np.concatenate(split(_h, x + q, z, pool)) - np.concatenate(split(_h, x - q, z, pool)); hz = np.concatenate(split(_h, x, z + q, pool)) - np.concatenate(split(_h, x, z - q, pool)); N = norm(np.stack([-hx / (2 * q), np.ones_like(hx), -hz / (2 * q)], 1)); print("높이", round(time.time() - t, 1), flush=True)
    C, D = cover(x, z, y, N, o); V = np.stack([x, y, z], 1); tri = 0; np.savez(os.path.join(OUT, "tin.npz"), P=P.astype("f4"), y=y.astype("f4"), T=T.astype("i4"))
    # 굴의 빈 속을 가로막는 땅은 걷어낸다
    import cave as CV, cliff as CL
    c3 = P[T].mean(1); ca, cb = W.cave_ab(*c3.T); q = np.where((np.abs(ca) < 4.5) & (cb > .3) & (cb < 10))[0]; keep = np.ones(len(T), bool); va, vb = W.cave_ab(*P[T[q]].reshape(-1, 2).T); va, vb, vy = np.c_[va.reshape(-1, 3), ca[q]], np.c_[vb.reshape(-1, 3), cb[q]], np.c_[y[T[q]], y[T[q]].mean(1)] - W.CAVE_Y; vd = np.stack([CV.void(va[:, [k]], vy[:, [k]], vb[:, [k]], False)[:, 0] for k in range(4)], 1)
    keep[q[(vd.min(1) < .10) | ((np.abs(ca[q] - CV.mid(cb[q])) < CV.wide(cb[q]) + .3) & (vy[:, 3] < 2.5) & (vy[:, 3] > -.1) & (cb[q] > .55))]] = False
    # 절벽이 덮어 주는 가파른 면도 걷어낸다 (그대로 두면 절벽 앞으로 삐져나온다)
    e1, e2 = V[T[:, 1]] - V[T[:, 0]], V[T[:, 2]] - V[T[:, 0]]; tn = np.abs(norm(np.cross(e1, e2))[:, 1]); cd = W.cliff_d(*c3.T)[0]; q = np.where((cd > -1) & (cd < 16) & (tn < .60))[0]; keep[q[CL.covers(*c3[q].T)]] = False; q = np.where((cd > -1) & (cd < 16))[0]; keep[q[CL.buried(*c3[q].T)]] = False; T, key = T[keep], key[keep]
    # 칸과 칸이 맞닿는 변: 이웃 칸이 성긴 땅으로 보일 때 그 사이로 하늘이 비치지 않게 긴 치마를 단다
    sg = np.array([BL[tuple(k)] for k in key.tolist()]); e = np.sort(np.concatenate([T[:, [0, 1]], T[:, [1, 2]], T[:, [0, 2]]]), 1); e = e[:, 0].astype("i8") * len(P) + e[:, 1]; sg = np.tile(sg, 3); o_ = np.lexsort((sg, e)); e, sg = e[o_], sg[o_]; seam = e[1:][(e[1:] == e[:-1]) & (sg[1:] != sg[:-1])]
    for (i, j), s in BL.items():
        t_ = T[(key[:, 0] == i) & (key[:, 1] == j)]; u, f = np.unique(t_, return_inverse=True); f = f.reshape(-1, 3); v, n, c1, c2 = V[u], N[u], C[u], D[u]
        # 바깥 테두리에 치마를 달아 틈을 가린다
        xx, zz = v[:, 0], v[:, 2]
        for da, db in ((-1, 0), (1, 0), (0, -1), (0, 1)):
            if (i + da, j + db) in BL: continue
            line = np.abs((xx - (i + (da > 0)) * B) if da else (zz - (j + (db > 0)) * B)) < 1e-3; idx = np.where(line)[0]; idx = idx[np.argsort(zz[idx] if da else xx[idx])]; k = len(v); m = len(idx)
            v = np.concatenate([v, v[idx] - [0, 5, 0]]); n = np.concatenate([n, n[idx]]); c1 = np.concatenate([c1, c1[idx]]); c2 = np.concatenate([c2, c2[idx]]); a, b = idx[:-1], idx[1:]; a2, b2 = k + np.arange(m - 1), k + np.arange(1, m); f = np.concatenate([f, np.stack([a, b, b2], 1), np.stack([a, b2, a2], 1), np.stack([b, a, b2], 1), np.stack([b2, a, a2], 1)])
        a = np.cross(v[f[:, 1]] - v[f[:, 0]], v[f[:, 2]] - v[f[:, 0]])[:, 1]; m = a > 1e-6; f[m] = f[m][:, ::-1]      # Godot 은 시계 방향이 앞면
        # 네모끼리 맞닿는 곳의 실금을 가리는 짧은 치마
        t3 = np.sort(np.searchsorted(u, t_), 1); e = np.concatenate([t3[:, [0, 1]], t3[:, [1, 2]], t3[:, [0, 2]]]); o_ = np.concatenate([t3[:, 2], t3[:, 0], t3[:, 1]]); _, fi, cn = np.unique(e[:, 0] * 100000 + e[:, 1], return_index=True, return_counts=True); e, o_ = e[fi[cn == 1]], o_[fi[cn == 1]]; n0 = len(u); k = len(v); dip = np.full(n0, .07); q = e[np.isin(u[e[:, 0]].astype("i8") * len(P) + u[e[:, 1]], seam)]; dip[q.ravel()] = 5.; ca, cb = W.cave_ab(v[:n0, 0], v[:n0, 2]); dip[(np.abs(ca) < 13) & (cb > -5) & (cb < 18)] = .07      # 굴 위에서는 길게 내리면 천장을 뚫고 나온다
        if len(e):
            v = np.concatenate([v, v[:n0] - dip[:, None] * [0, 1., 0]]); n = np.concatenate([n, n[:n0]]); c1 = np.concatenate([c1, c1[:n0]]); c2 = np.concatenate([c2, c2[:n0]]); a, b = e.T; q1 = np.stack([a, b, k + b], 1); q2 = np.stack([a, k + b, k + a], 1); cr = np.cross(v[b] - v[a], [0, -1., 0]); fl = (cr * (v[a] - v[o_])).sum(1) > 0; q1[fl] = q1[fl][:, ::-1]; q2[fl] = q2[fl][:, ::-1]; f = np.concatenate([f, q1, q2]); us = np.unique(f); re = np.zeros(len(v), int); re[us] = np.arange(len(us)); v, n, c1, c2, f = v[us], n[us], c1[us], c2[us], re[f]
        save(f"g{s:02d}_{i}_{j}", v=v, n=n, uv=v[:, [0, 2]], c=c1, c2=c2, i=f); tri += len(f)
    print("땅 네모", len(BL), "삼각형", tri, "칸마다", np.bincount([s for s in BL.values()])[1:], round(time.time() - t, 1), flush=True)


# ------------------------------------------------ 무엇이 덮고 있나
def cover(x, z, y, N, o):
    """(흙, 자갈, 물기, 이끼), (솔잎, 풀, 암반, 마사토)"""
    u, s, au, hw = o["u"], o["s"], np.abs(o["u"]), o["hw"]; n1, n2, n3 = gnoise(x, z, 1.9, 7), gnoise(x, z, .7, 8), gnoise(x, z, 7.5, 9); nz = n1 + .6 * n2; ny = N[:, 1]; pk = W.plain_k(x, z, o["cd"]); me = smooth(35.0, 33.6, o["mr"] + .5 * n1); top = smooth(W.S14 - 40, W.S14 + 30, s)
    by = lambda *q: W.by_s(s, q)
    soil = smooth(hw + .62, hw - .05, au + .42 * nz) * .97; soil = np.maximum(soil, smooth(.80, .62, ny + .05 * nz) * .75); soil = np.maximum(soil, .38 * smooth(hw + 2.6, hw + .3, au + 1.1 * n1) * smooth(-.1, .5, n3))
    a, b = o["ca"], o["cb"]; soil = np.maximum(soil, smooth(5.6, 3.6, np.abs(a) + .6 * nz) * smooth(-8.5, -5.5, b) * smooth(4, 1, b) * .95); soil = soil * (1 - me * smooth(.30, .10, au * 0 + .2)); soil = np.where(me > 0, np.maximum(soil, smooth(hw + .25, hw - .25, au + .25 * nz) * .55 * me), soil); soil = np.where(pk > .3, np.minimum(soil, smooth(hw + .35, hw - .1, au + .30 * nz)), soil)
    gravel = smooth(hw + .8, hw - .1, au + .5 * nz) * by((-100, 0), (W.S4 + 10, .0), (W.S4 + 40, .30), (W.S5 - 10, .30), (W.S5 + 20, 0), (W.S8, .1), (W.S8 + 60, .45), (W.S9 + 60, .55), (W.S10 + 60, .4), (W.S11 - 20, .1), (W.S12, 0), (W.S13 + 20, .25), (W.S14 - 60, .75), (W.S17, 1.0))
    gravel = np.maximum(gravel, top * smooth(.05, .55, n3 + .35 * n1) * smooth(16, 6, au) * .9); gravel = np.maximum(gravel, smooth(-4.5, -.6, o["cd"] + .9 * n1) * smooth(9, 16, o["ch"]) * (o["cd"] < 1) * .8)
    # 능선과 정상에서는 암반이 드러난다. 가파른 곳일수록 많이
    rock = top * smooth(.10, .42, .62 * gnoise(x, z, 13, 170) + .45 * gnoise(x, z, 5.5, 171) + 1.1 * smooth(.90, .70, ny) + .30 * smooth(W.S16 - 30, W.S16 + 10, s) - .06) * smooth(46, 24, au); rock = np.maximum(rock, smooth(.70, .52, ny) * smooth(W.S8 - 40, W.S8 + 30, s) * .9); rock = np.maximum(rock, smooth(-2.2, -.5, o["cd"] + .7 * n1) * smooth(9, 16, o["ch"]) * np.maximum(smooth(10, 7.5, o["cd"] + .8 * n1), smooth(.88, .72, ny) * smooth(17, 12, o["cd"]))); rock = np.where(me > 0, 0, rock)
    rock = rock * (1 - .75 * W.stepped(s) * smooth(hw + .30, hw + .02, au + .12 * nz))            # 계단 사이는 바위 위에도 흙과 마사토가 고여 있다
    pine = needle_k(x, z, s, o["mr"]) * smooth(-.35, .25, n3 + .4)
    turf = np.maximum(pk * (1 - .55 * smooth(.25, .75, gnoise(x, z, 3.4, 172) + .3 * n2)), me)
    turf = np.maximum(turf, .55 * smooth(.25, .7, gnoise(x, z, 6, 173)) * smooth(W.S10 - 10, W.S10 + 30, s) * smooth(W.S11 - 5, W.S11 - 50, s) * (au < 26)); turf = np.maximum(turf, top * .45 * smooth(.2, .6, gnoise(x, z, 5, 174))); turf = np.maximum(turf, .35 * smooth(.15, .6, gnoise(x, z, 4.4, 175)) * smooth(7, 1.5, au - hw) * by((-100, .7), (W.S3, .5), (W.S5, .2), (W.S7, .5), (W.S9, .8), (W.S11, 0), (W.S13, .4), (W.S17, .6)))
    db, wb, dt, wt, tt = o["db"], o["wb"], o["dt"], o["wt"], o["tt"]; on = smooth(1, 5, tt)
    peb = smooth(wb + 1.5, wb + .4, db + .45 * nz); wet = smooth(wb + .8, wb + .15, db); peb = np.maximum(peb, smooth(wt + .5, wt + .05, dt + .2 * nz) * on * .9); wet = np.maximum(wet, smooth(wt + .30, wt + .05, dt) * on); peb = np.maximum(peb, smooth(.30, -.05, o["dp"] + .15 * nz)); wet = np.maximum(wet, smooth(.22, .02, o["dp"]))
    peb = np.maximum(peb, o["talus"] * smooth(-.15, .45, n1 + .4 * n3) * .75)
    moss = np.maximum(smooth(wb + 7, wb + 1.2, db) * .9, smooth(2.6, .5, dt) * on * .9) * smooth(-.35, .45, n3 + .5 * n1 + .1); moss = np.maximum(moss, dark_k(x, z, s) * smooth(-.05, .5, n3 + .4 * n1) * .75); moss = np.maximum(moss, smooth(12, 5, np.hypot(a, b - 4)) * smooth(0, .5, n1 + n3) * .6)
    moss = moss * (1 - .88 * me)
    f = o["first"]; m = f > .001                      # 첫 칸
    if m.any():
        X, Z = x[m], z[m]; _, U, S, ds, dl, t = L.height(X, Z, True); AU = np.abs(U); w = np.interp(t, L.st_t, L.st_w); wat = t < L.st_end + .4; q = nz[m]
        so = smooth(L.HALF + .85, L.HALF, AU + .5 * q) * .95; so = np.maximum(so, smooth(.80, .62, ny[m] + .05 * q) * .75); so = np.maximum(so, smooth(2.3, .7, dl + .5 * q)); pe = np.where(wat, smooth(w + .95, w + .25, ds + .30 * q), smooth(.6, .1, ds + .3 * q) * .5); pe = np.maximum(pe, smooth(.9, .1, np.abs(dl - .5) + .5 * q) * .55); we = np.maximum(np.where(wat, smooth(w + .75, w + .15, ds), 0), smooth(.75, .1, dl))
        pd = L.pool_d(X, Z); pe = np.maximum(pe, smooth(.30, -.05, pd + .15 * q)); we = np.maximum(we, smooth(.20, .02, pd)); td, _ = L.side_trail(X, Z); so = np.maximum(so, smooth(.95, .25, td + .35 * q) * .85) * smooth(-.1, .3, pd); mo = np.where(wat, smooth(5.5, 1.0, ds), 0) * smooth(-.1, .7, noise2(X, Z, 2.6, 9) + .2) * .8; F = f[m]
        for arr, v in ((soil, so), (peb, pe), (wet, we), (moss, mo), (gravel, 0), (rock, 0)): arr[m] = arr[m] * (1 - F) + v * F
        turf[m] = np.maximum(turf[m] * (1 - F), .5 * smooth(.1, .6, gnoise(X, Z, 3.6, 176)) * smooth(7, 2, dl) * smooth(.4, 1.2, dl))
    q = lambda *a: np.clip(np.stack(a, 1), 0, 1); return q(soil, peb, wet, moss), q(pine, turf, rock, gravel)


def needle_k(x, z, s, mr=None):
    """바닥에 솔잎이 깔린 정도 (소나무 숲, 전나무 숲)"""
    mr = W.meadow_r(x, z) if mr is None else mr; k = W.by_s(s, [(-100, 0), (W.S3 - 30, 0), (W.S3 + 25, 1), (W.S4 - 10, 1), (W.S4 + 35, .1), (W.S8 - 20, .1), (W.S8 + 60, .35), (W.S9, 0), (W.S11 - 15, .1), (W.S11 + 25, 1), (W.S13 + 5, 1), (W.S13 + 45, 0), (W.S17, 0)]); return np.maximum(k, smooth(66, 48, mr) * smooth(33, 36, mr))
def dark_k(x, z, s): return W.by_s(s, [(-100, 0), (W.S11 + 5, 0), (W.S11 + 45, 1), (W.S13 - 60, 1), (W.S13, 0), (W.S17, 0)])


# ------------------------------------------------ 길 한가운데의 띠
def strips():
    """계단과 울퉁불퉁한 흙길. 땅 그물 위에 살짝 덮는다"""
    s0 = 100.6; S = []; runs = [(r[0], r[-1], r) for _, r, _h in W.RUNS]; s = s0
    marks = sorted([(a, b, r) for a, b, r in runs if b > s0], key=lambda q: q[0]); cur = s0
    for a, b, r in marks:
        a = max(a, s0)
        if a > cur: S += list(np.arange(cur, a - .1, .30))
        r = r[r >= s0 - .01]; S += [r[i] + (r[i + 1] - r[i]) * f for i in range(len(r) - 1) for f in (0, .12, .4, .7, .985)]; cur = b
    S += list(np.arange(cur, W._smax - .3, .30)); S = np.unique(np.array(S)); hw = W.half(S); mr = W.meadow_r(*W.path_at(S).T); us = np.linspace(-1, 1, 13); P, R = W.path_at(S), W.path_right(S); n = 0
    wide = hw + .30; X = P[:, None, 0] + R[:, None, 0] * us * wide[:, None]; Z = P[:, None, 1] + R[:, None, 1] * us * wide[:, None]; y, o = W.height(X.ravel(), Z.ravel(), True); y = y.reshape(X.shape); py = W.path_y(S)[:, None]; au = np.abs(us)[None] * wide[:, None]
    Y = W.tread(S)[:, None] + .016 * gnoise(X, Z, .50, 11) + .008 * gnoise(X, Z, .18, 12); st = W.stepped(S)[:, None]; Y = np.where(st, Y, Y + .035 * gnoise(X, Z, 1.6, 13) - .045 * smooth(1, .2, au / hw[:, None]))
    sk = np.zeros(len(S), bool)
    for kind, r, _ in W.RUNS: sk |= (kind == 1) & (S >= r[0]) & (S < r[-1])
    q = smooth(hw[:, None] - .38, hw[:, None] - .06, au) * sk[:, None]; Y = Y * (1 - q) + (py - .02 + .016 * gnoise(X, Z, .50, 11)) * q      # 돌계단의 양 끝은 턱 없이 비탈로 묻힌다
    k = smooth(hw[:, None] - .12, hw[:, None] + .28, au); Y = Y * (1 - k) + (y - .035) * k
    br = smooth(W.BROOK.at("w", o["tb"]) + 1.1, W.BROOK.at("w", o["tb"]) + .5, o["db"]).reshape(X.shape); br = np.maximum(br, (smooth(.60, .3, o["dt"]) * smooth(0, 5, o["tt"])).reshape(X.shape)); Y = Y * (1 - br) + (y - .14) * br      # 물을 건너는 자리에서는 띠를 땅 밑으로 가라앉힌다
    f1 = o["first"].reshape(X.shape); V = np.stack([X, Y, Z], -1); nz = gnoise(X, Z, .95, 13) + .7 * gnoise(X, Z, .34, 14); e = np.abs(us)[None]; soil = np.clip(1.02 - .55 * smooth(.35, 1.0, nz * .5 + .45 * e ** 3 + .28), 0, 1)
    zero = np.zeros(X.size); N0 = np.tile([0., 1, 0], (X.size, 1)); C, D = cover(X.ravel(), Z.ravel(), Y.ravel(), N0, o); C = C.reshape(*X.shape, 4); D = D.reshape(*X.shape, 4); t = (smooth(hw[:, None] + .15, hw[:, None] - .1, au))[..., None]; C[..., 0] = C[..., 0] * (1 - t[..., 0]) + soil * t[..., 0]; sg = W.seg_of(S); mo = smooth(24, 32, mr); C[..., 0] *= (.5 + .5 * mo)[:, None]
    for g in range(1, 17):
        i0 = np.where(sg == g)[0]
        if not len(i0): continue
        a, b = i0[0], min(i0[-1] + 1, len(S) - 1)
        for c, k in enumerate(range(a, b, 150)):
            sl = slice(k, min(k + 151, b + 1)); v = V[sl]; r, w = v.shape[:2]
            if r < 2: continue
            i = np.arange(r * w).reshape(r, w); q = [i[:-1, :-1], i[:-1, 1:], i[1:, 1:], i[1:, :-1]]; f = np.stack([q[0], q[1], q[2], q[0], q[2], q[3]], -1).reshape(-1, 3); vv = v.reshape(-1, 3); a_ = np.cross(vv[f[:, 1]] - vv[f[:, 0]], vv[f[:, 2]] - vv[f[:, 0]]); nn = np.zeros_like(vv)
            fl = np.abs(a_[:, 1]) / (np.linalg.norm(a_, axis=1) + 1e-12) > .35                    # 계단 앞면은 노멀에 섞지 않는다
            for c_ in range(3): np.add.at(nn, f[fl, c_], a_[fl] * np.sign(a_[fl, 1:2]))
            nn = norm(nn); nn[np.abs(nn).sum(1) < .5] = [0, 1, 0]; m = a_[:, 1] > 0; f[m] = f[m][:, ::-1]; save(f"p{g:02d}_{c}", v=vv, n=nn, uv=vv[:, [0, 2]], c=C[sl].reshape(-1, 4), c2=D[sl].reshape(-1, 4), i=f); n += len(f)
    print("길 띠", n, "삼각형")


if __name__ == "__main__":
    os.makedirs(OUT, exist_ok=True)
    for f in os.listdir(OUT):
        if f[0] in "gp" and f[1:3].isdigit(): os.remove(os.path.join(OUT, f))
    t = time.time(); mesh(); strips(); print("다 됨", round(time.time() - t, 1))
