"""특별한 자리의 모양: 동굴, 절벽, 계곡 물, 작은 샘, 나무 데크 계단, 통나무와 돌 계단, 드러난 뿌리, 징검돌. 실행: python places.py <출력 폴더>
이름의 첫 글자들이 재질이다: rockface(동굴과 절벽), wood_b(판자), wood_l(통나무), step(돌 계단), root(뿌리), rope(밧줄), water_brook, water_trickle, water_pool"""
import os, sys
import numpy as np
import world as W, layout as L
from world import smooth, gnoise, noise2
from plants import unit, vnoise, normals, walk, UP, block

OUT = sys.argv[1] if len(sys.argv) > 1 else "."
def save(name, **k): np.savez(os.path.join(OUT, name + ".npz"), **{a: np.asarray(b, "i4" if a.endswith("i") else "f4") for a, b in k.items()})


# 지도에서 누르면 서는 자리: (길 위의 거리, 오른쪽으로, 바라볼 곳 = 길 위의 거리나 (x, z), 고개)
SPOTS = [(-3, 0, 10, .03), (W.S2 + 14, 0, W.S2 + 40, .06), (W.S3 + 16, 0, W.S3 + 42, .06), (W.S4 + 34, 0, W.S4 + 62, .05), (W.CAVE_S - 2.4, .2, tuple(W.CAVE_M + W.CAVE_IN * 3), .05), (W.S6 + 92, 0, W.S6 + 116, .0), (W.S7 + 128, 0, W.S7 + 150, .22), (W.S8 + 38, 0, W.S8 + 60, .16),
         (W.S9 + 62, 0, W.S9 + 100, .02), (W.S10 + 96, 0, W.S10 + 130, .02), (W.S11 + 90, 0, W.S11 + 116, .05), (W.S12 + 22, 0, tuple(W.MEADOW), .08), (W.S13 + 80, 0, W.S13 + 104, .03), (W.S14 + 70, 0, W.S14 + 96, .03), (W.S15 + 60, 0, W.S15 + 84, .10), (W._smax - 5, 0, (560., -800.), -.03)]


def merge(parts):
    o = {k: [] for k in parts[0]}; n = 0
    for p in parts:
        for k in o: o[k].append(p[k] + n if k == "i" else p[k])
        n += len(p["v"])
    return {k: np.concatenate(v) for k, v in o.items()}


def cw(v, i, n):
    """Godot 은 시계 방향이 앞면"""
    i = np.array(i); a = np.cross(v[i[:, 1]] - v[i[:, 0]], v[i[:, 2]] - v[i[:, 0]]); m = (a * (n[i[:, 0]] + n[i[:, 1]] + n[i[:, 2]])).sum(1) > 0; i[m] = i[m][:, ::-1]; return i


def grid(r, c): i = np.arange(r * c).reshape(r, c); a, b, d, e = i[:-1, :-1], i[:-1, 1:], i[1:, 1:], i[1:, :-1]; return np.stack([a, b, d, a, d, e], -1).reshape(-1, 3)
def fr(s):
    """길 거리 s 의 (자리, 앞, 오른쪽). 높이는 길 높이"""
    p = W.path_at(s); r = W.path_right(s); y = W.path_y(s); sl = (W.path_y(s + .4) - W.path_y(s - .4)) / .8; return np.array([p[0], y, p[1]]), unit(np.array([r[1], sl, -r[0]])), np.array([r[0], 0, r[1]])


# ================================================= 동굴
def cave():
    """바윗덩이 사이의 굴. 거리 함수의 겉을 떠낸다"""
    import cave as CV
    from skimage.measure import marching_cubes
    from scipy.interpolate import RegularGridInterpolator
    h = .12; a = np.arange(-8.6, 8.61, h); b = np.arange(-2.4, 11.8, h); y = np.arange(-1.7, 6.0, h); Y0 = W.CAVE_Y; A, Yy, B = np.meshgrid(a, y, b, indexing="ij"); M, I, AL = W.CAVE_M, W.CAVE_IN, W.CAVE_AL
    gx = M[0] + AL[0] * A[:, 0] + I[0] * B[:, 0]; gz = M[1] + AL[1] * A[:, 0] + I[1] * B[:, 0]; top = W.height(gx.ravel(), gz.ravel()).reshape(gx.shape)[:, None] - Y0; S = CV.solid(A, Yy, B, np.broadcast_to(top, A.shape))
    S = np.pad(S, 1, constant_values=3.); v, f, _, _ = marching_cubes(S, 0, spacing=(h,) * 3); v = v - h + np.array([a[0], y[0], b[0]]); e = .05; F = RegularGridInterpolator([np.concatenate([[t[0] - h], t, [t[-1] + h]]) for t in (a, y, b)], S, bounds_error=False, fill_value=3.); nn = unit(np.stack([F(v + d * e) - F(v - d * e) for d in np.eye(3)], 1))
    # 땅 밑에 묻힌 면은 버린다. 굴 속은 남긴다
    vd = CV.void(v[:, 0], v[:, 1], v[:, 2]); inn = (vd < .35) & (v[:, 2] > -.3) & (v[:, 1] < 3.1); vt = W.height(M[0] + AL[0] * v[:, 0] + I[0] * v[:, 2], M[1] + AL[1] * v[:, 0] + I[1] * v[:, 2]) - Y0; bury = (v[:, 1] < vt - .30) & ~inn; f = f[~bury[f].all(1) & (v[f][:, :, 1].max(1) > -.9) & (v[f][:, :, 2].max(1) < 11.2)]
    R = np.array([[AL[0], 0, I[0]], [0, 1, 0], [AL[1], 0, I[1]]]); V = v @ R.T + np.array([M[0], Y0, M[1]]); N = nn @ R.T; u, j = np.unique(f, return_inverse=True); f = j.reshape(-1, 3); V, N, vl, inn, vd = V[u], N[u], v[u], inn[u], vd[u]; ins = inn * smooth(.2, 1.6, vl[:, 2])
    fl = ins * smooth(.55, .85, N[:, 1]) * smooth(1.2, .7, vl[:, 1]); mo = smooth(.25, .75, N[:, 1]) * (1 - ins) * (.55 + .6 * vnoise(vl * .9 + 3, 21)) + .35 * smooth(.6, .0, vl[:, 1]) * (1 - ins); C = np.stack([fl, np.clip(mo, 0, 1), ins, 1 - .55 * smooth(.1, .6, vnoise(vl * np.array([1.1, .18, 1.1]) + 5, 22)) * (1 - ins)], 1)      # 흙바닥, 이끼, 굴 속, 마른 정도
    save("rockface_cave_05", v=V, n=N, uv=np.zeros((len(V), 2)), c=C, tail=np.tile([-1., 0, 0], (len(V), 1)), i=cw(V, f, N))
    A2, B2 = np.meshgrid(a, b, indexing="ij"); head = np.stack([CV.solid(A2, CV.floor(A2, B2) + t, B2, np.broadcast_to(top[:, 0], A2.shape)) for t in (.5, .9, 1.3, 1.62)]).min(0); fy = np.stack([CV.floor(A2, B2) + .05 * CV.noise(A2, 0 * A2, B2, 1.1, 9), CV.floor(A2, B2)]).max(0); np.savez(os.path.join(OUT, "cavewalk.npz"), a=a, b=b, h=np.where((head > .16) & (B2 > .35) & (B2 < 8.6) & (np.abs(A2 - CV.mid(B2)) < CV.wide(B2) + .2), fy, np.nan)); print("동굴", len(f), "걸을 수 있는 넓이", round(float(np.isfinite(np.load(os.path.join(OUT, "cavewalk.npz"))["h"]).sum() * h * h), 1))


# ================================================= 절벽
def cliff():
    import cliff as CL
    CL.build(save, grid, cw, OUT, os.environ.get("TEXOUT", OUT))


# ================================================= 물
def brook(br, name, seg_of_t, extra=.42):
    """물길 하나. 색 = (흰 물살, 가장자리 투명도, 끝 투명도, 깊이)"""
    t = np.arange(0, br.t[-1] - .1, .25); x, z, w = br.at("x", t), br.at("z", t), br.at("w", t); dx, dz = np.gradient(x), np.gradient(z); q = np.hypot(dx, dz); rx, rz = -dz / q, dx / q; us = np.linspace(-1, 1, 9); f = br.at("bed", t); y = np.maximum.accumulate(f + br.water) + .0 * t
    lip = W.gauss(y, 1.2); y = np.maximum(y, lip * .5 + y * .5); W_ = (w + extra)[:, None] * us[None]; X = x[:, None] + rx[:, None] * W_; Z = z[:, None] + rz[:, None] * W_; Y = np.repeat(y[:, None], 9, 1); slope = np.clip(np.gradient(y, .25), 0, 4); fo = smooth(.12, .75, W.gauss(slope, 1.0)); fo = np.maximum(fo, .75 * W.gauss(np.interp(t + 1.2, t, fo), 2.0))
    Y = Y + .05 * fo[:, None] * np.sin(us * 7 + t[:, None] * 5)[...]; V = np.stack([X, Y, Z], -1); c = np.stack([np.repeat(fo[:, None], 9, 1), np.repeat((1 - np.abs(us) ** 3)[None], len(t), 0), np.repeat(smooth(0, 2, br.t[-1] - .1 - t)[:, None], 9, 1), np.full((len(t), 9), .35)], -1); sg = seg_of_t(t); n = 0
    for g in np.unique(sg):
        idx = np.where(sg == g)[0]
        for k, a in enumerate(range(idx[0], idx[-1] + 1, 200)):
            sl = slice(a, min(a + 201, idx[-1] + 2)); v = V[sl]; r_ = v.shape[0]
            if r_ < 2: continue
            I = grid(r_, 9); vv = v.reshape(-1, 3); N = normals(vv, I); N = N * np.sign(N[:, 1:2]); save(f"water_{name}{k}_{g:02d}", v=vv, n=N, uv=np.stack(np.broadcast_arrays(W_[sl] * .5, t[sl, None]), -1).reshape(-1, 2), c=c[sl].reshape(-1, 4), i=cw(vv, I, N)); n += len(I)
    print("물길", name, n)


def water():
    B, T = W.BROOK, W.TRICKLE; s = W.path_uv(B.x[::5], B.z[::5])[1]; brook(B, "brook", lambda t: np.clip(W.seg_of(np.interp(t, B.t[::5], np.maximum.accumulate(s))), 5, 7)); brook(T, "trickle", lambda t: np.full(len(t), 11), .16)
    # 작은 샘 웅덩이
    x0, z0, r0 = W.SPR2; a = np.linspace(0, 2 * np.pi, 33); q = np.linspace(0, 1, 7)[:, None]; r = r0 * (1.02 + .12 * np.sin(np.arctan2(np.sin(a), np.cos(a)) * 3)); y0 = float(T.bed[-1]) - .04; X = x0 + np.cos(a) * r * q; Z = z0 + np.sin(a) * r * q; dep = y0 - W.height(X, Z); V = np.stack([X, np.full_like(X, y0), Z], -1).reshape(-1, 3); N = np.tile([0., 1, 0], (len(V), 1))
    save("water_pool2_11", v=V, n=N, uv=V[:, [0, 2]] * .8, c=np.stack([np.zeros_like(dep), np.clip(dep / .06, 0, 1) * .35, np.ones_like(dep), np.clip(dep / .3, 0, 1)], -1).reshape(-1, 4), i=cw(V, grid(7, 33), N))


# ================================================= 나무로 만든 것
g = np.random.default_rng(2028)


def board(c, ax, ay, az, hx, hy, hz, row, off, shade):
    """판자 하나. ax 는 긴 방향, az 는 폭 방향"""
    P = lambda x, y, z: c + ax * hx * x + ay * hy * y + az * hz * z
    r0, r1 = (row + .06) / 8, (row + .94) / 8; u0, u1 = off, off + 2 * hx / 1.2; V, N, T, I = [], [], [], []
    def face(p, n, t): k = len(V); V.extend(p); N.extend([n] * 4); T.extend(t); I.extend([[k, k + 1, k + 2], [k, k + 2, k + 3]])
    face([P(-1, 1, -1), P(1, 1, -1), P(1, 1, 1), P(-1, 1, 1)], ay, [(u0, r0), (u1, r0), (u1, r1), (u0, r1)])
    for s in (-1, 1):
        face([P(-1, 1, s), P(1, 1, s), P(1, -1, s), P(-1, -1, s)], az * s, [(u0, r0), (u1, r0), (u1, r0 + .06), (u0, r0 + .06)])
        face([P(s, 1, -1), P(s, 1, 1), P(s, -1, 1), P(s, -1, -1)], ax * s, [(u0, r0), (u0, r1), (u0 + .02, r1), (u0 + .02, r0)])
    V = np.array(V); N = np.array(N); C = np.ones((len(V), 4)); C[:, :3] = shade; low = np.arange(len(V)) >= 4; C[low, :3] = np.asarray(shade) * .72; return dict(v=V, n=N, uv=np.array(T), c=C, i=cw(V, I, N))


def rod(a, b, r0, r1, sides=9, shade=.9, row=None, caps=True):
    """둥근 기둥"""
    a, b = np.asarray(a, float), np.asarray(b, float); d = unit(b - a); u = unit(np.cross(d, [0, 0, 1.] if abs(d[2]) < .9 else [1., 0, 0])); w = np.cross(d, u); th = np.linspace(0, 2 * np.pi, sides + 1); D = np.cos(th)[:, None] * u + np.sin(th)[:, None] * w; row = g.integers(8) if row is None else row; l = np.linalg.norm(b - a); tri = np.abs(((th / np.pi) % 2) - 1); o = g.random()
    V = np.concatenate([a + D * r0, b + D * r1]); N = np.concatenate([D, D]); T = np.concatenate([np.stack([np.full(sides + 1, o + e * l / 1.2), (row + .1 + .8 * tri) / 8], 1) for e in (0, 1)]); I = grid(2, sides + 1)
    if caps: k = len(V); V = np.concatenate([V, b + D * r1, b[None]]); N = np.concatenate([N, np.tile(d, (sides + 2, 1))]); T = np.concatenate([T, np.full((sides + 2, 2), [o, (row + .5) / 8])]); I = np.concatenate([I, [[k + j, k + j + 1, k + sides + 1] for j in range(sides)]])
    C = np.ones((len(V), 4)); C[:, :3] = shade; return dict(v=V, n=N, uv=T, c=C, i=cw(V, I, N))


def logs():
    """통나무 계단"""
    parts = {}
    for kind, S, Y in W.RUNS:
        if kind: continue
        for s, y in zip(S, Y):
            P, T, R = fr(s); hw = float(W.half(s)) + g.uniform(-.06, .16); rad = g.uniform(.066, .090); a = unit(R + T * g.normal(0, .025) + UP * g.normal(0, .010)); c = np.array([P[0], y + g.uniform(.004, .022) - rad, P[2]]) + R * g.normal(0, .05); m, k = 5, 10; th = np.linspace(0, 2 * np.pi, k + 1); f = unit(np.cross(a, UP)); u_ = np.cross(f, a); u_ = u_ * np.sign(u_[1]); t = np.linspace(-1, 1, m); ph = g.uniform(0, 6, 3)
            rr = rad * (1 + .05 * np.sin(t[:, None] * 3 + th[None] * 2 + ph[0]) + .035 * np.sin(t[:, None] * 7 + ph[1])) * (1 - .10 * (np.abs(t[:, None]) > .99)); d = np.sin(th)[:, None] * f + np.cos(th)[:, None] * u_; V = (c + (a * hw * t[:, None])[:, None] + d[None] * rr[..., None] + u_ * (.012 * np.sin(t * 2.2 + ph[2]))[:, None, None]).reshape(-1, 3); N = np.repeat(d[None], m, 0).reshape(-1, 3); row = g.integers(8); tri = np.abs(((th / np.pi + .5) % 2) - 1)
            uv = np.stack(np.broadcast_arrays(t[:, None] * hw / 1.2 + g.random(), ((row + .10 + .80 * tri) / 8)[None]), -1).reshape(-1, 2); I = grid(m, k + 1)
            for e, sg in ((0, -1), (m - 1, 1)): k0 = len(V); ring = V[e * (k + 1):(e + 1) * (k + 1)]; V = np.concatenate([V, ring, ring.mean(0)[None]]); N = np.concatenate([N, np.repeat((a * sg)[None], k + 2, 0)]); uv = np.concatenate([uv, np.repeat([[g.random(), (row + .5) / 8]], k + 2, 0)]); I = np.concatenate([I, [[k0 + j, k0 + j + 1, k0 + k + 1] for j in range(k)]])
            C = np.ones((len(V), 4)); C[:, :3] = g.uniform(.62, .95) * np.array([1, .95, .88]); C[:, :3] *= (.45 + .55 * smooth(-.4, .7, N[:, 1]))[:, None]; parts.setdefault((int(W.seg_of(s)), int(s // 60)), []).append(dict(v=V, n=N, uv=uv, c=C, i=cw(V, I, N)))
            for sd in (-1, 1):                       # 통나무를 붙드는 말뚝
                if g.random() < .7: q = c + R * sd * hw * g.uniform(.62, .9) - T * (rad + .028); parts[(int(W.seg_of(s)), int(s // 60))].append(rod(q - UP * .20, q + UP * g.uniform(.05, .10), .026, .024, 6, .75))
    for (sg, k), p in parts.items(): save(f"wood_l{k}_{sg:02d}", **merge(p))
    print("통나무", sum(len(v) for v in parts.values()))


def slab(c, a, f, u, hx, hy, hz, seed):
    """정으로 쪼갠 디딤돌. 위는 발에 닳아 평평하고, 모서리는 군데군데 이가 빠졌고, 옆은 거친 면으로 땅속까지 들어간다"""
    r = np.random.default_rng(seed); P = []
    for sx, sz in ((1, 1), (-1, 1), (-1, -1), (1, -1)):                   # 귀마다 비스듬히 깎인 정도가 다르다
        big = r.random() < .30; e = np.array([[sx * (hx - min(r.uniform(.10, .20) if big else r.uniform(.015, .07), hx * .7)), sz * hz], [sx * hx, sz * (hz - min(r.uniform(.06, .13) if big else r.uniform(.015, .05), hz * .6))]]); P += list(e if sx * sz < 0 else e[::-1])
    P = np.array(P) + r.normal(0, .006, (8, 2)); Q, chip = [], []
    for p, q in zip(P, np.roll(P, -1, 0)):                                 # 긴 변은 조금 꺾이고, 잘게 나눈 점마다 이가 빠진다
        l = np.linalg.norm(q - p); k = max(1, int(round(l / .15))); out = np.array([q[1] - p[1], p[0] - q[0]]) / max(l, 1e-6); b = r.normal(0, .014) if l > .35 else 0; t = np.arange(k) / k
        for w in t: Q.append(p + (q - p) * w + out * (b * np.sin(w * np.pi) + (r.normal(0, .005) if w else 0))); chip.append(r.uniform(.012, .030) if r.random() < .22 else r.uniform(0, .005))
    Q, chip = np.array(Q), np.array(chip); n = len(Q); d = np.roll(Q, -1, 0) - np.roll(Q, 1, 0); out = np.stack([d[:, 1], -d[:, 0]], 1); out /= np.linalg.norm(out, axis=1, keepdims=True); out *= np.sign((out * Q).sum(1))[:, None]; tl = r.normal(0, .009, 2); V = [[0, hy + r.normal(0, .002), 0]]
    for k, off, y in ((.62, 0, hy + r.normal(0, .0025, n)), (1, -.034 - chip * .5, hy + r.normal(0, .002, n)), (1, -.007 - chip * .7, hy - .006 - chip * .45), (1, r.normal(0, .003, n), hy - .024 - chip * 1.2), (1, .006 + r.normal(0, .008, n), hy - .095 + r.normal(0, .012, n)), (1, .004, np.full(n, -hy - .08))): q = Q * k + out * np.broadcast_to(off, n)[:, None]; V += np.stack([q[:, 0], y + tl[0] * q[:, 0] / hx + tl[1] * q[:, 1] / hz, q[:, 1]], 1).tolist()
    V = np.array(V); q = np.arange(n); q1 = (q + 1) % n; I = [np.stack([0 * q, 1 + q, 1 + q1], 1)]
    for w in range(5):
        x, z = 1 + w * n + q, 1 + w * n + q1; m = r.random(n) < .5; I += [np.where(m[:, None], np.stack([x, z, z + n], 1), np.stack([x, z, x + n], 1)), np.where(m[:, None], np.stack([x, z + n, x + n], 1), np.stack([z, z + n, x + n], 1))]
    I = np.concatenate(I); fn = np.cross(V[I[:, 1]] - V[I[:, 0]], V[I[:, 2]] - V[I[:, 0]]); m = (fn * (V[I].mean(1) - [0, -hy * .3, 0])).sum(1) < 0; I[m] = I[m][:, ::-1]; fn[m] *= -1; un = unit(fn); at = [[] for _ in V]
    for k, t in enumerate(I): [at[v].append(k) for v in t]
    N = np.array([[unit((fn[at[v]] * (un[at[v]] @ un[k] > .80)[:, None]).sum(0)) for v in t] for k, t in enumerate(I)]).reshape(-1, 3); key = np.concatenate([I.reshape(-1, 1), np.round(N * 24)], 1); _, first, inv = np.unique(key, axis=0, return_index=True, return_inverse=True); V, N, I = V[I.ravel()[first]], N[first], inv.reshape(-1, 3)      # 꺾인 모서리에서만 노멀을 나눈다
    M = np.stack([a, u, f], 1); C = np.ones((len(V), 4)); C[:, :3] = (np.clip(.62 + .38 * N[:, 1], .42, 1) * np.where(V[:, 1] < hy - .06, .82, 1) * r.uniform(.80, 1.08))[:, None]; C[:, 3] = r.random(); V = V @ M.T + c; N = unit(N @ M.T); return dict(v=V, n=N, uv=np.zeros((len(V), 2)), c=C, i=cw(V, I, N))


def stones():
    """돌 계단과 징검돌"""
    parts = {}
    for kind, S, Y in W.RUNS:
        if not kind: continue
        for s, y in zip(S, Y):
            P, T, R = fr(s); T = unit(T * [1, 0, 1]); hw = float(W.half(s)); n = g.choice([1, 2, 2, 3]); w = g.dirichlet(np.full(n, 6)) * 2 * (hw + .06); x = -hw - .06
            for i in range(n):
                q = np.array([P[0], y + g.uniform(-.012, .018), P[2]]) + R * (x + w[i] / 2) + T * (g.uniform(.10, .18)); a = g.normal(0, .09); R2, T2 = R * np.cos(a) + T * np.sin(a), T * np.cos(a) - R * np.sin(a); hy = g.uniform(.13, .17); up = unit(UP + R * g.normal(0, .025) + T * g.normal(0, .02)); parts.setdefault((int(W.seg_of(s)), int(s // 60)), []).append(slab(q - UP * hy, unit(R2 - up * (R2 @ up)), T2, up, w[i] / 2 * 1.04, hy, g.uniform(.21, .29), int(g.integers(1 << 30)))); x += w[i]
    # 계곡을 건너는 징검돌
    B = W.BROOK; s0 = 1189.; hop = np.arange(-3.0, 3.31, .62)
    for d in hop:
        P, T, R = fr(s0 + d); db, tb = B.d(P[0], P[2]); y = B.at("bed", tb) + B.water + .17 if db < 1.9 else W.height(P[0], P[2]) + .07; q = np.array([P[0], y + g.uniform(-.015, .02), P[2]]) + R * g.normal(0, .07); a = g.uniform(0, 3); parts.setdefault((6, 999), []).append(slab(q - UP * .26, np.array([np.cos(a), 0, np.sin(a)]), np.array([-np.sin(a), 0, np.cos(a)]), unit(UP + g.normal(0, .02, 3)), g.uniform(.27, .36), .26, g.uniform(.24, .31), int(g.integers(1 << 30))))
    for (sg, k), p in parts.items(): save(f"step{k}_{sg:02d}", **merge(p))
    print("디딤돌", sum(len(v) for v in parts.values()))


def deck():
    """절벽 옆의 나무 데크 계단: 디딤판, 옆 틀, 기둥, 밧줄 난간"""
    s0, s1 = W.DECK; parts, rope = [], []; y = lambda s: float(W.path_y(s)) + .20; posts = []; HW = .78; s = s0; i = 0; tops = []
    while s < s1:                                    # 디딤판
        sl = max((y(s + .5) - y(s - .5)), .02); run = np.clip(.165 / sl, .30, .60); P, T, R = fr(s); T = unit(T * [1, 0, 1]); yy = y(s); n = 2 if run > .40 else 1; w = (run + .03) / n
        for j in range(n): parts.append(board(np.array([P[0], yy - .02 + g.uniform(-.002, .002), P[2]]) + T * (w * (j + .5)), unit(R + T * g.normal(0, .004)), UP, T, HW + g.uniform(-.006, .006), .022, w / 2 - .005, g.integers(8), g.random(), np.ones(3) * g.uniform(.80, 1.08)))
        parts.append(board(np.array([P[0], yy - .105, P[2]]) + T * .012, R, UP, T, HW - .04, .062, .012, g.integers(8), g.random(), np.ones(3) * .62)); tops.append((s, yy)); s += run; i += 1
    tops = np.array(tops); ps = np.arange(s0, s1 + .1, 1.9)
    for a, b in zip(ps[:-1], ps[1:]):                # 옆 틀
        (P, T, R), (Q, _, R2) = fr(a), fr(b)
        for sd in (-1, 1):
            p = np.array([P[0], y(a) - .15, P[2]]) + R * sd * (HW + .025); q = np.array([Q[0], y(b) - .15, Q[2]]) + R2 * sd * (HW + .025); d = unit(q - p); up = unit(np.cross(np.cross(d, UP), d)); up *= np.sign(up[1]); parts.append(board((p + q) / 2, d, up, np.cross(d, up), np.linalg.norm(q - p) / 2 + .02, .10, .022, g.integers(8), g.random(), np.ones(3) * .78))
    for k, a in enumerate(ps):                       # 기둥과 밧줄
        P, T, R = fr(a)
        for sd in (-1, 1):
            b = np.array([P[0], 0, P[2]]) + R * sd * (HW + .10); gy = float(W.height(b[0], b[2])) - .3; h = y(a) + 1.02; b[1] = gy; t = b.copy(); t[1] = h; parts.append(rod(b, t, .050, .047, 9, .84)); posts.append((k, sd, t - UP * .10))
    for sd in (-1, 1):
        q = [p for k, s_, p in posts if s_ == sd]
        for lv in (0., -.40):
            for a, b in zip(q[:-1], q[1:]):
                f = np.linspace(0, 1, 7); pts = (a + UP * lv) + (b - a) * f[:, None] - UP * (.075 * np.sin(np.pi * f))[:, None]; r_ = .0135; L_ = np.linalg.norm(b - a)
                for c in range(6): m = rod(pts[c], pts[c + 1], r_, r_, 6, .95, caps=False); m["uv"] = np.stack([np.tile(np.linspace(0, 1, 7), 2), np.repeat([c / 6 * L_ * 9, (c + 1) / 6 * L_ * 9], 7)], 1); rope.append(m)
    m = merge(parts); seg = 8; save(f"wood_bdeck_{seg:02d}", **m); save(f"rope_deck_{seg:02d}", **merge(rope)); np.savez(os.path.join(OUT, "deckwalk.npz"), s=tops[:, 0], y=tops[:, 1]); print("데크", len(tops), "단", len(m["i"]))


def roots():
    """길을 가로지르는 나무뿌리 (소나무 숲과 전나무 숲)"""
    r = np.random.default_rng(31); parts = {}
    for a, b, n in ((W.S3 + 4, W.S4 - 10, 78), (W.S11 + 20, W.S12 - 6, 46), (W.S2 + 60, W.S2 + 95, 8), (W.S5 + 64, W.S5 + 90, 8)):
        for _ in range(n):
            s = r.uniform(a, b); hw = float(W.half(s)); sd = r.choice([-1, 1]); P, T, R = fr(s); T = unit(T * [1, 0, 1]); L_ = r.uniform(1.0, 2.9); m = 13; ang = r.normal(0, .55); p = P * [1, 0, 1] + R * sd * (hw + r.uniform(-.1, .7)); d = -R * sd * np.cos(ang) + T * np.sin(ang); pts = [p]
            for i in range(m - 1): h = r.normal(0, .26); d = unit(d * np.cos(h) + np.cross(UP, d) * np.sin(h)); pts.append(pts[-1] + d * L_ / (m - 1))
            pts = np.array(pts); u, s_ = W.path_uv(pts[:, 0], pts[:, 2]); on = np.abs(u) < W.half(s_); gy = np.where(on, W.tread(s_) - .02, W.height(pts[:, 0], pts[:, 2])); R0 = r.uniform(.022, .055); t = np.linspace(0, 1, m); rad = R0 * (1 - .75 * t) * (1 + .15 * np.sin(t * 17 + s)); pts[:, 1] = gy + rad * .25 + .022 * np.sin(t * r.uniform(6, 14) + r.uniform(0, 6)) - .06 * smooth(.85, 1, t) - .05 * smooth(.12, 0, t)
            tan = unit(np.gradient(pts, axis=0)); k = 7; th = np.linspace(0, 2 * np.pi, k + 1); f = unit(np.cross(tan, UP)); u_ = np.cross(f, tan); D = np.sin(th)[None, :, None] * f[:, None] + np.cos(th)[None, :, None] * u_[:, None]; V = (pts[:, None] + D * rad[:, None, None] * np.array([1, .85, 1])).reshape(-1, 3); N = D.reshape(-1, 3); uv = np.stack(np.broadcast_arrays(th[None] / 6.28, (t * L_ / 1.4)[:, None] + s), -1).reshape(-1, 2); C = np.ones((len(V), 4)); C[:, :3] = r.uniform(.75, 1.05); C[:, 3] = .7; parts.setdefault(int(W.seg_of(s)), []).append(dict(v=V, n=N, uv=uv, c=C, i=cw(V, grid(m, k + 1), N)))
    for sg, p in parts.items(): save(f"root_{sg:02d}", **merge(p))
    print("뿌리", sum(map(len, parts.values())))


if __name__ == "__main__":
    import time; from multiprocessing import Process
    os.makedirs(OUT, exist_ok=True)
    for f in os.listdir(OUT):
        if f.startswith(("rockface", "wood_", "step", "root_", "rope_", "water_")) and not (f.endswith("_01.npz") and not f.startswith("wood_l") or f == "water_lake.npz"): os.remove(os.path.join(OUT, f))      # 첫 칸의 것은 first.py 가 만든다
    ps = [Process(target=f) for f in (cave, cliff, water, logs, stones, deck, roots)]; [p.start() for p in ps]; [p.join() for p in ps]; print([p.exitcode for p in ps])
