"""layout.py 의 산을 삼각형으로 만들고, 나무와 돌과 풀을 놓을 자리를 정한다.
실행: python build.py <출력 폴더>   (plants.py 를 먼저 돌려 둔 폴더)"""
import sys, os
import numpy as np
import layout as L
from layout import smooth, noise2
from plants import normals, unit

OUT = sys.argv[1]
g = np.random.default_rng(2027)


def save(name, **k):
    np.savez(os.path.join(OUT, name + ".npz"), **{a: np.asarray(b, "i4" if a.endswith("i") else "f4") for a, b in k.items()})


def quads(r, c, flip=False):
    i = np.arange(r * c).reshape(r, c); a, b, d, e = i[:-1, :-1], i[:-1, 1:], i[1:, 1:], i[1:, :-1]
    f = np.stack([a, b, d, a, d, e], -1).reshape(-1, 3)
    return f[:, ::-1] if flip else f


# ================================================= 길 표면
ST = L.steps(); S_B1 = float(L.z_to_s(L.BRIDGE[1])); S_B0 = float(ST[ST[:, 0] < L.z_to_s(L.BRIDGE[0]) + .5][-1, 0])     # 다리 시작과 끝
CW = L.HALF - L.BOARD_W                             # 가운데 통나무 계단의 반폭
UW = .98                                            # 다리 위쪽 산길의 반폭


def tread(s):
    """가운데 흙 계단의 높이"""
    i = np.clip(np.searchsorted(ST[:, 0], s, "right") - 1, 0, len(ST) - 2)
    a, b = ST[i], ST[i + 1]; q = np.clip((s - a[:, 0]) / (b[:, 0] - a[:, 0]), 0, 1); rise = np.minimum(b[:, 1] - a[:, 1], .4)
    y0 = a[:, 1] - .012; y1 = b[:, 1] - np.minimum(rise * .86 + .022, .15)
    gap = b[:, 0] - a[:, 0] > 2                      # 다리 구간
    return np.where(gap, L.path_y(L.s_to_z(s)) - .03, y0 + (y1 - y0) * q - .016 * np.sin(np.pi * q))


def surface(x, z):
    """발밑의 높이 (판자, 계단, 땅)"""
    y, u, s, ds, dl, t = L.height(x, z, True); py = L.path_y(L.s_to_z(s)); au = np.abs(u)
    low = s < S_B1; tr = tread(np.ravel(s)).reshape(s.shape)
    y = np.where(low & (au < L.HALF), py + .034, y)
    y = np.where((au < CW) & (s < S_B0), tr, y)
    y = np.where((au < UW) & (s >= S_B1), tr, y)
    return y, u, s


# ================================================= 땅
def terrain():
    U = [0.]
    while U[-1] < 20: U.append(U[-1] + (.38 if U[-1] < 4.5 else .47))
    rp = np.array(U); up = rp[:]; lf = -rp[1:][rp[1:] < 12.5][::-1]; near = np.concatenate([lf, rp])
    def out(a, end, k=1.18, m=3.0):
        r = [a]; d = .62
        while abs(r[-1]) < end: d = min(d * k, m); r.append(r[-1] + np.sign(a) * d)
        return np.array(r)
    fl = out(near[0], 86)[::-1]; fr = out(near[-1], 104)
    zs = np.arange(L.Z1, L.Z0 - .01, -.45); zs = zs[: (len(zs) - 1) // 4 * 4 + 1]
    n = 0
    CH = 60                                         # 세로로 60줄(27m)씩 자른다
    H = {}
    def patch(name, cols, step, zz, stitch=None):
        X = L.path_x(np.clip(zz, L.ZE, L.ZS))[:, None] + cols[None]; Z = np.repeat(zz[:, None], len(cols), 1)
        Y, u, s, ds, dl, t = L.height(X, Z, True)
        if stitch:                                  # 성긴 그물과 만나는 가장자리는 네 줄에 한 번씩만 꺾이게 해서 틈을 없앤다
            for c in stitch:
                k = np.arange(len(zz)); base = np.arange(0, len(zz), 4); Y[:, c] = np.interp(k, base, Y[base, c])
        V = np.stack([X, Y, Z], -1); F = quads(len(zz), len(cols), True)
        N = normals(V.reshape(-1, 3), F); N = N * np.sign(N[:, 1:2])
        au = np.abs(u); w = np.interp(t, L.st_t, L.st_w); wat = t < L.st_end + .4
        nz = noise2(X, Z, 1.7, 7) + .6 * noise2(X, Z, .6, 8)
        up_ = s > S_B1
        soil = smooth(L.HALF + .85, L.HALF + .0, au + .50 * nz) * .95
        soil = np.maximum(soil, smooth(.80, .62, N[:, 1].reshape(X.shape) + .05 * nz) * .75)          # 가파른 곳은 흙이 드러난다
        soil = np.maximum(soil, smooth(2.3, .7, dl + .5 * nz))                                        # 저수지 물가
        peb = np.where(wat, smooth(w + .95, w + .25, ds + .30 * nz), smooth(.6, .1, ds + .3 * nz) * .5)
        peb = np.maximum(peb, smooth(.9, .1, np.abs(dl - .5) + .5 * nz) * .55)
        wet = np.maximum(np.where(wat, smooth(w + .75, w + .15, ds), 0), smooth(.75, .1, dl))
        pd = L.pool_d(X, Z); peb = np.maximum(peb, smooth(.30, -.05, pd + .15 * nz)); wet = np.maximum(wet, smooth(.20, .02, pd)); td, _ = L.side_trail(X, Z); soil = np.maximum(soil, smooth(.95, .25, td + .35 * nz) * .85) * smooth(-.1, .3, pd)
        moss = np.where(wat, smooth(5.5, 1.0, ds), 0) * smooth(-.1, .7, noise2(X, Z, 2.6, 9) + .2) * .8
        C = np.stack([np.clip(soil, 0, 1), np.clip(peb, 0, 1), wet, moss], -1)
        for i, a in enumerate(range(0, len(zz) - 1, CH // step)):
            b = min(a + CH // step, len(zz) - 1); v = V[a:b + 1]
            keep = (v[..., 0].max(0) > L.X0 - 4) & (v[..., 0].min(0) < L.X1 + 4); c0, c1 = np.where(keep)[0][[0, -1]]
            sl = (slice(a, b + 1), slice(c0, c1 + 1)); sh = V[sl].shape
            H[f"terrain_{name}{i}"] = dict(v=V[sl].reshape(-1, 3), n=N.reshape(V.shape)[sl].reshape(-1, 3), c=C[sl].reshape(-1, 4), uv=V[sl][..., [0, 2]].reshape(-1, 2), i=quads(sh[0], sh[1], True))
    patch("m", near, 1, zs, (0, -1)); patch("l", fl, 4, zs[::4]); patch("r", fr, 4, zs[::4])
    tri = 0
    for k, m in H.items(): save(k, **m); tri += len(m["i"])
    print("terrain", len(H), "chunks", tri, "tris")


# ================================================= 가운데 흙 계단, 통나무, 판자
def merge(parts):
    o = {k: [] for k in ("v", "n", "uv", "c", "i")}; n = 0
    for p in parts:
        for k in ("v", "n", "uv", "c"): o[k].append(p[k])
        o["i"].append(p["i"] + n); n += len(p["v"])
    return {k: np.concatenate(v) for k, v in o.items()}


def soil_strip():
    out = {}
    for tag, a, b, hw in (("a", 0, S_B0 + .05, CW + .03), ("b", S_B1 - .2, 1e9, UW + .30)):
        idx = np.where((ST[:-1, 0] >= (a or -999)) & (ST[1:, 0] <= b))[0]; ss = []
        for i in idx: ss += list(ST[i, 0] + (ST[i + 1, 0] - ST[i, 0]) * np.array([.0, .12, .4, .7, .985]))
        ss = np.array(ss); us = np.linspace(-hw, hw, 9 if tag == "a" else 13)
        P, T, R = L.frame(ss); X = P[:, None, 0] + R[:, None, 0] * us; Z = P[:, None, 2] + R[:, None, 2] * us
        Y = tread(ss)[:, None] + .016 * noise2(X, Z, .42, 11) + .008 * noise2(X, Z, .16, 12)
        if tag == "b":
            t = smooth(UW - .12, UW + .28, np.abs(us))[None]; Y = Y * (1 - t) + (L.height(X, Z) - .03) * t
        nz = noise2(X, Z, .8, 13) + .7 * noise2(X, Z, .3, 14); e = np.abs(us)[None] / hw
        soil = np.clip(1.02 - .55 * smooth(.35, 1.0, nz * .5 + .45 * e ** 3 + .28), .0, 1)
        C = np.stack([soil, np.zeros_like(soil), np.zeros_like(soil), np.zeros_like(soil)], -1)
        V = np.stack([X, Y, Z], -1)
        for c, k in enumerate(range(0, len(ss) - 1, 200)):
            sl = slice(k, min(k + 201, len(ss))); v = V[sl]; f = quads(v.shape[0], v.shape[1], False)
            nn = normals(v.reshape(-1, 3), f)
            if nn[:, 1].mean() < 0: f = f[:, ::-1]; nn = -nn
            m = dict(v=v.reshape(-1, 3), n=nn, c=C[sl].reshape(-1, 4), uv=v[..., [0, 2]].reshape(-1, 2), i=f)
            save(f"terrain_s{tag}{c}", **m); out[f"{tag}{c}"] = len(f)
    print("soil strip", sum(out.values()), "tris")


def board(c, ax, ay, az, hx, hy, hz, row, off, shade):
    """판자 하나. ax 는 긴 방향, az 는 폭 방향"""
    P = lambda x, y, z: c + ax * hx * x + ay * hy * y + az * hz * z
    r0, r1 = (row + .06) / 8, (row + .94) / 8; u0, u1 = off, off + 2 * hx / 1.2; V, N, T, I = [], [], [], []
    def face(p, n, t): k = len(V); V.extend(p); N.extend([n] * 4); T.extend(t); I.extend([[k, k + 1, k + 2], [k, k + 2, k + 3]])
    face([P(-1, 1, -1), P(1, 1, -1), P(1, 1, 1), P(-1, 1, 1)], ay, [(u0, r0), (u1, r0), (u1, r1), (u0, r1)])
    for s in (-1, 1):
        face([P(-1, 1, s), P(1, 1, s), P(1, -1, s), P(-1, -1, s)][::s], az * s, [(u0, r0), (u1, r0), (u1, r0 + .02), (u0, r0 + .02)][::s])
        face([P(s, 1, -1), P(s, 1, 1), P(s, -1, 1), P(s, -1, -1)][::-s], ax * s, [(u0, r0), (u0, r1), (u0 + .02, r1), (u0 + .02, r0)][::-s])
    V = np.array(V); N = np.array(N); I = np.array(I)
    a = np.cross(V[I[:, 1]] - V[I[:, 0]], V[I[:, 2]] - V[I[:, 0]]); bad = (a * N[I[:, 0]]).sum(1) > 0      # Godot 은 시계 방향이 앞면
    I[bad] = I[bad][:, ::-1]
    C = np.ones((len(V), 4)); C[:, :3] = shade; low = np.arange(len(V)) >= 4; C[low, :3] = shade * .55
    return dict(v=V, n=N, uv=np.array(T), c=C, i=I)


def boards():
    parts = {}
    def add(s, m): parts.setdefault(int((s + 120) // 30), []).append(m)
    pitch = .205; s = L.z_to_s(92.0); n = 0
    while s < S_B1:
        P, T, R = L.frame(np.array([s])); P, T, R = P[0], T[0], R[0]; z = P[2]
        sl = float(L.path_y(L.s_to_z(s + .4)) - L.path_y(L.s_to_z(s - .4))) / .8; F = unit(T + np.array([0, sl, 0])); Up = unit(np.cross(R, F)); Up = Up if Up[1] > 0 else -Up
        bridge = s > S_B0
        for c, hw in (((0, L.HALF + .02),) if bridge else ((-(CW + L.BOARD_W / 2), L.BOARD_W / 2), (CW + L.BOARD_W / 2, L.BOARD_W / 2))):
            j = g.normal(0, 1, 5); a = unit(R + F * j[0] * .005 + Up * j[1] * .004); u_ = unit(Up + F * j[2] * .010); a = unit(a - u_ * (a @ u_)); f = np.cross(u_, a)
            shade = np.clip(1 + .10 * j[4], .72, 1.25) * np.ones(3) * np.array([1, 1 - .02 * g.random(), 1 - .05 * g.random()])
            add(s, board(P + R * (c + j[3] * .006) + Up * (.012 + g.uniform(-.002, .003)), a, u_, f, hw + g.uniform(-.008, .008), .022, pitch / 2 - .0055, g.integers(8), g.random(), shade)); n += 1
        s += pitch
    # 다리 받침
    P, T, R = L.frame(np.array([S_B0 - .3, S_B1 + .3])); a = P[0]; b = P[1]; F = unit(b - a); Rr = unit(np.cross(F, [0, 1, 0])); Up = np.cross(Rr, F)
    for off, y, hy, hz in ((-1.2, -.13, .11, .07), (0, -.13, .11, .07), (1.2, -.13, .11, .07), (-1.60, .085, .055, .055), (1.60, .085, .055, .055)):
        add((S_B0 + S_B1) / 2, board((a + b) / 2 + Rr * off + Up * y, F, Up, Rr, np.linalg.norm(b - a) / 2, hy, hz, g.integers(8), g.random(), np.ones(3) * .82))
    for k, p in parts.items(): save(f"wood_b{k}", **merge(p))
    print("boards", n)


def logs():
    parts = {}
    for i, (s, y) in enumerate(ST):
        up = s > S_B1; P, T, R = L.frame(np.array([s])); P, T, R = P[0], T[0], R[0]
        hw = (UW + g.uniform(-.10, .14)) if up else CW + .05; rad = g.uniform(.066, .084) * (1.12 if up else 1)
        a = unit(R + T * g.normal(0, .02) + np.array([0, g.normal(0, .008), 0])); c = P * np.array([1, 0, 1]) + np.array([0, y + g.uniform(.004, .022) - rad, 0]) + R * g.normal(0, .05 if up else .0)
        m, k = 5, 10; th = np.linspace(0, 2 * np.pi, k + 1); f = unit(np.cross(a, [0, 1, 0])); u_ = np.cross(f, a); u_ = u_ if u_[1] > 0 else -u_
        t = np.linspace(-1, 1, m); ph = g.uniform(0, 6, 3)
        rr = rad * (1 + .05 * np.sin(t[:, None] * 3 + th[None] * 2 + ph[0]) + .035 * np.sin(t[:, None] * 7 + ph[1])) * (1 - .10 * (np.abs(t[:, None]) > .99))
        d = np.sin(th)[:, None] * f + np.cos(th)[:, None] * u_; bend = .010 * np.sin(t * 2.2 + ph[2])
        V = c + (a * hw * t[:, None])[:, None] + d[None] * rr[..., None] + u_ * bend[:, None, None]; N = np.repeat(d[None], m, 0)
        row = g.integers(8); tri = np.abs(((th / np.pi + .5) % 2) - 1); tt = (row + .10 + .80 * tri) / 8
        uv = np.stack(np.broadcast_arrays((t[:, None] * hw / 1.2 + g.random()), tt[None]), -1).reshape(-1, 2); I = quads(m, k + 1)
        V = V.reshape(-1, 3); N = N.reshape(-1, 3); q = np.cross(V[I[:, 1]] - V[I[:, 0]], V[I[:, 2]] - V[I[:, 0]]); bad = (q * N[I[:, 0]]).sum(1) > 0; I[bad] = I[bad][:, ::-1]
        if up:                                      # 끝 단면
            for e, sg in ((0, -1), (m - 1, 1)):
                k0 = len(V); ring = V[e * (k + 1):(e + 1) * (k + 1)]; V = np.concatenate([V, ring, ring.mean(0)[None]]); N = np.concatenate([N, np.repeat((a * sg)[None], k + 2, 0)])
                uv = np.concatenate([uv, np.repeat([[g.random(), (row + .5) / 8]], k + 2, 0)]); J = np.array([[k0 + j, k0 + j + 1, k0 + k + 1] for j in range(k)])
                q = np.cross(V[J[:, 1]] - V[J[:, 0]], V[J[:, 2]] - V[J[:, 0]]) @ (a * sg); J[q > 0] = J[q > 0][:, ::-1]; I = np.concatenate([I, J])
        sh = g.uniform(.62, .95); C = np.ones((len(V), 4)); C[:, :3] = sh * np.array([1, .95, .88]); C[:, :3] *= (.45 + .55 * smooth(-.4, .7, N[:, 1]))[:, None]
        parts.setdefault(int((s + 120) // 30), []).append(dict(v=V, n=N, uv=uv, c=C, i=I))
    for k, p in parts.items(): save(f"wood_l{k}", **merge(p))
    print("logs", len(ST))


# ================================================= 물
def water():
    n = int(np.searchsorted(L.st_t, L.st_end - .9)); t = L.st_t[:n:1]; x, z, f, w = L.st_x[:n], L.st_z[:n], L.st_f[:n], L.st_w[:n]
    dx, dz = np.gradient(x), np.gradient(z); q = np.hypot(dx, dz); rx, rz = -dz / q, dx / q; us = np.linspace(-1, 1, 7)
    y = np.maximum(f + .135 + .02 * np.sin(t * 2.1), -.002); k = smooth(L.st_end - 2.0, L.st_end - 1.25, t); y = np.maximum(y, y * (1 - k) + (L.POOL_Y - .004) * k)      # 샘에서 넘쳐 나오는 자리
    W = (w + .42)[:, None] * us[None]; X = x[:, None] + rx[:, None] * W; Z = z[:, None] + rz[:, None] * W; Y = np.repeat(y[:, None], 7, 1)
    slope = np.clip(np.gradient(f, .2), 0, 2); fo = smooth(.10, .55, L.gauss(slope, 1.0))
    V = np.stack([X, Y, Z], -1).reshape(-1, 3); I = quads(n, 7); N = normals(V, I)
    if N[:, 1].mean() < 0: N = -N
    q_ = np.cross(V[I[:, 1]] - V[I[:, 0]], V[I[:, 2]] - V[I[:, 0]])[:, 1]; I[q_ > 0] = I[q_ > 0][:, ::-1]
    C = np.stack([np.repeat(fo[:, None], 7, 1), np.repeat((1 - np.abs(us) ** 3)[None], n, 0), np.repeat(smooth(0, 5, t)[:, None], 7, 1), np.zeros((n, 7))], -1).reshape(-1, 4)
    save("water_stream", v=V, n=N, uv=np.stack(np.broadcast_arrays((W * .5), t[:, None]), -1).reshape(-1, 2), c=C, i=I)
    # 샘 웅덩이
    a = np.linspace(0, 2 * np.pi, 33); q = np.linspace(0, 1, 9)[:, None]; r = np.array([np.interp(.14, L.pool_d(L.POOL[0] + np.cos(b) * (e := np.linspace(.4, 2.2, 90)), L.POOL[1] + np.sin(b) * e), e) for b in a])
    X = L.POOL[0] + np.cos(a) * r * q; Z = L.POOL[1] + np.sin(a) * r * q; dep = L.POOL_Y - L.height(X, Z); V = np.stack([X, np.full_like(X, L.POOL_Y), Z], -1).reshape(-1, 3); F = quads(9, 33)
    F[np.cross(V[F[:, 1]] - V[F[:, 0]], V[F[:, 2]] - V[F[:, 0]])[:, 1] > 0] = F[np.cross(V[F[:, 1]] - V[F[:, 0]], V[F[:, 2]] - V[F[:, 0]])[:, 1] > 0][:, ::-1]
    save("water_pool", v=V, n=np.tile([0, 1, 0], (len(V), 1)), uv=V[:, [0, 2]] * .8, c=np.stack([np.zeros_like(dep), np.clip(dep / .10, 0, 1) * .35, np.ones_like(dep), np.clip(dep / .36, 0, 1)], -1).reshape(-1, 4), i=F)
    bx = np.arange(4, 53.1, 1.0); bz = np.arange(29, -54.1, -1.0); X, Z = np.meshgrid(bx, bz); dep = np.clip(-L.height(X, Z), -1, 3)
    V = np.stack([X, np.zeros_like(X), Z], -1).reshape(-1, 3); F = quads(len(bz), len(bx), True)
    ok = (dep.reshape(-1)[F] > -.35).any(1); F = F[ok]; q_ = np.cross(V[F[:, 1]] - V[F[:, 0]], V[F[:, 2]] - V[F[:, 0]])[:, 1]; F[q_ > 0] = F[q_ > 0][:, ::-1]
    C = np.stack([np.clip(dep / 2.5, 0, 1), np.clip(dep / .25 * .5 + .5, 0, 1), np.zeros_like(dep), np.ones_like(dep)], -1).reshape(-1, 4)
    save("water_lake", v=V, n=np.tile([0, 1, 0], (len(V), 1)), uv=V[:, [0, 2]], c=C, i=F); print("water ok")


def mirror_ground():
    """저수지에 비칠 때만 쓰는 성긴 땅"""
    x = np.arange(-14, 101, 2.0); z = np.arange(40, -82, -2.0); X, Z = np.meshgrid(x, z); Y = L.height(X, Z)
    V = np.stack([X, Y, Z], -1).reshape(-1, 3); F = quads(len(z), len(x)); N = normals(V, F); N = N * np.sign(N[:, 1:2]); F = F[(V[F][:, :, 1] > -.3).any(1)]
    save("mirror_ground", v=V, n=N, uv=V[:, [0, 2]], c=np.ones((len(V), 4)) * .3, i=F)


# ================================================= 먼 산
def hills():
    a = np.linspace(0, 2 * np.pi, 145); r = np.concatenate([[52], 52 * 1.075 ** np.arange(1, 50)]); r = r[r < 1500]
    A, R = np.meshgrid(a, r); X = 10 + np.cos(A) * R * .95; Z = -97 + np.sin(A) * R * 1.5
    y, ds, dl, t = L._base(X, Z)
    cap = 74 + 26 * noise2(X, Z, 120, 20) + 14 * noise2(X, Z, 48, 21) + np.maximum(-Z - 200, 0) * .24 - np.maximum(Z - 40, 0) * .06
    k = 26; h = np.clip(.5 + .5 * (cap - y) / k, 0, 1); y = cap * (1 - h) + y * h - k * h * (1 - h)
    fr = smooth(260, 640, R); y = y * (1 - fr) + fr * (95 + 85 * noise2(X, Z, 330, 22) + 34 * noise2(X, Z, 120, 23) + np.clip(-Z - 200, 0, 700) * .20)
    y = y + smooth(60, 160, R) * (3.0 * noise2(X, Z, 26, 24))
    box = np.minimum(np.minimum(X - (L.X0 + 6), (L.X1 - 6) - X), np.minimum(Z - (L.Z0 + 8), (L.Z1 - 6) - Z)); y = y - smooth(-1, 9, box) * 16 - .5
    V = np.stack([X, y, Z], -1).reshape(-1, 3); F = quads(len(r), len(a)); N = normals(V, F)
    if N[:, 1].mean() < 0: N = -N
    q = np.cross(V[F[:, 1]] - V[F[:, 0]], V[F[:, 2]] - V[F[:, 0]])[:, 1]; F[q > 0] = F[q > 0][:, ::-1]
    F = F[(box.reshape(-1)[F] < 9).any(1)]
    pine = smooth(.1, .5, noise2(X, Z, 60, 25) + .5 * noise2(X, Z, 22, 26)); C = np.stack([pine, np.zeros_like(pine), np.zeros_like(pine), np.ones_like(pine)], -1).reshape(-1, 4)
    save("hills", v=V, n=N, uv=V[:, [0, 2]], c=C, i=F)
    from scipy.interpolate import LinearNDInterpolator
    global HILL_Y; m = (R < 420).ravel(); HILL_Y = LinearNDInterpolator(V[m][:, [0, 2]], V[m][:, 1]); print("hills", len(F))


# ================================================= 심기
def basis(yaw, scale, tilt=None):
    c, s = np.cos(yaw), np.sin(yaw); n = len(yaw); M = np.zeros((n, 3, 3)); M[:, 0, 0] = c; M[:, 0, 2] = s; M[:, 1, 1] = 1; M[:, 2, 0] = -s; M[:, 2, 2] = c
    if tilt is not None:                             # tilt: 위쪽 방향
        up = unit(tilt); x = unit(np.stack([c, np.zeros(n), -s], 1)); x = unit(x - up * (x * up).sum(1, keepdims=True)); z = np.cross(x, up); M = np.stack([x, up, z], -1)
    return M * np.broadcast_to(np.asarray(scale, float).reshape(n, 1, -1), (n, 1, 1 if np.ndim(scale) == 1 else 3))


def inst(pos, M, custom):
    n = len(pos); o = np.zeros((n, 16)); o[:, :12] = np.concatenate([M, pos[:, :, None]], 2).reshape(n, 12); o[:, 12:] = custom; return o


def ground_normal(x, z, e=.4):
    hx = (L.height(x + e, z) - L.height(x - e, z)) / (2 * e); hz = (L.height(x, z + e) - L.height(x, z - e)) / (2 * e); return unit(np.stack([-hx, np.ones_like(hx), -hz], 1))


INST = {}


def plant():
    box = (L.X0, L.X1, L.Z0, L.Z1 - 2)
    def info(x, z):
        u, s = L.path_uv(x, z); ds, f, t = L.stream_d(x, z); dl = L.lake_d(x, z); return u, s, np.where(t < L.st_end, ds, 9), dl
    # ---- 큰 나무
    def ok(x, z):
        u, s, ds, dl = info(x, z); au = np.abs(u); k = (au > L.HALF + .95) & (ds > 1.7) & (dl > 1.1)
        thin = 1 - .55 * smooth(14, 5, dl) * (u > 0)                                                 # 저수지 쪽은 조금 성기게 해서 물이 보이게
        return k * thin
    P = L.poisson(62000, lambda x, z: 1.95 + .95 * smooth(-.6, .8, noise2(x, z, 13, 30)) + .7 * smooth(20, 60, np.abs(x - L.path_x(np.clip(z, L.ZE, L.ZS)))), box, ok, 5)
    x, z = P.T; u, s, ds, dl = info(x, z); n = len(x); r = np.random.default_rng(6)
    pp = .10 + .62 * smooth(.12, .55, noise2(x, z, 30, 31) + .35 * noise2(x, z, 11, 32)) + .10 * smooth(-140, -200, z); pp = np.where(ds < 3, .03, pp)
    pine = r.random(n) < pp; kind = np.where(pine, 4 + r.choice(3, n, p=[.4, .33, .27]), r.choice(4, n, p=[.30, .28, .17, .25]))
    sc = np.where(r.random(n) < .28, r.uniform(.50, .78, n), r.uniform(.80, 1.20, n)); y = np.minimum(L.height(x, z), np.minimum(L.height(x + .2, z), np.minimum(L.height(x - .2, z), np.minimum(L.height(x, z + .2), L.height(x, z - .2))))) + .03
    down = ground_normal(x, z, 1.0); tilt = np.stack([down[:, 0] * .10 + r.normal(0, .025, n), np.ones(n), down[:, 2] * .10 + r.normal(0, .025, n)], 1)
    T = inst(np.stack([x, y, z], 1), basis(r.uniform(0, 6.28, n), sc, tilt), np.stack([r.random(n), r.uniform(.82, 1.15, n), kind, np.abs(u)], 1))
    INST["trees"] = T; print("trees", n, "pine", int(pine.sum()), "near path(<12m)", int((np.abs(u) < 12).sum()))
    TP = np.stack([x, z], 1)
    # ---- 먼 산비탈의 나무 (그림 나무만)
    m = 13500; rr = r.uniform(0, 1, m) ** 1.15 * 260; a = r.uniform(0, 6.28, m); fx = 10 + np.cos(a) * (70 + rr); fz = -97 + np.sin(a) * (100 + rr * 1.1); y0 = HILL_Y(fx, fz)
    k = ((fx < L.X0 + 1) | (fx > L.X1 - 1) | (fz < L.Z0 + 1) | (fz > L.Z1 - 3)) & np.isfinite(y0); fx, fz, y0 = fx[k], fz[k], y0[k]; m = len(fx)
    pn = r.random(m) < .12 + .6 * smooth(.1, .5, noise2(fx, fz, 60, 25) + .5 * noise2(fx, fz, 22, 26))
    INST["far_trees"] = inst(np.stack([fx, y0 - .3, fz], 1), basis(np.zeros(m), r.uniform(.9, 1.35, m)), np.stack([r.random(m), r.uniform(.8, 1.15, m), np.where(pn, 4 + r.integers(0, 3, m), r.integers(0, 4, m)), np.full(m, 99.)], 1)); print("far trees", m)
    # ---- 어린 나무, 덤불
    def scatter(names, cnt, rad, fn, seed, sc, lift=0.0, tint=(.85, 1.15), bx=box, tilt=.3):
        p = L.poisson(cnt, lambda x, z: np.full_like(x, rad), bx, fn, seed); x, z = p.T; q = np.random.default_rng(seed + 1); y = L.height(x, z) + lift; nn = ground_normal(x, z)
        up = nn * tilt + np.array([0, 1 - tilt, 0]); kk = q.integers(len(names), size=len(x)); M = basis(q.uniform(0, 6.28, len(x)), q.uniform(*sc, len(x)), up); c = np.stack([q.random(len(x)), q.uniform(*tint, len(x)), np.zeros(len(x)), np.zeros(len(x))], 1)
        for i, nme in enumerate(names):
            m = kk == i
            if m.any(): INST[nme] = np.concatenate([INST[nme], inst(np.stack([x, y, z], 1)[m], M[m], c[m])]) if nme in INST else inst(np.stack([x, y, z], 1)[m], M[m], c[m])
        return p
    bn = (-34, 50, -226, 70)
    def under(dens, lo, hi, scale, off):
        def f(x, z):
            u, s, ds, dl = info(x, z); au = np.abs(u); return ((au > lo) & (ds > 1.0) & (dl > .9)) * smooth(hi, hi * .6, au) * smooth(-.15, .55, noise2(x, z, scale, off)) * dens
        return f
    a1 = scatter(["sapling0", "sapling1"], 9000, 1.8, under(.65, L.HALF + .9, 26, 9, 40), 50, (.75, 1.2))
    a2 = scatter(["shrub0", "shrub1", "shrub2"], 20000, .95, under(.7, L.HALF + .55, 24, 6, 41), 52, (.7, 1.25))
    # ---- 풀: 길가, 도랑, 물가
    def fg(x, z):
        u, s, ds, dl = info(x, z); au = np.abs(u); nn = noise2(x, z, 4.2, 42); e = smooth(L.HALF + .12, L.HALF + .45, au) * smooth(4.6, 2.0, au + 1.1 * nn)
        d = .5 * smooth(3, 14, s) * smooth(66, 52, s) * np.exp(-((u - 3.2) / 1.1) ** 2) * smooth(-.2, .5, nn); return np.clip(.75 * e * smooth(-.35, .4, nn) + .9 * d + .55 * smooth(3.0, 1.2, ds) * (ds > .75) + .8 * smooth(5, 1, dl) * (dl > .3) + .05 * smooth(-.1, .6, nn), 0, 1) * (au > L.HALF + .12)
    a3 = scatter(["grass0", "grass1", "grass2"], 52000, .24, fg, 54, (.65, 1.25), bx=(-26, 50, -226, 62))
    def fr(x, z): dl = L.lake_d(x, z); return ((dl > -.55) & (dl < 1.7)) * smooth(-.25, .35, noise2(x, z, 7, 43)) * (np.abs(L.path_uv(x, z)[0]) > 2.4)
    a4 = scatter(["reed0", "reed1"], 9000, .42, fr, 56, (.75, 1.35), bx=(4, 53, -56, 28), tilt=0)
    a5 = scatter(["branch0", "branch1"], 5000, 1.3, lambda x, z: (lambda I: (np.abs(I[0]) > L.HALF + .5) * (I[2] > .9) * (I[3] > .3) * smooth(20, 9, np.abs(I[0])) * .5)(info(x, z)), 58, (.7, 1.3), tilt=1.0, lift=.01)
    def fd(x, z):                                    # 쓰러진 나무는 큰 나무에 걸치지 않는 자리에
        from scipy.spatial import cKDTree
        u, s, ds, dl = info(x, z); d, _ = cKDTree(TP).query(np.stack([x, z], 1)); return ((np.abs(u) > 5.2) & (np.abs(u) < 17) & (ds > 2.2) & (dl > 2) & (d > .9)) * .05
    a6 = scatter(["deadfall0", "deadfall1"], 5000, 9.0, fd, 60, (.85, 1.2), tilt=1.0); print("branches", len(a5), "deadfall", len(a6))
    print("saplings", len(a1), "shrubs", len(a2), "grass", len(a3), "reeds", len(a4))
    # ---- 돌
    q = np.random.default_rng(70); R = {k: [] for k in ("rock0", "rock1", "rock2", "stone0", "stone1", "stone2")}
    def stone(name, x, z, size, sink=.35, tint=1.0, wet=0., flat=1.):
        x = np.atleast_1d(x); z = np.atleast_1d(z); n = len(x); size = np.broadcast_to(size, n).astype(float); th = np.arange(6) * np.pi / 3; ring = L.height(x[:, None] + np.cos(th) * size[:, None] * .8, z[:, None] + np.sin(th) * size[:, None] * .8).min(1); y = .35 * L.height(x, z) + .65 * ring + size * (.55 - sink * 1.2) * .6; up = ground_normal(x, z) * .5 + np.array([0, .5, 0]) + q.normal(0, .16, (n, 3))
        sc = size[:, None] * q.uniform(.82, 1.2, (n, 3)) * np.array([1, flat, 1]); R[name].append(inst(np.stack([x, y, z], 1), basis(q.uniform(0, 6.28, n), sc, up), np.stack([q.random(n), np.full(n, tint) * q.uniform(.85, 1.12, n), np.broadcast_to(wet, n), np.zeros(n)], 1)))
    t = np.arange(1.5, L.st_end + .5, .16); side = q.normal(0, 1, len(t)); w = np.interp(t, L.st_t, L.st_w); nx, nz = -np.interp(t, L.st_t, L._sdz), np.interp(t, L.st_t, L._sdx)
    off = np.sign(side) * (w * q.uniform(.35, 1.0, len(t)) + np.abs(side) * .55); sx, sz = np.interp(t, L.st_t, L.st_x) + nx * off, np.interp(t, L.st_t, L.st_z) + nz * off
    au = np.abs(L.path_uv(sx, sz)[0]); m = (au > L.HALF + .25) | (q.random(len(t)) < .5); size = .09 + .26 * q.random(len(t)) ** 2.2
    for i in range(3): k = m & (q.integers(3, size=len(t)) == i); stone(f"stone{i}", sx[k], sz[k], size[k], .4, wet=smooth(w[k] + .35, w[k], np.abs(off[k])))
    t = np.arange(4, L.st_end, 1.55) + q.uniform(-.6, .6, len(np.arange(4, L.st_end, 1.55))); sd = q.choice([-1, 1], len(t)); w = np.interp(t, L.st_t, L.st_w); off = sd * (w + q.uniform(.05, 1.0, len(t)))
    sx, sz = np.interp(t, L.st_t, L.st_x) - np.interp(t, L.st_t, L._sdz) * off, np.interp(t, L.st_t, L.st_z) + np.interp(t, L.st_t, L._sdx) * off; au = np.abs(L.path_uv(sx, sz)[0]); m = au > L.HALF + .75; size = q.uniform(.28, .72, len(t))
    for i in range(3): k = m & (q.integers(3, size=len(t)) == i); stone(f"rock{i}", sx[k], sz[k], size[k], .5)
    # 샘: 바위 틈에서 물이 나온다
    cx, cz = L.SPRING; for_ = [(-.95, -1.05, .95, 1), (.55, -1.45, 1.15, 0), (1.25, -.25, .62, 2), (-1.35, .35, .60, 2), (-.15, -2.1, 1.3, 1), (1.1, .75, .36, 0), (-1.0, 1.35, .40, 1)]
    for a, b, sz_, i in for_: stone(f"rock{i}", cx + a, cz + b, sz_, .42)
    # 비탈의 바위 무더기
    p = L.poisson(900, lambda x, z: np.full_like(x, 5.0), (-38, 60, -226, 80), lambda x, z: (lambda I: ((np.abs(I[0]) > L.HALF + 1.5) & (I[3] > 1.5) & (I[2] > 2)) * smooth(.15, .6, noise2(x, z, 19, 45)))(info(x, z)), 72)
    for px, pz in p:
        m = q.integers(1, 4); ox, oz = px + q.normal(0, .9, m), pz + q.normal(0, .9, m); si = q.uniform(.35, 1.25, m); si[1:] *= .6
        for a, b, c in zip(ox, oz, si):
            if np.abs(L.path_uv(np.array([a]), np.array([b]))[0][0]) > L.HALF + .4 + c: stone(f"rock{q.integers(3)}", a, b, c, .5)
    # 위쪽 산길 가장자리의 돌, 길가 잔돌
    s_ = np.arange(S_B1 + 1, L.z_to_s(-222), .42); s_ = s_ + q.uniform(-.2, .2, len(s_)); sg = q.choice([-1, 1], len(s_)); F, T_, Rr = L.frame(s_); o = sg * (UW + q.uniform(.06, .5, len(s_))); sx, sz = F[:, 0] + Rr[:, 0] * o, F[:, 2] + Rr[:, 2] * o; size = .07 + .17 * q.random(len(s_)) ** 1.8
    for i in range(3): k = q.integers(3, size=len(s_)) == i; stone(f"stone{i}", sx[k], sz[k], size[k], .45)
    s_ = q.uniform(-50, S_B0, 250); sg = q.choice([-1, 1], 250); F, T_, Rr = L.frame(s_); o = sg * (L.HALF + q.uniform(.1, 1.6, 250)); sx, sz = F[:, 0] + Rr[:, 0] * o, F[:, 2] + Rr[:, 2] * o; size = .035 + .10 * q.random(250) ** 2.5
    for i in range(3): k = q.integers(3, size=250) == i; stone(f"stone{i}", sx[k], sz[k], size[k], .45)
    # 샘 둘레: 물을 가리는 돌은 치우고, 가장자리에 돌을 두른다
    for k, v in R.items(): v = np.concatenate(v); d = L.pool_d(v[:, 3], v[:, 11]); R[k] = [v[~((d < (.10 if k[0] == "s" else .75)) & ((k[0] == "s") | (v[:, 3] > L.POOL[0] + .55)) & (v[:, 11] > L.POOL[1] - 1.2))]]
    q = np.random.default_rng(90); a = np.arange(0, 2 * np.pi, .21) + q.uniform(-.05, .05, 30); d = L.POOL[2] * (1 + .10 * np.sin(a * 2 + .6) + .06 * np.sin(a * 5 + 2)) + q.uniform(.03, .16, 30); sx, sz = L.POOL[0] + np.cos(a) * d, L.POOL[1] + np.sin(a) * d; m = ~((L.stream_d(sx, sz)[0] < .30) & (sz > L.POOL[1])); size = q.uniform(.12, .24, 30)
    for i in range(3): k = m & (np.arange(30) % 3 == i); stone(f"stone{i}", sx[k], sz[k], size[k], .30, wet=.45)
    stone("stone1", [-12.28, -12.05, -11.55], [-165.72, -166.55, -165.95], [.33, .30, .27], .62, flat=.55)
    for k, v in R.items(): INST[k] = np.concatenate(v)
    print("rocks", {k: len(v) for k, v in INST.items() if k[:4] in ("rock", "ston")})
    # ---- 낙엽 낱장
    N = 28000; r = np.random.default_rng(80); s_ = r.uniform(-40, L.z_to_s(-222), N); mode = r.random(N) * .94 + .06
    o = np.where(mode < .42, r.choice([-1, 1], N) * (L.HALF + np.abs(r.normal(0, .55, N))), np.where(mode < .72, r.uniform(-CW, CW, N), r.uniform(-L.HALF, L.HALF, N))); o = np.where((mode > .42) & (mode < .55), np.sign(o) * (CW - np.abs(r.normal(0, .10, N))), o)
    up = s_ > S_B1; o = np.where(up & (np.abs(o) < UW * .8) & (r.random(N) < .3), o * 1.6, o)
    keep = (r.random(N) < .35 + .65 * smooth(-.4, .5, noise2(o + 50, s_, 1.6, 50))); s_, o = s_[keep], o[keep]; N = len(s_)
    F, T_, Rr = L.frame(s_); x, z = F[:, 0] + Rr[:, 0] * o, F[:, 2] + Rr[:, 2] * o; y, u, _ = surface(x, z); e = .05
    nn = unit(np.stack([-(surface(x + e, z)[0] - surface(x - e, z)[0]) / (2 * e), np.ones(N), -(surface(x, z + e)[0] - surface(x, z - e)[0]) / (2 * e)], 1).clip(-1, 1)); nn = unit(nn + r.normal(0, .09, (N, 3)))
    sc = r.uniform(.085, .165, N); fl = np.where(r.random(N) < .3, -1, 1); M = basis(r.uniform(0, 6.28, N), np.stack([sc, sc * fl, sc], 1), nn); kk = r.integers(3, size=N); C = np.stack([r.integers(0, 8, N), r.uniform(.65, 1.2, N), r.random(N), np.zeros(N)], 1)
    P3 = np.stack([x, y + np.where(fl < 0, .020, .009), z], 1)
    for i in range(3): INST[f"leaf{i}"] = inst(P3[kk == i], M[kk == i], C[kk == i])
    print("leaves", N)
    # 샘 앞을 튼다: 길에서 물이 바로 보이게
    A, B = np.array([-6.9, -164.4]), np.array(L.POOL[:2]); D = B - A
    for k, v in INST.items():
        if k[:4] in ("rock", "ston", "leaf", "far_"): continue
        p = v[:, [3, 11]]; h = np.clip((p - A) @ D / (D @ D), 0, 1); d = np.linalg.norm(p - A - D * h[:, None], axis=1); e = L.pool_d(p[:, 0], p[:, 1]); lim = {"tree": (.5 + 1.5 * h, 1.0), "sapl": (.6 + 2.0 * h, 1.7), "shru": (.5 + 1.8 * h, 1.2)}.get(k[:4], (0, .22)); INST[k] = v[(d > lim[0]) & (e > lim[1])]
    r = np.random.default_rng(91); a = r.uniform(0, 6.28, 16); d = np.sqrt(r.uniform(.05, .85, 16)); x, z = L.POOL[0] + np.cos(a) * d, L.POOL[1] + np.sin(a) * d * 1.0; sc = r.uniform(.08, .13, 16)      # 물에 뜬 낙엽
    INST["leaf0"] = np.concatenate([INST["leaf0"], inst(np.stack([x, np.full(16, L.POOL_Y + .012), z], 1), basis(r.uniform(0, 6.28, 16), sc, np.tile([0., 1, 0], (16, 1)) + r.normal(0, .03, (16, 3)) * [1, 0, 1]), np.stack([r.integers(0, 8, 16), r.uniform(.7, 1.1, 16), r.random(16), np.zeros(16)], 1))])
    np.savez(os.path.join(OUT, "instances.npz"), **{k: v.astype("f4") for k, v in INST.items()})


def walkmap():
    """걸어 다닐 때 쓰는 높이표 (0.25m 격자)"""
    x = np.arange(-32, 32.01, .25); z = np.arange(30, -226.01, -.25); X, Z = np.meshgrid(x, z); y, u, s, ds, dl, t = L.height(X, Z, True); py = L.path_y(L.s_to_z(s))
    k = smooth(L.HALF + .5, L.HALF - .1, np.abs(u)); y = y * (1 - k) + (py + .03) * k
    np.savez(os.path.join(OUT, "walk.npz"), h=y.astype("f4"), u=u.astype("f4"), dl=dl.astype("f4"), ds=np.minimum(np.where(t < L.st_end, ds - np.interp(t, L.st_t, L.st_w), 99), L.pool_d(X, Z)).astype("f4"), rect=np.array([-32, 30, .25, len(x), len(z)], "f4"))


if __name__ == "__main__":
    import time
    for f in (terrain, soil_strip, boards, logs, water, mirror_ground, hills, plant, walkmap):
        t = time.time(); f(); print(f"   {f.__name__} {time.time() - t:.1f}s", flush=True)
