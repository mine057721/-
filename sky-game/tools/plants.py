"""나무, 덤불, 풀, 바위, 낙엽의 모양을 만든다.

모양은 두 가지 조각으로 이루어진다.
 tube   : 굵은 줄기. 진짜 둥근 통.
 ribbon : 가는 가지와 풀잎. 띠 하나인데 셰이더가 항상 카메라 쪽으로 돌려서 둥글게 보인다.
"""
import numpy as np

UP = np.array([0., 1., 0.])


def unit(v):
    return v / (np.linalg.norm(v, axis=-1, keepdims=True) + 1e-12)


def around(axis, angle, azim):
    """axis 에서 angle 만큼 벌어지고 azim 만큼 돌린 방향"""
    axis = unit(axis)
    a = np.cross(axis, [0, 0, 1.] if abs(axis[2]) < .9 else [1., 0, 0]); a = unit(a); b = np.cross(axis, a)
    return axis * np.cos(angle) + (a * np.cos(azim) + b * np.sin(azim)) * np.sin(angle)


def walk(r, p, d, L, n, wander, lift):
    """조금씩 비틀거리며 뻗는 선"""
    pts = [p]; d = unit(d)
    for _ in range(n):
        d = unit(d + r.normal(0, wander, 3) + UP * lift)
        pts.append(pts[-1] + d * L / n)
    return np.array(pts)


def at(pts, t):
    x = t * (len(pts) - 1); i = min(int(x), len(pts) - 2); f = x - i
    return pts[i] * (1 - f) + pts[i + 1] * f, unit(pts[i + 1] - pts[i])


class Mesh:
    """tube 와 ribbon 과 카드(잎 그림판)를 모은다"""

    def __init__(self):
        self.t = {k: [] for k in ("v", "n", "uv", "c", "i")}; self.tn = 0
        self.r = {k: [] for k in ("v", "d", "uv", "c", "i")}; self.rn = 0
        self.k = {k: [] for k in ("v", "n", "uv", "c", "i")}; self.kn = 0

    def tube(self, pts, rad, sides, rep, shade=1.0, flare=None, r=None):
        m = len(pts); tan = unit(np.gradient(pts, axis=0))
        ref = np.cross(tan[0], [0, 0, 1.] if abs(tan[0][2]) < .9 else [1., 0, 0]); ref = unit(ref)
        a = np.linspace(0, 2 * np.pi, sides + 1)
        L = np.concatenate([[0], np.cumsum(np.linalg.norm(np.diff(pts, axis=0), axis=1))])
        V, N = [], []
        for j in range(m):
            ref = unit(ref - tan[j] * (ref @ tan[j])); b = np.cross(tan[j], ref)
            d = np.cos(a)[:, None] * ref + np.sin(a)[:, None] * b
            rr = np.full(sides + 1, rad[j])
            if flare is not None: rr = rr * flare(a, L[j])
            V.append(pts[j] + d * rr[:, None]); N.append(d)
        V = np.array(V); N = np.array(N)
        uv = np.stack(np.broadcast_arrays(a[None] / (2 * np.pi) * rep, L[:, None] / 1.4), -1)
        idx = np.arange(m * (sides + 1)).reshape(m, sides + 1) + self.tn
        q = [idx[:-1, :-1], idx[1:, :-1], idx[1:, 1:], idx[:-1, 1:]]
        self.t["i"].append(np.stack([q[0], q[1], q[2], q[0], q[2], q[3]], -1).reshape(-1, 3))
        self.t["v"].append(V.reshape(-1, 3)); self.t["n"].append(N.reshape(-1, 3)); self.t["uv"].append(uv.reshape(-1, 2))
        c = np.ones((m * (sides + 1), 4)); c[:, :3] = shade; c[:, 3] = np.repeat(np.clip(rad / .12, 0, 1), sides + 1)
        self.t["c"].append(c); self.tn += len(c)

    def ribbon(self, pts, w0, w1, color, color2=None, power=1.0):
        m = len(pts); tan = unit(np.gradient(pts, axis=0)); t = np.linspace(0, 1, m)
        w = w0 + (w1 - w0) * t ** power
        L = np.concatenate([[0], np.cumsum(np.linalg.norm(np.diff(pts, axis=0), axis=1))])
        c = np.asarray(color, float)[None] + (np.asarray(color if color2 is None else color2, float) - np.asarray(color, float))[None] * t[:, None]
        v = np.repeat(pts, 2, 0); d = np.zeros((2 * m, 4)); d[:, :3] = np.repeat(tan, 2, 0)
        d[0::2, 3] = -w; d[1::2, 3] = w
        uv = np.zeros((2 * m, 2)); uv[1::2, 0] = 1; uv[:, 1] = np.repeat(L, 2)
        i = np.arange(m - 1) * 2 + self.rn
        self.r["i"].append(np.concatenate([np.stack([i, i + 1, i + 3], 1), np.stack([i, i + 3, i + 2], 1)]))
        self.r["v"].append(v); self.r["d"].append(d); self.r["uv"].append(uv)
        cc = np.ones((2 * m, 4)); cc[:, :3] = np.repeat(c, 2, 0); self.r["c"].append(cc); self.rn += 2 * m

    def card(self, center, x, y, uvr, normal, color):
        """center 기준 가로 x, 세로 y 벡터로 펼친 그림판. uvr=(u0,v0,u1,v1)"""
        v = np.array([center - x - y, center + x - y, center + x + y, center - x + y])
        u0, v0, u1, v1 = uvr
        self.k["v"].append(v); self.k["n"].append(np.repeat(normal[None], 4, 0) if normal.ndim == 1 else normal)
        self.k["uv"].append(np.array([[u0, v1], [u1, v1], [u1, v0], [u0, v0]]))
        c = np.ones((4, 4)); c[:, :3] = color; self.k["c"].append(c)
        self.k["i"].append(np.array([[0, 1, 2], [0, 2, 3]]) + self.kn); self.kn += 4

    def pack(self):
        out = {}
        for tag, d in (("t", self.t), ("r", self.r), ("k", self.k)):
            if d["v"]:
                for k, x in d.items(): out[tag + "_" + k] = np.concatenate(x).astype("i4" if k == "i" else "f4")
        return out

    def tris(self):
        return tuple(sum(len(x) for x in d["i"]) for d in (self.t, self.r, self.k))


def flare(seed, r0):
    """뿌리목이 퍼지고 울퉁불퉁한 밑동"""
    g = np.random.default_rng(seed); ph = g.uniform(0, 6, 3); k = g.integers(3, 6)
    def f(a, h):
        e = np.exp(-h / .28)
        return 1 + e * (.42 + .30 * np.sin(a * k + ph[0]) + .12 * np.sin(a * (k + 3) + ph[1])) + .05 * np.sin(a * 2 + h * 3 + ph[2])
    return f


BARK_T = np.array([.135, .112, .092])      # 잔가지 색
BARK_S = np.array([.185, .158, .132])


def oak(seed, H=12.0, r0=.13, lod=0, fork=.5, lean=.06, dens=1.0):
    """잎 떨어진 참나무. lod 0 은 가까이서, 1 은 멀리서 볼 때."""
    r = np.random.default_rng(seed); M = Mesh()
    trunk = walk(r, np.array([0., -.25, 0.]), UP + np.array([r.normal(0, lean), 0, r.normal(0, lean)]), H * .93, 16, .055, .05)
    tt = np.linspace(0, 1, 17); rad = r0 * ((1 - tt) ** .85 * .93 + .07)
    M.tube(trunk, rad, 11 if lod == 0 else 5, 1 if r0 < .16 else 2, flare=flare(seed, r0) if lod == 0 else None)
    leaders = [(trunk, rad, .36)]
    for i in range(1 + (r.random() < .65)):
        t = fork + i * .12 + r.uniform(-.05, .05); p, d = at(trunk, t); R = r0 * ((1 - t) ** .85 * .93 + .07) * r.uniform(.62, .8)
        q = walk(r, p, around(d, r.uniform(.45, .7), r.uniform(0, 6.28)), H * (1 - t) * r.uniform(.8, .98), 9, .10, .13)
        rr = R * ((1 - np.linspace(0, 1, 10)) ** .8 * .9 + .1)
        M.tube(q, rr, 7 if lod == 0 else 4, 1); leaders.append((q, rr, .22))
    az = r.uniform(0, 6.28)
    for li, (path, prad, start) in enumerate(leaders):
        n = int((11 if path is trunk else 7) * dens)
        for i in range(n):
            r = np.random.default_rng((seed, li, i))
            t = start + (1 - start) * (i + r.random() * .7) / n; t = min(t, .985)
            p, d = at(path, t); az += 2.4; rel = (t - start) / (1 - start)
            L = H * r.uniform(.19, .28) * (1 - .62 * rel) * (1 if path is trunk else .8)
            q = walk(r, p, around(d, r.uniform(.75, 1.15) * (1 - .35 * rel), az), L, 6, .15, .10)
            R = min(np.interp(t, np.linspace(0, 1, len(prad)), prad) * .55, .012 + .011 * L)
            if lod == 0: M.tube(q, R * (1 - np.linspace(0, 1, 7) * .78), 5, 1)
            else: M.ribbon(q[::2], R * 1.0, R * .35, BARK_S)
            m = max(4, int(L / .235)); side = r.random() < .5
            for j in range(m):
                r = np.random.default_rng((seed, li, i, j))
                u = .22 + .78 * (j + r.random() * .5) / m; u = min(u, .99); pp, dd = at(q, u); side = not side
                l2 = L * r.uniform(.26, .42) * (1.15 - .7 * u) + .16
                s = around(dd, r.uniform(.6, 1.0), (0 if side else np.pi) + r.normal(0, .7))
                q2 = walk(r, pp, s, l2, 3, .20, .10); w2 = .0050 + .0035 * l2
                M.ribbon(q2 if lod == 0 else q2[[0, 3]], w2 * (1 if lod == 0 else 1.25), w2 * .45, BARK_S, BARK_T)
                k3 = max(2, int(l2 / .115))
                for k in range(k3):
                    if lod and k % 2: continue
                    r = np.random.default_rng((seed, li, i, j, k))
                    v = .25 + .75 * (k + r.random() * .6) / k3; v = min(v, .99); p3, d3 = at(q2, v)
                    l3 = r.uniform(.16, .46) * (1.1 - .4 * v)
                    q3 = walk(r, p3, around(d3, r.uniform(.5, 1.0), r.uniform(0, 6.28)), l3, 2, .22, .08)
                    M.ribbon(q3 if lod == 0 else q3[[0, 2]], .0030 * (1 if lod == 0 else 1.7), .0014 * (1 if lod == 0 else 1.7), BARK_T)
                    if lod == 0 and r.random() < .8:
                        p4, d4 = at(q3, r.uniform(.3, .8)); q4 = walk(r, p4, around(d4, r.uniform(.5, 1.), r.uniform(0, 6.28)), r.uniform(.09, .22), 1, .2, .05)
                        M.ribbon(q4, .0020, .0011, BARK_T)
    return M


# 솔잎 그림판(needles_a.png)에서 솔가지 네 개가 있는 자리 (u0,v0,u1,v1)
NEEDLE_UV = [tuple(c / 1024 for c in b) for b in ((76, 203, 451, 484), (624, 218, 969, 466), (70, 739, 473, 1000), (573, 735, 969, 997))]


def pine(seed, H=10.0, r0=.14, lod=0, bend=.20):
    """소나무. 줄기가 굽고 위쪽에만 층층이 잎이 달린다."""
    r = np.random.default_rng(seed); M = Mesh()
    n = 18; y = np.linspace(-.25, H * .96, n); t = np.linspace(0, 1, n); a = r.uniform(0, 6.28); b = a + r.uniform(1, 2.2)
    s1 = np.sin(t * np.pi * r.uniform(1.2, 1.9) + r.uniform(-.4, .4)) * bend * H * .28; s1 -= s1[0]
    s2 = np.sin(t * np.pi * r.uniform(2.0, 3.2)) * bend * H * .11
    trunk = np.stack([np.cos(a) * s1 + np.cos(b) * s2, y, np.sin(a) * s1 + np.sin(b) * s2], 1)
    rad = r0 * ((1 - t) ** .75 * .9 + .1)
    M.tube(trunk, rad, 11 if lod == 0 else 5, 1 if r0 < .16 else 2, flare=flare(seed + 50, r0) if lod == 0 else None)
    top = trunk[-1]; crown_c = at(trunk, .82)[0]
    az = r.uniform(0, 6.28)
    for i in range(4):                                   # 아래쪽 죽은 가지
        p, d = at(trunk, r.uniform(.3, .55)); q = walk(r, p, around(d, 1.45, r.uniform(0, 6.28)), r.uniform(.3, .9), 3, .12, -.02)
        M.ribbon(q, .011, .004, BARK_S * .8)
    nb = 19; tips = []
    for i in range(nb):
        r = np.random.default_rng((seed, i))
        k = i / (nb - 1); tt = .56 + .43 * k; p, d = at(trunk, tt); az += 2.4
        L = H * r.uniform(.17, .27) * (1 - .62 * k ** 1.6) * (.65 + .35 * min(1, k * 4))
        q = walk(r, p, around(d, r.uniform(1.25, 1.6) * (1 - .45 * k ** 2), az), L, 6, .13, .035)
        R = np.interp(tt, t, rad) * .42
        if lod == 0: M.tube(q, R * (1 - np.linspace(0, 1, 7) * .8), 5, 1)
        else: M.ribbon(q[::2], R, R * .3, np.array([.21, .125, .085]))
        m = max(4, int(L / .21))
        for j in range(m):
            u = .24 + .76 * (j + .5 * r.random()) / m; pp, dd = at(q, min(u, .99))
            l2 = r.uniform(.25, .62) * (1.2 - .5 * u)
            q2 = walk(r, pp, around(dd, r.uniform(.5, 1.05), (0 if j % 2 else np.pi) + r.normal(0, .5)), l2, 2, .15, .12)
            M.ribbon(q2, .0075, .004, np.array([.19, .115, .08])); tips += [(q2[2], unit(q2[2] - q2[1])), (q2[1] * .6 + q2[2] * .4, unit(q2[2] - q2[0])), (q2[1] * .7 + q2[0] * .3, unit(q2[1] - q2[0]))]
        tips.append((q[-1], unit(q[-1] - q[-2])))
    tips.append((top, UP))
    lo = min(p[1] for p, _ in tips); hi = max(p[1] for p, _ in tips)
    for ti, (p, d) in enumerate(tips):
        r = np.random.default_rng((seed, 99, ti))
        if lod and ti % 3: continue
        g = unit(unit(p - crown_c) * np.array([1, 1.2, 1]) + UP * .55)
        out = np.linalg.norm((p - crown_c) * np.array([1, 1.4, 1])) / (H * .26)
        c = np.array([1., 1., 1.]) * (.42 + .58 * np.clip(.55 * out + .55 * (p[1] - lo) / (hi - lo + .01), 0, 1)) * r.uniform(.82, 1.12)
        y_ = unit(d * .8 + UP * r.uniform(.45, .9)); s = r.uniform(.20, .29) * (1.45 if lod else 1)
        a0 = r.uniform(0, np.pi)
        for q in range(2):
            x_ = unit(np.cross(y_, around(UP, 1.57, a0 + q * 1.57))); cell = r.integers(4)
            e = NEEDLE_UV[cell]; k = (e[3] - e[1]) / (e[2] - e[0]); M.card(p + y_ * s * k * .55, x_ * s, y_ * s * k, e, g, c)
    return M


LEAF_UV = [(i % 4 / 4, i // 4 / 2, (i % 4 + 1) / 4, (i // 4 + 1) / 2) for i in range(8)]


def sapling(seed, H=3.6):
    """겨울에도 마른 잎을 달고 있는 어린 참나무"""
    r = np.random.default_rng(seed); M = Mesh(); bs, bt = BARK_S * 1.55, BARK_T * 1.7
    for s in range(r.integers(1, 3)):
        tr = walk(r, np.array([r.normal(0, .05) * s, -.1, r.normal(0, .05) * s]), UP + r.normal(0, .12, 3), H * r.uniform(.75, 1), 9, .09, .07)
        M.tube(tr, .020 * (1 - np.linspace(0, 1, 10) * .8), 5, 1); az = r.uniform(0, 6)
        for i in range(12):
            t = .25 + .74 * i / 12; p, d = at(tr, t); az += 2.4
            L = H * .27 * (1.05 - .6 * t); q = walk(r, p, around(d, r.uniform(.8, 1.15), az), L, 4, .14, .08); M.ribbon(q, .0065, .002, bs, bt)
            for j in range(7):
                u = .25 + .75 * j / 7; pp, dd = at(q, u); q2 = walk(r, pp, around(dd, .8, (0 if j % 2 else np.pi) + r.normal(0, .5)), L * .33, 2, .15, .05)
                M.ribbon(q2, .0030, .0013, bt)
                for e in range(2 if r.random() < .75 else 1):
                    c0, dl = at(q2, r.uniform(.4, 1)); x_ = unit(dl + r.normal(0, .5, 3) - UP * .5); y_ = unit(np.cross(x_, r.normal(0, 1, 3)))
                    sz = r.uniform(.038, .062); cell = [0, 2, 4, 7][r.integers(4)]; n = np.cross(x_, y_); n = n if n[1] > 0 else -n
                    M.card(c0 + x_ * sz, x_ * sz, y_ * sz, LEAF_UV[cell], unit(n + UP * .4), np.ones(3) * r.uniform(.7, 1.15) * np.array([1., .93, .85]))
    return M


def shrub(seed, H=1.5, stems=9):
    r = np.random.default_rng(seed); M = Mesh(); col = np.array([.32, .265, .215])
    for s in range(stems):
        a = r.uniform(0, 6.28); q = walk(r, np.array([np.cos(a) * .06, -.05, np.sin(a) * .06]), UP + np.array([np.cos(a), 0, np.sin(a)]) * r.uniform(.15, .6), H * r.uniform(.6, 1.05), 5, .13, .05)
        M.ribbon(q, .0062, .0022, col)
        for i in range(6):
            p, d = at(q, .3 + .69 * i / 6); q2 = walk(r, p, around(d, r.uniform(.5, .9), r.uniform(0, 6.28)), H * r.uniform(.14, .32), 3, .16, .08); M.ribbon(q2, .0030, .0014, col)
            for j in range(2):
                p3, d3 = at(q2, r.uniform(.3, .9)); M.ribbon(walk(r, p3, around(d3, .7, r.uniform(0, 6.28)), H * r.uniform(.06, .13), 1, .1, .05), .0021, .0012, col)
    return M


def grass(seed, n=30, L=.40, w=.0024, droop=1.0, plume=False):
    """마른 풀 한 포기. plume 이면 억새."""
    r = np.random.default_rng(seed); M = Mesh()
    for i in range(n):
        a = r.uniform(0, 6.28); o = np.array([np.cos(a), 0, np.sin(a)]); l = L * r.uniform(.55, 1.15); k = r.uniform(.15, .75)
        d = unit(UP + o * k); p = o * r.uniform(0, .05) * (1 + 2 * plume) + np.array([0, -.03, 0]); pts = [p]; m = 3
        for j in range(m):
            d = unit(d - UP * droop * r.uniform(.10, .30) * (j + .5) / m * 1.8 + o * .06); pts.append(pts[-1] + d * l / m)
        base = np.array([.430, .335, .190]) * r.uniform(.6, 1.15) * np.array([1, r.uniform(.92, 1.06), r.uniform(.8, 1.1)])
        M.ribbon(np.array(pts), w * r.uniform(.7, 1.2), .0006, base * .55, base * 1.15, 2.2)
    if plume:
        for i in range(5):
            a = r.uniform(0, 6.28); o = np.array([np.cos(a), 0, np.sin(a)]); q = walk(r, o * .04, UP + o * r.uniform(.05, .22), L * r.uniform(1.25, 1.6), 6, .03, 0)
            M.ribbon(q, .0026, .0014, (.30, .22, .13)); tip = q[-1]; dd = unit(q[-1] - q[-2])
            for j in range(9):
                p = tip - dd * r.uniform(0, .13); M.ribbon(walk(r, p, around(dd, r.uniform(.15, .5), r.uniform(0, 6.28)), r.uniform(.12, .20), 3, .05, -.10), .0030, .0010, (.46, .39, .31), (.55, .49, .42))
    return M


def branch(seed, L=1.3):
    """땅에 떨어진 가지"""
    r = np.random.default_rng(seed); M = Mesh(); col = np.array([.175, .145, .118])
    q = walk(r, np.array([-L / 2, .015, 0.]), np.array([1., 0, 0]), L, 6, .16, 0); q[:, 1] = .012 + np.abs(q[:, 1]) * .25; M.ribbon(q, .011, .004, col)
    for i in range(5):
        p, d = at(q, .2 + .75 * i / 5); a = (1 if i % 2 else -1) * r.uniform(.5, .9); d2 = np.array([d[0] * np.cos(a) - d[2] * np.sin(a), r.uniform(-.02, .16), d[0] * np.sin(a) + d[2] * np.cos(a)])
        q2 = walk(r, p, d2, L * r.uniform(.18, .42), 3, .16, 0); q2[:, 1] = np.maximum(q2[:, 1], .008); M.ribbon(q2, .0055, .002, col)
        for j in range(2): p3, d3 = at(q2, r.uniform(.3, .9)); q3 = walk(r, p3, around(d3, .7, r.uniform(0, 6)), L * r.uniform(.06, .14), 1, .1, 0); q3[:, 1] = np.maximum(q3[:, 1], .006); M.ribbon(q3, .003, .0015, col)
    return M


def deadfall(seed, L=5.5, R=.10):
    """쓰러진 나무"""
    r = np.random.default_rng(seed); M = Mesh(); q = walk(r, np.array([-L / 2, R * .55, 0.]), np.array([1., 0, 0]), L, 9, .035, 0); q[:, 1] = R * .55 + (q[:, 1] - q[:, 1].mean()) * .4
    M.tube(q, R * (1 - np.linspace(0, 1, 10) * .55), 9, 1, .8)
    for i in range(4):
        p, d = at(q, .35 + .6 * i / 4); s = walk(r, p, np.array([.5, r.uniform(.15, .8), r.choice([-1, 1]) * .8]), r.uniform(.3, 1.1), 3, .12, 0); M.ribbon(s, .020 * (1 - .12 * i), .006, BARK_S * .85)
    return M


# ---------------------------------------------------------------- 바위와 낙엽

def ico(sub):
    p = (1 + 5 ** .5) / 2
    v = [(-1, p, 0), (1, p, 0), (-1, -p, 0), (1, -p, 0), (0, -1, p), (0, 1, p), (0, -1, -p), (0, 1, -p), (p, 0, -1), (p, 0, 1), (-p, 0, -1), (-p, 0, 1)]
    f = [(0, 11, 5), (0, 5, 1), (0, 1, 7), (0, 7, 10), (0, 10, 11), (1, 5, 9), (5, 11, 4), (11, 10, 2), (10, 7, 6), (7, 1, 8), (3, 9, 4), (3, 4, 2), (3, 2, 6), (3, 6, 8), (3, 8, 9), (4, 9, 5), (2, 4, 11), (6, 2, 10), (8, 6, 7), (9, 8, 1)]
    v = [np.array(x) / np.linalg.norm(x) for x in v]
    for _ in range(sub):
        c = {}; g = []
        def mid(a, b):
            k = (min(a, b), max(a, b))
            if k not in c: m = v[a] + v[b]; v.append(m / np.linalg.norm(m)); c[k] = len(v) - 1
            return c[k]
        for a, b, d in f:
            x, y, z = mid(a, b), mid(b, d), mid(d, a); g += [(a, x, z), (b, y, x), (d, z, y), (x, y, z)]
        f = g
    return np.array(v), np.array(f)


def vnoise(p, seed):
    """부드러운 3차원 값 잡음"""
    r = np.random.default_rng(seed); T = r.random((32, 32, 32)) * 2 - 1
    i = np.floor(p).astype(int); f = p - i; f = f * f * (3 - 2 * f); o = 0
    for dx in (0, 1):
        for dy in (0, 1):
            for dz in (0, 1):
                w = np.where(dx, f[:, 0], 1 - f[:, 0]) * np.where(dy, f[:, 1], 1 - f[:, 1]) * np.where(dz, f[:, 2], 1 - f[:, 2])
                o = o + w * T[(i[:, 0] + dx) % 32, (i[:, 1] + dy) % 32, (i[:, 2] + dz) % 32]
    return o


def normals(v, f):
    n = np.zeros_like(v); a = np.cross(v[f[:, 1]] - v[f[:, 0]], v[f[:, 2]] - v[f[:, 0]])
    for k in range(3): np.add.at(n, f[:, k], a)
    return unit(n)


def rock(seed, sub=3, shape=(1, .72, .85), cuts=7, rough=.16):
    """화강암 덩어리: 둥근데 군데군데 쪼개진 면이 있다"""
    r = np.random.default_rng(seed); v, f = ico(sub); d = v.copy()
    rad = 1 + rough * vnoise(d * 1.6 + 7, seed) + rough * .45 * vnoise(d * 3.8 + 3, seed + 1)
    v = d * rad[:, None]
    for _ in range(cuts):
        n = unit(r.normal(0, 1, 3)); h = r.uniform(.62, .88); e = v @ n - h
        v = v - n * (np.maximum(e, 0) * .88)[:, None]
    v += d * (.050 * vnoise(d * 6 + 1, seed + 2) + .026 * vnoise(d * 13, seed + 3))[:, None]
    v *= np.array(shape)
    n = normals(v, f)
    ao = np.clip(.62 + .38 * (n[:, 1] * .6 + .5) + .5 * vnoise(d * 3.8 + 3, seed + 1) * .3, .3, 1.1)
    c = np.ones((len(v), 4)); c[:, :3] = ao[:, None]
    return dict(t_v=v.astype("f4"), t_n=n.astype("f4"), t_uv=np.zeros((len(v), 2), "f4"), t_c=c.astype("f4"), t_i=f.astype("i4"))


def leaf(seed):
    """바닥에 떨어진 잎 한 장. 살짝 말려 있다."""
    r = np.random.default_rng(seed); M = 3; g = np.linspace(-1, 1, M)
    X, Y = np.meshgrid(g, g, indexing="ij"); a, b, t = r.uniform(.02, .22), r.uniform(-.05, .16), r.uniform(-.15, .15)
    Z = a * Y ** 2 + b * X ** 2 + t * X * Y
    v = np.stack([X, Z, Y], -1).reshape(-1, 3) * .5
    i = np.arange(M * M).reshape(M, M); q = [i[:-1, :-1], i[1:, :-1], i[1:, 1:], i[:-1, 1:]]
    f = np.stack([q[0], q[2], q[1], q[0], q[3], q[2]], -1).reshape(-1, 3)
    n = normals(v, f); n = n * np.sign(n[:, 1:2])
    uv = np.stack([(X + 1) / 2, (Y + 1) / 2], -1).reshape(-1, 2)
    return dict(k_v=v.astype("f4"), k_n=n.astype("f4"), k_uv=uv.astype("f4"), k_c=np.ones((len(v), 4), "f4"), k_i=f.astype("i4"))


# ---------------------------------------------------------------- 쓰는 모양 목록

TREES = {
    "oak0": (oak, dict(seed=11, H=12.5, r0=.140)),
    "oak1": (oak, dict(seed=23, H=11.0, r0=.105, fork=.42)),
    "oak2": (oak, dict(seed=37, H=13.5, r0=.175, fork=.56)),
    "oak3": (oak, dict(seed=41, H=9.5, r0=.080, fork=.6, lean=.12, dens=.8)),
    "pine0": (pine, dict(seed=5, H=10.5, r0=.150, bend=.22)),
    "pine1": (pine, dict(seed=9, H=8.5, r0=.120, bend=.34)),
    "pine2": (pine, dict(seed=17, H=12.0, r0=.170, bend=.14)),
}
SMALL = {
    "sapling0": lambda: sapling(3), "sapling1": lambda: sapling(8, 2.6),
    "shrub0": lambda: shrub(1), "shrub1": lambda: shrub(2, 1.1, 7), "shrub2": lambda: shrub(3, 1.9, 6),
    "branch0": lambda: branch(1), "branch1": lambda: branch(4, .9), "deadfall0": lambda: deadfall(2), "deadfall1": lambda: deadfall(5, 4.2, .075),
    "grass0": lambda: grass(1), "grass1": lambda: grass(2, 22, .56, .0026, 1.2), "grass2": lambda: grass(3, 34, .26, .0021, .8),
    "reed0": lambda: grass(5, 24, .95, .0036, .8, True), "reed1": lambda: grass(6, 18, .80, .0034, .9, True),
}
ROCKS = {
    "rock0": lambda: rock(1, 3), "rock1": lambda: rock(2, 3, (1.15, .60, .9), 9), "rock2": lambda: rock(3, 3, (.9, .85, 1.0), 6, .2),
    "rockfar0": lambda: rock(1, 2), "rockfar1": lambda: rock(2, 2, (1.15, .60, .9), 9), "rockfar2": lambda: rock(3, 2, (.9, .85, 1.0), 6, .2),
    "stone0": lambda: rock(4, 2, (1, .55, .8), 4), "stone1": lambda: rock(5, 2, (1, .7, .75), 5), "stone2": lambda: rock(6, 2, (1.1, .45, .9), 4),
}
LEAVES = {"leaf0": lambda: leaf(1), "leaf1": lambda: leaf(4), "leaf2": lambda: leaf(9)}

if __name__ == "__main__":
    import sys, os
    out = sys.argv[1]; os.makedirs(out, exist_ok=True)
    for k, (fn, a) in TREES.items():
        for l in (0, 1):
            m = fn(lod=l, **a); np.savez(f"{out}/{k}_{l}.npz", **m.pack()); print(k, l, "tube/ribbon/card tris", m.tris())
    for k, fn in SMALL.items():
        m = fn(); np.savez(f"{out}/{k}.npz", **m.pack()); print(k, m.tris())
    for k, fn in {**ROCKS, **LEAVES}.items():
        d = fn(); np.savez(f"{out}/{k}.npz", **d); print(k, len(d.get("t_i", d.get("k_i"))))
