"""나무, 덤불, 풀, 꽃, 바위, 낙엽의 모양을 만든다. 실행: python plants.py <출력 폴더>

모양은 세 가지 조각으로 이루어진다.
 tube   : 굵은 줄기. 진짜 둥근 통.
 ribbon : 가는 가지와 풀잎. 띠 하나인데 셰이더가 항상 카메라 쪽으로 돌려서 둥글게 보인다.
 card   : 잎과 꽃 그림판. k_b 는 붙은 자리에서부터의 벡터라서, 높은 곳의 나무는 셰이더가 잎을 덜 자란 크기로 줄인다.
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
        self.k = {k: [] for k in ("v", "n", "uv", "c", "i", "b")}; self.kn = 0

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

    def blade(self, pts, side, w, uvr, color, up=UP):
        """잎 한 장을 휘어진 띠로. pts 는 밑에서 끝까지, side 는 폭 방향, w 는 반폭"""
        m = len(pts); u0, v0, u1, v1 = uvr; side = unit(np.asarray(side, float)); t = np.linspace(0, 1, m); d = unit(np.gradient(pts, axis=0)); n = unit(np.cross(side, d)); n = n * np.where((n @ up)[:, None] < 0, -1, 1)
        V = np.stack([pts - side * w, pts + side * w], 1).reshape(-1, 3); self.k["v"].append(V); self.k["n"].append(np.repeat(n, 2, 0)); self.k["uv"].append(np.stack([np.tile([u0, u1], m), np.repeat(v1 + (v0 - v1) * t, 2)], 1)); c = np.ones((2 * m, 4)); c[:, :3] = color; self.k["c"].append(c); self.k["b"].append(V - pts[0])
        i = np.arange(m - 1) * 2 + self.kn; self.k["i"].append(np.concatenate([np.stack([i, i + 1, i + 3], 1), np.stack([i, i + 3, i + 2], 1)])); self.kn += 2 * m

    def card(self, center, x, y, uvr, normal, color, base=None):
        """center 기준 가로 x, 세로 y 벡터로 펼친 그림판. uvr=(u0,v0,u1,v1)"""
        v = np.array([center - x - y, center + x - y, center + x + y, center - x + y]); self.k["b"].append(v - (center - y if base is None else base))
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


def cells(nx, ny, pick, pad=.004): return [(i % nx / nx + pad, i // nx / ny + pad, (i % nx + 1) / nx - pad, (i // nx + 1) / ny - pad) for i in pick]
YOUNG = [(.02, .60, .47, .96), (.52, .57, .98, .96), (.03, .10, .47, .46), (.54, .12, .96, .46)]      # young_a.png: 참나무 둘, 잔잎, 붉은 어린잎 (아래 세로 여백은 뺀다)
BLOOM = cells(4, 4, range(16))


def cluster(M, r, p, d, s, uvs, crown, tone=1.0, spread=.9, flat=0.):
    """가지 끝 p 에 잎(꽃) 뭉치 한 장. 빛은 나무 전체의 둥근 모양을 따라 받는다"""
    uv = uvs[r.integers(len(uvs))]; k = (uv[3] - uv[1]) / (uv[2] - uv[0]); y_ = unit(unit(d) * .7 + UP * r.uniform(-.1, .75) + r.normal(0, .35, 3) * spread); x_ = unit(np.cross(y_, r.normal(0, 1, 3) + UP * flat)); g = unit(unit(p - crown) * np.array([1, 1.1, 1]) + UP * .5 + r.normal(0, .18, 3))
    c = np.ones(3) * tone * r.uniform(.82, 1.14); M.card(p + y_ * s * k * .82, x_ * s, y_ * s * k, uv, g, c, p)


def oak(seed, H=12.0, r0=.13, lod=0, fork=.5, lean=.06, dens=1.0, leaf=None, size=.23, first=.36, full=1.0):
    """참나무. lod 0 은 가까이서, 1 은 멀리서 볼 때. leaf 는 잎(꽃) 그림의 자리들."""
    r = np.random.default_rng(seed); M = Mesh()
    trunk = walk(r, np.array([0., -.25, 0.]), UP + np.array([r.normal(0, lean), 0, r.normal(0, lean)]), H * .93, 16, .055, .05)
    tt = np.linspace(0, 1, 17); rad = r0 * ((1 - tt) ** .85 * .93 + .07)
    M.tube(trunk, rad, 11 if lod == 0 else 5, 1 if r0 < .16 else 2, flare=flare(seed, r0) if lod == 0 else None)
    leaders = [(trunk, rad, first)]; crown = at(trunk, .68)[0]; top = trunk[-1][1]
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
                if leaf:
                    q_ = np.random.default_rng((seed, li, i, j, 77)); tone = .62 + .38 * np.clip((pp[1] - .35 * H) / (.6 * H), 0, 1); k3 = max(2, k3 * 2 // 3)
                    for n_, (v, e) in enumerate(((1.0, 1.0), (.55, .85), (.78, .9), (.30, .75))):
                        if q_.random() > full * (1, .85, .7, .5)[n_] or (lod and (n_ > 1 or (j + i + n_) % 2)): continue
                        c_, d_ = at(q2, min(v, .999)); cluster(M, q_, c_, d_, size * e * q_.uniform(.8, 1.2) * (1.55 if lod else 1), leaf, crown, tone)
                for k in range(k3):
                    if lod and (k % 2 or leaf): continue
                    r = np.random.default_rng((seed, li, i, j, k))
                    v = .25 + .75 * (k + r.random() * .6) / k3; v = min(v, .99); p3, d3 = at(q2, v)
                    l3 = r.uniform(.16, .46) * (1.1 - .4 * v)
                    q3 = walk(r, p3, around(d3, r.uniform(.5, 1.0), r.uniform(0, 6.28)), l3, 2, .22, .08)
                    M.ribbon(q3 if lod == 0 else q3[[0, 2]], .0030 * (1 if lod == 0 else 1.7), .0014 * (1 if lod == 0 else 1.7), BARK_T)
                    if leaf and lod == 0 and r.random() < .8 * full: cluster(M, r, q3[-1], q3[-1] - q3[-2], size * r.uniform(.7, 1.0), leaf, crown, tone)
                    if lod == 0 and not leaf and r.random() < .8:
                        p4, d4 = at(q3, r.uniform(.3, .8)); q4 = walk(r, p4, around(d4, r.uniform(.5, 1.), r.uniform(0, 6.28)), r.uniform(.09, .22), 1, .2, .05)
                        M.ribbon(q4, .0020, .0011, BARK_T)
    return M


# 솔잎 그림판(needles_a.png)에서 솔가지 네 개가 있는 자리 (u0,v0,u1,v1)
NEEDLE_UV = [tuple(c / 1024 for c in b) for b in ((76, 203, 451, 484), (624, 218, 969, 466), (70, 739, 473, 1000), (573, 735, 969, 997))]


def pine(seed, H=10.0, r0=.14, lod=0, bend=.20, low=.56, wide=1.0, nb=19):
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
    tips = []
    for i in range(nb):
        r = np.random.default_rng((seed, i))
        k = i / (nb - 1); tt = low + (.99 - low) * k; p, d = at(trunk, tt); az += 2.4
        L = H * wide * r.uniform(.17, .27) * (1 - .62 * k ** 1.6) * (.65 + .35 * min(1, k * 4))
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
        out = np.linalg.norm((p - crown_c) * np.array([1, 1.4, 1])) / (H * wide * .26)
        c = np.array([1., 1., 1.]) * (.42 + .58 * np.clip(.55 * out + .55 * (p[1] - lo) / (hi - lo + .01), 0, 1)) * r.uniform(.82, 1.12)
        y_ = unit(d * .8 + UP * r.uniform(.45, .9)); s = r.uniform(.20, .29) * (1.45 if lod else 1)
        a0 = r.uniform(0, np.pi)
        for q in range(2):
            x_ = unit(np.cross(y_, around(UP, 1.57, a0 + q * 1.57))); cell = r.integers(4)
            e = NEEDLE_UV[cell]; k = (e[3] - e[1]) / (e[2] - e[0]); M.card(p + y_ * s * k * .55, x_ * s, y_ * s * k, e, g, c)
    return M


LEAF_UV = [(i % 4 / 4, i // 4 / 2, (i % 4 + 1) / 4, (i // 4 + 1) / 2) for i in range(8)]


FIR = cells(2, 2, (2, 3), .01); KPINE = [(.04, .03, .46, .44), (.54, .03, .96, .44)]      # fir_a.png: 아래 줄이 전나무, 위 줄이 잣나무


def fir(seed, H=17.0, r0=.19, lod=0, bare=.30, korean=False):
    """전나무와 잣나무. 곧은 줄기에 가지가 층층이 돌려난다"""
    r = np.random.default_rng(seed); M = Mesh(); t = np.linspace(0, 1, 15); trunk = np.stack([np.cumsum(r.normal(0, .018, 15)), -.25 + t * H, np.cumsum(r.normal(0, .018, 15))], 1); rad = r0 * ((1 - t) ** .9 * .95 + .05); M.tube(trunk, rad, 11 if lod == 0 else 5, 1 if r0 < .16 else 2, flare=flare(seed + 9, r0) if lod == 0 else None)
    for i in range(26 if lod == 0 else 10):          # 볕을 못 받아 죽은 아랫가지
        p, d = at(trunk, r.uniform(.07, bare + .06)); q = walk(r, p, around(UP, r.uniform(1.45, 1.75), r.uniform(0, 6.28)), r.uniform(.3, 1.5), 3, .12, -.02); M.ribbon(q, .010, .003, BARK_S * .75)
    y = bare; az = 0; uv = KPINE if korean else FIR; lev = 0; tone = 1.0 if korean else .95
    while y < .985:
        rel = (y - bare) / (1 - bare); R = H * (.19 if korean else .165) * (1 - rel) ** .8 * (.55 + .45 * min(1, rel * 5)) + .18; n = 5 if lod == 0 else 4; az += .7; lev += 1
        for i in range(n):
            q0 = np.random.default_rng((seed, lev, i)); p, _ = at(trunk, min(y + q0.uniform(-.013, .013), .995)); a = az + i * 2 * np.pi / n + q0.normal(0, .15); L = R * q0.uniform(.8, 1.12); up = (.50 if korean else .22) - (0 if korean else .40) * (1 - rel) + q0.normal(0, .09); d = unit(np.array([np.cos(a), up, np.sin(a)])); q = walk(q0, p, d, L, 5, .06, .045)
            M.ribbon(q if lod == 0 else q[[0, 5]], .010 + .006 * L, .004, BARK_S * .7); m = max(2, int(L / (.24 if korean else .27))); m = m if lod == 0 else max(2, (m + 1) // 2); sz = (.215 if korean else .27) * (1 if lod == 0 else 1.45)
            for j in range(m):
                u = .22 + .78 * (j + .8) / m; pp, dd = at(q, min(u, .99)); shade = .46 + .54 * np.clip(u * .75 + .35 * rel, 0, 1)
                for sd in ((-1, 1, 0) if (lod == 0 and not korean) else (-1, 1)):
                    if sd == 0 and j < m - 1 and j % 2: continue
                    ang = sd * q0.uniform(.5, 1.0) * (1.15 - .4 * u); f = unit(dd * np.array([1, .35, 1])); s_ = np.cross(UP, f); y_ = unit(f * np.cos(ang) + s_ * np.sin(ang) + UP * (q0.uniform(-.05, .75) if korean else q0.uniform(-.55, .35))); x_ = unit(np.cross(y_, UP * (.35 if korean else .8) + q0.normal(0, .75, 3))); e = uv[q0.integers(2)]; k = (e[3] - e[1]) / (e[2] - e[0]); s1 = sz * q0.uniform(.82, 1.15) * (1 - .25 * rel); g = unit(np.array([np.cos(a), .75, np.sin(a)]) + UP * .3 + q0.normal(0, .15, 3))
                    M.card(pp + y_ * s1 * k * .8, x_ * s1, y_ * s1 * k, e, g, np.ones(3) * shade * tone * q0.uniform(.85, 1.12), pp)
        y += (.026 if korean else .021) * (1 if lod == 0 else 1.65) * r.uniform(.8, 1.2)
    p = trunk[-1]                                    # 우듬지
    for i in range(7 if lod == 0 else 4): a = i * 2.4; e = uv[i % 2]; k = (e[3] - e[1]) / (e[2] - e[0]); s1 = .20 * r.uniform(.8, 1.1); y_ = unit(UP + np.array([np.cos(a), 0, np.sin(a)]) * (.18 + .14 * (i % 3))); b = p - UP * (.02 + .09 * (i % 4)); M.card(b + y_ * s1 * k * .8, unit(np.cross(y_, np.array([np.sin(a), .1, np.cos(a)]))) * s1, y_ * s1 * k, e, unit(UP + .4 * y_), np.ones(3) * tone, b)
    return M


def dwarf(seed, H=3.6, r0=.085, lod=0, stems=3):
    """바람에 눌려 뒤틀린 키 작은 참나무"""
    r = np.random.default_rng(seed); M = Mesh(); a0 = r.uniform(0, 6.28); crown = np.array([0, H * .62, 0.])
    for s in range(stems):
        a = a0 + s * 2.1 + r.normal(0, .3); h = H * r.uniform(.8, 1.05); q = walk(r, np.array([np.cos(a) * .07, -.18, np.sin(a) * .07]), UP + np.array([np.cos(a), 0, np.sin(a)]) * r.uniform(.25, .75), h, 12, .24, .16); R = r0 * r.uniform(.6, 1); rr = R * ((1 - np.linspace(0, 1, 13)) ** .8 * .88 + .12); M.tube(q, rr, 8 if lod == 0 else 4, 1, flare=flare(seed + s, R) if lod == 0 else None)
        nb = 11
        for i in range(nb):
            r = np.random.default_rng((seed, s, i)); t = .26 + .73 * (i + r.random() * .5) / nb; p, d = at(q, min(t, .99)); L = H * r.uniform(.20, .36) * (1.1 - .5 * t); b = walk(r, p, around(d, r.uniform(.7, 1.25), i * 2.4 + r.normal(0, .3)), L, 6, .27, .10); R2 = min(np.interp(t, np.linspace(0, 1, 13), rr) * .6, .010 + .012 * L)
            if lod == 0: M.tube(b, R2 * (1 - np.linspace(0, 1, 7) * .75), 5, 1)
            else: M.ribbon(b[::2], R2, R2 * .35, BARK_S)
            m = max(4, int(L / .13))
            for j in range(m):
                r = np.random.default_rng((seed, s, i, j)); u = .2 + .8 * (j + r.random() * .5) / m; pp, dd = at(b, min(u, .99)); l2 = r.uniform(.14, .34); c = walk(r, pp, around(dd, r.uniform(.6, 1.1), r.uniform(0, 6.28)), l2, 3, .25, .12)
                if lod == 0 or j % 2 == 0: M.ribbon(c if lod == 0 else c[[0, 3]], .0052, .0022, BARK_S, BARK_T)
                if lod == 0:
                    for _ in range(2): p3, d3 = at(c, r.uniform(.3, .95)); M.ribbon(walk(r, p3, around(d3, .8, r.uniform(0, 6.28)), r.uniform(.07, .16), 1, .2, .1), .0028, .0013, BARK_T)
                if (lod == 0 and r.random() < .85) or (lod and j % 3 == 0): cluster(M, r, c[-1], c[-1] - c[-2], .165 * r.uniform(.8, 1.15) * (1.6 if lod else 1), YOUNG[:2], crown, .72 + .28 * np.clip(c[-1][1] / H, 0, 1))
    return M


def snag(seed, H=9.0, r0=.16, lod=0):
    """선 채로 죽은 나무"""
    r = np.random.default_rng(seed); M = Mesh(); q = walk(r, np.array([0, -.25, 0.]), UP + r.normal(0, .06, 3), H, 14, .05, .04); t = np.linspace(0, 1, 15); rad = r0 * (1 - t * .55); rad[-1] = r0 * .12; M.tube(q, rad, 10 if lod == 0 else 5, 1, 1.15, flare=flare(seed, r0) if lod == 0 else None)
    for i in range(9):
        p, d = at(q, .30 + .66 * i / 9); L = H * r.uniform(.05, .24); b = walk(r, p, around(d, r.uniform(.8, 1.3), i * 2.4), L, 4, .16, .05); R = .012 + .014 * L
        if lod == 0: M.tube(b, R * (1 - np.linspace(0, 1, 5) * .6), 5, 1, 1.15)
        else: M.ribbon(b, R, R * .4, BARK_S * 1.2)
        for j in range(3): p2, d2 = at(b, r.uniform(.3, .95)); M.ribbon(walk(r, p2, around(d2, .8, r.uniform(0, 6)), L * r.uniform(.15, .4), 2, .2, 0), .006, .002, BARK_S * 1.1)
    return M


def sapling(seed, H=3.6, uvs=None, size=.115, n=12, lod=0):
    """어린 참나무. 새잎이 막 펴졌다"""
    r = np.random.default_rng(seed); M = Mesh(); bs, bt = BARK_S * 1.55, BARK_T * 1.7; uvs = uvs or YOUNG[:2]
    for s in range(r.integers(1, 3)):
        tr = walk(r, np.array([r.normal(0, .05) * s, -.1, r.normal(0, .05) * s]), UP + r.normal(0, .12, 3), H * r.uniform(.75, 1), 9, .09, .07)
        M.tube(tr[::3] if lod else tr, .020 * (1 - np.linspace(0, 1, 4 if lod else 10) * .8), 3 if lod else 5, 1); az = r.uniform(0, 6)
        for i in range(n):
            t = .25 + .74 * i / n; p, d = at(tr, t); az += 2.4
            L = H * .27 * (1.05 - .6 * t); q = walk(r, p, around(d, r.uniform(.8, 1.15), az), L, 4, .14, .08); M.ribbon(q[[0, 2, 4]] if lod else q, .0065, .002, bs, bt); cluster(M, r, q[-1], q[-1] - q[-2], size * r.uniform(.8, 1.15) * (1.5 if lod else 1), uvs, tr[5], r.uniform(.85, 1.05))
            if lod:                                   # 잔가지 없이 큰 잎 뭉치 몇 개만
                for u in (.35, .62, .85): cluster(M, r, at(q, u)[0] + r.normal(0, L * .10, 3), at(q, u)[1], size * r.uniform(1.4, 1.9), uvs, tr[5], r.uniform(.8, 1.05))
                continue
            for j in range(6):
                u = .25 + .75 * j / 6; pp, dd = at(q, u); q2 = walk(r, pp, around(dd, .8, (0 if j % 2 else np.pi) + r.normal(0, .5)), L * .33, 2, .15, .05); M.ribbon(q2, .0030, .0013, bt)
                if r.random() < .8: cluster(M, r, q2[-1], q2[-1] - q2[-2], size * r.uniform(.7, 1.1), uvs, tr[5], r.uniform(.8, 1.05))
    return M


def shrub(seed, H=1.5, stems=9, uvs=None, size=.05, col=(.32, .265, .215), dens=1.0, spread=.6, lod=0, tip=1.0):
    """덤불. uvs 가 있으면 가지에 잎이나 꽃을 단다"""
    r = np.random.default_rng(seed); M = Mesh(); col = np.array(col); C = np.array([0, H * .45, 0]); K = 1.7 if lod else 1.0
    def bl(p, d, k):
        if uvs and r.random() < k * dens * (.42 if lod else 1): cluster(M, r, p, d, size * r.uniform(.75, 1.2) * K, uvs, C, .75 + .25 * np.clip(p[1] / H, 0, 1), .8)
    for s in range(stems):
        a = r.uniform(0, 6.28); q = walk(r, np.array([np.cos(a) * .06, -.05, np.sin(a) * .06]), UP + np.array([np.cos(a), 0, np.sin(a)]) * r.uniform(.15, spread), H * r.uniform(.6, 1.05), 5, .13, .05)
        M.ribbon(q, .0062, .0022, col); bl(q[-1], q[-1] - q[-2], tip)
        for i in range(6):
            p, d = at(q, .3 + .69 * i / 6); q2 = walk(r, p, around(d, r.uniform(.5, .9), r.uniform(0, 6.28)), H * r.uniform(.14, .32), 3, .16, .08); bl(q2[-1], q2[-1] - q2[-2], tip); bl(*at(q2, .55), .35)
            if lod == 0 or i % 2: M.ribbon(q2 if lod == 0 else q2[[0, 3]], .0030 * K, .0014 * K, col)
            for j in range(2):
                p3, d3 = at(q2, r.uniform(.3, .9)); q3 = walk(r, p3, around(d3, .7, r.uniform(0, 6.28)), H * r.uniform(.06, .13), 1, .1, .05); bl(q3[-1], q3[-1] - q3[0], .55 * tip)
                if lod == 0: M.ribbon(q3, .0021, .0012, col)
    return M


# ---- 풀꽃. 한 포기씩이 아니라 작은 무리로 만든다
def ground_leaf(M, r, o, a, L, w, uv, rise, tone=1.0, droop=1.1, m=4):
    """땅에서 돋아 휘어지는 잎"""
    d = np.array([np.cos(a), 0, np.sin(a)]); t = np.linspace(0, 1, m); pts = o + d * (L * np.cos(rise) * t)[:, None] + UP * (L * np.sin(rise) * (t - droop * .5 * t ** 2))[:, None]; M.blade(pts, np.cross(d, UP), w, uv, np.ones(3) * tone * r.uniform(.85, 1.15))


def fern(seed, n=8, L=.62):
    r = np.random.default_rng(seed); M = Mesh()
    for i in range(n): a = i * 2 * np.pi / n + r.normal(0, .25); l = L * r.uniform(.7, 1.15); ground_leaf(M, r, np.array([np.cos(a), 0, np.sin(a)]) * .03, a, l, l * .30, BLOOM[13], r.uniform(.75, 1.25), .85, 1.45, 6)
    for i in range(3):                               # 아직 말려 있는 새순
        a = r.uniform(0, 6.28); h = L * r.uniform(.25, .5); t = np.linspace(0, 1, 5); q = np.stack([np.cos(a) * .05 + 0 * t, t * h, np.sin(a) * .05 + 0 * t], 1); c = np.linspace(0, 5.5, 9); s_ = np.array([np.cos(a), 0, np.sin(a)]); R = .022 * (1 - c / 8); curl = q[-1] + s_ * (.022 - R * np.cos(c))[:, None] + UP * (R * np.sin(c))[:, None]; M.ribbon(np.concatenate([q, curl[1:]]), .0045, .0035, (.20, .25, .07), (.25, .34, .09))
    return M


def flowers(seed, kind, n=6, R=.16, lod=0):
    """violet 제비꽃, gold 양지꽃, erythro 얼레지, pulsa 할미꽃, star 개별꽃"""
    r = np.random.default_rng(seed); M = Mesh(); G0, G1 = (.115, .165, .045), (.165, .245, .065)
    if lod:
        k, h0, h1, s0, up, row = dict(violet=(6, .05, .10, .021, .5, 8), gold=(8, .05, .11, .021, 1.4, 9), star=(7, .06, .10, .019, 1.2, 12), erythro=(4, .08, .10, .085, 0, 10), pulsa=(3, .07, .09, .080, 0, 11))[kind]
        for i in range(k):
            a, b = r.uniform(0, 6.28, 2); d = R * np.sqrt((i + r.random()) / k); p = np.array([np.cos(a) * d, r.uniform(h0, h1), np.sin(a) * d]); f = unit(np.array([np.cos(b), up, np.sin(b)])); x = unit(np.cross(f, UP)); y = np.cross(x, f); M.card(p, x * s0, y * s0, BLOOM[row], unit(f + UP * .8), np.ones(3) * r.uniform(.9, 1.08), p)
        return M
    for i in range(n):
        a = r.uniform(0, 6.28); d = R * np.sqrt(r.random()); o = np.array([np.cos(a) * d, -.008, np.sin(a) * d]); b = r.uniform(0, 6.28)
        def stem(h, bend, w=.0016, c=(G0, G1)): e = np.array([np.cos(b), 0, np.sin(b)]); t = np.linspace(0, 1, 4)[:, None]; q = o + UP * h * t + e * bend * t ** 2; M.ribbon(q, w, w * .7, *c); return q[-1], e
        def head(p, f, s, uv, spin, tone=1.0): f = unit(f); x = unit(np.cross(f, UP if abs(f[1]) < .95 else np.array([1., 0, 0]))); y = np.cross(x, f); c, s_ = np.cos(spin), np.sin(spin); M.card(p, (x * c + y * s_) * s, (y * c - x * s_) * s, uv, unit(f + UP * .8), np.ones(3) * tone * r.uniform(.9, 1.08), p)
        if kind == "violet":
            for j in range(4): ground_leaf(M, r, o, b + j * 1.6 + r.normal(0, .3), r.uniform(.045, .075), r.uniform(.014, .021), BLOOM[14], r.uniform(.5, 1.1), .9, 1.0, 3)
            for j in range(r.integers(1, 4)): b = r.uniform(0, 6.28); p, e = stem(r.uniform(.06, .10), .022); head(p, e + UP * .30, .0125, BLOOM[8], 0)
        elif kind == "gold":
            for j in range(5): ground_leaf(M, r, o, b + j * 1.26, r.uniform(.05, .085), .020, BLOOM[14], r.uniform(.25, .7), .8, 1.0, 3)
            for j in range(r.integers(3, 6)): b = r.uniform(0, 6.28); p, e = stem(r.uniform(.05, .11), r.uniform(.02, .05), .0012); head(p, UP + e * .35, .0115, BLOOM[9], r.uniform(0, 6))
        elif kind == "erythro":
            for j in range(2): ground_leaf(M, r, o, b + j * 3.0 + r.normal(0, .2), r.uniform(.11, .16), r.uniform(.020, .028), BLOOM[15], r.uniform(.35, .8), .95, 1.1, 4)
            if r.random() < .8: h = r.uniform(.14, .20); e = np.array([np.cos(b), 0, np.sin(b)]); f = np.array([-np.sin(b), 0, np.cos(b)]); s_ = h * .5; [M.card(o + UP * h * .5, x * s_, UP * s_, BLOOM[10], unit(f + UP), np.ones(3) * r.uniform(.92, 1.05), o) for x in (e, unit(e * .35 + f))]
        elif kind == "pulsa":
            for j in range(6): ground_leaf(M, r, o, b + j * 1.05, r.uniform(.06, .10), r.uniform(.013, .02), BLOOM[13], r.uniform(.4, 1.0), 1.05, 1.0, 3)
            for j in range(r.integers(1, 4)): h = r.uniform(.12, .19); a2 = r.uniform(0, 6.28); e = np.array([np.cos(a2), 0, np.sin(a2)]); f = np.array([-np.sin(a2), 0, np.cos(a2)]); s_ = h * .5; o2 = o + e * r.uniform(0, .03); [M.card(o2 + UP * h * .5, x * s_, UP * s_, BLOOM[11], unit(f + UP), np.ones(3) * r.uniform(.92, 1.08), o2) for x in (e, unit(e * .3 + f))]
        else:
            for j in range(2): p, e = stem(r.uniform(.05, .09), .012, .0011); [ground_leaf(M, r, p - UP * .012, q, .030, .0085, BLOOM[14], .25, .85, .9, 3) for q in (b, b + 1.57, b + 3.14, b + 4.71)]; head(p + UP * .012, UP + e * .3, .0105, BLOOM[12], r.uniform(0, 6)); b += 2
    return M


def sprout(seed, n=5, R=.13):
    """낙엽 사이로 올라온 새싹"""
    r = np.random.default_rng(seed); M = Mesh()
    for i in range(n):
        a = r.uniform(0, 6.28); d = R * np.sqrt(r.random()); o = np.array([np.cos(a) * d, -.01, np.sin(a) * d]); h = r.uniform(.03, .11); q = o + np.array([[0, 0, 0], [r.normal(0, .01), h, r.normal(0, .01)]]); M.ribbon(q, .0014, .0010, (.17, .19, .07), (.18, .26, .07)); b = r.uniform(0, 6.28); m = r.integers(3, 6)
        for j in range(m): ground_leaf(M, r, q[1] - UP * .3 * h * r.random(), b + j * 6.28 / m, r.uniform(.028, .055), r.uniform(.010, .018), BLOOM[14], r.uniform(.1, .7), r.uniform(.85, 1.15), 1.0, 3)
    return M


def grass(seed, n=30, L=.40, w=.0024, droop=1.0, plume=False, green=0.0, lod=0, R=0.):
    """풀 한 포기. green 은 새 풀의 비율, plume 이면 억새. R 이 있으면 그 반지름에 고루 난 잔디 조각"""
    r = np.random.default_rng(seed); M = Mesh()
    if lod: n, w = max(6, round(n * .36)), w * 2.1
    for i in range(n):
        a = r.uniform(0, 6.28); o = np.array([np.cos(a), 0, np.sin(a)]); l = L * r.uniform(.55, 1.15); k = r.uniform(.15, .75)
        d = unit(UP + o * k); p = o * r.uniform(0, .05) * (1 + 2 * plume) + np.array([0, -.03, 0])
        if R: b = r.uniform(0, 6.28); p = np.array([np.cos(b), 0, np.sin(b)]) * R * np.sqrt((i + r.random()) / n) + np.array([0, -.012, 0])
        pts = [p]; m = 3
        for j in range(m):
            d = unit(d - UP * droop * r.uniform(.10, .30) * (j + .5) / m * 1.8 + o * .06); pts.append(pts[-1] + d * l / m)
        base = np.array([.430, .335, .190]) * r.uniform(.6, 1.15) * np.array([1, r.uniform(.92, 1.06), r.uniform(.8, 1.1)])
        if r.random() < green: base = np.array([.170, .270, .058] if R else [.150, .245, .055]) * r.uniform(.7, 1.3) * np.array([r.uniform(.8, 1.35), 1, r.uniform(.8, 1.1)])
        M.ribbon(np.array(pts)[([0, 3] if lod else [0, 2, 3]) if R else [0, 2, 3] if lod else slice(None)], w * r.uniform(.7, 1.2), .0006 * (1 + lod), base * (.55 if not lod else .75), base * 1.15, 2.2)
    if plume:
        for i in range(5):
            if lod and i > 3: break
            a = r.uniform(0, 6.28); o = np.array([np.cos(a), 0, np.sin(a)]); q = walk(r, o * .04, UP + o * r.uniform(.05, .22), L * r.uniform(1.25, 1.6), 6, .03, 0)
            M.ribbon(q, .0026, .0014, (.30, .22, .13)); tip = q[-1]; dd = unit(q[-1] - q[-2])
            for j in range(4 if lod else 9):
                p = tip - dd * r.uniform(0, .13); M.ribbon(walk(r, p, around(dd, r.uniform(.15, .5), r.uniform(0, 6.28)), r.uniform(.12, .20), 3, .05, -.10), .0030, .0010, (.46, .39, .31), (.55, .49, .42))
    return M


def lawn(seed, cells, n=12, R=.62, lod=0, tall=(.85, 1.2), more=3.2, thin=0.):
    """빽빽한 풀 그림(render_lawn.py)을 이리저리 세운 조각. cells 는 쓸 그림의 번호. 그림은 가로 40cm, 세로 20cm 이고 풀뿌리가 밑에서 1cm 에서 5cm 사이에 흩어져 있다.
    넓은 카드 n 장은 멀리서도 그대로 쓰고, 가까이서는 폭이 반쯤인 카드를 more 배 더 세운다 (색의 네 번째 값이 0. 멀어지면 셰이더가 눕힌다)"""
    M = Mesh(); r = np.random.default_rng(seed)
    for small in range(1 if lod else 2):
        m = round(n * more) if small else n
        for i in range(m):
            a = i * 2.39996 + r.normal(0, .35) + small; d = R * np.sqrt((i + .5) / m); p = np.array([np.cos(a) * d, 0, np.sin(a) * d]); y = r.uniform(0, 6.28); x, f = np.array([np.cos(y), 0, np.sin(y)]), np.array([-np.sin(y), 0, np.cos(y)]); l = r.uniform(.04, .50 if small else .34); up = unit(UP * np.cos(l) + f * np.sin(l))
            w, h = .20 * r.uniform(.95, 1.2), .10 * r.uniform(*tall); k = cells[int(r.integers(len(cells)))]; u = [k % 4 / 4 + .002, k // 4 / 4 + .004, (k % 4 + 1) / 4 - .002, (k // 4 + 1) / 4 - .001]
            if small or thin: q = r.uniform(.34, .58) if not thin else r.uniform(.6, 1.4) * thin; u0 = u[0] + (u[2] - u[0]) * r.uniform(0, 1 - q); u[2] = u0 + (u[2] - u[0]) * q; u[0] = u0; w *= q; h *= r.uniform(.9, 1.15)
            if r.random() < .5: u[0], u[2] = u[2], u[0]
            M.card(p + up * h * .80, x * w, up * h, u, unit(UP + f * .30), np.ones(3) * r.uniform(.86, 1.14))
            if small: M.k["c"][-1][:, 3] = 0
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


def litter(seed, n=24, R=.40):
    """낙엽 더미 한 줌. 아래 것은 누웠고 위의 것은 서로 기대어 일어서 있다. 잎 한 장은 가운데 맥을 따라 접힌 삼각형 넷"""
    r = np.random.default_rng(seed); V, N, U, C, I = [], [], [], [], []
    for j in range(n):
        k = j / n; tilt = r.uniform(.10, .38) if k < .5 else r.uniform(.30, .88); a, b, d = r.uniform(0, 6.283, 3); s = r.uniform(.098, .158); w = np.array([np.cos(a), 0, np.sin(a)]) * R * r.random() ** (.55 if k < .5 else .8)
        up = unit(np.array([np.cos(b) * np.sin(tilt), np.cos(tilt), np.sin(b) * np.sin(tilt)])); x = unit(np.cross(np.array([np.cos(d), .3, np.sin(d)]), up)); y = np.cross(up, x); fold = r.uniform(-.10, .35); i = r.integers(8)
        X, Y = np.meshgrid([-.47, .47], [-.27, 0, .27], indexing="ij"); X, Y = X.ravel(), Y.ravel(); v = (X[:, None] * x + Y[:, None] * y + (np.abs(Y) * fold + .10 * X * X)[:, None] * up) * s; v = v - [0, v[:, 1].min() * .78, 0] + w + [0, r.uniform(-.004, .010), 0]
        f = np.array([[0, 1, 4], [0, 4, 3], [1, 2, 5], [1, 5, 4]]); q = np.cross(v[f[:, 1]] - v[f[:, 0]], v[f[:, 2]] - v[f[:, 0]]); q *= np.sign(q @ up)[:, None]; q = unit(q); h = unit(np.stack([q[0] + q[1], up, q[2] + q[3]])); I.append(f + 6 * j); V.append(v); N.append(np.tile(h, (2, 1)))
        U.append(np.stack([(i % 4 + .5 + X * .98) / 4, (i // 4 + .5 + Y * .98) / 2], 1)); C.append(np.concatenate([np.tile((np.clip(.52 + v[:, 1:2] / .055, .52, 1.05) * r.uniform(.72, 1.08)), (1, 3)), np.ones((6, 1))], 1))
    return dict(k_v=np.concatenate(V).astype("f4"), k_n=np.concatenate(N).astype("f4"), k_uv=np.concatenate(U).astype("f4"), k_c=np.concatenate(C).astype("f4"), k_i=np.concatenate(I).astype("i4"))


def block(seed, n=30, shape=(1, .62, .8), wear=.10, faces=5, lod=0):
    """모난 돌덩이. 쪼개진 면이 그대로 남아 있다"""
    from scipy.spatial import ConvexHull
    r = np.random.default_rng(seed); p = unit(r.normal(0, 1, (n * 3, 3))); p = p * (1 / np.maximum(np.abs(p) ** 5 @ np.ones(3), 1e-9) ** .2)[:, None] * r.uniform(.86, 1.0, (n * 3, 1))
    for _ in range(faces): a = unit(r.normal(0, 1, 3)); h = r.uniform(.60, .85); e = p @ a - h; p = p - a * np.maximum(e, 0)[:, None]
    p = p * np.array(shape); H = ConvexHull(p)
    if lod:                                          # 가장 멀리 떨어진 꼭짓점 열한 개만
        q = p[H.vertices]; k = [int(np.argmax(q[:, 0]))]
        while len(k) < 11: k.append(int(np.argmax(np.linalg.norm(q[:, None] - q[k], axis=2).min(1))))
        p = q[k]; H = ConvexHull(p)
    f = H.simplices.copy(); c = p.mean(0); a = np.cross(p[f[:, 1]] - p[f[:, 0]], p[f[:, 2]] - p[f[:, 0]]); m = (a * (p[f[:, 0]] - c)).sum(1) < 0; f[m] = f[m][:, ::-1]
    fn = unit(np.cross(p[f[:, 1]] - p[f[:, 0]], p[f[:, 2]] - p[f[:, 0]]))
    if not lod:                                      # 면마다 넷으로 나누고 모서리를 군데군데 이지러뜨린다
        e = np.sort(np.concatenate([f[:, [0, 1]], f[:, [1, 2]], f[:, [2, 0]]]), 1); u, inv = np.unique(e, axis=0, return_inverse=True); inv = inv.ravel(); m = len(f); mid = p[u].mean(1); dn = np.zeros((len(u), 3)); np.add.at(dn, inv, np.tile(fn, (3, 1))); sharp = 1 - np.linalg.norm(dn, axis=1) / 2; k = len(p)
        q = np.concatenate([p, mid]); d = unit(q - c); amp = np.concatenate([np.full(k, .5), np.clip(sharp * 3.2, 0, 1)]); q = q - d * (.055 * amp * (vnoise(q * 3.1 + 9, seed + 40) * .5 + .5) + .022 * vnoise(q * 5.3 + 4, seed + 41))[:, None]; p = q; ab, bc, ca = inv[:m] + k, inv[m:2 * m] + k, inv[2 * m:] + k; f = np.concatenate([np.stack(t, 1) for t in ((f[:, 0], ab, ca), (ab, f[:, 1], bc), (ca, bc, f[:, 2]), (ab, bc, ca))]); fn = unit(np.cross(p[f[:, 1]] - p[f[:, 0]], p[f[:, 2]] - p[f[:, 0]]))
    ar = np.linalg.norm(np.cross(p[f[:, 1]] - p[f[:, 0]], p[f[:, 2]] - p[f[:, 0]]), axis=1, keepdims=True); vn = np.zeros_like(p); [np.add.at(vn, f[:, k], fn * ar) for k in range(3)]; vn = unit(vn); V = p[f].reshape(-1, 3); N = unit(np.repeat(fn, 3, 0) + vn[f].reshape(-1, 3) * (wear * 3 if lod else .55)); C = np.ones((len(V), 4)); C[:, :3] = np.clip(.72 + .28 * N[:, 1], .4, 1)[:, None]
    return dict(t_v=V.astype("f4"), t_n=N.astype("f4"), t_uv=np.zeros((len(V), 2), "f4"), t_c=C.astype("f4"), t_i=np.arange(len(V)).reshape(-1, 3).astype("i4"))


# ---------------------------------------------------------------- 쓰는 모양 목록

TREES = {
    "oak0": (oak, dict(seed=11, H=12.5, r0=.140, leaf=YOUNG[:2])),
    "oak1": (oak, dict(seed=23, H=11.0, r0=.105, fork=.42, leaf=YOUNG[:2])),
    "oak2": (oak, dict(seed=37, H=13.5, r0=.175, fork=.56, leaf=YOUNG[:1])),
    "oak3": (oak, dict(seed=41, H=9.5, r0=.080, fork=.6, lean=.12, dens=.8, leaf=YOUNG[2:4] + YOUNG[1:2])),
    "pine0": (pine, dict(seed=5, H=10.5, r0=.150, bend=.22)),
    "pine1": (pine, dict(seed=9, H=8.5, r0=.120, bend=.34)),
    "pine2": (pine, dict(seed=17, H=12.0, r0=.170, bend=.14)),
    "cherry0": (oak, dict(seed=53, H=8.5, r0=.105, fork=.38, lean=.10, dens=1.5, leaf=BLOOM[4:6], size=.108, first=.28)),
    "fir0": (fir, dict(seed=61, H=18.0, r0=.200)),
    "fir1": (fir, dict(seed=67, H=15.0, r0=.170, bare=.36, korean=True)),
    "dwarf0": (dwarf, dict(seed=71, H=3.7)),
    "dwarf1": (dwarf, dict(seed=79, H=2.9, r0=.070, stems=4)),
    "rpine0": (pine, dict(seed=83, H=4.6, r0=.135, bend=.62, low=.42, wide=1.75, nb=17)),
    "rpine1": (pine, dict(seed=89, H=3.2, r0=.105, bend=.80, low=.34, wide=2.0, nb=14)),
    "snag0": (snag, dict(seed=97)),
}
LOOK = {"oak": ("oak", "young_a"), "pine": ("pine", "needles_a"), "cherry": ("oak", "bloom_a"), "fir": ("oak", "fir_a"), "dwarf": ("oak", "young_a"), "rpine": ("pine", "needles_a"), "snag": ("oak", None), "azalea": (None, "bloom_a")}      # 껍질, 잎 그림
KINDS = list(TREES) + ["azalea0"]                    # 그림 나무 번호의 순서 (진달래도 멀리서는 그림)
AZ, SM, RED = BLOOM[1:4], YOUNG[2:3], YOUNG[3:4]
SMALL = {
    "sapling0": lambda: sapling(3), "sapling1": lambda: sapling(8, 2.6, RED + SM, .095),
    "shrub0": lambda: shrub(1, uvs=SM, size=.075, dens=.75), "shrub1": lambda: shrub(2, 1.1, 7, SM + RED, .065, dens=.8), "shrub2": lambda: shrub(3, 1.9, 6),
    "azalea0": lambda: shrub(21, 1.75, 8, AZ, .062, dens=.95, spread=.75), "azalea1": lambda: shrub(22, 1.25, 8, AZ, .058, dens=.9, spread=.85), "azalea2": lambda: shrub(23, 2.3, 7, AZ, .064, dens=.75, spread=.6),
    "azfar0": lambda: shrub(21, 1.75, 8, AZ, .062, dens=.95, spread=.75, lod=1), "azfar1": lambda: shrub(22, 1.25, 8, AZ, .058, dens=.9, spread=.85, lod=1), "azfar2": lambda: shrub(23, 2.3, 7, AZ, .064, dens=.75, spread=.6, lod=1),
    "spice0": lambda: shrub(31, 2.3, 6, BLOOM[6:7], .058, (.30, .27, .22), .85, .5), "spirea0": lambda: shrub(41, 1.25, 13, BLOOM[7:8], .068, (.27, .18, .12), 1.0, .95),
    "branch0": lambda: branch(1), "branch1": lambda: branch(4, .9), "deadfall0": lambda: deadfall(2), "deadfall1": lambda: deadfall(5, 4.2, .075),
    "grass0": lambda: grass(1, green=.45), "grass1": lambda: grass(2, 22, .56, .0026, 1.2, green=.25), "grass2": lambda: grass(3, 34, .26, .0021, .8, green=.85),
    "turf0": lambda: lawn(11, (0, 1, 2, 0, 3)), "turf1": lambda: lawn(12, (1, 3, 0, 4, 2)), "turf2": lambda: lawn(13, (2, 0, 2, 1)), "mead0": lambda: lawn(14, (4, 3, 5, 4, 1)), "mead1": lambda: lawn(15, (5, 6, 4, 7, 5)), "hay0": lambda: lawn(16, (6, 7, 5, 6), 7, .42),
    "sod0": lambda: lawn(17, (0, 2, 1), 7, .22, tall=(.6, 1.1), more=1.4, thin=.24), "sod1": lambda: lawn(18, (3, 0, 4), 7, .22, tall=(.6, 1.1), more=1.4, thin=.24), "sod2": lambda: lawn(19, (4, 5, 7), 7, .22, tall=(.6, 1.1), more=1.4, thin=.24),
    "goldlawn0": lambda: lawn(21, (8, 9, 8, 1, 15)), "starlawn0": lambda: lawn(22, (10, 11, 10, 0, 10)), "violawn0": lambda: lawn(23, (12, 0, 12, 15, 11)), "erylawn0": lambda: lawn(24, (13, 14, 1, 13)), "mixlawn0": lambda: lawn(25, (15, 1, 9, 11, 14, 0)),
    "reed0": lambda: grass(5, 24, .95, .0036, .8, True, .12), "reed1": lambda: grass(6, 18, .80, .0034, .9, True, .2),
    "grassfar0": lambda: grass(1, green=.45, lod=1), "grassfar1": lambda: grass(2, 22, .56, .0026, 1.2, green=.25, lod=1), "grassfar2": lambda: grass(3, 34, .26, .0021, .8, green=.85, lod=1),
    "turffar0": lambda: lawn(11, (0, 1, 2, 0, 3), lod=1), "turffar1": lambda: lawn(12, (1, 3, 0, 4, 2), lod=1), "turffar2": lambda: lawn(13, (2, 0, 2, 1), lod=1), "meadfar0": lambda: lawn(14, (4, 3, 5, 4, 1), lod=1), "meadfar1": lambda: lawn(15, (5, 6, 4, 7, 5), lod=1), "hayfar0": lambda: lawn(16, (6, 7, 5, 6), 7, .42, lod=1),
    "sodfar0": lambda: lawn(17, (0, 2, 1), 7, .22, lod=1, tall=(.6, 1.1), more=1.4, thin=.24), "sodfar1": lambda: lawn(18, (3, 0, 4), 7, .22, lod=1, tall=(.6, 1.1), more=1.4, thin=.24), "sodfar2": lambda: lawn(19, (4, 5, 7), 7, .22, lod=1, tall=(.6, 1.1), more=1.4, thin=.24),
    "goldlawnfar0": lambda: lawn(21, (8, 9, 8, 1, 15), lod=1), "starlawnfar0": lambda: lawn(22, (10, 11, 10, 0, 10), lod=1), "violawnfar0": lambda: lawn(23, (12, 0, 12, 15, 11), lod=1), "erylawnfar0": lambda: lawn(24, (13, 14, 1, 13), lod=1), "mixlawnfar0": lambda: lawn(25, (15, 1, 9, 11, 14, 0), lod=1),
    "saplingfar0": lambda: sapling(3, lod=1), "saplingfar1": lambda: sapling(8, 2.6, RED + SM, .095, lod=1),
    "shrubfar0": lambda: shrub(1, uvs=SM, size=.075, dens=.75, lod=1), "shrubfar1": lambda: shrub(2, 1.1, 7, SM + RED, .065, dens=.8, lod=1), "shrubfar2": lambda: shrub(3, 1.9, 6, lod=1),
    "violetfar0": lambda: flowers(1, "violet", lod=1), "goldfar0": lambda: flowers(2, "gold", 5, lod=1), "erythrofar0": lambda: flowers(3, "erythro", 5, .20, 1), "pulsafar0": lambda: flowers(4, "pulsa", 2, .10, 1), "starfar0": lambda: flowers(5, "star", 6, .14, 1),
    "reedfar0": lambda: grass(5, 24, .95, .0036, .8, True, .12, 1), "reedfar1": lambda: grass(6, 18, .80, .0034, .9, True, .2, 1),
    "fern0": lambda: fern(1), "fern1": lambda: fern(2, 6, .44), "sprout0": lambda: sprout(1), "sprout1": lambda: sprout(2, 4, .10),
    "violet0": lambda: flowers(1, "violet"), "gold0": lambda: flowers(2, "gold", 5), "erythro0": lambda: flowers(3, "erythro", 5, .20), "pulsa0": lambda: flowers(4, "pulsa", 2, .10), "star0": lambda: flowers(5, "star", 6, .14),
}
ROCKS = {
    "rock0": lambda: rock(1, 3), "rock1": lambda: rock(2, 3, (1.15, .60, .9), 9), "rock2": lambda: rock(3, 3, (.9, .85, 1.0), 6, .2),
    "rockfar0": lambda: rock(1, 2), "rockfar1": lambda: rock(2, 2, (1.15, .60, .9), 9), "rockfar2": lambda: rock(3, 2, (.9, .85, 1.0), 6, .2),
    "stone0": lambda: rock(4, 2, (1, .55, .8), 4), "stone1": lambda: rock(5, 2, (1, .7, .75), 5), "stone2": lambda: rock(6, 2, (1.1, .45, .9), 4),
    "stonefar0": lambda: rock(4, 1, (1, .55, .8), 4), "stonefar1": lambda: rock(5, 1, (1, .7, .75), 5), "stonefar2": lambda: rock(6, 1, (1.1, .45, .9), 4),
    "blockfar0": lambda: block(1, lod=1), "blockfar1": lambda: block(2, 26, (1, .48, .72), lod=1), "blockfar2": lambda: block(3, 34, (.85, .7, 1), lod=1), "blockfar3": lambda: block(4, 28, (1.2, .38, .85), lod=1),
    "chip0": lambda: block(5, 20, (1, .6, .8), lod=1), "chip1": lambda: block(6, 20, (1, .42, .7), lod=1), "chip2": lambda: block(7, 20, (.9, .7, 1), lod=1), "chip3": lambda: block(8, 20, (1.2, .4, .8), lod=1),
    "block0": lambda: block(1), "block1": lambda: block(2, 26, (1, .48, .72)), "block2": lambda: block(3, 34, (.85, .7, 1)), "block3": lambda: block(4, 28, (1.2, .38, .85)),
}
LEAVES = {"leaf0": lambda: leaf(1), "leaf1": lambda: leaf(4), "leaf2": lambda: leaf(9), "litter0": lambda: litter(21), "litter1": lambda: litter(22), "litter2": lambda: litter(23, 30, .46)}

if __name__ == "__main__":
    import sys, os
    from multiprocessing import Pool
    out = sys.argv[1]; os.makedirs(out, exist_ok=True)
    def one(q):
        k, l = q
        if l is not None: fn, a = TREES[k]; m = fn(lod=l, **a); np.savez(f"{out}/{k}_{l}.npz", **m.pack()); return k, l, *m.tris()
        if k in SMALL: m = SMALL[k](); np.savez(f"{out}/{k}.npz", **m.pack()); return k, "", *m.tris()
        d = {**ROCKS, **LEAVES}[k](); np.savez(f"{out}/{k}.npz", **d); return k, "", len(d.get("t_i", d.get("k_i"))), 0, 0
    with Pool(4) as pool:
        for r in pool.imap(one, [(k, l) for k in TREES for l in (0, 1)] + [(k, None) for k in [*SMALL, *ROCKS, *LEAVES]]): print("%-10s %s  줄기 %5d  가지 %5d  잎 %5d  합 %6d" % (*r, sum(r[2:])))
