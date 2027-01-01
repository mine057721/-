"""산 전체에 나무, 덤불, 꽃, 풀, 바위, 낙엽을 심는다. 실행: python forest.py <출력 폴더> <첫 칸의 instances.npz> [far 면 먼 숲만]
결과: scatter_<칸>.npz (이름마다 (n,16) = 3x4 행렬 + 난수, 밝기, 종류, 덧값), far_trees.npz, clumps.npz
나무의 종류는 plants.KINDS 의 순서, 덧값은 잎이 자란 정도(0..1). 길에서 먼 나무는 10 을 더해 늘 그림으로 그린다."""
import os, sys, time
import numpy as np
from multiprocessing import Pool
from scipy.spatial import cKDTree
import world as W, layout as L
from world import smooth, gnoise, noise2, B, by_s
from ground import BL, needle_k, dark_k, cover
from plants import KINDS, unit

OUT = sys.argv[1] if len(sys.argv) > 1 else "."; K = {k: i for i, k in enumerate(KINDS)}
S1, S2, S3, S4, S5, S6, S7, S8, S9, S10, S11, S12, S13, S14, S15, S16, S17 = W.SEG
POOL = None


def _info(a):
    x, z = a; y, o = W.height(x, z, True); e = .35; o.update(x=x, z=z, y=y, au=np.abs(o["u"]), pk=W.plain_k(x, z, o["cd"])); nx = -(W.height(x + e, z) - y) / e; nz = -(W.height(x, z + e) - y) / e; o["n"] = unit(np.stack([nx, np.ones_like(nx), nz], 1))
    f = o["first"] > .02; free = np.full(len(x), 9.)          # 첫 칸의 물가까지 거리
    if f.any(): ds, _, t = L.stream_d(x[f], z[f]); free[f] = np.minimum(np.where(t < L.st_end + 1, ds - .75, 9), np.minimum(L.lake_d(x[f], z[f]), L.pool_d(x[f], z[f]) - .25))
    free = np.minimum(free, o["db"] - o["wb"]); free = np.minimum(free, np.where(o["tt"] > .5, o["dt"] - o["wt"], 9)); o["free"] = np.minimum(free, o["dp"]); return o
def info(x, z):
    k = max(1, len(x) // 9000); R = POOL.map(_info, list(zip(np.array_split(x, k), np.array_split(z, k)))) if k > 1 else [_info((x, z))]; return {q: np.concatenate([r[q] for r in R]) for q in R[0]}
def pick(o, m): return {k: v[m] for k, v in o.items()}


def thin(p, r, seed, fixed=None):
    """서로 r 보다 가까운 점을 솎는다 (무작위 순서로 하나씩 놓아 보는 것과 같은 결과)"""
    n = len(p); r = np.broadcast_to(r, n); pr = np.random.default_rng(seed).permutation(n); alive = np.ones(n, bool); keep = np.zeros(n, bool)
    if fixed is not None and len(fixed): d, _ = cKDTree(fixed).query(p, workers=4); alive &= d > r
    q = cKDTree(p).query_pairs(float(r.max()), output_type="ndarray"); q = q[np.linalg.norm(p[q[:, 0]] - p[q[:, 1]], axis=1) < np.maximum(r[q[:, 0]], r[q[:, 1]])]; a = np.where(pr[q[:, 0]] < pr[q[:, 1]], q[:, 0], q[:, 1]); b = q.sum(1) - a       # a 가 먼저
    for _ in range(60):
        if not alive.any(): break
        m = alive[a] & alive[b]; a, b = a[m], b[m]; lose = np.zeros(n, bool); lose[b] = True; win = alive & ~lose; keep |= win; alive &= ~win; alive[b[win[a]]] = False
    return keep


def basis(yaw, scale, up=None):
    c, s = np.cos(yaw), np.sin(yaw); n = len(yaw); x = np.stack([c, np.zeros(n), -s], 1); up = np.tile([0., 1, 0], (n, 1)) if up is None else unit(up); x = unit(x - up * (x * up).sum(1, keepdims=True)); z = np.cross(x, up); sc = np.asarray(scale, float); return np.stack([x, up, z], -1) * (sc.reshape(n, 1, 1) if sc.ndim == 1 else sc.reshape(n, 1, 3))
def inst(pos, M, custom): n = len(pos); o = np.zeros((n, 16)); o[:, :12] = np.concatenate([M, pos[:, :, None]], 2).reshape(n, 12); o[:, 12:] = custom; return o


INST = {}
def put(name, a, s):
    """길 거리 s 로 칸을 나눠 담는다"""
    if len(a): INST.setdefault(name, []).append((np.asarray(a, "f4"), W.seg_of(s)))


def along(n, R, seed, a=-45., b=None):
    """길을 따라 폭 R 안에 고르게 뿌린 점"""
    r = np.random.default_rng(seed); s = r.uniform(a, b or S17 + 14, n); u = r.uniform(-R, R, n); p = W.path_at(s) + W.path_right(s) * u[:, None]; k = np.abs(W.path_uv(p[:, 0], p[:, 1])[0]) > np.abs(u) - .4; return p[k].T
def box(n, x0, x1, z0, z1, seed): r = np.random.default_rng(seed); return r.uniform(x0, x1, n), r.uniform(z0, z1, n)


def ledge(o): return (o["cd"] < -.9) | (o["cd"] > 8.2) | (o["ch"] < 5)            # 절벽 면이 아닌 곳
def cave_free(o, r=4.6): return ~((np.abs(o["ca"]) < r) & (o["cb"] > -10) & (o["cb"] < 1.5)) & ~((np.abs(o["ca"]) < 7.2) & (o["cb"] > -1.2) & (o["cb"] < 5.0))
_q = np.arange(0, W._smax, 2.); _qp, _qr = W.path_at(_q), W.path_right(_q); _qs = np.sign(W.cliff_d(*(_qp - _qr * 6).T)[0] - W.cliff_d(*(_qp + _qr * 6).T)[0])      # 절벽이 길의 오른쪽(+1)인지 왼쪽(-1)인지
def open_k(o):
    """절벽이 올려다보이게 나무를 비우는 정도: 절벽 발치의 돌밭과, 길에서 절벽 쪽으로 트인 자리"""
    foot = smooth(27, 15, o["cd"]) * (o["cd"] > 0) * (o["ch"] > 8); gap = smooth(S7 + 92, S7 + 116, o["s"]) * smooth(S7 + 222, S7 + 196, o["s"]) * (o["u"] * np.interp(o["s"], _q, _qs) > 0) * (o["cd"] > 0) * (o["cd"] < 70); return np.maximum(foot * .92, gap * .94)


# ================================================= 나무
def summit_k(x, z): c = W.path_at(S17 - 8.); return .42 + .58 * smooth(40, 125, np.hypot(x - c[0], z - c[1]) + 14 * gnoise(x, z, 26, 178))      # 정상 둘레는 바위가 많아 나무가 드물다
def slope_k(x, z, s): return .95 * smooth(S13 + 60, S14 + 20, s) * summit_k(x, z) * (.18 + .82 * smooth(-.42, .06, gnoise(x, z, 19, 187) + .35 * gnoise(x, z, 6, 188)))      # 비탈에도 군데군데 빈 데가 있다
def slope_kind(x, z, g):
    """능선 비탈의 나무 종류와 크기. 진달래는 떼를 지어 핀다"""
    n = len(x); a = g.random(n) < .10 + .72 * smooth(.02, .40, gnoise(x, z, 15, 60) + .35 * gnoise(x, z, 5, 61)); k = np.where(g.random(n) < .26, np.where(g.random(n) < .55, K["rpine0"], K["rpine1"]), np.where(g.random(n) < .5, K["dwarf0"], K["dwarf1"])); return np.where(a, K["azalea0"], k), np.where(a, g.uniform(.75, 1.25, n), np.where(k == K["rpine0"], g.uniform(.42, .80, n), g.uniform(.48, .95, n)))
def trees(first):
    t = time.time(); r = np.random.default_rng(11); keys = np.array(list(BL)); n = int(len(keys) * B * B * .55); q = keys[r.integers(len(keys), size=n)]; x, z = ((q + r.random((n, 2))) * B).T; o = info(x, z); au, s, mr, pk = o["au"], o["s"], o["mr"], o["pk"]; n1 = gnoise(x, z, 15, 30); n2 = gnoise(x, z, 34, 31); ring = smooth(33.9, 35.2, mr) * smooth(47, 41, mr)
    ta = o["talus"]; top = smooth(S13 - 10, S14, s); d = np.ones(n)                                 # d: 살아남을 확률
    d *= (au > o["hw"] + .85) & (o["free"] > .75) & cave_free(o) & ledge(o) & (o["first"] < .5) & (mr > 33.9); d *= 1 - .93 * ta; d *= 1 - open_k(o); d *= 1 - pk ** .5; edge = smooth(-14, -1, o["cd"]) * (o["ch"] > 6) * (o["cd"] < 0); d *= 1 - .55 * edge
    d *= by_s(s, [(-100, 1), (S10 + 20, .35), (S10 + 110, .30), (S11 - 30, .75), (S11 + 15, 1), (S13 + 30, 1), (S14, .60), (S14 + 60, .33), (S15 + 30, .42), (S16 - 40, .30), (S16 + 4, .05), (S17 + 40, .05)]); d *= np.where(W.TRICKLE.d(x, z)[0] < 1.2, 0, 1)
    d = np.where((np.hypot(x - W.SPR2[0], z - W.SPR2[1]) < 2.4), 0, d); away = smooth(22, 48, au)
    rad = 2.05 + .85 * smooth(-.4, .5, n1) + 1.0 * away; rad = np.where(dark_k(x, z, s) > .3, 1.75 + .5 * smooth(-.4, .5, n1) + .9 * away, rad); rad = np.where(ring > .4, 1.55, rad); rad = np.where((s > S3 - 10) & (s < S4) & (dark_k(x, z, s) < .1), rad * 1.18, rad); rad = np.where(top > .5, rad * .82, rad)
    m = r.random(n) < d; o = pick(o, m); rad = rad[m]; p = np.stack([o["x"], o["z"]], 1); k = thin(p, rad, 12, first[:, [3, 11]]); o = pick(o, k); x, z, s, au, mr = o["x"], o["z"], o["s"], o["au"], o["mr"]; n = len(x); r = np.random.default_rng(13); n2 = gnoise(x, z, 34, 31); n3 = gnoise(x, z, 12, 32)
    ring = smooth(33.9, 35.0, mr) * smooth(56, 44, mr); nk = needle_k(x, z, s, mr); dk = np.maximum(dark_k(x, z, s), ring); edge = smooth(-16, -2, o["cd"]) * (o["ch"] > 6) * (o["cd"] < 0); pine = np.clip(.05 + .55 * smooth(.12, .5, n2 + .3 * n3) + .9 * nk * (dk < .4) + .35 * edge, 0, .93); pine = np.where(o["db"] < 6, .04, pine)
    top = by_s(s, [(-100, 0), (S13 + 5, 0), (S13 + 50, .9), (S14, 1), (S17, 1)]); g = r.random(n); g2 = r.random(n); kind = np.where(g < .30, 0, np.where(g < .56, 1, np.where(g < .73, 2, 3))); P = np.where(g2 < .4, K["pine0"], np.where(g2 < .7, K["pine1"], K["pine2"])); kind = np.where(r.random(n) < pine, P, kind)
    ch = by_s(s, [(-100, .035), (S3, .02), (S4 + 60, .05), (S6, .06), (S8, .05), (S9, .14), (S11 - 10, .10), (S11 + 30, 0), (S17, 0)]) + .16 * smooth(-60, -20, o["cd"]) * (s > S9) * (s < S11); kind = np.where((r.random(n) < ch) & (nk < .5), K["cherry0"], kind)
    kind = np.where(r.random(n) < dk * .90, np.where(r.random(n) < .60 + .25 * ring, K["fir0"], K["fir1"]), kind); e = edge * smooth(-9, -3, o["cd"]); kind = np.where((r.random(n) < .8 * e), K["rpine0"], kind)
    kind = np.where(r.random(n) < top, np.where(r.random(n) < by_s(s, [(S13, .10), (S14 - 20, .20), (S14 + 20, .55), (S15, .5), (S16, .35)]), np.where(r.random(n) < .6, K["rpine0"], K["rpine1"]), np.where(r.random(n) < .55, K["dwarf0"], K["dwarf1"])), kind); sn = by_s(s, [(-100, .004), (S4, .02), (S5, .012), (S8, .02), (S11 + 20, .030), (S12, .02), (S13, .03), (S15, .035), (S17, .02)]); kind = np.where(r.random(n) < sn, K["snag0"], kind)
    sc = np.where(r.random(n) < .26, r.uniform(.52, .80, n), r.uniform(.82, 1.22, n)); sc = np.where(ring > .4, r.uniform(1.0, 1.32, n), sc); hi = smooth(S13, S14, s); sc *= 1 - .22 * hi * (kind != K["snag0"]) - .18 * smooth(S15, S16, s); sc = np.where((kind == K["snag0"]) & (hi > .5), sc * .62, sc); sc = np.where(np.isin(kind, [K["fir0"], K["fir1"]]) & (ring < .4), sc * r.uniform(.68, 1.05, n), sc)
    grow = np.clip(1.06 - (o["y"] - 60) / 300 + r.normal(0, .10, n) + .12 * gnoise(x, z, 60, 33), .20, 1.0); y = np.minimum.reduce([W.height(x + a, z + b) for a, b in ((0, 0), (.22, 0), (-.22, 0), (0, .22), (0, -.22))]) + .03; tilt = np.stack([o["n"][:, 0] * .12 + r.normal(0, .025, n), np.ones(n), o["n"][:, 2] * .12 + r.normal(0, .025, n)], 1); lean = np.isin(kind, [K["rpine0"], K["rpine1"], K["dwarf0"], K["dwarf1"]]); tilt[lean] += np.stack([r.normal(0, .10, n), np.zeros(n), r.normal(0, .10, n)], 1)[lean]
    T = inst(np.stack([x, y, z], 1), basis(r.uniform(0, 6.283, n), sc, tilt), np.stack([r.random(n), r.uniform(.84, 1.14, n), kind, grow + 10 * (au > 30)], 1)); put("trees", T, s)
    # 능선과 정상의 양옆 비탈: 길에서 떨어질수록 키 작은 나무와 진달래가 빽빽해져서 먼 숲과 이어진다 (늘 그림으로 그린다)
    g = np.random.default_rng(180); q = keys[[BL[tuple(k)] > 12 for k in keys.tolist()]]; q = q[g.integers(len(q), size=int(len(q) * B * B * .40))]; X, Z = ((q + g.random((len(q), 2))) * B).T; o = info(X, Z); m = (o["s"] > S13 + 60) & (o["au"] > 30) & (o["free"] > .75) & (o["mr"] > 60) & (g.random(len(X)) < slope_k(X, Z, o["s"]) * smooth(22, 46, o["au"])); o = pick(o, m); kd, w = slope_kind(o["x"], o["z"], g); k = thin(np.stack([o["x"], o["z"]], 1), np.where(kd == K["azalea0"], 1.75, 2.7), 183, np.stack([x, z], 1)); o = pick(o, k); kd, w = kd[k], w[k]; c = len(kd)
    put("trees", inst(np.stack([o["x"], o["y"] - .05, o["z"]], 1), basis(g.uniform(0, 6.283, c), w, np.stack([o["n"][:, 0] * .12 + g.normal(0, .1, c), np.ones(c), o["n"][:, 2] * .12 + g.normal(0, .1, c)], 1)), np.stack([g.random(c), g.uniform(.84, 1.14, c), kd, np.clip(1.06 - (o["y"] - 60) / 300 + g.normal(0, .1, c), .2, 1) + 10], 1)), o["s"]); print("비탈의 나무", c, "진달래", int((kd == K["azalea0"]).sum()))
    # 평원에 홀로 선 나무 몇 그루
    lone = [(W.S9 + 88, -21, "cherry0", 1.15), (W.S9 + 128, 24, "rpine1", 1.5), (W.S9 + 170, -30, "cherry0", .95), (W.S10 + 30, 17, "rpine0", 1.45), (W.S9 + 60, 14, "rpine0", 1.3)]; q = [W.path_at(a) + W.path_right(a) * b for a, b, _, _ in lone]; X, Z = np.array(q).T; put("trees", inst(np.stack([X, W.height(X, Z) - .02, Z], 1), basis(r.uniform(0, 6, len(q)), np.array([e[3] for e in lone])), np.stack([r.random(len(q)), np.ones(len(q)), [K[e[2]] for e in lone], np.full(len(q), .9)], 1)), np.array([e[0] for e in lone]))
    # 절벽의 턱에 매달린 소나무
    c = np.load(os.path.join(OUT, "cliffspots.npz")); p, nn = c["p"], c["n"]; m = len(p); a = r.random(m) < .55; X = p[a]; N_ = nn[a]; k = len(X); put("trees", inst(X - N_ * .12, basis(r.uniform(0, 6, k), r.uniform(.45, .95, k), N_ * .7 + np.array([0, .9, 0])), np.stack([r.random(k), r.uniform(.85, 1.1, k), np.where(r.random(k) < .45, K["rpine0"], K["rpine1"]), np.full(k, .5)], 1)), np.full(k, S7 + 100.)); X = p[~a]; N_ = nn[~a]; k = len(X); put("azalea1", inst(X - N_ * .03, basis(r.uniform(0, 6, k), r.uniform(.6, 1.0, k), N_ + np.array([0, .8, 0])), np.stack([r.random(k), r.uniform(.9, 1.1, k), np.ones(k), np.ones(k)], 1)), np.full(k, S7 + 100.))
    print("나무", n, {k_: int((kind == i).sum()) for k_, i in K.items()}, round(time.time() - t, 1), flush=True); return np.concatenate([a[:, [3, 11]] for a, _ in INST["trees"]] + [first[:, [3, 11]]])


# ================================================= 작은 것들
def scatter(names, xz, rad, dens, seed, sc, tilt=.3, lift=0.0, tint=(.85, 1.15), grow=None, flat=False, avoid=None, tread=False):
    x, z = xz; o = info(x, z); r = np.random.default_rng(seed); d = np.asarray(dens(o), float) * cave_free(o, 3.2) * ledge(o); m = r.random(len(x)) < d; o = pick(o, m)
    if not len(o["x"]): return o
    k = thin(np.stack([o["x"], o["z"]], 1), rad, seed + 1, avoid); o = pick(o, k); x, z, n = o["x"], o["z"], len(o["x"]); up = o["n"] * tilt + np.array([0, 1 - tilt, 0]); nm = r.integers(len(names), size=n); M = basis(r.uniform(0, 6.283, n), r.uniform(*sc, n), up); y = o["y"] + lift
    if tread: on = o["au"] < o["hw"]; y = np.where(on, W.tread(o["s"]) + lift, y)
    c = np.stack([r.random(n), r.uniform(*tint, n), np.zeros(n), np.ones(n) if grow is None else grow(o, r)], 1); A = inst(np.stack([x, y, z], 1), M, c)
    for i, nme in enumerate(names): q = nm == i; put(nme, A[q], o["s"][q])
    return o


def small(TP):
    t = time.time(); g1 = lambda o, w, s: gnoise(o["x"], o["z"], w, s); in1 = lambda o: o["first"] < .5; side = lambda o, lo, hi: (o["au"] > o["hw"] + lo) * smooth(hi, hi * .55, o["au"]); wood = lambda o: (1 - o["pk"]) * smooth(33.5, 35, o["mr"]) * (1 - .85 * o["talus"]) * (1 - .75 * open_k(o)); dry = lambda o, m: o["free"] > m
    n = {}
    def do(tag, *a, **k): q = scatter(*a, **k); n[tag] = n.get(tag, 0) + len(q["x"]); return q
    lf = lambda o, r: np.clip(1.05 - (o["y"] - 40) / 330 + r.normal(0, .12, len(o["y"])), .25, 1)
    do("어린나무", ["sapling0", "sapling1"], along(26000, 27, 50), 1.9, lambda o: in1(o) * side(o, .8, 26) * dry(o, .4) * wood(o) * smooth(-.25, .35, g1(o, 10, 40)) * by_s(o["s"], [(-100, .6), (S3 - 20, .6), (S3 + 20, .12), (S4 + 20, .3), (S5, .6), (S9, .5), (S11 + 20, .12), (S13, .3), (S14, 0), (S17, 0)]), 50, (.75, 1.2), grow=lf)
    do("덤불", ["shrub0", "shrub1", "shrub0", "shrub2"], along(70000, 25, 52), .95, lambda o: in1(o) * side(o, .5, 24) * dry(o, .3) * wood(o) * smooth(-.25, .30, g1(o, 6.5, 41)) * by_s(o["s"], [(-100, .7), (S3 - 20, .7), (S3 + 20, .25), (S4 + 20, .35), (S5, .7), (S9, .6), (S11 + 20, .12), (S13, .6), (S15, .45), (S17, .2)]), 52, (.7, 1.25), grow=lf)
    # ---- 진달래: 소나무 밑과 절벽 둘레, 평원의 넓은 떼, 높은 능선
    az = lambda o: np.maximum(smooth(.0, .38, g1(o, 13, 60) + .35 * g1(o, 5, 61)) * by_s(o["s"], [(-100, .10), (S2, .16), (S3 - 10, .30), (S3 + 30, .85), (S4 - 15, .8), (S4 + 20, .25), (S5, .35), (S7, .40), (S8, .65), (S9, .8), (S10 + 80, .5), (S11 - 10, .4), (S11 + 20, .0), (S13 + 5, .0), (S13 + 40, .85), (S15, .75), (S16 - 20, .6), (S16 + 10, .42), (S17, .36)]) * (1 - o["pk"]), o["pk"] * smooth(.06, .34, g1(o, 21, 62) + .3 * g1(o, 7, 63)) * smooth(o["hw"] + .9, o["hw"] + 2.6, o["au"] + g1(o, 6, 64)) * smooth(-.6, -2.4, o["cd"]))
    zone = lambda o: smooth(33.4, 35.5, o["mr"]) * (1 - .9 * o["talus"]) * (1 - .55 * open_k(o))
    AZ = ["azalea0", "azalea1", "azalea1", "azalea2"]; do("진달래", AZ, along(56000, 34, 54), 1.12, lambda o: side(o, .45, 60) * dry(o, .35) * zone(o) * az(o), 54, (.72, 1.18), tint=(.86, 1.12)); do("진달래", AZ, box(60000, 172, 470, -748, -610, 55), 1.18, lambda o: (o["au"] > 33.5) * (o["pk"] > .3) * az(o), 55, (.75, 1.2), tint=(.86, 1.12))
    do("생강나무", ["spice0"], along(9000, 22, 56), 2.6, lambda o: side(o, .8, 22) * dry(o, .3) * wood(o) * by_s(o["s"], [(-100, .10), (S2, .14), (S3, .03), (S4 + 40, .05), (S5, .16), (S6, .30), (S7, .14), (S9, .05), (S11, 0), (S17, 0)]), 56, (.8, 1.2)); do("조팝", ["spirea0"], along(12000, 24, 57), 1.3, lambda o: side(o, .7, 24) * dry(o, .4) * zone(o) * smooth(.1, .4, g1(o, 9, 65)) * by_s(o["s"], [(-100, .10), (S2, .0), (S6, .0), (S9, .05), (S9 + 50, .22), (S10 + 60, .55), (S11 - 15, .25), (S11, 0), (S17, 0)]), 57, (.75, 1.2))
    # ---- 고사리, 새싹, 풀꽃
    do("고사리", ["fern0", "fern1"], along(60000, 20, 58), .48, lambda o: side(o, .18, 19) * dry(o, .10) * wood(o) * smooth(-.15, .35, g1(o, 5, 66)) * np.maximum(by_s(o["s"], [(-100, .04), (S2, .06), (S3, .02), (S5, .22), (S6, .30), (S7 + 30, .16), (S9, .03), (S11, .10), (S11 + 30, .42), (S13, .22), (S13 + 30, .05), (S15, 0), (S17, 0)]), .85 * smooth(7, 1, o["free"])), 58, (.7, 1.3))
    do("새싹", ["sprout0", "sprout1"], along(80000, 8, 59), .42, lambda o: side(o, .06, 8) * dry(o, .1) * (1 - o["pk"]) * smooth(33, 35, o["mr"]) * smooth(-.35, .3, g1(o, 3, 67)) * by_s(o["s"], [(-100, .5), (S3 - 10, .6), (S3 + 20, .12), (S4 + 20, .2), (S5, .6), (S9, .5), (S11, .4), (S11 + 30, .10), (S13, .15), (S14, .15), (S17, 0)]), 59, (.7, 1.3))
    fl = lambda w, sd, a, b, pts: lambda o: side(o, .10, w) * dry(o, .1) * (1 - o["talus"]) * smooth(33, 35, o["mr"]) * smooth(a, b, g1(o, 4.2, sd) + .4 * g1(o, 1.4, sd + 1)) * by_s(o["s"], pts) * (1 - o["pk"])
    do("제비꽃", ["violet0"], along(42000, 6, 60), .5, fl(5.5, 70, .05, .4, [(-100, .5), (S3, .5), (S3 + 20, .2), (S5, .6), (S8, .4), (S9, .6), (S11 - 10, .5), (S11 + 10, 0), (S17, 0)]), 60, (.8, 1.25), tint=(.95, 1.1)); do("양지꽃", ["gold0"], along(42000, 6, 61), .5, fl(4.5, 72, .1, .45, [(-100, .5), (S2 + 20, .3), (S4, .3), (S4 + 40, .7), (S8, .7), (S11 - 10, .7), (S11 + 10, 0), (S13 + 30, .4), (S16, .5), (S17, .2)]), 61, (.8, 1.25), tint=(.95, 1.1))
    do("개별꽃", ["star0"], along(42000, 7, 62), .5, fl(6.5, 74, .08, .42, [(-100, .5), (S3 - 10, .7), (S3 + 10, .1), (S5, .7), (S7, .7), (S9, .2), (S11, .3), (S11 + 10, .12), (S13, 0), (S17, 0)]), 62, (.8, 1.25), tint=(.95, 1.1)); do("얼레지", ["erythro0"], along(60000, 13, 63), .55, lambda o: side(o, .25, 13) * dry(o, .3) * wood(o) * smooth(.12, .36, g1(o, 8, 76) + .3 * g1(o, 2.2, 77)) * by_s(o["s"], [(-100, .10), (S2, .3), (S3 - 10, .3), (S3 + 10, 0), (S5, .7), (S6, .9), (S7, .5), (S7 + 60, 0), (S10 + 60, .1), (S11 - 5, .6), (S11 + 20, .10), (S13, 0), (S17, 0)]), 63, (.8, 1.25), tint=(.95, 1.08))
    pl = lambda sd, a, b, w=46: lambda o: (o["pk"] > .25) * smooth(o["hw"] + .02, o["hw"] + .25, o["au"]) * smooth(a, b, g1(o, 5.5, sd) + .45 * g1(o, 1.7, sd + 1)) * smooth(w, w * .65, o["au"]) * smooth(-.5, -1.2, o["cd"])
    for q, (nm, sd, a, b, rd) in enumerate((("gold0", 80, -.10, .30, .85), ("violet0", 82, .0, .36, .85), ("star0", 84, -.06, .34, .85), ("pulsa0", 86, .0, .36, .75))): do("평원의 꽃", [nm], along(110000, 24, 64 + q, S9 + 10, S11 + 10), rd, pl(sd, a, b, 22), 64 + q, (.85, 1.35), tint=(.95, 1.12))
    # ---- 풀: 길가, 물가, 평원과 둥근 풀밭
    do("길가의 풀", ["grass0", "grass1", "grass2", "grass2"], along(260000, 7, 70), .27, lambda o: in1(o) * smooth(o["hw"] + .06, o["hw"] + .35, o["au"]) * dry(o, .05) * (1 - o["pk"]) * smooth(33.2, 34.5, o["mr"]) * np.clip(.8 * smooth(4.0, 1.4, o["au"] - o["hw"] + 1.1 * g1(o, 4.2, 42)) * smooth(-.30, .35, g1(o, 4, 43)) + .04, 0, 1) * by_s(o["s"], [(-100, .9), (S3 - 5, .9), (S3 + 20, .22), (S4, .3), (S4 + 40, .4), (S5, .8), (S8, .7), (S10, 1), (S11, .5), (S11 + 25, .08), (S13, .3), (S14, .9), (S17, 1)]), 70, (.65, 1.25))
    do("물가의 풀", ["grass1", "grass2"], along(60000, 24, 71, S6 - 20, S7 + 60), .30, lambda o: ((o["db"] > o["wb"] + .05) & (o["db"] < o["wb"] + 2.4)) * .45 * smooth(-.2, .3, g1(o, 3, 44)) * (o["au"] > o["hw"] + .1), 71, (.7, 1.2)); do("높은 곳의 풀", ["hay0"], along(60000, 24, 108, S13 + 30, S17 + 12), .62, lambda o: side(o, .30, 24) * smooth(.02, .34, g1(o, 4.6, 45)) * by_s(o["s"], [(S13 + 30, 0), (S14, .5), (S15, .5), (S16, .7), (S17, .7)]), 108, (.8, 1.25), tilt=1.0); do("높은 곳의 풀", ["grass0", "grass1"], along(90000, 24, 72, S13, S17 + 12), .36, lambda o: side(o, .1, 24) * smooth(.05, .4, g1(o, 4.6, 45)) * by_s(o["s"], [(S13, .1), (S14, .5), (S15, .5), (S16, .75), (S17, .7)]), 72, (.7, 1.3))
    # 평원과 풀밭: 넓은 조각을 빈틈없이 깔고, 길가에는 작은 조각을 심는다. 꽃은 종류마다 떼를 지어 핀다
    field = lambda o: (o["pk"] > .30) * smooth(o["hw"] + .86, o["hw"] + .98, o["au"]) * smooth(-.55, -.95, o["cd"]); F = [("goldlawn0", 80, 9.0), ("starlawn0", 84, 8.0), ("violawn0", 82, 7.0), ("erylawn0", 88, 8.0), ("mixlawn0", 90, 6.0)]; rows = lambda x0, x1, z0, z1, d, sd: (lambda i, j, r: (x0 + (i + (j % 2) * .5 + r.uniform(-.24, .24, i.shape)).ravel() * d, z0 + (j * .866 + r.uniform(-.22, .22, i.shape)).ravel() * d))(*np.meshgrid(np.arange((x1 - x0) / d), np.arange((z1 - z0) / d / .866)), np.random.default_rng(sd))      # 조금씩 흐트러진 벌집 모양으로 빈틈없이
    qx, qz = rows(165, 640, -790, -600, .86, 91); m = W.plain_k(qx, qz, W.cliff_d(qx, qz)[0]) > .30; o = info(qx[m], qz[m]); o = pick(o, np.random.default_rng(92).random(len(o["x"])) < field(o)); w = np.stack([smooth(.02, .36, g1(o, z, sd) + .40 * g1(o, 2.2, sd + 1)) for _, sd, z in F], 1); r = np.random.default_rng(94); bl = w.argmax(1); on = r.random(len(bl)) < w.max(1) * .92; dr = g1(o, 15, 95) + .5 * g1(o, 4, 96)
    kind = np.where(on, bl, np.where(r.random(len(bl)) < smooth(-.10, .45, dr), 5, 6)); own = dict(rad=.01, sc=(.92, 1.18), tilt=1.0, tint=(.92, 1.08))
    for j in range(7): q = pick(o, kind == j); names_ = [F[j][0]] if j < 5 else ["mead0", "mead1"] if j == 5 else ["turf0", "turf1", "turf2"]; do("평원의 꽃밭" if j < 5 else "평원의 풀", names_, (q["x"], q["z"]), dens=lambda o: np.ones(len(o["x"])), seed=97 + j, **own)
    rim = lambda o: smooth(o["hw"] - .04, o["hw"] + .42, o["au"] + .15 * g1(o, 1.2, 46)) * (o["au"] < o["hw"] + 1.22); do("평원의 길가", ["sod0", "sod1", "sod2", "sod1"], along(110000, 2.6, 104, S9 - 14, S11 + 5), .24, lambda o: (o["pk"] > .25) * rim(o) * smooth(-.35, -.7, o["cd"]) * .85, 104, (.8, 1.15), tilt=1.0, tint=(.92, 1.08)); do("평원 가장자리", ["sod1", "sod2", "hay0"], along(200000, 62, 105, S9 - 20, S11 + 15), .55, lambda o: (o["pk"] > .05) * (o["pk"] < .42) * smooth(o["hw"] + .2, o["hw"] + .5, o["au"]) * smooth(-.3, -.6, o["cd"]) * smooth(-.2, .3, g1(o, 3, 106)), 105, (.85, 1.2), tilt=1.0)
    do("평원의 풀", ["grass0", "grass1"], along(120000, 40, 74, S9, S11 + 5), 1.3, lambda o: (o["pk"] > .2) * smooth(o["hw"] + .1, o["hw"] + .4, o["au"]) * smooth(.05, .40, g1(o, 6, 47)) * .40 * smooth(-.35, -.8, o["cd"]), 74, (.6, 1.0))
    c = W.MEADOW; do("둥근 풀밭", ["turf0", "turf2", "turf1", "turf0"], rows(c[0] - 35, c[0] + 35, c[1] - 35, c[1] + 35, .84, 75), .01, lambda o: (o["mr"] < 34.1) * smooth(o["hw"] + .84, o["hw"] + .96, o["au"]), 75, (.95, 1.2), tint=(.95, 1.06), tilt=1.0); do("풀밭의 길가", ["sod0", "sod1", "sod0"], box(110000, c[0] - 35, c[0] + 35, c[1] - 35, c[1] + 35, 107), .24, lambda o: (o["mr"] < 34.4) * np.maximum(rim(o) * .9, .22 * (o["au"] < o["hw"] - .05)), 107, (.7, 1.05), tint=(.95, 1.06), tilt=1.0)
    do("억새", ["reed0", "reed1"], along(60000, 26, 76, S10 - 40, S11 + 10), .50, lambda o: side(o, .35, 26) * smooth(-.12, .22, g1(o, 11, 48) + .2 * g1(o, 3, 49)) * by_s(o["s"], [(S10 - 40, 0), (S10 + 10, .7), (S10 + 100, 1), (S11 - 40, .8), (S11, 0)]), 76, (.8, 1.45), tilt=.1); do("억새", ["reed1"], along(20000, 22, 77, S14, S17 + 12), .7, lambda o: side(o, .3, 22) * smooth(.15, .4, g1(o, 7, 50)) * .5, 77, (.5, .85), tilt=.1)
    do("가지", ["branch0", "branch1"], along(20000, 18, 78), 1.35, lambda o: in1(o) * side(o, .35, 18) * dry(o, .2) * wood(o) * .5 * (o["s"] < S14), 78, (.7, 1.3), tilt=1.0, lift=.01); tr = cKDTree(TP); do("쓰러진 나무", ["deadfall0", "deadfall1"], along(16000, 24, 79), 8.0, lambda o: in1(o) * (o["au"] > 4.4) * dry(o, 1.5) * wood(o) * (tr.query(np.stack([o["x"], o["z"]], 1))[0] > .8) * by_s(o["s"], [(-100, .07), (S9, .07), (S11, .14), (S13, .12), (S14, 0), (S17, 0)]), 79, (.85, 1.2), tilt=1.0)
    print("작은 것", n, round(time.time() - t, 1), flush=True)


# ================================================= 바위
def stone(names, x, z, size, seed, sink=.35, tint=1.0, wet=0., flat=1., up_k=.5, jit=.16, y=None):
    """돌을 땅에 박는다. size 는 반지름쯤"""
    q = np.random.default_rng(seed); n = len(x)
    if not n: return
    size = np.broadcast_to(size, n).astype(float); th = np.arange(6) * np.pi / 3; ring = W.height((x[:, None] + np.cos(th) * size[:, None] * .75).ravel(), (z[:, None] + np.sin(th) * size[:, None] * .75).ravel()).reshape(n, 6); mid = W.height(x, z); yy = (.35 * mid + .65 * ring.min(1) + size * (.55 - sink * 1.2) * .6) if y is None else y
    nx = (ring[:, 3] - ring[:, 0]) / (1.5 * size); nz = (ring[:, 4] + ring[:, 5] - ring[:, 1] - ring[:, 2]) / (2.6 * size); up = unit(np.stack([nx, np.ones(n), nz], 1)) * up_k + np.array([0, 1 - up_k, 0]) + q.normal(0, jit, (n, 3)); sc = size[:, None] * q.uniform(.82, 1.2, (n, 3)) * np.array([1, 1, 1]); sc[:, 1] *= flat; A = inst(np.stack([x, yy, z], 1), basis(q.uniform(0, 6.283, n), sc, up), np.stack([q.random(n), np.full(n, tint) * q.uniform(.85, 1.12, n), np.broadcast_to(wet, n), np.zeros(n)], 1)); s = W.path_uv(x, z)[1]; k = q.integers(len(names), size=n)
    for i, nm in enumerate(names): put(nm, A[k == i], s[k == i])


def spread(n, R, seed, a, b, dens, sizes, power=2.0, gap=.75):
    """돌의 자리와 크기를 뽑는다. 큰 돌부터 놓고 겹치지 않게"""
    x, z = along(n, R, seed, a, b); o = info(x, z); r = np.random.default_rng(seed + 1); m = r.random(len(x)) < dens(o); o = pick(o, m); n = len(o["x"]); size = sizes[0] + (sizes[1] - sizes[0]) * r.random(n) ** power; m = o["au"] > o["hw"] + size * .85 + .05; o, size = pick(o, m), size[m]; k = thin(np.stack([o["x"], o["z"]], 1), size * 2 * gap, seed + 2); return pick(o, k), size[k]


def rocks():
    t = time.time(); RK, ST, BK, CH = ["rock0", "rock1", "rock2"], ["stone0", "stone1", "stone2"], ["block0", "block1", "block2", "block3"], ["chip0", "chip1", "chip2", "chip3"]; in1 = lambda o: o["first"] < .5; g1 = lambda o, w, s: gnoise(o["x"], o["z"], w, s); ok = lambda o: cave_free(o, 3.4) * ledge(o) * (o["mr"] > 35.5) * in1(o)
    o, s = spread(9000, 40, 100, -30, S14, lambda o: ok(o) * (o["free"] > .8) * (1 - o["pk"] * .8) * smooth(.12, .5, g1(o, 19, 90)) * by_s(o["s"], [(-100, .10), (S3, .05), (S4, .16), (S5, .14), (S7, .3), (S9, .12), (S10, .06), (S11, .05), (S13, .12), (S14, .3)]), (.30, 1.35), 2.4); stone(RK, o["x"], o["z"], s, 101, .48)
    def chips(x, z, s, seed, sink, **k): m = s < .21; stone(CH, x[m], z[m], s[m], seed, sink, **k); stone(BK, x[~m], z[~m], s[~m], seed + 500, sink, **k)      # 손바닥보다 큰 조각은 모서리가 닳은 모양으로
    # 돌무더기 비탈: 큰 것, 중간 것, 잔 것
    ta = lambda o: ok(o) * o["talus"]; o1, s1 = spread(26000, 52, 102, S4, S5, lambda o: ta(o) * .16, (.75, 1.55), 1.7, .70); stone(BK, o1["x"], o1["z"], s1, 103, .34, up_k=.75, jit=.22); big = np.stack([o1["x"], o1["z"]], 1); o, s = spread(90000, 44, 104, S4, S5, lambda o: ta(o) * .75, (.34, .82), 1.4, .62); d, i = cKDTree(big).query(np.stack([o["x"], o["z"]], 1)); m = d > s1[i] * .82; stone(BK, o["x"][m], o["z"][m], s[m], 105, .24, up_k=.6, jit=.3); o, s = spread(60000, 22, 106, S4, S5, lambda o: ta(o) * .6, (.10, .30), 1.6, .8); stone(CH, o["x"], o["z"], s, 107, .30, jit=.3)
    # 절벽 밑에 떨어진 큰 돌
    base = lambda o: ok(o) * (o["ch"] > 8) * smooth(30, 11, o["cd"]) * (o["cd"] > 8.4); o, s = spread(26000, 34, 108, S7 - 20, S9, lambda o: base(o) * .34, (.55, 2.1), 1.9, .72); stone(BK[:3], o["x"], o["z"], s, 109, .38, up_k=.4, jit=.24); o, s = spread(30000, 26, 110, S7 - 20, S9, lambda o: base(o) * .5, (.12, .5), 1.8, .8); chips(o["x"], o["z"], s, 111, .34, jit=.3)
    # 굴 둘레
    q = np.random.default_rng(112); m = 34; a = q.uniform(-7.5, 7.5, m); b = q.uniform(-7.5, .6, m); k = np.abs(a) > 2.6 + .25 * (b + 8); a, b = a[k], b[k]; p = W.CAVE_M + W.CAVE_AL * a[:, None] + W.CAVE_IN * b[:, None]; au = np.abs(W.path_uv(p[:, 0], p[:, 1])[0]); k = au > 1.7; stone(RK + BK[:2], p[k, 0], p[k, 1], .16 + .75 * q.random(k.sum()) ** 1.8, 113, .42)
    # 계곡: 물속과 물가의 바위. 물에 닿은 것은 젖고, 나머지는 이끼가 낀다
    Bk = W.BROOK; c = W.path_uv(Bk.x, Bk.z); on = np.where(np.abs(c[0]) < 62)[0]; t0, t1 = Bk.t[on[0]], Bk.t[on[-1]]
    def bank(step, lo, hi, off, seed, power, keep, **k):
        q = np.random.default_rng(seed); t_ = np.arange(t0, t1, step); t_ = t_ + q.uniform(-step, step, len(t_)); w = Bk.at("w", t_); o_ = q.choice([-1, 1], len(t_)) * (w * off[0] + q.uniform(0, 1, len(t_)) ** 1.4 * off[1]); i = np.clip((t_ / .2).astype(int), 0, len(Bk.t) - 1); l = np.hypot(Bk.dx[i], Bk.dz[i]); x, z = Bk.at("x", t_) - Bk.dz[i] / l * o_, Bk.at("z", t_) + Bk.dx[i] / l * o_; size = lo + (hi - lo) * q.random(len(t_)) ** power; u, s = W.path_uv(x, z); m = (np.abs(u) > W.half(s) + size * .85) & (np.abs(s - 1189) > 1.4) & (q.random(len(t_)) < keep); x, z, size = x[m], z[m], size[m]; kk = thin(np.stack([x, z], 1), size * 1.25, seed + 1); x, z, size = x[kk], z[kk], size[kk]; d, _ = Bk.d(x, z); w = Bk.at("w", _); stone(k["names"], x, z, size, seed + 2, k.get("sink", .42), wet=smooth(w + size * .6 + .15, w * .7, d), jit=.2)
    bank(.75, .42, 1.55, (.95, 3.4), 120, 1.9, .85, names=RK); bank(.42, .22, .62, (.55, 1.5), 123, 1.5, .9, names=RK + ST); bank(.12, .07, .26, (.10, 1.9), 126, 1.8, .9, names=ST); bank(2.6, .5, 1.1, (.05, .5), 129, 1.4, .7, names=RK, sink=.50)
    # 작은 샘 둘레
    q = np.random.default_rng(130); a = np.arange(0, 6.28, .33) + q.uniform(-.08, .08, 20)[:len(np.arange(0, 6.28, .33))]; d = W.SPR2[2] * (1 + .12 * np.sin(a * 3)) + q.uniform(.08, .22, len(a)); x, z = W.SPR2[0] + np.cos(a) * d, W.SPR2[1] + np.sin(a) * d; m = W.TRICKLE.d(x, z)[1] > W.TRICKLE.t[-1] - .3; m |= W.TRICKLE.d(x, z)[0] > .35; stone(ST + RK, x[m], z[m], q.uniform(.13, .30, m.sum()), 131, .32, wet=.4); al = np.array([W.SPR2[0], W.SPR2[1]]) - W.path_at(S11 + 108); al = al / np.linalg.norm(al); pr = np.array([-al[1], al[0]]); p = np.array([W.SPR2[:2]] * 5) + al * np.array([[1.05], [.95], [1.25], [.5], [.35]]) + pr * np.array([[.0], [1.0], [-1.05], [1.45], [-1.4]]); stone(RK, p[:, 0], p[:, 1], np.array([.95, .7, .8, .5, .45]), 132, .40)
    # 능선과 정상: 납작한 너럭바위, 모난 바위
    rd = lambda o: ok(o) * by_s(o["s"], [(S13, .03), (S13 + 60, .10), (S14 - 30, .3), (S14 + 20, .9), (S15 - 10, .8), (S15 + 40, .5), (S16 - 20, .6), (S16 + 10, .5), (S17, .35), (S17 + 10, .3)]) * smooth(-.25, .30, g1(o, 9, 91)); o, s = spread(22000, 30, 140, S13, S17 + 12, lambda o: rd(o) * .40, (.7, 2.3), 1.8, .78); m = (o["s"] < S16 + 4) | (s < 1.3); stone(["block1", "block3", "block3", "block0"], o["x"][m], o["z"][m], s[m], 141, .46, flat=.85, up_k=.85, jit=.10); o, s = spread(40000, 24, 142, S13, S17 + 12, lambda o: rd(o) * .5, (.12, .62), 1.8, .85); chips(o["x"], o["z"], s, 143, .40, jit=.22)
    o, s = spread(9000, 34, 144, S9, S11, lambda o: ok(o) * o["pk"] * smooth(.18, .5, g1(o, 14, 92)) * .30 + ok(o) * .6 * smooth(-9, -1.5, o["cd"]) * (o["cd"] < -.8) * (o["ch"] > 6) * (o["s"] < S10), (.25, 1.25), 2.0, .9); stone(RK + ["block3"], o["x"], o["z"], s, 145, .5)      # 평원에 드문드문, 절벽 위 가장자리
    # 정상: 닳아서 둥글어진 큰 바위 몇 덩이
    q = np.array([(-8.5, -7.0, 2.1), (-11.2, -4.2, 1.35), (-6.3, -10.2, 1.1), (7.6, -9.4, 1.8), (10.4, -7.0, 1.15), (12.8, 5.2, 2.3), (10.6, 8.6, 1.3), (-13.5, 5.5, 1.7), (15.2, 1.4, 1.2)]); c = W.path_at(S17); p = c + q[:, :2]; u, s_ = W.path_uv(*p.T); m = np.abs(u) > W.half(s_) + q[:, 2] * .9; stone(RK, p[m, 0], p[m, 1], q[m, 2], 146, .50, flat=.8)
    # 길가의 잔돌
    q = np.random.default_rng(150); s_ = q.uniform(L.z_to_s(-100), S17, 15000); w = W.half(s_); o_ = q.choice([-1, 1], len(s_)) * (w + np.abs(q.normal(0, .35, len(s_))) + .02); k = q.random(len(s_)) < by_s(s_, [(-100, .32), (S3, .25), (S3 + 20, .08), (S4 + 20, .5), (S5, .3), (S7, .4), (S9, .45), (S9 + 50, .12), (S11, .10), (S13, .15), (S13 + 60, .5), (S17, .7)]) * (np.abs(s_ - 1189) > 3) * ((s_ < W.DECK[0] - 1) | (s_ > W.DECK[1] + 1)); s_, o_ = s_[k], o_[k]; p = W.path_at(s_) + W.path_right(s_) * o_[:, None]; m = (W.meadow_r(*p.T) > 35) & (W.first(*p.T) < .5) & (W.TRICKLE.d(*p.T)[0] > .5); stone(ST, p[m, 0], p[m, 1], .035 + .15 * q.random(m.sum()) ** 2.2, 151, .45)
    print("바위", {k: sum(len(a) for a, _ in v) for k, v in INST.items() if k[:4] in ("rock", "ston", "bloc", "chip")}, round(time.time() - t, 1), flush=True)


def leaves():
    r = np.random.default_rng(160); n = 150000; s = r.uniform(L.z_to_s(-97), S14 + 40, n); hw = W.half(s); mode = r.random(n); u = np.where(mode < .5, r.choice([-1, 1], n) * (hw + np.abs(r.normal(0, .6, n))), np.where(mode < .75, r.choice([-1, 1], n) * (hw - np.abs(r.normal(0, .18, n))), r.uniform(-hw, hw, n))); p = W.path_at(s) + W.path_right(s) * u[:, None]; x, z = p.T
    k = r.random(n) < (.35 + .65 * smooth(-.35, .4, gnoise(x, z, 1.9, 51))) * by_s(s, [(-100, .95), (S3 - 5, .95), (S3 + 25, .22), (S4 + 10, .3), (S4 + 50, .25), (S5, .8), (S6, .9), (S7 + 40, .7), (S8, .45), (S9, .3), (S9 + 30, .0), (S11 - 20, .1), (S11, .5), (S11 + 25, .12), (S12, 0), (S13 + 5, .1), (S13 + 40, .6), (S14 + 40, .2)]) * ((s < W.DECK[0] - 1) | (s > W.DECK[1] + 1)); s, x, z, u, hw = s[k], x[k], z[k], u[k], hw[k]; o = info(x, z); m = (o["free"] > .1) & (o["mr"] > 35) & cave_free(o, 2.0) & (o["first"] < .6); s, x, z, u, hw = s[m], x[m], z[m], u[m], hw[m]; o = pick(o, m); n = len(x); on = np.abs(u) < hw - .05
    y = np.where(on, W.tread(s), o["y"]); nn = np.where(on[:, None], [[0, 1, 0]], o["n"]) + r.normal(0, .10, (n, 3)); sc = r.uniform(.085, .160, n); fl = np.where(r.random(n) < .3, -1, 1); M = basis(r.uniform(0, 6.283, n), np.stack([sc, sc * fl, sc], 1), nn); C = np.stack([r.integers(0, 8, n), r.uniform(.65, 1.2, n), r.random(n), np.zeros(n)], 1); A = inst(np.stack([x, y + np.where(fl < 0, .020, .010), z], 1), M, C); k = r.integers(3, size=n)
    for i in range(3): put(f"leaf{i}", A[k == i], s[k == i])
    print("낙엽", n, flush=True)


def litter():
    """낙엽 더미: 낙엽이 덮인 땅에 깔되, 길에서 비스듬히 보이는(길에서 멀어지며 내려가는) 비탈일수록 많이. 납작한 바닥 그림만으로는 줄무늬처럼 보인다"""
    x, z = along(260000, 13, 165); o = info(x, z); C, D = cover(o["x"], o["z"], o["y"], o["n"], o); k = (1 - C).prod(1) * (1 - D).prod(1); e = W.path_right(o["s"]) * np.sign(o["u"])[:, None]; fall = o["n"][:, 0] * e[:, 0] + o["n"][:, 2] * e[:, 1]; r = np.random.default_rng(166)
    m = (r.random(len(k)) < k * (.22 + .78 * smooth(-.05, .30, fall)) * smooth(-.55, .10, gnoise(o["x"], o["z"], 2.1, 167)) * smooth(13, 10, o["au"])) & (o["au"] > o["hw"] + .22) & (o["free"] > .12) & (o["mr"] > 36) & cave_free(o, 2.4) & ledge(o); o = pick(o, m); a = thin(np.stack([o["x"], o["z"]], 1), .43, 168); o = pick(o, a); n = len(o["x"])
    A = inst(np.stack([o["x"], o["y"], o["z"]], 1), basis(r.uniform(0, 6.283, n), r.uniform(.85, 1.2, n), o["n"]), np.stack([r.random(n), r.uniform(.82, 1.08, n), np.zeros(n), np.zeros(n)], 1)); j = r.integers(3, size=n)
    for i in range(3): put(f"litter{i}", A[j == i], o["s"][j == i])
    print("낙엽 더미", n, flush=True)


# ================================================= 먼 숲
def far_slopes(have, inbl, tr):
    """능선에서 건너다보이는 비탈: 드문드문한 먼 나무 사이를 키 작은 나무와 진달래로 채운다"""
    g = np.random.default_rng(185); x, z = g.uniform(100, 800, 190000), g.uniform(-1800, -1000, 190000); d, _ = tr.query(np.stack([x, z], 1), workers=4); m = (d < 235) & ~inbl(x, z); x, z, d = x[m], z[m], d[m]; q = np.array_split(np.arange(len(x)), 24); y = np.concatenate([v[0] for v in POOL.map(_far, [(x[a], z[a]) for a in q])]); m = g.random(len(x)) < smooth(340, 378, y + 14 * gnoise(x, z, 60, 31)) * slope_k(x, z, S15) * smooth(235, 150, d); x, z, y = x[m], z[m], y[m]
    kd, w = slope_kind(x, z, g); k = thin(np.stack([x, z], 1), np.where(kd == K["azalea0"], 1.9, 2.9), 186, have); x, z, y, kd, w = x[k], z[k], y[k], kd[k], w[k]; n = len(x); print("먼 비탈의 나무", n, "진달래", int((kd == K["azalea0"]).sum())); return np.stack([x, y - .15, z, w, kd, np.clip(1.06 - (y - 60) / 300 + g.normal(0, .10, n), .2, 1), g.random(n), g.uniform(.84, 1.14, n)], 1)
def far():
    """길에서 먼 비탈의 나무(그림 한 그루씩)와, 더 먼 산의 나무 떼(여덟 그루쯤을 그림 한 장으로)"""
    t = time.time(); r = np.random.default_rng(170); s = np.arange(-60, W._smax, 3.); tr = cKDTree(W.path_at(s)); x = r.uniform(-420, 1240, 330000); z = r.uniform(-1800, 460, 330000); d, i = tr.query(np.stack([x, z], 1), workers=4); inbl = lambda x, z: np.array([(a, b) in BL for a, b in zip((x // B).astype(int).tolist(), (z // B).astype(int).tolist())]); m = (d < 330) & ~inbl(x, z) & (r.random(len(x)) < 1.05 - d / 520); x, z, i = x[m], z[m], i[m]; k = thin(np.stack([x, z], 1), 4.3, 171); x, z, s_ = x[k], z[k], s[i[k]]; q = np.array_split(np.arange(len(x)), 24); o = {}
    R = POOL.map(_far, [(x[a], z[a]) for a in q]); y, pk, cd, ch, rock, lake = [np.concatenate(v) for v in zip(*R)]; m = (pk < .25) & (rock < .5) & (lake > 3) & ((cd < -1) | (cd > 9) | (ch < 5)); x, z, y, s_ = x[m], z[m], y[m], s_[m]; n = len(x); kind, sc, grow = species(x, z, y, r); a = np.stack([x, y - .35, z, sc, kind, grow, r.random(n), r.uniform(.84, 1.14, n)], 1); a = a[np.random.default_rng(172).random(n) < summit_k(x, z)]; a = np.concatenate([a, far_slopes(a[:, [0, 2]], inbl, tr)]); np.savez(os.path.join(OUT, "far_trees.npz"), a=a.astype("f4")); print("먼 나무", len(a), round(time.time() - t, 1), flush=True)
    X, Z = np.meshgrid(np.arange(-690, 1500, 17.), np.arange(-2090, 600, 15.)); X = (X + (np.arange(X.shape[0])[:, None] % 2) * 8.5 + r.normal(0, 3.2, X.shape)).ravel(); Z = (Z + r.normal(0, 3, Z.shape)).ravel(); q = np.array_split(np.arange(len(X)), 24); R = POOL.map(_far, [(X[a], Z[a]) for a in q]); y, pk, cd, ch, rock, lake = [np.concatenate(v) for v in zip(*R)]; m = (pk < .15) & (rock < .45) & (lake > 9) & ((cd < -7) | (cd > 14) | (ch < 5)) & (W.meadow_r(X, Z) > 45) & (W.talus_k(X, Z, *W.path_uv(X, Z)) < .4); X, Z, y = X[m], Z[m], y[m]; n = len(X); kind, sc, grow = species(X, Z, y, r); con = np.isin(kind, [K["pine0"], K["pine1"], K["pine2"], K["rpine0"], K["rpine1"]]); f = np.isin(kind, [K["fir0"], K["fir1"]]); low = np.isin(kind, [K["dwarf0"], K["dwarf1"]]); c = np.where(f, 3, np.where(con, 2, np.where(low, 4, np.where(grow > .62, 0, 1)))); np.savez(os.path.join(OUT, "clumps.npz"), a=np.stack([X, y, Z, r.uniform(.85, 1.2, n), c, r.random(n), r.uniform(.86, 1.12, n), np.zeros(n)], 1).astype("f4")); print("나무 떼", n, np.bincount(c), round(time.time() - t, 1), flush=True)


def _far(a): x, z = a; y, o = W.height(x, z, True); rock = smooth(S15 + 60, S16, o["s"]) * smooth(60, 20, np.abs(o["u"])); lk = np.full(len(x), 99.); m = (np.abs(x - 28) < 60) & (np.abs(z + 14) < 70); lk[m] = L.lake_d(x[m], z[m]); return y, W.plain_k(x, z, o["cd"]), o["cd"], o["ch"], rock, lk
def species(x, z, y, r):
    """길에서 먼 곳의 나무 종류: 높이와 골짜기에 따라"""
    n = len(x); n2 = gnoise(x, z, 60, 31) + .4 * gnoise(x, z, 22, 32); _, s = W.path_uv(x, z); d = np.hypot(x - W.path_at(s)[:, 0], z - W.path_at(s)[:, 1]); nk = needle_k(x, z, s) * smooth(170, 80, d); dk = np.maximum(dark_k(x, z, s) * smooth(210, 110, d), smooth(80, 60, W.meadow_r(x, z))); dk = np.maximum(dk, .55 * smooth(.2, .5, gnoise(x, z, 130, 34)) * smooth(230, 300, y) * smooth(400, 340, y)); hi = smooth(352, 395, y + 14 * n2); kind = np.array([0, 1, 2, 3])[r.integers(4, size=n)]; g = r.random(n)
    kind = np.where(r.random(n) < np.clip(.08 + .6 * smooth(.12, .5, n2) + .8 * nk, 0, .9), np.where(g < .4, 4, np.where(g < .7, 5, 6)), kind); kind = np.where(r.random(n) < .045, K["cherry0"], kind); kind = np.where(r.random(n) < dk * .9, np.where(r.random(n) < .65, K["fir0"], K["fir1"]), kind); kind = np.where(r.random(n) < hi, np.where(r.random(n) < .3, K["rpine0"], np.where(r.random(n) < .5, K["dwarf0"], K["dwarf1"])), kind); return kind, r.uniform(.85, 1.3, n), np.clip(1.06 - (y - 60) / 300 + r.normal(0, .10, n), .2, 1)


if __name__ == "__main__":
    if sys.argv[3:] == ["far"]: POOL = Pool(4); far(); POOL.close(); sys.exit()
    f1 = np.load(sys.argv[2]); keep = {}
    for k in f1.files:                               # 첫 칸은 전에 심은 것을 그대로 쓴다
        if k == "far_trees": continue
        a = f1[k].astype("f4"); m = W.first(a[:, 3].astype(float), a[:, 11].astype(float)) > .5; a = a[m]
        if k == "trees": gr = np.random.default_rng(1).uniform(.8, 1, len(a)); a[:, 15] = gr + 10 * (a[:, 15] > 28); c = np.random.default_rng(2).random(len(a)) < .035; a[c & (a[:, 14] < 4), 14] = K["cherry0"]
        elif k[:4] in ("sapl", "shru"): a[:, 15] = 1
        s = W.path_uv(a[:, 3].astype(float), a[:, 11].astype(float))[1]; keep[k] = a; INST[k] = [(a, W.seg_of(s))]
    POOL = Pool(4); TP = trees(keep["trees"]); small(TP); rocks(); leaves(); litter(); POOL.close(); tot = np.zeros(17, int)
    for k in INST:                                   # 위쪽 칸은 하늘이 트여서, 길에 바짝 붙은 진달래가 눈앞을 가린다
        if k[:6] == "azalea":
            for i, (a, s) in enumerate(INST[k]): u, q = W.path_uv(a[:, 3].astype(float), a[:, 11].astype(float)); m = (s < 13) | (np.abs(u) > W.half(q) + 1.05); INST[k][i] = (a[m], s[m])
    for g in range(1, 17):
        o = {k: np.concatenate([a[s == g] for a, s in v]) for k, v in INST.items()}; o = {k: v for k, v in o.items() if len(v)}; np.savez(os.path.join(OUT, f"scatter_{g:02d}.npz"), **o); tot[g] = sum(map(len, o.values()))
    print("칸마다", tot[1:].tolist(), "모두", tot.sum())
    POOL = Pool(4); far(); POOL.close()
