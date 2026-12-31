"""화강암 절벽. 땅의 가파른 면을 따라가며 그 앞에 덧씌운다.
큰 모양(세로로 갈라진 덩어리, 물러나는 턱, 벗겨진 켜)은 삼각형으로, 손바닥만 한 요철은 절벽만의 그림 한 장(cliff_n)으로 만든다.
그림: R, G = 면이 보는 쪽 (옆, 위)   B = 옴폭한 정도(어둡다)   A = 마른 정도 (물이 흘러내린 자리는 0)"""
import functools, os
import numpy as np
from PIL import Image
from scipy.ndimage import gaussian_filter, map_coordinates
from scipy.spatial import cKDTree
from multiprocessing import Pool
import world as W
from world import smooth
from plants import vnoise, normals

NX, NY, W1, SS = 4096, 512, 1.09, 3   # 그림 크기, 아래로 땅속까지 내려가는 몫, 한 점을 몇 x 몇으로 잘게 셈해 평균 낼지 (얇은 금이 점선으로 끊기지 않게)
DD = np.arange(-3, 15.01, .25)


@functools.lru_cache(1)
def profile():
    """자리마다 땅의 옆모습: (모서리를 따라 잰 자리, 윗면 높이, 비탈이 완만해지는 발치의 거리와 깊이, 깊이 -> 앞으로 나온 거리)"""
    ct, cx, cz, nx, nz, hh, top = W.cliff_line(); a = np.arange(ct[0] + 1, ct[-1] - 1, .5); a = a[np.interp(a, ct, hh) > 3.0]; t = np.arange(a[0], a[-1], .5); m = len(t); c = lambda q: np.interp(t, ct, q)
    gy = W.height((c(cx)[:, None] + c(nx)[:, None] * DD).ravel(), (c(cz)[:, None] + c(nz)[:, None] * DD).ravel()).reshape(m, -1); i0 = np.argmin(np.abs(DD)); T_ = W.gauss(gy[:, i0], 1.5); dep = np.maximum.accumulate(T_[:, None] - gy, 1); sl = np.gradient(dep, .25, axis=1); ok = (sl < 1.7) & (DD > 2.0)
    foot = W.gauss(np.array([DD[max(i0 + 4, np.where(ok[q])[0][0])] if ok[q].any() else DD[-1] for q in range(m)]), 2.0); H = np.maximum(W.gauss(np.array([np.interp(foot[q], DD, dep[q]) for q in range(m)]), 1.0), 2.0); return t, T_, foot, H, dep


def covers(x, z):
    """절벽이 덮어 주는 자리인가 (땅의 가파른 면을 여기서는 걷어내도 된다)"""
    t, _, foot, H, _ = profile(); d, q, _ = W.cliff_d(x, z); return (q > t[0] + 1.5) & (q < t[-1] - 1.5) & (d > -.7) & (d < np.interp(q, t, foot) + .5) & (np.interp(q, t, H) > 3.6)


def buried(x, z):
    """절벽 뒤에 확실히 묻힌 자리 (비탈이 어떻든 땅을 걷어낸다)"""
    t, _, foot, H, _ = profile(); d, q, _ = W.cliff_d(x, z); return (q > t[0] + 2.5) & (q < t[-1] - 2.5) & (d > .5) & (d < np.interp(q, t, foot) - .25) & (np.interp(q, t, H) > 3.6)


def facets(t, s, st, ss, seed, tilt, step, box):
    """깨진 바위 면: 평평한 조각마다 조금씩 다른 쪽을 본다. (튀어나온 정도, 이웃 조각과 만나는 금까지의 거리)"""
    r = np.random.default_rng(seed); x, y = t / st, s / ss; i, j = np.arange(np.floor(box[0] / st) - 3, np.ceil(box[1] / st) + 4), np.arange(np.floor(-4 / ss), np.ceil(box[2] / ss) + 4); X, Y = np.meshgrid(i, j); p = np.stack([X + .5 * (np.arange(len(j))[:, None] % 2) + r.uniform(-.42, .42, X.shape), Y + r.uniform(-.42, .42, X.shape)], -1).reshape(-1, 2)
    d, k = cKDTree(p).query(np.stack([x.ravel(), y.ravel()], 1), k=2); d, k = d.reshape(*x.shape, 2), k[:, 0].reshape(x.shape); a, b, c = r.normal(0, tilt, len(p)), r.normal(0, tilt, len(p)), r.normal(0, step, len(p)); return c[k] + a[k] * (x - p[k, 0]) * st + b[k] * (y - p[k, 1]) * ss, (d[..., 1] - d[..., 0]) * min(st, ss)


def relief():
    """절벽 앞으로 나온 거리 D(옆, 깊이) 를 촘촘히 셈한다"""
    tc = profile()[0]; t, w = np.linspace(tc[0], tc[-1], NX), np.linspace(0, W1, NY); H = np.interp(t, tc, profile()[3])
    with Pool(4) as pool: R = pool.map(part, [(a, min(a + 128, NX)) for a in range(0, NX, 128)])
    D, crack, wet = (np.concatenate([r[k] for r in R], 1) for k in range(3)); return t, w, H, w[:, None] * H, D, dict(crack=crack, wet=wet)


def part(ab):
    tc, T_, foot, H_, dep = profile(); dt, dw = (tc[-1] - tc[0]) / (NX - 1), W1 / (NY - 1); sub_ = (np.arange(SS) + .5) / SS - .5; t = tc[0] + (np.arange(*ab)[:, None] + sub_).ravel() * dt; w = ((np.arange(NY)[:, None] + sub_) * dw).ravel(); H = np.interp(t, tc, H_); box = (tc[0], tc[-1], H_.max() * W1); T, Wd = np.meshgrid(t, w); S = Wd * H; ql = np.linspace(0, 1, 256); G = np.stack([np.interp(ql * H_[q], dep[q], DD) for q in range(len(tc))]); ci = (T - tc[0]) / (tc[1] - tc[0]); face = lambda s: map_coordinates(G, [ci, np.clip(s / H, 0, 1) * 255], order=1, mode="nearest")
    P = np.stack([T, S, 0 * S], -1).reshape(-1, 3); n = lambda sx, sy, s: vnoise(P / np.array([sx, sy, 1.]) + 31.7 * s, s).reshape(S.shape); r = np.random.default_rng(4)
    # 세로로 갈라진 덩어리
    e = np.cumsum(r.uniform(3.2, 9.5, 110)) + tc[0] - 5; off = r.normal(0, .62, 110); wob = T + 1.5 * n(9, 14, 1) + .5 * n(3, 6, 2) + .10 * S + .12 * n(.9, 1.3, 40); i = np.clip(np.searchsorted(e, wob) - 1, 0, 108); f = (wob - e[i]) / (e[i + 1] - e[i]); L = e[i + 1] - e[i]; blk = off[i] + (off[i + 1] - off[i]) * smooth(.93, .985, f); cr = np.minimum(np.abs(f - .985), np.abs(f + .015)) * L; crack = np.exp(-(cr / .10) ** 2)
    # 켜마다 곧게 섰다가 턱에서 물러난다
    lv = r.uniform(4.2, 9.5, 14); le = np.concatenate([[0], np.cumsum(lv)]); s2 = S + 1.8 * n(12, 9, 3) + .25 * n(1.4, 1.4, 41) + (i * 2.3) % 5.1; j = np.clip(np.searchsorted(le, s2) - 1, 0, 13); fj = (s2 - le[j]) / lv[j]; D0 = face(S); D1 = face(S + (1 - fj) * lv[j]); al = smooth(0, 5, S) * (.35 + .5 * smooth(-.4, .5, n(22, 15, 4))); D = D0 * (1 - al) + D1 * al - (D1 - D0) * al * smooth(.90, 1.0, fj) * .15; hor = np.exp(-((fj - .012) * lv[j] / .09) ** 2)
    # 벗겨진 켜: 화강암은 양파처럼 얇은 판으로 벗겨져 날카로운 테두리가 남는다
    sheet = 0
    for q, (sx, sy, th) in enumerate(((13, 9, .12), (9, 7, .22), (17, 12, -.05), (6, 5, .30))): v = n(sx, sy, 50 + q) + .10 * n(1.3, 1.2, 60 + q); sheet = sheet - (.13 + .05 * q) * smooth(th - .012, th + .012, v)
    rough = smooth(-.15, .40, n(19, 13, 70)); F1, b1 = facets(T + .35 * n(1.6, 1.6, 71), S + .35 * n(1.6, 1.6, 72), 2.3, 3.1, 73, .17, .16, box); F2, b2 = facets(T + .12 * n(.6, .6, 74), S + .12 * n(.6, .6, 75), .80, 1.05, 76, .16, .045, box); joint = np.exp(-(b1 / .045) ** 2) * rough
    k0 = smooth(0, 4, S); D = D + .42 + k0 * (blk + .95 * n(15, 12, 5) + .42 * n(5.5, 6.0, 6) + .14 * n(1.9, 2.1, 7) + sheet + rough * F1 + (.18 + .82 * rough) * F2 + .035 * n(.8, .9, 8) + .015 * n(.3, .33, 9) - .50 * crack - .30 * hor - .12 * joint); m = lambda A: A.reshape(NY, SS, -1, SS).mean((1, 3)).astype("f4"); return m(np.maximum(D, D0 + .16 + .08 * n(1.3, 1.6, 9))), m(np.maximum(np.maximum(crack, hor * .8), joint * .7) * k0), m(smooth(.10, .55, n(1.5, 50, 11) + .45 * n(.45, 24, 12) + .8 * n(26, 70, 13) - .10) * smooth(0, 5, S))


def picture(t, w, H, S, D, o):
    """요철 그림. 반환: (NY, NX, 4) 0..1"""
    dt, dw = t[1] - t[0], w[1] - w[0]; D = gaussian_filter(D, .55); Ds = np.gradient(D, axis=0) / (dw * H); Dt = np.gradient(D, axis=1) / dt - Ds * w[:, None] * np.gradient(H, dt); q = lambda a: np.clip(a, -2.6, 2.6); a, b = -q(Dt), q(Ds); l = np.sqrt(a * a + b * b + 1); hollow = gaussian_filter(D, (3, 4)) - D; hollow2 = gaussian_filter(D, (9, 11)) - D
    cav = np.clip(.72 - 1.5 * hollow - .45 * hollow2 - .45 * o["crack"], 0, 1); dry = 1 - np.clip(o["wet"] * .92, 0, 1); return np.stack([a / l * .5 + .5, b / l * .5 + .5, cav, dry], -1)


def build(save, grid, cw, OUT, TEX):
    ct, cx, cz, nx, nz, hh, top = W.cliff_line(); tc, T_, foot, H_, dep = profile(); ft, fw, fH, fS, fD, o = relief(); im = picture(ft, fw, fH, fS, fD, o); Image.fromarray((np.clip(im, 0, 1) * 255 + .5).astype("u1")).save(f"{TEX}/cliff_n.png")
    k, up = 104, 6; t = np.arange(tc[0], tc[-1], .50); m = len(t); H = np.interp(t, tc, H_); Ty = np.interp(t, tc, T_); c = lambda a: np.interp(t, ct, a); w = np.concatenate([np.linspace(-1, 0, up, endpoint=False), np.linspace(0, W1, k - up)]); Tt, Ww = np.meshgrid(t, w); S = np.where(Ww < 0, Ww * 2.6, Ww * H)
    at = lambda A, s=(2.7, 3.0): map_coordinates(gaussian_filter(A, s), [np.clip(Ww, 0, W1) / W1 * (NY - 1), (Tt - ft[0]) / (ft[-1] - ft[0]) * (NX - 1)], order=1, mode="nearest"); D0 = np.stack([np.interp(np.clip(S[:, q], 0, H[q]), dep[min(q, len(dep) - 1)], DD) for q in range(m)], 1); D = np.maximum(at(fD), D0 + .16); D = np.where(S < 0, S + .42, D) - 1.0 * smooth(1.0, 1.08, Ww)
    X, Z, Y = c(cx) + c(nx) * D, c(cz) + c(nz) * D, Ty - S; gt = W.height(X[:up + 1].ravel(), Z[:up + 1].ravel()).reshape(up + 1, m); P = np.stack([Tt, S, 0 * S], -1); n = lambda sx, sy, s: vnoise(P.reshape(-1, 3) / np.array([sx, sy, 1.]) + 31.7 * s, s).reshape(S.shape); lift = np.interp(np.arange(up + 1), [0, 1, up], [-.35, .06, .10])[:, None]; Y[:up + 1] = np.minimum(gt + lift + .10 * n(1.6, 1.6, 10)[:up + 1], np.where(np.arange(up + 1)[:, None] == up, Ty + .05, 1e9))
    v = np.stack([X, Y, Z], -1).reshape(-1, 3); F = grid(k, m); N = normals(v, F); out = np.stack([np.interp(Tt, ct, nx), 0 * Tt, np.interp(Tt, ct, nz)], -1).reshape(-1, 3); N = N * np.sign((N * out).sum(1).mean()); ny = N[:, 1].reshape(S.shape)
    moss = np.clip(smooth(.35, .8, ny) * .9 * smooth(-.4, .4, n(3, 3, 14) + .3) + .5 * smooth(.75, 1.0, Ww) * smooth(-.2, .6, n(4, 4, 13)), 0, 1); C = np.stack([0 * S, moss, 0 * S, np.ones_like(S)], -1).reshape(-1, 4); tail = np.stack([(Tt - ft[0]) / (ft[-1] - ft[0]), Ww / W1, np.arctan2(np.interp(Tt, ct, W.gauss(nx, 3)), np.interp(Tt, ct, W.gauss(nz, 3)))], -1).reshape(-1, 3); h = m // 6 + 1
    for q in range(6):                               # 가로로 여섯 조각
        a, b = q * h, min((q + 1) * h, m - 1)
        if b <= a: continue
        sl = (np.arange(k)[:, None] * m + np.arange(a, b + 1)[None]).ravel(); save(f"rockface_cliff{q}_07", v=v[sl], n=N[sl], uv=np.zeros((len(sl), 2)), c=C[sl], tail=tail[sl], i=cw(v[sl], grid(k, b - a + 1), N[sl]))
    r = np.random.default_rng(4); Hh = np.broadcast_to(H, S.shape).ravel(); got = []      # 틈과 턱에 자라는 소나무, 덤불의 자리
    for q in [q for q in r.permutation(len(v)) if N[q, 1] > .42 and 3 < S.ravel()[q] < Hh[q] - 4][:260]:
        if all(np.linalg.norm(v[q] - g[0]) > 4.5 for g in got): got.append((v[q], N[q]))
    np.savez(os.path.join(OUT, "cliffspots.npz"), p=np.array([g[0] for g in got]), n=np.array([g[1] for g in got])); print("절벽", len(F), "턱의 자리", len(got), "길이", round(t[-1] - t[0]), "높이", round(H.max()))
