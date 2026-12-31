"""산 전체의 모양을 정한다: 길, 능선과 골짜기, 절벽, 물, 그리고 칸(1~16)마다의 자리.

좌표는 Godot 과 같다. x 가 동쪽, y 가 위, -z 가 북쪽. 단위는 미터. 길은 z=14 에서 시작해 정상까지 약 3km.
첫 칸의 저수지, 다리, 샘 둘레는 layout.py 의 모양을 그대로 쓰고, 나머지는 여기 적힌 뼈대에서 만든다.
큰 높이장은 한 번 셈해서 $WORK/world.npz 에 넣어 두고 다시 쓴다.
"""
import functools, os, sys, subprocess
import numpy as np
from scipy.interpolate import RBFInterpolator, CubicSpline, PchipInterpolator
from scipy.ndimage import gaussian_filter, map_coordinates, zoom, distance_transform_edt
from scipy.spatial import cKDTree
import layout as L
from layout import smooth, noise2, gauss

WORK = os.environ.get("WORK", os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "build", "work"))
TERRAIN = os.environ.get("TERRAIN", os.path.join(WORK, "terrain"))

# ------------------------------------------------ 길의 뼈대: x, z, 바라는 높이
TRAIL = np.array([
    [6.0, -200, 30.2], [14, -228, 36], [34, -252, 41], [62, -268, 45.5], [95, -274, 49], [128, -270, 53], [160, -258, 57.5], [192, -252, 61.5],            # 2 참나무 숲
    [225, -256, 65.5], [258, -268, 69.5], [290, -272, 73], [322, -262, 77], [352, -250, 81], [384, -250, 85.5],                                            # 3 소나무 숲
    [414, -262, 91], [442, -282, 98], [470, -300, 105.5], [500, -306, 112], [530, -298, 118.5], [560, -294, 124.5],                                       # 4 돌무더기 비탈
    [590, -302, 130], [618, -318, 135.5], [644, -340, 141.5], [664, -368, 147], [676, -398, 151.5], [682, -428, 154.5],                                   # 5 작은 동굴
    [676, -458, 157], [658, -482, 160], [632, -498, 163], [602, -506, 166], [570, -508, 169], [538, -514, 172.5], [508, -524, 176],                      # 6 계곡 길
    [478, -531, 180], [448, -545, 185.5], [420, -567, 192.5], [392, -590, 200], [362, -607, 206], [330, -617, 210.5], [299, -624, 214], [268, -616, 216.5],  # 7 암벽 아래
    [238, -604, 220.5], [212, -606, 227.5], [192, -620, 236.5], [177, -642, 246.5], [168, -667, 255], [172, -691, 260.5],                              # 8 가파른 길
    [196, -704, 263.5], [240, -697, 265.5], [280, -688, 267], [320, -684, 268], [360, -688, 269.5],                                                      # 9 꽃이 핀 평원
    [400, -698, 271.5], [440, -712, 274.5], [478, -730, 279], [512, -752, 285], [540, -778, 292],                                                        # 10 평원 끝
    [562, -808, 299.5], [578, -840, 306.5], [598, -870, 313.5], [626, -892, 320], [656, -910, 326], [684, -932, 331],                                    # 11 빽빽한 숲
    [702, -955, 334], [722, -985, 335], [718, -1022, 336.5],                                                                                             # 12 둥근 풀밭
    [702, -1050, 342], [676, -1072, 349], [646, -1086, 356], [614, -1094, 363], [582, -1104, 370.5], [552, -1120, 378.5], [524, -1140, 387],             # 13 키 작은 나무숲
    [496, -1158, 395.5], [466, -1170, 403], [434, -1178, 410], [402, -1190, 418], [374, -1208, 427],                                                     # 14 바위 능선
    [352, -1232, 437.5], [338, -1262, 449], [334, -1292, 460], [344, -1322, 470.5], [362, -1348, 479],                                                   # 15 마지막 오르막
    [384, -1368, 485.5], [404, -1380, 489]])                                                                                                             # 16 정상
SUMMIT = np.array([404.0, -1380.0]); MEADOW = np.array([722.0, -985.0]); MEADOW_R = 34.0
# 절벽: 윗모서리를 따라가는 선 (서쪽 끝에서 동쪽으로)과 높이
CLIFF = np.array([[196, -650, 8], [212, -642, 26], [234, -634, 40], [262, -640, 46], [292, -648, 48], [324, -650, 48], [356, -644, 47], [388, -640, 46], [418, -648, 44], [446, -664, 40], [474, -680, 32], [500, -694, 20], [524, -708, 8]], float)
# 계곡 물길: 아래에서 위로. 앞쪽은 x, z / 뒤쪽은 길 거리 s 와 옆으로 떨어진 거리 u (여섯째 칸에서 길 옆을 따라가다 한 번 건넌다)
VALLEY_LOW = np.array([[800, 80, 46], [792, -60, 64], [800, -170, 84], [792, -270, 104], [776, -350, 122], [752, -402, 136], [727, -436, 145]], float)
VALLEY_SU = np.array([[1050, 13], [1074, 9], [1098, 7.0], [1122, 9.5], [1146, 7.0], [1167, 5.6], [1181, 2.8], [1189, 0], [1197, -3.2], [1214, -7.0], [1238, -9.0], [1262, -7.5], [1288, -11], [1312, -17], [1340, -27], [1368, -38]], float)
# 그 밖의 뼈대: 골짜기, 능선, 먼 비탈 (x, z, 높이)
BONES = np.array([
    [60, 250, -18], [130, 420, -32], [-160, 180, 60], [-240, 20, 110], [250, 160, 52], [380, 60, 60],
    [96, 30, 24], [92, -30, 26], [98, -90, 38], [100, -140, 47], [104, -190, 50], [160, -90, 38], [165, -170, 46], [235, -110, 26], [230, 0, 14], [220, 120, 0], [330, -150, 48], [430, -150, 58], [540, -170, 76], [640, -190, 98], [700, -260, 116], [430, -40, 40], [600, -40, 70], [690, 0, 74],
    [900, -260, 172], [980, -420, 226], [930, -560, 236], [870, -700, 272], [880, -860, 320], [700, -560, 186], [760, -640, 222], [640, -620, 204], [700, -760, 268], [820, -560, 214],
    [560, -400, 184], [480, -410, 186], [400, -420, 180], [330, -440, 170], [260, -470, 168], [600, -430, 178], [520, -350, 150], [420, -340, 142], [300, -350, 118], [180, -350, 92], [120, -380, 102],
    [300, -540, 194], [262, -545, 192], [225, -535, 183], [180, -520, 166], [120, -560, 170], [60, -480, 122], [8, -300, 62], [0, -400, 92], [-10, -500, 118], [4, -600, 146], [50, -690, 190], [90, -760, 236], [60, -860, 262],
    [-90, -250, 100], [-150, -380, 156], [-110, -520, 170], [-190, -640, 214], [-120, -760, 230], [-60, -900, 268], [-260, -500, 186], [-340, -300, 140],
    [180, -780, 284], [260, -780, 283], [340, -780, 286], [420, -790, 292], [180, -880, 314], [300, -900, 332], [420, -900, 342], [500, -880, 330], [560, -960, 352], [460, -1020, 372], [300, -1020, 368], [200, -1000, 346], [620, -1010, 348],
    [240, -1140, 402], [300, -1260, 438], [260, -1340, 446], [140, -1330, 404], [20, -1270, 366], [-110, -1160, 332], [-220, -1000, 296], [-300, -840, 254], [120, -1200, 378],
    [404, -1480, 442], [430, -1600, 384], [280, -1470, 412], [520, -1420, 424], [600, -1500, 366], [480, -1300, 436], [470, -1240, 410], [560, -1200, 372], [640, -1160, 350], [720, -1100, 344], [820, -1090, 340], [920, -1130, 322], [1040, -1220, 344], [780, -1220, 306], [820, -980, 326], [780, -900, 308], [900, -1000, 324], [1000, -900, 330], [1060, -640, 270], [1100, -300, 210], [960, -60, 120], [900, 160, 80]], float)
SEG_NAMES = ["저수지와 샘", "참나무 숲", "소나무 숲", "돌무더기 비탈", "작은 동굴", "계곡 길", "암벽 아래", "암벽 옆 가파른 길", "꽃이 핀 평원", "평원 끝", "빽빽한 숲", "둥근 풀밭", "키 작은 나무숲", "바위 능선", "마지막 오르막", "정상"]

# ------------------------------------------------ 길 곡선 (u, s)
_rng = np.random.default_rng(16)
_z1 = np.arange(100, -190.1, -1.0); _first = np.stack([L.path_x(_z1), _z1], 1)            # 첫 칸은 layout.py 의 길


def _curve():
    P = np.concatenate([_first[::6], TRAIL[:, :2]]); d = np.concatenate([[0], np.cumsum(np.linalg.norm(np.diff(P, axis=0), axis=1))])
    t = np.arange(0, d[-1], .05); C = np.stack([CubicSpline(d, P[:, 0])(t), CubicSpline(d, P[:, 1])(t)], 1)
    # 뼈대 점 사이가 너무 매끈하지 않게, 실제 산길처럼 나무와 바위를 비켜 가는 잔굽이를 준다 (첫 칸은 그대로)
    n = np.gradient(C, axis=0); n = np.stack([-n[:, 1], n[:, 0]], 1); n /= np.linalg.norm(n, axis=1, keepdims=True); s = t
    amp = smooth(310, 345, s) * smooth(t[-1] + 100, t[-1] + 80, s)
    w = 1.7 * noise2(s, s * 0, 27, 101) + .8 * noise2(s, s * 0, 11.5, 102)
    C = C + n * (amp * w)[:, None]; s = np.concatenate([[0], np.cumsum(np.linalg.norm(np.diff(C, axis=0), axis=1))]); return C, s


_C, _s = _curve(); _s0 = float(np.interp(0, -_C[:4400, 1], _s[:4400])); _s = _s - _s0      # s=0 은 z=0
_smax = float(_s[-1]); PS = np.arange(_s[0], _smax, .05); PX, PZ = np.interp(PS, _s, _C[:, 0]), np.interp(PS, _s, _C[:, 1])
_g = lambda a: gauss(a, 6); TX, TZ = np.gradient(_g(PX), .05), np.gradient(_g(PZ), .05); _q = np.hypot(TX, TZ); TX, TZ = TX / _q, TZ / _q
_ptree = cKDTree(np.stack([PX, PZ], 1))


def path_uv(x, z, far=np.inf):
    """길에서 옆으로 떨어진 거리 u(오른쪽 +)와 길 거리 s"""
    p = np.stack([np.ravel(x), np.ravel(z)], 1); d, i = _ptree.query(p, workers=-1); i = np.minimum(i, len(PS) - 1)
    side = np.sign(-(p[:, 0] - PX[i]) * TZ[i] + (p[:, 1] - PZ[i]) * TX[i]); side[side == 0] = 1
    return (d * side).reshape(np.shape(x)), PS[i].reshape(np.shape(x))


def path_at(s): return np.stack([np.interp(s, PS, PX), np.interp(s, PS, PZ)], -1)


def path_right(s): return np.stack([-np.interp(s, PS, TZ), np.interp(s, PS, TX)], -1)
_ts = np.array([PS[np.argmin(np.hypot(PX - q[0], PZ - q[1]))] for q in TRAIL]); _y1 = L.path_y(_z1)
design_y = PchipInterpolator(np.concatenate([[-90, 0, 60, 120, 170], _ts]), np.concatenate([L.path_y(np.interp([-90, 0, 60, 120, 170], PS, PZ)), TRAIL[:, 2]]))      # 뼈대에서 바라는 길 높이
def _valley():
    su = VALLEY_SU; p = path_at(su[:, 0]) + path_right(su[:, 0]) * su[:, 1:2]; y = design_y(su[:, 0]) - .32 - .17 * np.minimum(np.abs(su[:, 1]), 13)
    V = np.concatenate([VALLEY_LOW, np.concatenate([p, y[:, None]], 1)]); V[:, 2] = np.maximum.accumulate(V[:, 2]); return V
VALLEY = _valley()


# 칸의 경계 (길 거리 s)
_near = lambda x, z: float(PS[np.argmin(np.hypot(PX - x, PZ - z))])
SEG = np.array([-14.0, _near(5.8, -199), _near(200, -252), _near(398, -254), _near(580, -298), _near(683, -440), _near(490, -528), _near(262, -613), _near(184, -699), _near(385, -694), _near(552, -794), _near(693, -944), _near(710, -1038), _near(510, -1149), _near(364, -1218), _near(372, -1358), _smax])

# ------------------------------------------------ 큰 높이장
INNER = (-700, -2100, 4.0, 550, 676)                 # x0, z0, 간격, 가로, 세로
OUTER = (-7600, -8900, 32.0, 512, 512)
CTOP = np.array([252, 258, 262, 264, 266, 267, 267.5, 268, 269, 271, 275, 279, 282.])      # 절벽 윗모서리의 높이


def _frames(P):
    t = np.gradient(P[:, :2], axis=0); t /= np.linalg.norm(t, axis=1, keepdims=True); return t, np.stack([-t[:, 1], t[:, 0]], 1)      # 앞, 오른쪽


@functools.lru_cache(1)
def cliff_line():
    """절벽 윗모서리: (거리, x, z, 바깥쪽 방향, 높이차, 윗면 높이)"""
    d = np.concatenate([[0], np.cumsum(np.linalg.norm(np.diff(CLIFF[:, :2], axis=0), axis=1))]); t = np.arange(0, d[-1], .5)
    x, z = CubicSpline(d, CLIFF[:, 0])(t), CubicSpline(d, CLIFF[:, 1])(t)
    x = x + 0; z = z + smooth(0, 30, t) * smooth(d[-1], d[-1] - 30, t) * (2.6 * noise2(t, t * 0, 21, 110) + 1.2 * noise2(t, t * 0, 8, 111))
    dx, dz = np.gradient(gauss(x, 8)), np.gradient(gauss(z, 8)); q = np.hypot(dx, dz)
    return t, x, z, -dz / q, dx / q, PchipInterpolator(d, CLIFF[:, 2])(t), PchipInterpolator(d, CTOP)(t)


@functools.lru_cache(1)
def _ctree(): return cKDTree(np.stack(cliff_line()[1:3], 1))


def cliff_d(x, z):
    """절벽 윗모서리까지의 거리(바깥=낮은 쪽이 +), 모서리를 따라 잰 자리, 높이차"""
    t, cx, cz, nx, nz, h, _ = cliff_line(); d, i = _ctree().query(np.stack([np.ravel(x), np.ravel(z)], 1), workers=-1)
    s = np.sign((np.ravel(x) - cx[i]) * nx[i] + (np.ravel(z) - cz[i]) * nz[i]); s[s == 0] = 1
    return (d * s).reshape(np.shape(x)), t[i].reshape(np.shape(x)), h[i].reshape(np.shape(x))


def _constraints():
    C, lo, hi = [], [], []
    X, Z = np.meshgrid(np.arange(-60, 61, 15), np.arange(-190, 88, 18)); y = L.natural(X, Z)[0]; m = X < 50 + 14 * smooth(-150, -90, Z); C += list(zip(X[m], Z[m], y[m]))
    T = TRAIL; t, r = _frames(T)
    side = {}                                        # 뼈대 점마다 (왼쪽 25m, 60m, 오른쪽 25m, 60m) 의 높이차
    seg = lambda a, b, v: side.update({i: v for i in range(a, b)})
    n = [0, 8, 14, 20, 26, 33, 41, 47, 52, 57, 63, 66, 73, 78, 83, 85]
    names = dict(zip(range(2, 17), zip(n[:-1], n[1:]))); 
    seg(*names[2], (11, 28, -9.5, -24)); seg(*names[3], (7, 18, -7, -19)); seg(*names[4], (13, 33, -13, -31)); seg(*names[5], (11, 25, -11, -28))
    seg(*names[6], (7, 19, 5, 20)); seg(*names[7], (-6, -11, None, None)); seg(*names[8], (-13, -34, None, None)); seg(*names[9], (2, 7, None, None))
    seg(*names[10], (3, 11, None, None)); seg(*names[11], (9, 21, -8, -20)); seg(*names[13], (-10, -25, 6, 5)); seg(*names[14], (-10, -31, -10, -31)); seg(*names[15], (-9, -27, -9, -27))
    for i, p in enumerate(T):
        C.append(tuple(p)); v = side.get(i)
        if v is None: continue
        for off, dy in zip((-25, -60, 25, 60), v):
            if dy is None: continue
            q = p[:2] + r[i] * off; C.append((q[0], q[1], p[2] + dy))
    for i, p in enumerate(VALLEY):
        C.append(tuple(p)); tt, rr = _frames(VALLEY)
        if i < 7:
            for off, dy in ((-20, 8), (20, 8), (-48, 22), (48, 22)): q = p[:2] + rr[i] * off; C.append((q[0], q[1], p[2] + dy))
    C += [tuple(b) for b in BONES]
    for a in np.arange(0, 2 * np.pi, .5):
        c, s = np.cos(a), np.sin(a)
        C += [(MEADOW[0] + c * 20, MEADOW[1] + s * 20, 335), (MEADOW[0] + c * 36, MEADOW[1] + s * 36, 335.4 - 1.2 * c - 1.2 * s), (MEADOW[0] + c * 52, MEADOW[1] + s * 52, 335 - 3.5 * c - 4.5 * s)]
        C += [(SUMMIT[0] + c * 24, SUMMIT[1] + s * 24, 484.5), (SUMMIT[0] + c * 58, SUMMIT[1] + s * 58, 467)]
    tt, cx, cz, nx, nz, h, top = cliff_line()
    for i in range(0, len(tt), 24):
        if h[i] < 12: continue
        for off, dy in ((9, 0), (17, -3.5)): lo.append((cx[i] + nx[i] * off, cz[i] + nz[i] * off, top[i] - h[i] + dy))
        for off, dy in ((0, 0), (-10, .4), (-22, 1.2)): hi.append((cx[i] + nx[i] * off, cz[i] + nz[i] * off, top[i] + dy))
    return np.array(C, float), np.array(lo, float), np.array(hi, float)


def _rbf(P, X, Z):
    k = cKDTree(P[:, :2]); keep = np.ones(len(P), bool)                                # 너무 가까운 점은 하나만
    for i, js in enumerate(k.query_ball_point(P[:, :2], 7.0)):
        if keep[i]:
            for j in js:
                if j > i: keep[j] = False
    P = P[keep]; f = RBFInterpolator(P[:, :2], P[:, 2], kernel="thin_plate_spline", smoothing=3.0); return f(np.stack([X.ravel(), Z.ravel()], 1)).reshape(X.shape)


_G = np.random.default_rng(78).random((256, 256)) * 2 * np.pi; _GX, _GZ = np.cos(_G), np.sin(_G)
def gnoise(x, z, scale, off=0):
    """기울기 잡음 (격자 티가 덜 난다). 대략 -1..1"""
    a = .5 + off * .37; x, z = (x * np.cos(a) - z * np.sin(a)) / scale + 31.7 + off * 17.3, (x * np.sin(a) + z * np.cos(a)) / scale + 11.9 + off * 9.1
    i = np.floor(x).astype(int); j = np.floor(z).astype(int); f = x - i; g = z - j; u = f ** 3 * (f * (f * 6 - 15) + 10); v = g ** 3 * (g * (g * 6 - 15) + 10)
    d = lambda a, b: _GX[(j + b) % 256, (i + a) % 256] * (f - a) + _GZ[(j + b) % 256, (i + a) % 256] * (g - b)
    return ((d(0, 0) * (1 - u) + d(1, 0) * u) * (1 - v) + (d(0, 1) * (1 - u) + d(1, 1) * u) * v) * 1.5


def erode(h, dx, it, K, D, up=None, soft=None):
    n = os.path.join(WORK, "_er%d" % os.getpid()); H, W = h.shape; h.astype("f4").tofile(n + ".in"); a = [TERRAIN, n + ".in", n + ".out", str(W), str(H), str(dx), str(it), str(K), str(D), "-"]
    if up is not None: up.astype("f4").tofile(n + ".up"); a[-1] = n + ".up"
    if soft is not None: soft.astype("f4").tofile(n + ".soft"); a.append(n + ".soft")
    subprocess.run(a, check=True); o = np.fromfile(n + ".out", "f4").reshape(2, H, W)
    for e in ("in", "out", "up", "soft"):
        if os.path.exists(f"{n}.{e}"): os.remove(f"{n}.{e}")
    return o[0].astype(float), o[1]


def axes(g): x0, z0, d, w, h = g; return x0 + np.arange(w) * d, z0 + np.arange(h) * d


def build():
    # 먼 산줄기: 솟아오르고 깎이기를 되풀이한 산
    x, z = axes(OUTER); X, Z = np.meshgrid(x, z); r = np.hypot(X - 380, Z + 650)
    band = (1 - np.abs(gnoise(X, Z, 3300, 120))) ** 2; up = (1.2 + 3.2 * band + 1.5 * gnoise(X, Z, 1500, 121)) * (.50 + .50 * smooth(600, 4200, r)) * (1 + .55 * smooth(-1200, -5600, Z)) * (1 - .45 * smooth(300, 2600, Z)); up = np.maximum(up, .25)
    h = 40 + 60 * gnoise(X, Z, 900, 123) + 25 * gnoise(X, Z, 300, 124); out, _ = erode(h, OUTER[2], 150, .115, .16, up); out = out - np.percentile(out[np.hypot(X - 380, Z + 200) < 1400], 20) + 20
    # 우리 산
    x, z = axes(INNER); X, Z = np.meshgrid(x, z); C, lo, hi = _constraints(); cs = 4; Xc, Zc = X[::cs, ::cs], Z[::cs, ::cs]
    up4 = lambda a: map_coordinates(a, np.meshgrid(np.arange(len(z)) / cs, np.arange(len(x)) / cs, indexing="ij"), order=3, mode="nearest")
    A = up4(_rbf(np.concatenate([lo, C]), Xc, Zc)); B = up4(_rbf(np.concatenate([hi, C]), Xc, Zc))
    d, t, ch = cliff_d(X, Z); tmax = cliff_line()[0][-1]; end = np.minimum(t, tmax - t); w = 7 + 50 * smooth(34, 0, end) ** 2; k = smooth(w, 0, d); design = A * (1 - k) + B * k
    o = map_coordinates(out, [(Z - OUTER[1]) / OUTER[2], (X - OUTER[0]) / OUTER[2]], order=3, mode="nearest")
    dt = _ptree.query(np.stack([X.ravel(), Z.ravel()], 1), workers=-1)[0].reshape(X.shape); inside = smooth(760, 330, dt)
    cl = smooth(45, 90, np.abs(d) + 60 * smooth(1.0, 0, end)); md = np.hypot(X - MEADOW[0], Z - MEADOW[1]); free = smooth(14, 90, dt) * cl * smooth(45, 90, md)
    s1 = smooth(0, 60, np.hypot(np.maximum(np.abs(X - 2) - 58, 0), np.maximum(np.abs(Z + 50) - 138, 0)))      # 첫 칸 둘레는 그대로 둔다
    n = 11 * gnoise(X, Z, 210, 130) + 8 * gnoise(X, Z, 96, 131) + 4 * gnoise(X, Z, 47, 132) + 1.6 * gnoise(X, Z, 21, 133)
    h = design * inside + o * (1 - inside) + n * free * s1
    soft = np.clip((.10 + .90 * smooth(12, 60, dt)) * cl * smooth(40, 70, md) * np.maximum(s1, .0), 0, 1)
    e, area = erode(h, INNER[2], 36, .020, .30, None, soft)
    e = gaussian_filter(e, .7)
    np.savez(os.path.join(WORK, "world.npz"), inner=e.astype("f4"), outer=out.astype("f4"), area=area)
    print("안쪽 높이", e.min(), e.max(), "바깥", out.min(), out.max(), "깎인 깊이", np.percentile(h - e, [1, 50, 99]))


# ================================================= 다듬은 땅
from scipy.ndimage import spline_filter
_d = np.load(os.path.join(WORK, "world.npz")) if os.path.exists(os.path.join(WORK, "world.npz")) and "build" not in sys.argv else None
if _d is not None:
    _hc = spline_filter(_d["inner"].astype(float), 3); _oc = spline_filter(_d["outer"].astype(float), 3)


def _look(c, g, x, z):
    x, z = np.broadcast_arrays(np.asarray(x, float), np.asarray(z, float)); return map_coordinates(c, [(z.ravel() - g[1]) / g[2], (x.ravel() - g[0]) / g[2]], order=3, prefilter=False, mode="nearest").reshape(x.shape)
def raster(x, z): return _look(_hc, INNER, x, z)
def outer(x, z): return _look(_oc, OUTER, x, z)
def seg_of(s): return np.clip(np.searchsorted(SEG, s, "right"), 1, 16)      # 칸 번호 1..16


def by_s(s, pts):
    """길 거리에 따라 바뀌는 값: [(s, 값), ...] 사이를 부드럽게 잇는다"""
    a = np.array(pts, float); return PchipInterpolator(a[:, 0], a[:, 1], extrapolate=False)(np.clip(s, a[0, 0], a[-1, 0]))


_hs = np.arange(PS[0], _smax + 10, .25)
def _heights():
    p = path_at(_hs); y = gauss(raster(p[:, 0], p[:, 1]), 36); y0 = L.path_y(np.clip(p[:, 1], -240, 100)); k = smooth(150, 200, _hs); return y0 * (1 - k) + y * k
_hy = _heights() if _d is not None else None
def path_y(s): return np.interp(s, _hs, _hy)
S1, S2, S3, S4, S5, S6, S7, S8, S9, S10, S11, S12, S13, S14, S15, S16, S17 = SEG


def half(s):
    """길 폭의 절반"""
    return by_s(s, [(-100, L.HALF), (L.z_to_s(-96), L.HALF), (L.z_to_s(-100), .98), (S2, .95), (S4, .90), (S6, .92), (S8, .85), (S9, .75), (S9 + 30, .55), (S11 - 20, .60), (S11 + 20, .80), (S12, .7), (S12 + 25, .45), (S13 - 20, .45), (S13 + 15, .72), (S15, .75), (S16, .8), (S17, .9)])


# ---- 계곡 물
def _line(P, step=.2):
    d = np.concatenate([[0], np.cumsum(np.linalg.norm(np.diff(P[:, :2], axis=0), axis=1))]); t = np.arange(0, d[-1], step); return t, CubicSpline(d, P[:, 0])(t), CubicSpline(d, P[:, 1])(t), PchipInterpolator(d, P[:, 2])(t)
class Brook:
    """물길 하나: 아래(t=0)에서 위로. bed 는 바닥 높이, w 는 물의 반폭"""
    def __init__(self, P, w, seed, gap=(1.8, 5.0), falls=(), jump=.78, water=.135):
        self.t, self.x, self.z, f = _line(P); t = self.t; n = len(t); f = np.maximum.accumulate(gauss(f, 8)); r = np.random.default_rng(seed); e = np.cumsum(r.uniform(*gap, 400)); e = e[e < t[-1] - 1]
        for a in falls: e = np.append(e[(e < a - 9.5) | (e > a + 1.5)], [a - 9.5, a])       # 큰 폭포 위아래로는 자잘한 턱을 없앤다
        e = np.unique(np.concatenate([[0], e, [t[-1]]])); lv = np.interp(e, t, f); q = np.clip((t - e[(i := np.clip(np.searchsorted(e, t, "right") - 1, 0, len(e) - 2))]) / (e[i + 1] - e[i]), 0, 1); L_ = e[i + 1] - e[i]
        k0 = np.clip(1 - .85 / L_, .5, .97); self.smoothbed = f; self.bed = gauss(lv[i] + (lv[i + 1] - lv[i]) * ((1 - jump) * q + jump * smooth(k0, 1.0, q)), 1.1); self.w = w * (1 + .24 * np.sin(t * .83 + seed) + .16 * np.sin(t * .31 + 1)); self.water = water; self.edges = e
        self.tree = cKDTree(np.stack([self.x, self.z], 1)); self.dx, self.dz = np.gradient(self.x, .2), np.gradient(self.z, .2)
    def d(self, x, z):
        """(물길 가운데까지 거리, 그 자리 t)"""
        p = np.stack([np.ravel(x), np.ravel(z)], 1); _, i = self.tree.query(p, workers=-1); q = (p[:, 0] - self.x[i]) * self.dx[i] + (p[:, 1] - self.z[i]) * self.dz[i]; t = np.clip(self.t[i] + np.clip(q, -.2, .2), 0, self.t[-1]); d = np.hypot(p[:, 0] - np.interp(t, self.t, self.x), p[:, 1] - np.interp(t, self.t, self.z)); return d.reshape(np.shape(x)), t.reshape(np.shape(x))
    def at(self, name, t): return np.interp(t, self.t, getattr(self, name))


def _brooks():
    V = VALLEY.copy(); y = raster(V[:, 0], V[:, 1]); su = VALLEY_SU; n = len(VALLEY_LOW)
    V[:n, 2] = y[:n] - .8; V[n:, 2] = path_y(su[:, 0]) - .42 - .20 * np.minimum(np.abs(su[:, 1]), 11); V[n:, 2] = np.minimum(V[n:, 2], np.maximum(y[n:] - .5, V[n:, 2] - 1.2)); V[:, 2] = np.maximum.accumulate(V[:, 2])
    b = Brook(V, 1.12, 5, (2.0, 6.0)); at = lambda s, u: float(b.t[np.argmin(np.hypot(b.x - (path_at(s) + path_right(s) * u)[0], b.z - (path_at(s) + path_right(s) * u)[1]))])
    b = Brook(V, 1.12, 5, (2.0, 6.0), [at(1110, 8), at(1158, 6), at(1246, -9), at(1300, -14)])
    # 열한째 칸의 작은 샘: 왼쪽 비탈에서 솟아 길을 가로질러 내려간다
    s0 = S11 + 108; p = [path_at(s0 + 2.2) + path_right(s0) * -4.4, path_at(s0 + 1.4) + path_right(s0) * -2.6, path_at(s0 + .4) + path_right(s0) * -.6, path_at(s0 - .2) + path_right(s0) * 1.2]; q = p[-1].copy()
    for _ in range(60):                               # 가장 가파른 쪽으로 흘러내린다
        g_ = np.array([raster(q[0] + 3, q[1]) - raster(q[0] - 3, q[1]), raster(q[0], q[1] + 3) - raster(q[0], q[1] - 3)]).ravel(); g_ /= np.linalg.norm(g_) + 1e-9; q = q - g_ * 1.5 + np.array([noise2(q[0], q[1], 5, 140), noise2(q[0], q[1], 5, 141)]).ravel() * .35; p.append(q.copy())
    p = np.array(p); y = raster(p[:, 0], p[:, 1]) - .20; y[0] = path_y(s0) + .62; y[1] = path_y(s0) + .30; y[2] = path_y(s0) - .10; y[3] = path_y(s0) - .22; P = np.concatenate([p, y[:, None]], 1)[::-1]; P[:, 2] = np.maximum.accumulate(P[:, 2]); return b, Brook(P, .24, 8, (.9, 2.2), water=.055)
if _d is not None: BROOK, TRICKLE = _brooks()
SPR2 = (float(TRICKLE.x[-1]), float(TRICKLE.z[-1]), .62) if _d is not None else None


# ---- 특별한 자리
CAVE_S = 1012.0
_cp, _cr = path_at(CAVE_S), path_right(CAVE_S); CAVE_IN = -_cr; CAVE_AL = np.array([-CAVE_IN[1], CAVE_IN[0]])      # 들어가는 방향, 옆 방향
CAVE_M = _cp + CAVE_IN * 7.4                          # 굴 입구
def cave_ab(x, z): return (x - CAVE_M[0]) * CAVE_AL[0] + (z - CAVE_M[1]) * CAVE_AL[1], (x - CAVE_M[0]) * CAVE_IN[0] + (z - CAVE_M[1]) * CAVE_IN[1]      # (옆으로, 안쪽으로)
CAVE_Y = float(path_y(CAVE_S)) + .22 if _d is not None else 0


def plain_k(x, z, cd=None):
    """꽃 평원인 정도 0..1"""
    cd = cliff_d(x, z)[0] if cd is None else cd; edge = -746 + 9 * noise2(x, z, 34, 150) + 4 * noise2(x, z, 11, 151) - smooth(400, 520, x) * 14 + smooth(230, 170, x) * 30
    return smooth(edge - 7, edge + 7, z) * smooth(.3, -.8, cd) * smooth(172, 190, x + 4 * noise2(x, z, 13, 152)) * smooth(470, 425, x + 8 * noise2(x, z, 19, 153))
def meadow_r(x, z): return np.hypot(x - MEADOW[0], z - MEADOW[1])
def talus_k(x, z, u, s): return smooth(S4 + 6, S4 + 26, s + 7 * noise2(x, z, 14, 154)) * smooth(S5 - 14, S5 - 36, s + 7 * noise2(x, z, 12, 155)) * smooth(62, 42, np.abs(u + 6) + 10 * noise2(x, z, 21, 156))


def _rough(x, z, s, cd, mr):
    k = 1 - .62 * plain_k(x, z, cd); return k * (.10 + .90 * smooth(33, 44, mr))


def side(d, w): return .72 * smooth(w, w + 1.35, d) + .24 * np.clip(d - 2.3, 0, 8) + .55 * np.clip(d - 10.3, 0, 20) + 2.5 * np.maximum(d - 30, 0)


def first(x, z):
    """첫 칸의 모양을 쓰는 정도"""
    return smooth(20, 0, np.maximum(np.abs(x - 2) - 48, 0)) * smooth(-196, -172, z) * smooth(92, 66, z)


def natural(x, z, s=None, cd=None, mr=None):
    """길을 내기 전의 산 (첫 칸 밖)"""
    if s is None: s = path_uv(x, z)[1]
    if cd is None: cd = cliff_d(x, z)[0]
    if mr is None: mr = meadow_r(x, z)
    y = raster(x, z); r = _rough(x, z, s, cd, mr)
    y = y + r * (.95 * gnoise(x, z, 24) + .60 * gnoise(x, z, 10.5, 1) + .30 * gnoise(x, z, 4.3, 2) + .10 * gnoise(x, z, 1.6, 3)); k = smooth(44, 33.5, mr)
    return y * (1 - k) + (335.15 + .16 * noise2(x, z, 17, 157) + .012 * (MEADOW[1] - z)) * k


def height(x, z, full=False, bare=False):
    """마지막 땅 높이. full 이면 (높이, 그 자리의 여러 값) 을 준다"""
    x = np.asarray(x, float); z = np.asarray(z, float); u, s = path_uv(x, z); au = np.abs(u); cd, ct, ch = cliff_d(x, z); mr = meadow_r(x, z); py = path_y(s); y = natural(x, z, s, cd, mr); o = dict(u=u, s=s, cd=cd, ct=ct, ch=ch, mr=mr)
    ta = talus_k(x, z, u, s); o["talus"] = ta; y = y + ta * smooth(1.2, 4.5, au) * (.36 * gnoise(x, z, 3.0, 158) + .45 * gnoise(x, z, 5.6, 159))
    # 굴 둘레: 바위 둔덕을 올리고 굴 앞은 평평하게 고른다
    a, b = cave_ab(x, z); near = np.hypot(a, b - 3) < 30; o["ca"], o["cb"] = a, b
    if near.any():
        q = np.abs(a + 1.5 * noise2(x, z, 5, 160)); top = CAVE_Y + 3.05 + .115 * np.clip(b, 0, 30) + .75 * gnoise(x, z, 2.9, 163) + .35 * gnoise(x, z, 1.3, 164) - .35 * smooth(2, 7, q); y = np.where(near & (b > -1.5), y + np.maximum(top - y, 0) * smooth(9.8, 5.2, q) * smooth(-.6, 2.1, b + .7 * noise2(x, z, 2.2, 165)), y)      # 산자락에서 나온 바위 등성이
        k = smooth(5.6, 3.4, np.abs(a) + .5 * noise2(x, z, 3, 161)) * smooth(-9.5, -6.5, b) * smooth(1.9, .5, b); y = y * (1 - k) + (py + (CAVE_Y - py) * smooth(-6.5, -2.0, b) + .04 * noise2(x, z, 1.4, 162)) * k
    # 물
    for br, nm in ((BROOK, "b"), (TRICKLE, "t")):
        d, t = br.d(x, z); w = br.at("w", t); f = br.at("bed", t); kk = smooth(1.3, 6, d); f2 = f * (1 - kk) + br.at("smoothbed", t) * kk; o["d" + nm], o["t" + nm], o["w" + nm] = d, t, w; m = smooth(0, 6, t) if nm == "t" else 1.0
        if nm == "b": c = f2 + side(d, w); k = 1.6; h = np.clip(.5 + .5 * (y - c) / k, 0, 1); y1 = y * (1 - h) + c * h - k * h * (1 - h); q = smooth(w + 3.6, w + 1.0, d); y = y1 * (1 - q) + (f + side(d, w)) * q
        else: c = f + .30 * smooth(w, w + .55, d) + .40 * np.clip(d - w - .5, 0, 9); q = smooth(w + .75, w + .25, d) * m; h = np.clip(.5 + .5 * (y - c) / .4, 0, 1); y1 = np.where(d < 9, y * (1 - h) + c * h - .4 * h * (1 - h), y); y1 = y * (1 - m) + y1 * m; y = y1 * (1 - q) + (f + .30 * smooth(w, w + .55, d)) * q
    d2 = np.hypot(x - SPR2[0], z - SPR2[1]) - SPR2[2] * (1 + .12 * np.sin(np.arctan2(z - SPR2[1], x - SPR2[0]) * 3)); o["dp"] = d2; yb = TRICKLE.bed[-1]; k = smooth(.5, .0, d2); y = y * (1 - k) + (yb + .02 - .30 * smooth(0, -.45, d2)) * k
    # 길
    hw = half(s); free = smooth(20, 26, mr); out = 2.7 + 1.4 * gnoise(x, z, 8.5, 60) + .5 * gnoise(x, z, 2.8, 61); w = smooth(hw + out, hw + .12, au) * (.25 + .75 * free); w = w * (1 - .85 * smooth(BROOK.at("w", o["tb"]) + 1.2, BROOK.at("w", o["tb"]) + .3, o["db"])); w = w * (1 - .7 * smooth(.62, .25, o["dt"]) * smooth(0, 6, o["tt"]))
    y = y * (1 - w) + (py - .02 + .05 * noise2(x, z, 1.1, 5) * smooth(hw - .2, hw + .8, au) - .035 * smooth(hw, .1, au)) * w; o["hw"] = hw; o["py"] = py
    k = first(x, z); o["first"] = k; m = k > 0
    if m.any(): y1 = np.array(y); y1[m] = L.height(x[m], z[m]) if np.ndim(x) else L.height(x, z); y = y * (1 - k) + y1 * k
    if not bare: q = smooth(.2, 1.3, cd) * smooth(7.6, 6.0, cd) * smooth(6, 14, ch); y = y - 1.6 * q      # 절벽 그물 뒤로 숨긴다
    return (y, o) if full else y


# ================================================= 계단과 길 표면
B = 51.2                                              # 땅을 나누는 네모 칸
LOGS = [(112, S2 + 2), (S2 + 18, S2 + 58), (S2 + 96, S2 + 140), (S2 + 188, S3 - 8), (S5 + 8, S5 + 62), (S11 + 8, S11 + 96), (S11 + 122, S12 - 10), (S13 + 8, S13 + 74)]
STONES = [(S4 + 26, S4 + 92), (S4 + 110, S5 - 22), (S5 + 92, S5 + 138), (S7 + 62, S7 + 148), (S8 - 10, S8 + 42), (S13 + 96, S13 + 200), (S15 + 6, S15 + 72), (S15 + 84, S16 - 4)]
DECK = (S8 + 46, S8 + 134)                            # 나무 데크 계단


def _steps():
    out = []; g = np.random.default_rng(9)
    for kind, runs in ((0, LOGS), (1, STONES)):
        for a, b in runs:
            s, r = a, []
            while s < b:
                sl = max(float(path_y(s + 1) - path_y(s - 1)) / 2, .02); r.append(s); s += np.clip((.155, .17)[kind] / sl, (.50, .44)[kind], (.95, 1.05)[kind]) * g.uniform(.92, 1.08)
            r = np.array(r); out.append((kind, r, path_y(r)))
    return sorted(out, key=lambda q: q[1][0])
RUNS = _steps() if _d is not None else []


def tread(s):
    """발밑의 높이. 계단에서는 디딤면마다 거의 평평하다"""
    s = np.asarray(s, float); y = path_y(s)
    for kind, r, h in RUNS:
        m = (s >= r[0]) & (s < r[-1])
        if not m.any(): continue
        q = s[m]; i = np.clip(np.searchsorted(r, q, "right") - 1, 0, len(r) - 2); f = (q - r[i]) / (r[i + 1] - r[i]); rise = h[i + 1] - h[i]; y0 = h[i] - (.010, .034)[kind]; y1 = h[i + 1] - np.minimum(np.abs(rise) * .86 + .02, .15) * np.sign(rise); y[m] = y0 + (y1 - y0) * f - .014 * np.sin(np.pi * f)
    return y


def stepped(s):
    s = np.asarray(s, float); m = np.zeros(s.shape, bool)
    for _, r, _h in RUNS: m |= (s >= r[0]) & (s < r[-1])
    return m


if __name__ == "__main__":
    if "len" in sys.argv: print("길이", _smax, "칸", np.round(np.diff(SEG)))
    if "build" in sys.argv: build()
