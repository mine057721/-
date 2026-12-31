"""산의 모양을 정한다: 길, 물길, 저수지, 땅 높이, 그리고 무엇을 어디에 놓을지.

좌표는 Godot 과 같다. y 가 위, 길은 z=0 에서 시작해 -z 쪽으로 올라간다. 단위는 미터.
"""
import numpy as np
from scipy.interpolate import PchipInterpolator, CubicSpline
from scipy.ndimage import gaussian_filter, map_coordinates
from scipy.spatial import cKDTree

rng = np.random.default_rng(1231)

# ------------------------------------------------ 큰 뼈대 (여기를 고치면 산이 바뀐다)
PATH = np.array([            # z, x, 높이
    [100, 13.5, -1.6], [84, 9.0, -.5], [66, 4.4, .9], [48, 1.4, 2.2], [32, .3, 2.8], [18, 0, 2.75], [0, 0, 2.6], [-20, 0, 3.7], [-45, .6, 5.45], [-62, 3.0, 6.2], [-78, 6.2, 6.65],
    [-88, 7.0, 6.95], [-97, 6.4, 7.2], [-108, 3.2, 9.3], [-125, -4.0, 13.2], [-145, -9.0, 17.8], [-160, -8.4, 20.5],
    [-172, -5.0, 22.2], [-185, .5, 25.6], [-200, 6.0, 30.2], [-215, 9.5, 35.2], [-240, 12, 43.0]])
STREAM = np.array([          # x, z, 바닥 높이 (저수지 -> 샘)
    [25, -47, -.9], [23.2, -53, -.15], [21.5, -60, .75], [19, -70, 2.3], [15.6, -80, 4.0], [11.3, -87.5, 5.25], [6.6, -92.6, 6.0],
    [1.0, -98.0, 6.9], [-4.6, -106, 8.1], [-9.6, -116, 9.9], [-14.6, -127, 12.1], [-18.4, -140, 14.6], [-18.4, -151, 16.9],
    [-15.8, -160, 18.9], [-13.6, -166.5, 20.35],
    [-11.4, -173, 21.6], [-7.0, -186, 24.6], [-1.8, -201, 29.0], [2.5, -217, 34.2], [5.0, -242, 42.2]])      # 샘 위로는 물 없는 골짜기
LAKE = np.array([            # x, z 저수지 물가
    [14, 21], [9.2, 11], [7.6, 0], [8.4, -10], [11, -20], [14.6, -31], [18.6, -41], [23.6, -50], [28, -48],
    [35, -37], [43, -22], [49, -4], [46, 12], [36, 23], [24, 27]])
OUTLET = np.array([          # x, z, 바닥 높이. 저수지 아래로 이어지는 골짜기(뒤돌아볼 때만 보인다)
    [25, 24, -.5], [24, 36, -1.6], [22.5, 50, -3.0], [24, 68, -4.6], [30, 86, -6.2], [36, 108, -8]])
BRIDGE = (-88.6, -96.4)      # 다리가 놓인 z 구간
HALF = 1.62                  # 길 폭의 절반
BOARD_W = 1.0                # 양옆 판자길의 폭
SPRING = np.array([-13.6, -166.5])
POOL = (-13.55, -166.25, 1.12); POOL_Y = 20.26              # 샘 웅덩이: x, z, 반지름, 수면 높이
POOL_IN = np.array([[-8.5, -164.9, 21.26], [-12.35, -166.0, POOL_Y + .13]])      # 길에서 샘으로 내려가는 샛길
SUN = np.array([.77, .62, .20]); SUN /= np.linalg.norm(SUN)
ZS, ZE = 100, -240                   # 길을 셈하는 z 범위
X0, X1, Z0, Z1 = -75, 93, -235, 90   # 땅의 범위. 빛 지도의 범위는 bake_light.py 와 common.gdshaderinc 에 있다


def smooth(a, b, x):
    t = np.clip((x - a) / (b - a), 0, 1)
    return t * t * (3 - 2 * t)


def gauss(y, s):
    n = int(s * 4); k = np.exp(-.5 * (np.arange(-n, n + 1) / s) ** 2); k /= k.sum()
    return np.convolve(np.pad(y, n, mode="reflect", reflect_type="odd"), k, "valid")


# ------------------------------------------------ 길
_z = PATH[::-1, 0]
path_x = CubicSpline(_z, PATH[::-1, 1])
_hz = np.arange(ZE, ZS + .01, .25)
_hy = gauss(PchipInterpolator(_z, PATH[::-1, 2])(_hz), 14)
def path_y(z): return np.interp(z, _hz, _hy)

_zz = np.arange(ZS - 1, ZE + 2, -.05)
_xx = path_x(_zz)
_s = np.concatenate([[0], np.cumsum(np.hypot(np.diff(_xx), np.diff(_zz)))])
_s -= np.interp(0, -_zz, _s)                       # s=0 이 출발점
def s_to_z(s): return np.interp(s, _s, _zz)
def z_to_s(z): return np.interp(-np.asarray(z), -_zz, _s)
def frame(s):
    """길 위의 점과 앞 방향, 오른쪽 방향"""
    z = s_to_z(s); dx = path_x(z, 1)
    t = np.stack([-dx, np.zeros_like(z), -np.ones_like(z)], -1); t /= np.linalg.norm(t, axis=-1, keepdims=True)
    r = np.stack([-t[..., 2], np.zeros_like(z), t[..., 0]], -1)
    return np.stack([path_x(z), path_y(z), z], -1), t, r
_ptree = cKDTree(np.stack([_xx, _zz], 1))
def path_uv(x, z):
    """길에서 옆으로 떨어진 거리 u(오른쪽 +)와 길 거리 s"""
    p = np.stack([np.ravel(x), np.ravel(z)], 1); d, i = _ptree.query(p, workers=-1)
    dx = path_x(_zz[i], 1); n = np.sqrt(1 + dx * dx)
    side = np.sign((p[:, 0] - _xx[i]) * (1 / n) + (p[:, 1] - _zz[i]) * (-dx / n))
    return (d * side).reshape(np.shape(x)), _s[i].reshape(np.shape(x))


# ------------------------------------------------ 물
def _spline(P, step):
    d = np.concatenate([[0], np.cumsum(np.linalg.norm(np.diff(P[:, :2], axis=0), axis=1))])
    t = np.arange(0, d[-1] + 1e-6, step)
    return t, CubicSpline(d, P[:, 0])(t), CubicSpline(d, P[:, 1])(t), PchipInterpolator(d, P[:, 2])(t)

st_t, st_x, st_z, _f = _spline(STREAM, .2)
# 물길은 매끈한 비탈이 아니라 웅덩이와 작은 턱이 번갈아 나온다
_r = np.random.default_rng(4); _edge = np.cumsum(_r.uniform(1.8, 5.0, 60)); _edge = _edge[(_edge > 7) & (_edge < st_t[-1] - 1)]
_k = np.concatenate([[0], _edge, [st_t[-1]]]); _lev = np.interp(_k, st_t, _f)
_step = np.zeros_like(st_t)
for a, b, la, lb in zip(_k[:-1], _k[1:], _lev[:-1], _lev[1:]):
    m = (st_t >= a) & (st_t <= b); q = (st_t[m] - a) / max(b - a, 1e-6)
    _step[m] = la + (lb - la) * (.22 * q + .78 * smooth(.80, 1.0, q))
st_end = float(st_t[np.argmin(np.hypot(st_x - SPRING[0], st_z - SPRING[1]))])      # 물이 시작되는 곳(샘)
st_f = gauss(np.where((st_t < 6) | (st_t > st_end), _f, _step), 1.2)
st_w = .55 + .16 * np.sin(st_t * .9) + .12 * np.sin(st_t * .37 + 1); st_w[st_t > st_end - 6] *= .75
_stree = cKDTree(np.stack([st_x, st_z], 1))
_sdx, _sdz = np.gradient(st_x, .2), np.gradient(st_z, .2)
def stream_d(x, z):
    """(물길까지 거리, 바닥 높이, 물길 위 위치 t). 멀어지면 턱이 없는 매끈한 높이를 쓴다."""
    p = np.stack([np.ravel(x), np.ravel(z)], 1); _, i = _stree.query(p, workers=-1)
    q = (p[:, 0] - st_x[i]) * _sdx[i] + (p[:, 1] - st_z[i]) * _sdz[i]; t = np.clip(st_t[i] + np.clip(q, -.2, .2), 0, st_t[-1])
    d = np.hypot(p[:, 0] - np.interp(t, st_t, st_x), p[:, 1] - np.interp(t, st_t, st_z)); k = smooth(1.2, 5, d)
    f = np.interp(t, st_t, st_f) * (1 - k) + np.interp(t, st_t, _f) * k
    return d.reshape(np.shape(x)), f.reshape(np.shape(x)), t.reshape(np.shape(x))

ot_t, ot_x, ot_z, ot_f = _spline(OUTLET, .3); _otree = cKDTree(np.stack([ot_x, ot_z], 1))

_c = np.vstack([LAKE, LAKE[:1]]); _d = np.concatenate([[0], np.cumsum(np.linalg.norm(np.diff(_c, axis=0), axis=1))])
_t = np.linspace(0, _d[-1], 1600, endpoint=False)
shore = np.stack([CubicSpline(_d, _c[:, 0], bc_type="periodic")(_t), CubicSpline(_d, _c[:, 1], bc_type="periodic")(_t)], 1)
_a = np.linspace(0, 2 * np.pi, 1600, endpoint=False)
_n = np.roll(shore, -1, 0) - np.roll(shore, 1, 0); _n = np.stack([-_n[:, 1], _n[:, 0]], 1); _n /= np.linalg.norm(_n, axis=1, keepdims=True)
shore = shore + _n * (.45 * np.sin(_a * 17 + 1) + .30 * np.sin(_a * 31 + 2) + .18 * np.sin(_a * 57))[:, None]
_ltree = cKDTree(shore)
def lake_d(x, z):
    """물가까지의 거리. 물속은 음수"""
    p = np.stack([np.ravel(x), np.ravel(z)], 1); d, _ = _ltree.query(p, workers=-1)
    a, b = shore, np.roll(shore, -1, 0); inside = np.zeros(len(p), bool)
    box = (p[:, 0] > a[:, 0].min()) & (p[:, 0] < a[:, 0].max()) & (p[:, 1] > a[:, 1].min()) & (p[:, 1] < a[:, 1].max())
    q = p[box]; w = np.zeros(len(q), bool)
    for i in range(0, len(a)):
        c = (a[i, 1] > q[:, 1]) != (b[i, 1] > q[:, 1])
        if c.any(): w[c] ^= q[c, 0] < (b[i, 0] - a[i, 0]) * (q[c, 1] - a[i, 1]) / (b[i, 1] - a[i, 1]) + a[i, 0]
    inside[box] = w
    return np.where(inside, -d, d).reshape(np.shape(x))


# ------------------------------------------------ 땅
_T = np.random.default_rng(77).random((256, 256)) * 2 - 1
def noise2(x, z, scale, off=0):
    x = x / scale + 31.7 + off * 17.3; z = z / scale + 11.9 + off * 9.1
    i = np.floor(x).astype(int); j = np.floor(z).astype(int); f = x - i; g = z - j
    f = f ** 3 * (f * (f * 6 - 15) + 10); g = g ** 3 * (g * (g * 6 - 15) + 10); T = _T
    a = T[j % 256, i % 256]; b = T[j % 256, (i + 1) % 256]; c = T[(j + 1) % 256, i % 256]; d = T[(j + 1) % 256, (i + 1) % 256]
    return (a * (1 - f) + b * f) * (1 - g) + (c * (1 - f) + d * f) * g


def side_stream(d, w):
    return .66 * smooth(w, w + 1.15, d) + .22 * np.clip(d - 1.7, 0, 9) + .40 * np.clip(d - 10.7, 0, 25) + .50 * np.clip(d - 35.7, 0, 40) + .30 * np.maximum(d - 75.7, 0)


def side_lake(d):
    return np.where(d < 0, -np.minimum(.34 * -d, 3.2), .13 * np.clip(d, 0, 2.2) + .37 * np.clip(d - 2.2, 0, 13) + .42 * np.clip(d - 15.2, 0, 30) + .48 * np.maximum(d - 45.2, 0))


def _base(x, z):
    ds, f, t = stream_d(x, z); dl = lake_d(x, z)
    a = f + side_stream(ds, np.interp(t, st_t, st_w)); b = side_lake(dl); k = 2.2
    h = np.clip(.5 + .5 * (b - a) / k, 0, 1); y = b * (1 - h) + a * h - k * h * (1 - h) * (ds > .1)
    d, i = _otree.query(np.stack([np.ravel(x), np.ravel(z)], 1), workers=-1); d = d.reshape(np.shape(x)); c = ot_f[i].reshape(np.shape(x)) + side_stream(d, 1.0) * .92; k = 3.0
    h = np.clip(.5 + .5 * (y - c) / k, 0, 1); return np.where(dl > .3, y * (1 - h) + c * h - k * h * (1 - h), y), ds, dl, t


# 멀리 떨어진 비탈은 1m 격자에서 부드럽게 다듬어 쓴다 (골짜기 안쪽에 생기는 주름을 없앤다)
_gx, _gz = np.arange(X0 - 12, X1 + 12.1), np.arange(Z0 - 12, Z1 + 12.1)
_far = gaussian_filter(_base(*np.meshgrid(_gx, _gz))[0], 4.5)


def natural(x, z):
    """길을 내기 전의 산"""
    y, ds, dl, t = _base(x, z); m = np.minimum(ds, np.maximum(dl, 0))
    q = map_coordinates(_far, [np.ravel(z - _gz[0]), np.ravel(x - _gx[0])], order=3, mode="nearest").reshape(np.shape(x))
    k = smooth(6, 15, m); y = y * (1 - k) + q * k
    y = y + smooth(2.5, 14, m) * (1.5 * noise2(x, z, 21) + .75 * noise2(x, z, 9.5, 1)) + smooth(1.2, 5, m) * (.26 * noise2(x, z, 3.6, 2) + .10 * noise2(x, z, 1.3, 3))
    return y, ds, dl, t


def pool_d(x, z):
    """샘 웅덩이 가장자리까지의 거리. 물속은 음수"""
    a = np.arctan2(z - POOL[1], x - POOL[0]); return np.hypot(x - POOL[0], z - POOL[1]) - POOL[2] * (1 + .10 * np.sin(a * 2 + .6) + .06 * np.sin(a * 5 + 2))


def side_trail(x, z):
    """(샛길 가운데까지 거리, 샛길 위 위치 0..1)"""
    a, b = POOL_IN; d = b[:2] - a[:2]; q = np.clip(((x - a[0]) * d[0] + (z - a[1]) * d[1]) / (d @ d), 0, 1); return np.hypot(x - a[0] - d[0] * q, z - a[1] - d[1] * q), q


def height(x, z, full=False):
    x = np.asarray(x, float); z = np.asarray(z, float)
    y, ds, dl, si = natural(x, z)
    u, s = path_uv(x, z); au = np.abs(u); py = path_y(s_to_z(s))
    br = smooth(BRIDGE[0] + 1.2, BRIDGE[0] - .4, z) * smooth(BRIDGE[1] - 1.2, BRIDGE[1] + .4, z)      # 다리 밑은 물길을 살린다
    keep = br * smooth(2.7, 1.5, ds)
    out = 3.1 + 1.5 * noise2(x, z, 7.5, 60) + .5 * noise2(x, z, 2.4, 61)          # 길에서 산비탈로 이어지는 폭이 들쭉날쭉하게
    w = smooth(HALF + out, HALF + .10, au) * (1 - keep)
    y2 = y * (1 - w) + (py - .02 + .05 * noise2(x, z, 1.1, 5) * smooth(HALF - .2, HALF + .8, au)) * w
    # 비탈 쪽(왼쪽)을 따라가는 얕은 물길. 낙엽이 쌓이는 자리
    dt = smooth(3, 14, s) * smooth(66, 52, s) * (.75 + .5 * noise2(x, z, 6, 62)); y2 = y2 - dt * .24 * np.exp(-((u + HALF + 1.05 + .3 * np.sin(s * .21) + .3 * noise2(x, z, 5, 63)) / .52) ** 2)
    # 샘: 샛길 쪽 둔덕을 깎고 웅덩이를 판다
    d, q = side_trail(x, z); c = POOL_IN[0, 2] + (POOL_IN[1, 2] - POOL_IN[0, 2]) * q + .34 * np.maximum(d - .75, 0) + .05 * noise2(x, z, .9, 64); k = .35; h = np.clip(.5 + .5 * (y2 - c) / k, 0, 1); y2 = np.where(au > HALF, y2 * (1 - h) + c * h - k * h * (1 - h), y2)
    d = pool_d(x, z); bowl = np.where(d < 0, POOL_Y - .04 - .40 * smooth(0, -.6, d), POOL_Y - .04 + .42 * np.clip(d, 0, 1)); k = smooth(.15, 1.1, d); k = np.maximum(k, smooth(.55, .30, ds) * smooth(-.15, .1, d) * (z > POOL[1]))      # 물이 흘러 나가는 쪽은 터 둔다
    y2 = y2 * k + bowl * (1 - k)
    if full: return y2, u, s, ds, dl, si
    return y2


# ------------------------------------------------ 통나무 계단
def steps():
    """통나무 자리: (길거리 s, 윗면 높이)"""
    out = []; s = z_to_s(92.0); g = np.random.default_rng(9); end = z_to_s(-226.0)
    while s < end:
        z = float(s_to_z(s)); up = z < BRIDGE[1]
        if BRIDGE[1] - .3 < z < BRIDGE[0] + .3: s += .3; continue
        slope = (path_y(s_to_z(s + 1)) - path_y(s_to_z(s - 1))) / 2
        run = np.clip(.155 / max(slope, .02), .52, .95) if up else .60
        out.append((s, float(path_y(z)))); s += run * g.uniform(.92, 1.08)
    return np.array(out)


# ------------------------------------------------ 흩뿌리기
def poisson(n, rad, box, ok, seed, tries=1):
    """서로 rad(x,z) 이상 떨어진 점. ok(x,z) 가 0..1 이면 그 확률로 남긴다."""
    g = np.random.default_rng(seed); p = np.stack([g.uniform(box[0], box[1], n), g.uniform(box[2], box[3], n)], 1)
    p = p[g.random(n) < ok(p[:, 0], p[:, 1])]
    R = rad(p[:, 0], p[:, 1]); cell = R.max(); H = {}; keep = []
    for k, (x, z) in enumerate(p):
        i, j = int(x // cell), int(z // cell); bad = False
        for a in (-1, 0, 1):
            for b in (-1, 0, 1):
                for m in H.get((i + a, j + b), ()):
                    if (p[m, 0] - x) ** 2 + (p[m, 1] - z) ** 2 < max(R[m], R[k]) ** 2: bad = True; break
                if bad: break
            if bad: break
        if not bad: H.setdefault((i, j), []).append(k); keep.append(k)
    return p[keep]
