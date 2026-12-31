"""이어 붙는(주기적인) 잡음 모음. 모든 결과는 가로세로로 반복해도 이음매가 없다."""
import numpy as np
from scipy.spatial import cKDTree


def field(h, w, rng, beta=1.8, lo=1, hi=1e9, ay=1.0, ax=1.0):
    """k^-beta 스펙트럼의 잡음. ay, ax 가 크면 그 방향으로 길게 늘어난다. 평균 0, 표준편차 1."""
    ky = np.fft.fftfreq(h, 1 / h)[:, None] * ay
    kx = np.fft.rfftfreq(w, 1 / w)[None, :] * ax
    k = np.hypot(ky, kx)
    amp = np.where((k >= lo) & (k <= hi), np.maximum(k, 1e-6) ** -beta, 0)
    s = amp * (rng.normal(size=k.shape) + 1j * rng.normal(size=k.shape))
    x = np.fft.irfft2(s, (h, w))
    x -= x.mean()
    return x / (x.std() + 1e-12)


def worley(h, w, ny, nx, rng, warp=None, k=2, jitter=.95):
    """반복되는 보로노이. (거리들, 가장 가까운 칸 번호)"""
    gy, gx = np.mgrid[0:ny, 0:nx]
    pts = np.stack([(gx + .5 + (rng.random((ny, nx)) - .5) * jitter).ravel() % nx,
                    (gy + .5 + (rng.random((ny, nx)) - .5) * jitter).ravel() % ny], 1)
    y, x = np.mgrid[0:h, 0:w]
    px = x / w * nx; py = y / h * ny
    if warp is not None:
        px = px + warp[0]; py = py + warp[1]
    d, i = cKDTree(pts, boxsize=(nx, ny)).query(np.stack([(px % nx).ravel(), (py % ny).ravel()], 1) % (nx, ny), k=k, workers=-1)
    return [d[:, j].reshape(h, w) for j in range(k)], i[:, 0].reshape(h, w)


def smooth(a, b, x):
    t = np.clip((x - a) / (b - a), 0, 1)
    return t * t * (3 - 2 * t)


def mix(a, b, t):
    return a + (b - a) * t


def col(*c):
    return np.array(c, dtype=float)[None, None, :]


def normal(height, strength):
    """height(픽셀 단위 기울기 * strength) -> OpenGL 방식 노멀맵(위쪽이 +Y)"""
    dx = (np.roll(height, -1, 1) - np.roll(height, 1, 1)) * .5 * strength
    dy = (np.roll(height, -1, 0) - np.roll(height, 1, 0)) * .5 * strength
    n = np.stack([-dx, dy, np.ones_like(dx)], -1)
    n /= np.linalg.norm(n, axis=-1, keepdims=True)
    return n * .5 + .5


def blur(x, s):
    """주기적인 가우시안 흐림"""
    h, w = x.shape[:2]
    ky = np.fft.fftfreq(h)[:, None]; kx = np.fft.rfftfreq(w)[None, :]
    g = np.exp(-2 * (np.pi * s) ** 2 * (kx ** 2 + ky ** 2))
    if x.ndim == 3:
        return np.stack([np.fft.irfft2(np.fft.rfft2(x[..., c]) * g, (h, w)) for c in range(x.shape[2])], -1)
    return np.fft.irfft2(np.fft.rfft2(x) * g, (h, w))
