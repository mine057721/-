"""나무껍질, 바위, 판자, 물결 텍스처. 실행: python make_textures.py <출력 폴더>
색은 전부 선형(linear) 값으로 만들고 저장할 때 sRGB로 바꾼다."""
import sys, os
import numpy as np
from PIL import Image
from noise import field, worley, smooth, mix, col, normal, blur

OUT = sys.argv[1]
N = 1024


def srgb(x):
    x = np.clip(x, 0, 1)
    return np.where(x <= .0031308, x * 12.92, 1.055 * x ** (1 / 2.4) - .055)


def save(name, rgb, linear=True):
    a = srgb(rgb) if linear else np.clip(rgb, 0, 1)
    Image.fromarray((a * 255 + .5).astype("uint8")).save(os.path.join(OUT, name + ".png"))


def oak():
    """참나무: 세로로 길게 갈라져 서로 얽힌 골"""
    r = np.random.default_rng(3)
    n1 = field(N, N, r, 1.55, 5, 60, ay=2.1); n2 = field(N, N, r, 1.3, 14, 130, ay=2.6)
    wp = [field(N, N, r, 1.6, 2, 60) * .22, field(N, N, r, 1.6, 2, 60) * .16]
    (a1, a2), cid = worley(N, N, 12, 12, r, wp)
    fis = smooth(.0, .55, np.abs(n1 + .22 * n2)) * (.45 + .55 * smooth(.0, .26, a2 - a1))
    fis2 = smooth(.0, .7, np.abs(n2))
    fib = field(N, N, r, .9, 8, 400, ay=5, ax=1)
    fine = field(N, N, r, .7, 40, 500, ay=2.2)
    low = field(N, N, r, 1.8, 1, 7)
    h = fis ** .8 * (.70 + .30 * fis2) + fib * .050 + fine * .02
    plate = np.random.default_rng(5).normal(0, 1, cid.max() + 1)[cid]
    t = np.clip(h, 0, 1)[..., None]
    c = mix(col(.034, .027, .021), col(.205, .172, .138), t ** 1.05)
    c = mix(c, col(.285, .250, .210), (smooth(.72, 1.05, h) * .6)[..., None])
    c *= (1 + .13 * low + .08 * fib + .05 * plate)[..., None]
    li = smooth(.9, 1.6, field(N, N, r, 1.25, 2, 60) + .5 * low) * smooth(.45, .8, h)   # 지의류
    c = mix(c, col(.30, .31, .265) * (1 + .12 * fine[..., None]), (li * .5)[..., None])
    save("oak_a", c); save("oak_n", normal(blur(h, .8), 9.0), False)


def pine():
    r = np.random.default_rng(8)
    wp = [field(N, N, r, 1.6, 2, 50) * .13, field(N, N, r, 1.6, 2, 50) * .10]
    (a1, a2), cid = worley(N, N, 6, 7, r, wp)
    fis = smooth(.02, .22, a2 - a1)
    n1 = field(N, N, r, 1.5, 3, 90, ay=.6)
    scale = a1 * 5.2 + n1 * .30 + np.random.default_rng(2).random(cid.max() + 1)[cid] * 3     # 껍질이 겹겹이 벗겨진 결
    layer = scale - np.floor(scale)
    edge = smooth(.0, .10, layer) * (1 - .35 * layer)
    fine = field(N, N, r, .8, 30, 500, ay=1.8)
    low = field(N, N, r, 1.8, 1, 6)
    plate = np.random.default_rng(6).normal(0, 1, cid.max() + 1)[cid]
    h = fis ** .6 * (.72 + .26 * edge) + fine * .018
    c = mix(col(.022, .015, .012), col(.205, .118, .078), np.clip(h, 0, 1)[..., None] ** 1.2)
    c = mix(c, col(.330, .175, .105), (smooth(.80, .98, h) * .55)[..., None])
    c = mix(c, col(.225, .195, .170), (smooth(.1, 1.3, low + .5 * n1) * .55 * fis)[..., None])
    c *= (1 + .10 * plate + .09 * fine + .08 * low)[..., None]
    save("pine_a", c); save("pine_n", normal(blur(h, .8), 11.0), False)


def rock():
    r = np.random.default_rng(21)
    (g1, g2), gid = worley(N, N, 210, 210, r)
    q = r.random(gid.max() + 1)[gid]
    base = np.where(q < .13, .16, np.where(q < .42, .52, np.where(q < .55, .40, .33 + .10 * (q - .55))))
    base = blur(base, .9)
    low = field(N, N, r, 1.9, 1, 8); mid = field(N, N, r, 1.5, 4, 60); fine = field(N, N, r, .8, 40, 500)
    wp = [field(N, N, r, 1.7, 2, 40) * .25, field(N, N, r, 1.7, 2, 40) * .25]
    (c1, c2), _ = worley(N, N, 3, 3, r, wp)
    crack = (1 - smooth(.0, .022, c2 - c1)) * smooth(-.3, .5, field(N, N, r, 1.8, 1, 5))
    pits = smooth(.9, 1.9, field(N, N, r, .9, 15, 160))
    h = .5 + .10 * mid + .035 * fine + .05 * (base - .4) - .45 * crack - .12 * pits
    c = base[..., None] * col(1.0, .955, .885)
    c = mix(c, col(.30, .235, .165), (smooth(.2, 1.6, low + .4 * mid) * .55)[..., None])            # 녹물 얼룩
    c = mix(c, col(.12, .118, .105), (smooth(.35, 1.4, -low + .7 * mid) * .55)[..., None])           # 검은 이끼 자국
    li = smooth(1.05, 1.5, field(N, N, r, 1.2, 5, 70))
    c = mix(c, col(.42, .45, .37) * (1 + .1 * fine[..., None]), (li * .6)[..., None])
    c *= (1 - .75 * crack - .30 * pits + .05 * mid)[..., None]
    save("rock_a", c); save("rock_n", normal(blur(h, .7), 7.0), False)


def crag():
    """깨진 바위의 요철 (3m 짜리). R, G = 면이 보는 쪽, B = 옴폭한 정도"""
    r = np.random.default_rng(77); f = lambda b, lo, hi: field(N, N, r, b, lo, hi); h = 0
    for n, tilt, step, wp, a in ((5, 1.0, .30, .05, 1.0), (12, .9, .22, .05, .45), (30, .8, .2, .06, .16)):
        w = [f(1.7, 2, 60) * wp, f(1.7, 2, 60) * wp]; (d1, d2), i = worley(N, N, n, n, r, w); m = i.max() + 1; y, x = np.mgrid[0:N, 0:N] / N * n; g = lambda q, v: np.sin(2 * np.pi * (q / n)) * n / 6.2832 * v[0][i] + np.cos(2 * np.pi * (q / n)) * n / 6.2832 * v[1][i]
        e = np.exp(-((d2 - d1) / .05) ** 2); h = h + a / n * 5 * (g(x, r.normal(0, tilt, (2, m))) * .12 + g(y, r.normal(0, tilt, (2, m))) * .12 + r.normal(0, step, m)[i] - .16 * e)
    wp = [f(1.9, 2, 30) * .07, f(1.9, 2, 30) * .07]; (c1, c2), _ = worley(N, N, 3, 3, r, wp); crack = np.exp(-((c2 - c1) / .010) ** 2) * smooth(-.5, .4, f(1.8, 1, 5)); h = h + .05 * f(1.9, 3, 60) + .012 * f(1.0, 40, 400) - .35 * crack
    hol = blur(h, 9) - h; n_ = normal(blur(h, .8), 26.0); n_[..., 2] = np.clip(.72 - 1.3 * hol - .5 * crack, 0, 1); save("crag_n", n_, False)


def wood():
    """가로로 긴 판자 8장. 판자 하나의 높이는 텍스처의 1/8."""
    r = np.random.default_rng(12)
    rows = 8; bh = N // rows
    y = (np.arange(N) % bh) / bh
    b = np.arange(N) // bh
    A = np.zeros((N, N, 3)); H = np.zeros((N, N))
    warp = field(N, N, r, 2.0, 1, 30, ay=.35, ax=3.2)
    fiber = field(N, N, r, .55, 10, 512, ay=.35, ax=26)
    fiber2 = field(N, N, r, .9, 4, 200, ay=.5, ax=12)
    crackf = field(N, N, r, .8, 6, 260, ay=.45, ax=22)
    stain = field(N, N, r, 1.7, 1, 24)
    fine = field(N, N, r, .5, 80, 512)
    tone = r.normal(0, 1, rows); hue = r.random(rows); off = r.random(rows) * 9; dens = r.uniform(4.5, 8, rows)
    yy = y[:, None]; bb = b
    ring = (yy - .5) * dens[bb][:, None] + warp * .8 + off[bb][:, None]
    late = smooth(.55, .95, ring - np.floor(ring))                    # 나이테의 진한 부분
    x = np.arange(N)[None, :] / N
    knot = np.zeros((N, N)); kr = np.zeros((N, N))
    for i in range(rows):
        for _ in range(r.integers(0, 3)):
            cx, cy, s = r.random(), r.uniform(.25, .75), r.uniform(.010, .020)
            dx = (x - cx + .5) % 1 - .5; dy = (yy - cy) / rows
            d = np.sqrt((dx / 1.5) ** 2 + dy ** 2) / s
            m = (bb == i)[:, None]
            knot = np.where(m, np.maximum(knot, 1 - smooth(.7, 1.15, d)), knot)
            kr = np.where(m, np.maximum(kr, np.exp(-d * .8)), kr)
    late = np.clip(late + .5 * kr * np.sin(ring * 9), 0, 1)
    grey = mix(col(.315, .285, .245), col(.355, .290, .215), hue[bb][:, None, None])
    dark = mix(col(.150, .125, .100), col(.170, .115, .072), hue[bb][:, None, None])
    c = mix(grey, dark, (late * .42 + .10)[..., None])
    c *= (1 + .16 * fiber2 + .11 * fiber + .05 * fine + .10 * tone[bb][:, None])[..., None]
    crack = smooth(1.7, 2.5, crackf)
    edge = smooth(.0, .055, np.minimum(yy, 1 - yy))
    c *= (1 - .72 * crack)[..., None]
    c = mix(c, col(.085, .058, .038), (knot * .8)[..., None])
    c = mix(c, col(.10, .083, .062), (smooth(.5, 2.0, stain) * .40)[..., None])
    c *= (.42 + .58 * edge)[..., None]
    H = .6 + .035 * fiber2 + .035 * fiber - .10 * late - .55 * crack - .5 * (1 - edge) + .06 * knot
    save("wood_a", c); save("wood_n", normal(blur(H, .6), 7.0), False)


def water():
    r = np.random.default_rng(31); n = 512
    h = field(n, n, r, 2.1, 3, 22) * .6 + field(n, n, r, 1.6, 12, 80, ay=1.5) * .35
    save("water_n", normal(h, 3.2), False)
    a, _ = worley(n, n, 18, 18, r, [field(n, n, r, 1.6, 3, 50) * .35 for _ in range(2)])
    foam = (1 - smooth(.02, .30, a[1] - a[0])) * smooth(-1.2, 1.0, field(n, n, r, 1.3, 3, 90))
    cloud = field(n, n, r, 1.7, 2, 200) * .17 + .5
    det = field(n, n, r, 1.2, 8, 256) * .17 + .5
    save("masks", np.stack([foam, cloud, det], -1), False)            # R 물거품, G 큰 얼룩, B 잔 얼룩


if __name__ == "__main__":
    os.makedirs(OUT, exist_ok=True)
    pick = sys.argv[2:] or ["oak", "pine", "rock", "crag", "wood", "water"]
    for p in pick:
        globals()[p]()
