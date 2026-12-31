"""종이에 그린 산의 지도. 실행: python make_map.py <그림 폴더> <저장할 png>
지도에 적힐 이름과 동그라미는 게임이 화면 크기에 맞춰 그 위에 그린다 (mountain/hud.gd). RECT 는 hud.gd 의 MAP 과 같아야 한다"""
import sys
import numpy as np
from PIL import Image, ImageDraw
from scipy.ndimage import gaussian_filter, map_coordinates
from skimage.measure import find_contours
import world as W, layout as L
from world import smooth, gnoise
from forest import species, KINDS

TEX, OUT = sys.argv[1:3]; X0, Z0, X1, Z1 = -260., -1520., 940., 160.; K = 1.2; SS = 2; w, h = int((X1 - X0) * K), int((Z1 - Z0) * K); q = K * SS
px = lambda x, z: np.stack([(np.asarray(x) - X0) * q, (np.asarray(z) - Z0) * q], -1)
r = np.random.default_rng(8)


def fbm(seed, beta=2.0):
    g = np.random.default_rng(seed); n = 1024; k = np.hypot(np.fft.fftfreq(n)[:, None], np.fft.rfftfreq(n)[None]) + 1e-4; a = np.fft.irfft2(k ** -beta * np.exp(2j * np.pi * g.random(k.shape)), (n, n)); a = (a - a.mean()) / a.std(); return np.asarray(Image.fromarray(a.astype("f4")).resize((w * SS, h * SS), Image.BICUBIC))


# 종이: 바랜 색, 얼룩, 접힌 자국
Y, X = np.mgrid[0:h * SS, 0:w * SS].astype("f4"); xs, zs = X / q + X0, Y / q + Z0; n1, n2 = fbm(1, 1.6), fbm(2, 1.0); P = np.array([.905, .865, .765])[None, None] * (1 + .018 * n1 + .012 * n2 + .010 * r.normal(0, 1, X.shape))[..., None]
e = np.minimum(np.minimum(X, w * SS - X), np.minimum(Y, h * SS - Y)) / (SS * 60.) + .25 * n1; P *= (1 - .16 * np.exp(-np.maximum(e, 0) * 2.2))[..., None] * np.array([1, .985, .95]); P *= (1 - .05 * smooth(.9, 2.4, n1 + .4 * n2))[..., None]
for a, c in ((X, w * SS / 2), (Y, h * SS / 3), (Y, h * SS * 2 / 3)): d = (a - c) / SS; P *= (1 - .10 * np.exp(-(d / 1.3) ** 2) + .035 * np.exp(-((d - 3.) / 2.2) ** 2))[..., None]
# 산: 옅은 그늘과 숲의 물감 자국
g = 4.; gx, gz = np.meshgrid(np.arange(X0, X1 + g, g), np.arange(Z0, Z1 + g, g)); H = W.raster(gx, gz); lake = L.lake_d(gx.ravel(), gz.ravel()).reshape(gx.shape); H = gaussian_filter(H, 1.6); at = lambda A: map_coordinates(A, [(zs - Z0) / g, (xs - X0) / g], order=1, mode="nearest")
dy, dx = np.gradient(gaussian_filter(H, 1.2), g); sh = (-dx * -.62 - dy * -.62 + 1) / np.sqrt(dx * dx + dy * dy + 1) / 1.33; P *= (1 + .42 * (np.clip(at(sh), .35, 1.0) - .75))[..., None]
B = np.asarray(Image.open(TEX + "/map_b.png").convert("RGB")).astype("f4")[..., 2] / 255; fo = map_coordinates(gaussian_filter(B, 2.2), [(zs + 2100) / 2, (xs + 700) / 2], order=1, mode="nearest"); wash = smooth(.25, .75, fo + .10 * n2) * (.80 + .16 * n1).clip(.45, 1.2); P *= 1 - (wash * .30)[..., None] * (1 - np.array([.70, .80, .58]))
im = Image.fromarray((np.clip(P, 0, 1) * 255 + .5).astype("u1")); D = ImageDraw.Draw(im, "RGBA"); INK = (94, 66, 44)
# 등고선
for lv in range(int(H.min() // 10 + 1) * 10, int(H.max()), 10):
    big = lv % 50 == 0
    for c in find_contours(H, lv):
        if len(c) < 14: continue
        p = px(c[:, 1] * g + X0, c[:, 0] * g + Z0); D.line([tuple(a) for a in p], fill=INK + ((120,) if big else (58,)), width=SS * 2 if big else SS, joint="curve")
# 나무 그림 도장
pts = np.stack([r.uniform(X0, X1, 14000), r.uniform(Z0, Z1, 14000)], 1); f = map_coordinates(B, [(pts[:, 1] + 2100) / 2, (pts[:, 0] + 700) / 2], order=1); pts = pts[(f > .5) & (np.abs(W.path_uv(pts[:, 0], pts[:, 1])[0]) > 13)]; keep = []
for p in pts:
    if all((p[0] - a[0]) ** 2 + (p[1] - a[1]) ** 2 > 21 ** 2 for a in keep[-1500:]): keep.append(p)
keep = np.array(sorted(keep, key=lambda a: a[1])); kind = species(keep[:, 0], keep[:, 1], W.raster(keep[:, 0], keep[:, 1]), r)[0]
for (x, z), k in zip(keep, kind):
    a, b = px(x, z); s = r.uniform(.85, 1.2) * SS * 4.4; t = KINDS[k][:3]; c = INK + (112,)
    if t in ("fir",): D.line([(a, b), (a, b - s * 2.3)], fill=c, width=SS); [D.line([(a - s * u, b - s * v), (a, b - s * (v + .55)), (a + s * u, b - s * v)], fill=c, width=SS) for u, v in ((.75, .45), (.55, 1.0), (.35, 1.55))]
    elif t in ("pin", "rpi"): D.line([(a, b), (a + s * .15, b - s * 1.2)], fill=c, width=SS); [D.arc([a - s * u + o, b - s * v - s * .35, a + s * u + o, b - s * v + s * .35], 180, 360, fill=c, width=SS) for u, v, o in ((.8, 1.1, 0), (.55, 1.6, s * .15))]
    else: D.line([(a, b), (a, b - s * .9)], fill=c, width=SS); D.arc([a - s * .75, b - s * 2.1, a + s * .75, b - s * .75], 150, 390, fill=c, width=SS)
# 물
WA = (78, 98, 108)
for c in find_contours(lake, 0): p = [tuple(a) for a in px(c[:, 1] * g + X0, c[:, 0] * g + Z0)]; D.polygon(p, fill=WA + (105,)); D.line(p, fill=WA + (230,), width=SS * 2, joint="curve")
for br in (W.BROOK, W.TRICKLE): D.line([tuple(a) for a in px(br.x[::3], br.z[::3])], fill=WA + (215,), width=SS * 2, joint="curve")
from_ = L.STREAM if hasattr(L, "STREAM") else None
if from_ is not None: a = np.asarray(from_, float); D.line([tuple(p) for p in px(a[:, 0], a[:, 1])], fill=WA + (215,), width=SS * 2, joint="curve")
x, z, rr = W.SPR2; a, b = px(x, z); D.ellipse([a - SS * 4, b - SS * 4, a + SS * 4, b + SS * 4], fill=WA + (120,), outline=WA + (240,), width=SS)
# 절벽: 낮은 쪽으로 그은 짧은 줄
t, cx, cz, nx, nz, hh, _ = W.cliff_line(); m = hh > 5; p = px(cx, cz); D.line([tuple(a) for a in p[m]], fill=(70, 48, 34, 240), width=SS * 3, joint="curve")
for i in np.where(m)[0][::7]: s = np.clip(hh[i] / 44, .3, 1) * 13 * SS * r.uniform(.8, 1.1); D.line([tuple(p[i]), (p[i][0] + nx[i] * s, p[i][1] + nz[i] * s)], fill=(70, 48, 34, 205), width=SS)
# 평원의 꽃과 둥근 풀밭
P2 = np.stack([r.uniform(180, 760, 9000), r.uniform(-1000, -640, 9000)], 1); pk = W.plain_k(P2[:, 0], P2[:, 1], W.cliff_d(P2[:, 0], P2[:, 1])[0]); P2 = P2[pk > .6]
for x, z in P2[:420]: a, b = px(x, z); s = SS * 1.5; D.ellipse([a - s, b - s, a + s, b + s], fill=[(176, 84, 112, 150), (190, 150, 60, 150), (150, 90, 110, 130)][r.integers(3)])
mx, mz = W.MEADOW; a, b = px(mx, mz); s = 34 * q; D.ellipse([a - s, b - s, a + s, b + s], outline=INK + (200,), width=SS * 2)
# 길: 붉은 흙빛 점선
s = np.arange(-14, W._smax, 1.); p = px(*W.path_at(s).T); on = 9
for i in range(0, len(s) - on, 14): D.line([tuple(a) for a in p[i:i + on + 1]], fill=(150, 52, 34, 245), width=int(SS * 3.4), joint="curve")
im.resize((w, h), Image.LANCZOS).save(OUT); print("지도", w, h, "나무 도장", len(keep))
