"""작은 동굴의 모양. 산자락 끝에 켜켜이 얹힌 바윗덩이 사이로 난 굴이다.
모두 거리 함수로 적는다 (안쪽이 음수). A 는 옆, Y 는 굴 바닥에서 잰 높이, B 는 안쪽으로 들어가는 거리"""
import numpy as np
from world import smooth
from plants import vnoise

# (가운데 a y b, 반 크기 a y b, 돌림 yaw pitch roll 도, 모서리 둥글기)
BOX = [((-2.85, .95, 1.55), (1.22, 1.95, 1.55), (14, -5, -9), .24), ((-4.95, .55, 1.75), (1.20, 1.55, 1.45), (-17, 4, 7), .26), ((-6.75, .10, 2.55), (1.10, 1.15, 1.40), (22, 0, -10), .26), ((-3.95, 2.55, 2.75), (1.55, .70, 1.65), (8, -4, 6), .2),
       ((2.75, .85, 1.35), (1.12, 1.80, 1.45), (-11, -4, 8), .24), ((4.75, .75, 1.90), (1.25, 1.75, 1.55), (19, 5, -5), .28), ((6.65, .15, 2.65), (1.15, 1.20, 1.45), (-24, 0, 8), .26), ((4.05, 2.70, 3.05), (1.60, .62, 1.55), (-14, -3, -7), .2),
       ((-.35, 2.93, 1.55), (2.95, .60, 1.95), (4, 7, -4.5), .15), ((1.35, 3.82, 2.75), (2.35, .50, 1.75), (-9, 4, 4), .15), ((-2.05, 3.98, 3.15), (2.05, .60, 1.70), (12, -3, -3), .18), ((.15, 4.72, 4.35), (1.75, .52, 1.45), (31, 5, 2), .18), ((-3.55, 4.55, 4.9), (1.0, .65, 1.1), (-20, 3, 8), .22),
       ((-1.95, -.10, -.55), (.62, .42, .55), (35, 6, -8), .16), ((2.35, -.05, -.75), (.75, .50, .60), (-28, -5, 9), .18), ((-4.35, -.15, -.55), (.85, .60, .70), (50, 0, 10), .2), ((4.45, -.10, -.75), (.90, .55, .65), (12, 8, -6), .2)]


def _rot(y, p, r):
    y, p, r = np.radians([y, p, r]); c, s = np.cos, np.sin
    return np.array([[c(y), 0, s(y)], [0, 1, 0], [-s(y), 0, c(y)]]) @ np.array([[1, 0, 0], [0, c(p), -s(p)], [0, s(p), c(p)]]) @ np.array([[c(r), -s(r), 0], [s(r), c(r), 0], [0, 0, 1]])


def noise(A, Y, B, f, seed): return vnoise(np.stack([A.ravel(), Y.ravel(), B.ravel()], 1) * f + 11, seed).reshape(A.shape)
def mid(B): t = np.clip(B, -1, 10); return .62 * np.sin(t * .37) - .05 * t                  # 굴의 가운데 줄: 조금 휘었다
def wide(B): return np.interp(B, [-1, .6, 2.4, 4.6, 6.8, 8.4, 9.2], [1.75, 1.55, 1.60, 2.25, 2.10, 1.45, .9])
def tall(B): return np.interp(B, [-1, .8, 2.4, 4.6, 6.8, 8.4, 9.2], [2.62, 2.42, 2.28, 2.62, 2.30, 1.65, 1.15])
def floor(A, B): return .03 + .045 * np.clip(B, 0, 9) - .22 * smooth(.55, -.35, B)


def void(A, Y, B, rough=True):
    """비어 있는 굴 속. 바닥은 floor 가 맡는다"""
    x = (A - mid(B)) / wide(B); h = tall(B) * (1 - .13 * x - .10 * np.sin(x * 4 + B)); q = (np.abs(x) ** 2.5 + np.maximum((Y - .35) / (h - .35), 0) ** 2.5 + (np.maximum(B - 7.6, 0) / 1.7) ** 2) ** .4
    d = (q - 1) * 1.35
    if rough: d = d + .20 * noise(A, Y, B, .55, 1) + .17 * noise(A, Y, B, 1.3, 2) + .07 * noise(A, Y, B, 3.1, 3)
    return np.maximum(np.maximum(d, floor(A, B) - Y), -.9 - B)


def solid(A, Y, B, top):
    """바위. top 은 그 자리의 땅 높이"""
    P = np.stack([A, Y, B], -1); n1, n2, n3 = noise(A, Y, B, .8, 4), noise(A, Y, B, 2.1, 5), noise(A, Y, B, 5.0, 6); d = np.full(A.shape, 9.); w = P + np.stack([n1, noise(A, Y, B, .8, 7), noise(A, Y, B, .8, 8)], -1) * .16
    for c, h, r, e in BOX:
        q = np.abs((w - np.array(c)) @ _rot(*r)) - (np.array(h) - e); b = np.linalg.norm(np.maximum(q, 0), axis=-1) + np.minimum(q.max(-1), 0) - e; k = .10; m = np.clip(.5 + .5 * (d - b) / k, 0, 1); d = d * (1 - m) + b * m - k * m * (1 - m)
    d = d + .07 * n2 + .035 * n3 - .05 * np.exp(-((np.abs(np.mod(Y * 1.05 + .13 * A + .35 * n1, 1.) - .5)) / .045) ** 2)      # 결을 따라 난 가로 틈
    walk = np.maximum(np.maximum(np.abs(A - mid(B)) - .92 + .12 * n1, Y - 1.98 + .10 * n1), -1.5 - B); d = np.maximum(d, -np.maximum(walk, .02 - Y))      # 사람이 드나들 틈은 늘 남긴다
    body = np.maximum.reduce([np.abs(A) - 5.6 + .5 * n1, .55 + .3 * n1 + .25 * (Y - 1) - B, B - 11.3, Y - np.minimum(top - .25, 4.6)]); inner = np.maximum(body, -void(A, Y, B)); d = np.minimum(d, inner)
    base = np.maximum.reduce([Y - floor(A, B) - .05 * noise(A, Y, B, 1.1, 9) - .025 * n3 - .26 * smooth(.62, 1.05, np.abs(A - mid(B)) / wide(B)) * smooth(0, 1.5, B), np.abs(A - mid(B)) - wide(B) - .8, -.55 - B, B - 10.4, -1.4 - Y]); return np.minimum(d, base)
