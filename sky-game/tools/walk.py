"""걸을 수 있는 땅의 높이표. 실행: python walk.py <땅 폴더> <첫 칸의 walk.npz>
결과 walk.npz: at (n,3) = (칸 번호, x, z) 12.8m 네모, h (n,33,33) 발밑 높이, ok (n,33,33) 설 수 있는지"""
import sys, time, glob
import numpy as np
from multiprocessing import Pool
from scipy.ndimage import map_coordinates, label, gaussian_filter
from scipy.spatial import cKDTree
import world as W, layout as L
from world import smooth

GEO, OLD = sys.argv[1:3]; T, M, D = 12.8, 32, .4
CW, DW, OW = (dict(np.load(f)) for f in (GEO + "/cavewalk.npz", GEO + "/deckwalk.npz", OLD))      # 갈라진 일꾼들이 파일을 같이 읽지 않게 미리 다 읽는다


def _sample(a):
    x, z = a; y, o = W.height(x, z, True); u, s, au, hw = o["u"], o["s"], np.abs(o["u"]), o["hw"]
    k = smooth(hw + .28, hw - .1, au) * (s > 100.6); w = W.BROOK.at("w", o["tb"]); k *= 1 - smooth(w + 1.1, w + .5, o["db"]); k *= 1 - smooth(.60, .3, o["dt"]) * smooth(0, 5, o["tt"]); y = W.tread(s) * k + y * (1 - k)      # 물을 건너는 자리에서는 길이 땅으로 내려간다
    ok = (au < 8.5) | (o["mr"] < 32.6); pk = W.plain_k(x, z, o["cd"]); ok |= (pk > .3) & (au < 27)
    dy = np.interp(s, DW["s"], DW["y"]); dk = (s > W.DECK[0] - .1) & (s < W.DECK[1] + .3); y = np.where(dk & (au < .85), dy, y); ok &= ~dk | (au < .66)      # 데크에서는 난간 안쪽만
    a, b = o["ca"], o["cb"]; ia = (a - CW["a"][0]) / (CW["a"][1] - CW["a"][0]); ib = (b - CW["b"][0]) / (CW["b"][1] - CW["b"][0]); h = CW["h"]; good = np.isfinite(h); q = map_coordinates(np.where(good, h, 0), [ia, ib], order=1, mode="nearest") / np.maximum(map_coordinates(good.astype(float), [ia, ib], order=1, mode="nearest"), 1e-6); g = map_coordinates(good.astype(float), [ia, ib], order=1, mode="constant")
    box = (np.abs(a) < 9.2) & (b > -.5) & (b < 13); y = np.where(box & (g > .5), q + W.CAVE_Y, y); ok = np.where(box, g > .97, ok)
    br = (o["db"] < W.BROOK.at("w", o["tb"]) + .25) & (np.abs(s - 1189) < 40); st = (au < .60) & (np.abs(s - 1189) < 4.8); wy = W.BROOK.at("bed", o["tb"]) + W.BROOK.water + .17; y = np.where(st & (np.abs(s - 1189) < 3.5) & (o["db"] < 1.9), wy, y); ok &= (o["free_b"] if "free_b" in o else (o["db"] > o["wb"] + .30)) | st
    ok &= (o["tt"] < .5) | (o["dt"] > o["wt"] + .12) | (au < 1.0); ok &= o["dp"] > .15; ok &= ~((o["cd"] > -1.0) & (o["cd"] < 9.2) & (o["ch"] > 3)); ok &= (s > -13) & (s < W._smax + 11)
    f = o["first"] > .5
    if f.any():                                      # 첫 칸은 전에 만든 표를 그대로
        r = OW["rect"]; i, j = (r[1] - z[f]) / r[2], (x[f] - r[0]) / r[2]; t = lambda k, od=1: map_coordinates(OW[k].astype(float), [i, j], order=od, mode="nearest"); inn = (i > 0) & (i < r[4] - 1) & (j > 0) & (j < r[3] - 1) & (s[f] < 100.6); y[f] = np.where(inn, t("h"), y[f]); U, dl, ds = np.abs(t("u")), t("dl"), t("ds"); k = ((U < 8) | (dl < 9)) & (dl > .25) & ((ds > .15) | (U < 1.5)) & (z[f] < 14); ok[f] = np.where((i > 0) & (i < r[4] - 1) & (j > 0) & (j < r[3] - 1), k, False)
    return y, ok, au


if __name__ == "__main__":
    t = time.time(); s = np.arange(-14, W._smax, 1.); p = W.path_at(s); tr = cKDTree(p); sg = W.seg_of(s); keys = []
    for i in range(-8, 68):
        for j in range(-116, 8):
            q = np.stack(np.meshgrid(np.linspace(i, i + 1, 5) * T, np.linspace(j, j + 1, 5) * T), -1).reshape(-1, 2); d, k = tr.query(q); a = d.argmin()
            if d[a] < 9 or (d[a] < 27 and W.S9 + 20 < s[k[a]] < W.S10 + 100) or np.hypot(*(q - W.MEADOW).T).min() < 32 or (np.hypot(q[:, 0] - 14, q[:, 1] + 10).min() < 4) or np.hypot(*(q - W.CAVE_M).T).min() < 9: keys.append((int(sg[k[a]]), i, j))
    keys = np.array(keys); i0, j0 = keys[:, 1].min(), keys[:, 2].min(); w, h = (keys[:, 1].max() - i0 + 1) * M + 1, (keys[:, 2].max() - j0 + 1) * M + 1; H = np.zeros((h, w), "f4"); OK = np.zeros((h, w), bool); AU = np.full((h, w), 99., "f4"); have = np.zeros((h, w), bool)
    for _, i, j in keys: have[(j - j0) * M:(j - j0 + 1) * M + 1, (i - i0) * M:(i - i0 + 1) * M + 1] = True
    r, c = np.where(have); x, z = i0 * T + c * D, j0 * T + r * D; k = max(1, len(x) // 20000)
    with Pool(4) as pool: R = pool.map(_sample, list(zip(np.array_split(x, k), np.array_split(z, k))))
    H[r, c] = np.concatenate([a[0] for a in R]); OK[r, c] = np.concatenate([a[1] for a in R]); AU[r, c] = np.concatenate([a[2] for a in R]); print("높이", len(keys), "네모", round(time.time() - t, 1), flush=True)
    gz, gx = np.gradient(np.where(have, H, np.nan)); g = np.nan_to_num(np.hypot(gx, gz) / D, nan=9); OK &= (g < 1.2) | (AU < 1.3)
    # 큰 돌은 막는다 (길 위는 비워 두었다)
    n = 0
    for f in sorted(glob.glob(GEO + "/scatter_*.npz")):
        S = np.load(f)
        for name in S.files:
            if name[:4] not in ("rock", "bloc", "dead"): continue
            a = S[name]; X, Z, Y = a[:, 3], a[:, 11], a[:, 7]; Mx = a[:, [0, 1, 2, 4, 5, 6, 8, 9, 10]].reshape(-1, 3, 3); sz = np.linalg.norm(Mx, axis=1); up = np.abs(Mx[:, 1]) @ np.array([1, .55, .8]) * .85; rad = .5 * (np.abs(Mx[:, 0]) @ np.array([1, .5, .8]) + np.abs(Mx[:, 2]) @ np.array([1, .5, .8])) * .88
            if name[:4] == "dead": continue
            for q in range(len(a)):
                R_ = rad[q] + .16; c0, c1 = int((X[q] - R_ - i0 * T) / D), int((X[q] + R_ - i0 * T) / D) + 2; r0, r1 = int((Z[q] - R_ - j0 * T) / D), int((Z[q] + R_ - j0 * T) / D) + 2
                if c0 < 0 or r0 < 0 or c1 > w or r1 > h or not OK[r0:r1, c0:c1].any(): continue
                xx, zz = np.meshgrid(i0 * T + np.arange(c0, c1) * D, j0 * T + np.arange(r0, r1) * D); m = np.hypot(xx - X[q], zz - Z[q]) < R_; top = Y[q] + up[q]; m &= (top - H[r0:r1, c0:c1] > .42) & (AU[r0:r1, c0:c1] > .55); OK[r0:r1, c0:c1] &= ~m; n += m.any()
    lb, k = label(OK); a, b = W.path_at(20.); start = lb[int((b - j0 * T) / D + .5), int((a - i0 * T) / D + .5)]; big = lb == start; print("막은 돌", n, "이어진 땅", round(big.sum() * D * D), "m2, 끊긴 땅", round((OK & ~big).sum() * D * D), "m2, 조각", k)
    q = W.path_at(np.arange(-13, W._smax - 1, .5)); on = big[((q[:, 1] - j0 * T) / D + .5).astype(int), ((q[:, 0] - i0 * T) / D + .5).astype(int)]; bad = np.arange(-13, W._smax - 1, .5)[~on]; print("길 한가운데가 막힌 곳", bad[:40])
    out_h = np.stack([H[(j - j0) * M:(j - j0 + 1) * M + 1, (i - i0) * M:(i - i0 + 1) * M + 1] for _, i, j in keys]); out_ok = np.stack([big[(j - j0) * M:(j - j0 + 1) * M + 1, (i - i0) * M:(i - i0 + 1) * M + 1] for _, i, j in keys]); m = out_ok.any((1, 2)); np.savez(GEO + "/walk.npz", at=keys[m].astype("i4"), h=out_h[m], ok=out_ok[m].astype("u1")); print("걷는 네모", m.sum(), round(time.time() - t, 1), "초")
