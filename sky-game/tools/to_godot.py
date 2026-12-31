"""npz 들을 Godot 이 읽을 한 파일(geo.bin + geo.json)로 모은다. 실행: python to_godot.py <geo> <tex>"""
import sys, os, glob, json
import numpy as np

GEO, TEX = sys.argv[1:3]; blob = []; pos = 0; index = {"meshes": {}, "data": {}}


def put(a, t):
    global pos
    b = np.ascontiguousarray(a, t).tobytes(); r = [pos, len(b)]; blob.append(b); pos += len(b); return r


def surf(v, n, uv, c, i, uv2=None, fix=True):
    i = np.array(i); v = np.asarray(v, "f4"); n = np.asarray(n, "f4")
    if fix:                                          # Godot 은 시계 방향이 앞면
        a = np.cross(v[i[:, 1]] - v[i[:, 0]], v[i[:, 2]] - v[i[:, 0]]); m = (a * (n[i[:, 0]] + n[i[:, 1]] + n[i[:, 2]])).sum(1) > 0; i[m] = i[m][:, ::-1]
    s = dict(v=put(v, "<f4"), n=put(n, "<f4"), uv=put(uv, "<f4"), c=put(np.clip(c, 0, 1), "<f4"), i=put(i, "<i4"))
    if uv2 is not None: s["uv2"] = put(uv2, "<f4")
    return s


def tidx(n, i):
    """쓰는 꼭짓점만 남긴다"""
    u, j = np.unique(i, return_inverse=True); return u, j.reshape(-1, 3)


for f in sorted(glob.glob(GEO + "/*.npz")):
    k = os.path.basename(f)[:-4]; d = np.load(f)
    if k in ("instances", "walk"): continue
    m = {}
    if "v" in d:
        c = d["c"] * (.7 if k.startswith("wood") else 1); u, j = tidx(len(d["v"]), d["i"]); m["m"] = surf(d["v"][u], d["n"][u], d["uv"][u], c[u], j)
    if "t_v" in d: m["t"] = surf(d["t_v"], d["t_n"], d["t_uv"], d["t_c"] * (.8 if k[:4] in ("rock", "ston") else 1), d["t_i"])
    if "r_v" in d:                                   # 띠마다 난수를 하나씩
        w = d["r_d"][:, 3]; start = np.concatenate([[True], (np.linalg.norm(np.diff(d["r_v"][::2], axis=0), axis=1) > 0) & (d["r_uv"][2::2, 1] <= 1e-9)]); rid = np.cumsum(start) - 1
        rr = np.random.default_rng(3).random(rid[-1] + 1); thin = np.zeros(rid[-1] + 1); np.maximum.at(thin, rid, np.abs(w[::2]))
        m["r"] = surf(d["r_v"], d["r_d"][:, :3], d["r_uv"], d["r_c"], d["r_i"], np.stack([w, np.repeat(rr[rid], 2) * .999], 1), False)
    if "k_v" in d: m["k"] = surf(d["k_v"], d["k_n"], d["k_uv"], d["k_c"] * .8, d["k_i"], None, False)
    index["meshes"][k] = m
I = np.load(GEO + "/instances.npz"); W = np.load(GEO + "/walk.npz")
def full(a):                                        # 행렬 12 + 색 4 + 값 4
    return np.concatenate([a[:, :12], np.ones((len(a), 4)), a[:, 12:]], 1)


def grouped(name, a, kind, cell):
    """칸끼리 모아 붙이고, (칸 x, 칸 z, 이름 번호, 시작, 개수) 표를 함께 적는다"""
    c = np.stack([np.floor(a[:, 3] / cell), np.floor(a[:, 11] / cell), kind], 1).astype(int); o = np.lexsort((c[:, 2], c[:, 1], c[:, 0])); a, c = a[o], c[o]
    s = np.concatenate([[0], np.where((np.diff(c, axis=0) != 0).any(1))[0] + 1]); n = np.diff(np.concatenate([s, [len(c)]]))
    index["data"][name] = put(a, "<f4"); index["data"][name + "_groups"] = put(np.concatenate([c[s], s[:, None], n[:, None]], 1), "<i4"); print("  ", name, len(a), "in", len(s), "groups")


sm = [k for k in I.files if k not in ("trees", "far_trees")]; index["names"] = sm
grouped("small", np.concatenate([full(I[k]) for k in sm]), np.concatenate([np.full(len(I[k]), i) for i, k in enumerate(sm)]), 8.0)
T, F = full(I["trees"]), full(np.concatenate([I["trees"], I["far_trees"]])); grouped("trees", T, np.zeros(len(T)), 8.0); grouped("far", F, np.zeros(len(F)), 12.0)
index["data"]["tree_groups"] = index["data"].pop("trees_groups")
index["data"]["walk_h"] = put(W["h"], "<f4"); index["walk_rect"] = W["rect"].tolist()
u, dl, ds = W["u"], W["dl"], W["ds"]                 # 걸을 수 있는 곳: 길 둘레와 물가까지. ds 는 개울 물가까지의 거리
z = W["rect"][1] - np.arange(W["h"].shape[0]) * W["rect"][2]; gz = np.abs(np.gradient(W["h"], .25, axis=0)); gx = np.abs(np.gradient(W["h"], .25, axis=1))
ok = (np.abs(u) < 8) | (dl < 9); ok &= (dl > .25) & ((ds > .15) | (np.abs(u) < 1.5)) & (z[:, None] < 14) & (z[:, None] > -198); ok &= (np.hypot(gx, gz) < 1.15) | (np.abs(u) < 2)
index["data"]["walk_ok"] = put(ok, "u1"); index["tree_size"] = json.load(open(TEX + "/trees_size.json"))
open(GEO + "/geo.bin", "wb").write(b"".join(blob)); json.dump(index, open(GEO + "/geo.json", "w")); print("geo.bin", round(pos / 1e6, 1), "MB", len(index["meshes"]), "meshes")
