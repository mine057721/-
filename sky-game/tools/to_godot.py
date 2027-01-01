"""npz 들을 Godot 이 읽을 한 파일(geo.bin + geo.json)로 모은다. 실행: python to_godot.py <땅 폴더> <식물 폴더> <그림 폴더> <빛 폴더> <출력 폴더> <게임의 seg 폴더>
 빛 조각은 webp 그림 그대로 이름만 .light 로 바꿔 게임의 칸 폴더에 넣는다 (Godot 이 그림으로 가져오지 않게)
 geo.json = {plants: 식물 모양, world: 늘 떠 있는 것(먼 산, 숲 그림, 길), segs: 칸마다의 땅과 심은 것}. 숫자 덩어리는 geo.bin 의 [시작, 길이]"""
import ctypes, glob, json, os, re, shutil, sys
import meshoptimizer as mo, numpy as np
from meshoptimizer._loader import lib
from scipy.ndimage import gaussian_filter
from scipy.spatial import cKDTree
import world as W
from plants import KINDS

GEO, PLANT, TEX, LIGHT, OUT, GAME = sys.argv[1:7]; blob = open(OUT + "/geo.bin", "wb"); pos = 0; index = {"plants": {}, "world": {}, "segs": {}}


def put(a, t):
    global pos
    b = np.ascontiguousarray(a).astype(t).tobytes(); r = [pos, len(b)]; blob.write(b); pos += len(b); return r


_z, _p = ctypes.c_size_t, ctypes.c_void_p; lib.meshopt_simplifyWithAttributes.argtypes = [_p, _p, _z, _p, _z, _z, _p, _z, _p, _z, _p, _z, ctypes.c_float, ctypes.c_uint, _p]; lib.meshopt_simplifyWithAttributes.restype = _z      # 이 파이썬 꾸러미가 빠뜨린 선언
def simpler(v, i, attr, border):
    """멀리서 그릴 성긴 모양들: [어긋난 크기(m), 삼각형]. 땅의 높낮이뿐 아니라 재질이 바뀌는 자리(attr: 1 만큼 다르면 몇 m 어긋난 셈인지 곱해 둔 값)도 지킨다"""
    out = []; last = i.size; w = np.full(attr.shape[1], 1 / np.ptp(v, 0).max(), "f4"); attr = np.ascontiguousarray(attr, "f4")
    for e in (.04, .10, .25, .60):
        t = np.empty(i.size, "u4"); n = mo.simplify_with_attributes(t, i.astype("u4").ravel(), v, attr, w, target_index_count=0, target_error=e, options=mo.SIMPLIFY_ERROR_ABSOLUTE | (mo.SIMPLIFY_LOCK_BORDER if border else mo.SIMPLIFY_PRUNE))
        if 0 < n < last * .75: out.append([e, put(t[:n], "<i4")]); last = n
    return out


def surf(v, n, uv, c, i, uv2=None, tail=None, fix=True, far=None):
    """한 면. tail 은 꼭짓점마다의 벡터 (CUSTOM0). 바이트나 반정밀도로 담으면 웹용 그리기 방식(gl_compatibility)이 뒤의 값을 못 읽어서 온전한 실수로 담는다"""
    i = np.array(i); v = np.asarray(v, "f4"); n = np.asarray(n, "f4"); s = {}
    if fix:                                          # Godot 은 시계 방향이 앞면
        a = np.cross(v[i[:, 1]] - v[i[:, 0]], v[i[:, 2]] - v[i[:, 0]]); m = (a * (n[i[:, 0]] + n[i[:, 1]] + n[i[:, 2]])).sum(1) > 0; i[m] = i[m][:, ::-1]
    u, j = np.unique(i, return_inverse=True); i = j.reshape(-1, 3); g = lambda a: None if a is None else np.asarray(a)[u]      # 쓰는 꼭짓점만 남긴다
    s = dict(v=put(v[u], "<f4"), n=put(n[u], "<f4"), i=put(i, "<i4"))
    if uv is not None: s["uv"] = put(g(uv), "<f4")
    if c is not None: s["c"] = put(np.clip(g(c), 0, 1), "<f4")
    if uv2 is not None: s["uv2"] = put(g(uv2), "<f4")
    if tail is not None: s["tail"] = put(g(tail), "<f4")
    if far is not None: s["lods"] = simpler(v[u], i, np.concatenate([n[u] * 2, g(far)], 1), border=True)
    return s


# ---------------------------------------------- 식물과 돌
for f in sorted(glob.glob(PLANT + "/*.npz")):
    k = os.path.basename(f)[:-4]; d = np.load(f); m = {}
    if "t_v" in d: m["t"] = surf(d["t_v"], d["t_n"], d["t_uv"], d["t_c"] * (.8 if k[:4] in ("rock", "ston", "bloc") else 1), d["t_i"])
    if "r_v" in d:                                   # 띠마다 난수를 하나씩
        w = d["r_d"][:, 3]; start = np.concatenate([[True], (np.linalg.norm(np.diff(d["r_v"][::2], axis=0), axis=1) > 0) & (d["r_uv"][2::2, 1] <= 1e-9)]); rid = np.cumsum(start) - 1; rr = np.random.default_rng(3).random(rid[-1] + 1)
        m["r"] = surf(d["r_v"], d["r_d"][:, :3], d["r_uv"], d["r_c"], d["r_i"], np.stack([w, np.repeat(rr[rid], 2) * .999], 1), fix=False)
    if "k_v" in d: m["k"] = surf(d["k_v"], d["k_n"], d["k_uv"], d["k_c"] * .8, d["k_i"], tail=d["k_b"] if "k_b" in d else None, fix=False)
    index["plants"][k] = m


# ---------------------------------------------- 심은 것
def neat(a):
    """끝자리를 버려 작게 눌리게 한다. 자리는 4mm, 모양은 1/1024"""
    a = np.array(a, "f8"); q = np.full(16, 1024.); q[[3, 7, 11]] = 256.; q[12:] = 256., 128., 64., 64.; return (np.round(a * q) / q).astype("f4")
def full(a): return np.concatenate([a[:, :12], np.ones((len(a), 4), "f4"), a[:, 12:]], 1)      # 행렬 12 + 색 4 (늘 1. Godot 은 색 자리가 있어야 값 네 개를 바로 읽는다) + 값 4
def grouped(a, kind, cell):
    """칸끼리 모아 붙이고, (칸 x, 칸 z, 이름 번호, 시작, 개수) 표를 함께"""
    c = np.stack([np.floor(a[:, 3] / cell), np.floor(a[:, 11] / cell), kind], 1).astype(int); o = np.lexsort((c[:, 2], c[:, 1], c[:, 0])); a, c = a[o], c[o]
    s = np.concatenate([[0], np.where((np.diff(c, axis=0) != 0).any(1))[0] + 1]); n = np.diff(np.concatenate([s, [len(c)]])); return a, np.concatenate([c[s], s[:, None], n[:, None]], 1)


S = {int(f[-6:-4]): dict(np.load(f)) for f in sorted(glob.glob(GEO + "/scatter_*.npz"))}
# 절벽에 매달리거나 바짝 붙어 자란 풀과 꽃에는 곁에 있는 바위의 빛을 적어 둔다 (common.gdshaderinc 의 light_root)
F = sorted(glob.glob(GEO + "/rockface_cliff*.npz")); near = cKDTree(np.concatenate([np.load(f)["v"] for f in F])); FL = np.concatenate([gaussian_filter(np.load(f"{LIGHT}/face_{os.path.basename(f)[:-4]}.npz")["l"].reshape(104, -1, 3), (2, 2, 0)).reshape(-1, 3) for f in F]); n = 0
for z in S.values():
    for k in z:
        if not re.match(r"azalea|shrub|spirea|spice|grass|fern\d|violet|star\d|gold\d", k): continue
        d, i = near.query(z[k][:, [3, 7, 11]]); h = (d < 1.6) | (z[k][:, 14] > .5); l = FL[i[h]]; z[k][h, 14] = 1 + np.round(l[:, 0].clip(0, 1) * 31) + l[:, 1].clip(.1, .98); n += h.sum()
print("바위의 빛을 받는 풀꽃", n)
# 작은 것들이 보이는 거리(m)와, 멀리서 대신 그릴 간단한 모양과 바꾸는 거리
REACH = {"block": 115, "rock": 80, "azalea": 48, "violet": 34, "gold": 34, "star": 34, "reed": 46, "pulsa": 34, "deadfall": 42, "sapling": 42, "spice": 42, "spirea": 42, "chip": 38, "shrub": 36, "goldlawn": 72, "starlawn": 72, "violawn": 72, "erylawn": 72, "mixlawn": 72, "turf": 48, "mead": 48, "hay": 40, "sod": 32, "grass": 28, "erythro": 28, "stone": 24, "branch": 22, "fern": 22, "litter": 17, "leaf": 13, "sprout": 12}
SIMPLE = {"rock": 16, "block": 17, "azalea": 14, "sapling": 15, "shrub": 13, "reed": 14, "grass": 10, "turf": 13, "mead": 13, "hay": 12, "sod": 12, "goldlawn": 13, "starlawn": 13, "violawn": 13, "erylawn": 13, "mixlawn": 13, "stone": 8, "violet": 6.5, "gold": 6.5, "star": 6.5, "pulsa": 7.5, "erythro": 9}
far_name = lambda k: (stem(k).replace("azalea", "az") + "far" + k[len(stem(k)):]) if stem(k) in SIMPLE else ""
stem = lambda k: k.rstrip("0123456789"); names = sorted({k for z in S.values() for k in z if k != "trees"}, key=lambda k: (-REACH[stem(k)], k)); w = index["world"]
w["small_names"], w["small_reach"], w["reach"] = names, [REACH[stem(k)] for k in names], REACH; w["small_simple"] = [far_name(k) for k in names]; w["small_simple_at"] = [SIMPLE.get(stem(k), 999) for k in names]; w["tree_names"] = KINDS[:-1]
WK = np.load(GEO + "/walk.npz"); TILES = {w: np.array(sorted(tuple(map(int, re.findall(r"-?\d+", os.path.basename(f)))) for f in glob.glob(f"{LIGHT}/{w}_*.webp"))).reshape(-1, 2) for w in ("near", "mid")}; tp = W.path_at(np.arange(-20, W._smax, 2.)); ts = W.seg_of(np.arange(-20, W._smax, 2.)); from ground import BL
def rects(ij, size, q, pad):                         # 점 q 들 가운데 하나라도 pad 안에 드는 네모
    lo = ij * size; d = np.maximum(np.maximum(lo[:, None] - q[None], q[None] - lo[:, None] - size), 0); return (np.hypot(d[..., 0], d[..., 1]) < pad).any(1)
mats = [(r"[gp]\d\d_|terr_", "ground"), (r"wood_b", "wood"), (r"wood_", "log"), (r"rope_", "rope"), (r"step", "step"), (r"root_", "root"), (r"rockface_", "rockface"), (r"water_pool", "pool"), (r"water_(brook|trickle|stream)", "stream")]
files = {}
for f in sorted(glob.glob(GEO + "/*.npz")):
    k = os.path.basename(f)[:-4]; m = next((b for a, b in mats if re.match(a, k)), None)
    if m: files.setdefault(int(k[1:3]) if re.match(r"[gp]\d\d_", k) else int(k[-2:]), []).append((k, m, f))
for g in range(1, 17):
    q = {"meshes": {}}; tris = 0
    for k, m, f in files[g]:
        d = np.load(f); c = d["c"] * np.array([.7, .7, .7, 1]) if m in ("wood", "log") else d["c"]; tris += len(d["i"]); uv2 = None; uv = d["uv"] if m != "step" else None
        if m == "ground": e = d["c2"] if "c2" in d else np.zeros((len(d["v"]), 4)); uv, uv2 = np.clip(e[:, :2], 0, 1), np.clip(e[:, 2:], 0, 1)      # (솔잎, 풀), (암반, 마사토)
        if m == "rockface": l = np.load(f"{LIGHT}/face_{k}.npz")["l"]; l = gaussian_filter(l.reshape(104, -1, 3), (.8, .8, 0)).reshape(-1, 3) if "cliff" in k else l; uv, uv2 = l[:, :2], np.stack([l[:, 2], l[:, 2] * 0], 1)
        far = {"ground": lambda: np.concatenate([c, uv, uv2], 1) * 15, "rockface": lambda: np.concatenate([c, uv, uv2], 1) * 15}.get(m); q["meshes"][k] = {"mat": m, "s": surf(d["v"], d["n"], uv, c, d["i"], uv2, tail=d["tail"] if "tail" in d else None, far=far and far())}
    z = S[g]; sm = [k for k in names if k in z]; a, t = grouped(neat(np.concatenate([z[k] for k in sm])), np.concatenate([np.full(len(z[k]), names.index(k)) for k in sm]), 8.); q["small"], q["small_groups"] = put(full(a), "<f4"), put(t, "<i4")
    a = z["trees"]; a = neat(a[a[:, 15] < 5]); a, t = grouped(a, np.zeros(len(a)), 8.); q["trees"], q["tree_groups"] = put(full(a), "<f4"), put(t, "<i4")
    m = WK["at"][:, 0] == g; h = WK["h"][m]; lo = np.floor(h.min((1, 2))); assert (h.max((1, 2)) - lo).max() < 65; q["walk_at"] = put(WK["at"][m][:, 1:], "<i4"); q["walk_base"] = put(lo, "<f4"); q["walk_h"] = put(np.round((h - lo[:, None, None]) * 1000), "<u2"); q["walk_ok"] = put(WK["ok"][m], "u1")
    p = tp[ts == g]; b = np.array([k for k, v in BL.items() if v == g]) * 51.2; near = TILES["near"]; near = near[rects(near, 25.6, p, 16 if g not in (9, 10, 12) else 34)]; mid = TILES["mid"]; mid = mid[[(((b + 51.2 > a * 102.4) & (b < (a + 1) * 102.4)).all(1)).any() for a in mid]]; q["near"], q["mid"] = near.ravel().tolist(), mid.ravel().tolist()
    to = f"{GAME}/{g:02d}"; os.makedirs(to, exist_ok=True); [os.remove(f) for f in glob.glob(to + "/*.light")]; [shutil.copy(f"{LIGHT}/{w_}_{i}_{j}.webp", f"{to}/{w_}_{i}_{j}.light") for w_, l_ in (("near", near), ("mid", mid)) for i, j in l_]
    index["segs"][g] = q; print(f"{g:2d}칸  모양 {len(q['meshes'])}, 삼각형 {tris}, 작은 것 {sum(len(z[k]) for k in sm)}, 나무 {len(a)}, 걷는 네모 {m.sum()}, 빛 {len(near)} + {len(mid)}")


# ---------------------------------------------- 늘 떠 있는 것
w = index["world"]; w["meshes"] = {}
for f in sorted(glob.glob(GEO + "/c[01][0-9].npz") + glob.glob(GEO + "/far[0-9].npz")): d = np.load(f); w["meshes"][os.path.basename(f)[:-4]] = surf(d["v"], d["n"], None, None, d["i"])
for k in ("water_lake", "mirror_ground"): d = np.load(f"{GEO}/{k}.npz"); w["meshes"][k] = surf(d["v"], d["n"], d["uv"], d["c"], d["i"])
F = np.load(GEO + "/far_trees.npz")["a"]; c, s, z = np.cos(F[:, 6] * 6.283) * F[:, 3], np.sin(F[:, 6] * 6.283) * F[:, 3], np.zeros(len(F))
A = neat(np.concatenate([np.stack([c, z, s, F[:, 0], z, F[:, 3], z, F[:, 1], -s, z, c, F[:, 2], F[:, 6], F[:, 7], F[:, 4], F[:, 5] + 10], 1)] + [z_["trees"] for z_ in S.values()] + [np.concatenate([z_[k][:, :14], np.full((len(z_[k]), 1), 15.), np.ones((len(z_[k]), 1))], 1) for z_ in S.values() for k in z_ if stem(k) == "azalea"]))      # 진달래도 멀리서는 그림으로
o = np.lexsort((np.floor(A[:, 11] / 96), np.floor(A[:, 3] / 96))); A = A[o]; bk = np.floor(A[:, [3, 11]] / 96).astype(int); st = np.concatenate([[0], np.where((np.diff(bk, axis=0) != 0).any(1))[0] + 1, [len(A)]]); parts, cells, blocks, n = [], [], [], 0
for a, b in zip(st[:-1], st[1:]): p, t = grouped(A[a:b], np.zeros(b - a), 12.); blocks.append([*bk[a], len(cells), len(t)]); cells += [[x, y, i + n, k] for x, y, _, i, k in t]; parts.append(p); n += b - a
w["far"], w["far_cells"], w["far_blocks"] = put(full(np.concatenate(parts)), "<f4"), put(np.array(cells), "<i4"), put(np.array(blocks), "<i4")
C = np.load(GEO + "/clumps.npz")["a"]; z = np.zeros(len(C)); a, t = grouped(neat(np.stack([C[:, 3], z, z, C[:, 0], z, C[:, 3], z, C[:, 1], z, z, C[:, 3], C[:, 2], C[:, 5], C[:, 6], C[:, 4], z], 1)), z, 48.); w["clumps"], w["clump_cells"] = put(full(a), "<f4"), put(t[:, [0, 1, 3, 4]], "<i4")
w["tree_size"] = json.load(open(TEX + "/trees_size.json")); s = np.arange(-14, W._smax, 4.); w["path"] = put(np.concatenate([W.path_at(s), W.tread(s)[:, None]], 1)[:, [0, 2, 1]], "<f4"); w["bounds"] = np.searchsorted(s, W.SEG).tolist()
# 지도에서 누르면 서게 되는 자리: (길 위의 거리, 옆으로, 바라볼 자리의 거리 또는 (x, z), 고개)
from places import SPOTS
sp = [];
for s0, side, to, pitch in SPOTS:
    p = W.path_at(s0) + W.path_right(s0) * side; q = np.array(to) if isinstance(to, tuple) else W.path_at(to); d = q - p; sp.append([float(p[0]), float(p[1]), float(np.arctan2(-d[0], -d[1])), pitch])
w["spots"] = sp; w["spot_at"] = [int(np.abs(s - a[0]).argmin()) for a in SPOTS]
blob.close(); json.dump(index, open(OUT + "/geo.json", "w")); print("geo.bin", round(pos / 1e6, 1), "MB, 먼 나무", len(A), "칸", len(cells), "묶음", len(blocks), "나무 떼", len(C), "칸", len(t))
