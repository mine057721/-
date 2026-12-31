"""첫 칸(저수지, 개울 다리)의 구조물을 산 전체의 폴더로 옮긴다. 실행: python first.py <build.py 의 출력 폴더> <땅 폴더>
다리까지의 흙길, 판자, 통나무와 개울, 샘, 저수지는 처음에 만든 것을 그대로 쓴다. 그 위쪽은 ground.py 와 places.py 가 새로 만든다"""
import glob, os, shutil, sys
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components
import world as W

A, B = sys.argv[1:3]
for f in glob.glob(B + "/wood_[bo]?_01.npz") + glob.glob(B + "/terr_*_01.npz"): os.remove(f)


def cut(d, keep, name):
    """고른 삼각형만 남긴다"""
    i = d["i"][keep]; q, j = np.unique(i, return_inverse=True); o = {a: (b[q] if len(b) == len(d["v"]) else b) for a, b in d.items() if a != "i"}; np.savez(f"{B}/{name}.npz", **o, i=j.reshape(-1, 3).astype("i4"))


for f in sorted(glob.glob(A + "/*.npz")):
    k = os.path.basename(f)[:-4]
    if k.startswith("terrain_sa"): shutil.copy(f, f"{B}/terr_{k[8:]}_01.npz")
    elif k.startswith("wood_b"): shutil.copy(f, f"{B}/{k}_01.npz")
    elif k in ("water_stream", "water_pool"): shutil.copy(f, f"{B}/{k}_01.npz")
    elif k in ("water_lake", "mirror_ground"): shutil.copy(f, f"{B}/{k}.npz")
    elif k == "terrain_sb0": d = dict(np.load(f)); _, s = W.path_uv(d["v"][:, 0], d["v"][:, 2]); cut(d, s[d["i"]].max(1) < 101.3, "terr_sb0_01")      # 다리와 새 길 사이의 짧은 틈
    elif k.startswith("wood_l"):                     # 통나무는 하나씩 통째로 고른다
        d = dict(np.load(f)); i = d["i"]; _, s = W.path_uv(d["v"][:, 0], d["v"][:, 2]); e = np.concatenate([i[:, [0, 1]], i[:, [1, 2]]]); m = connected_components(coo_matrix((np.ones(len(e)), (e[:, 0], e[:, 1])), shape=(len(s),) * 2), directed=False)[1]; keep = (np.bincount(m, s) / np.maximum(np.bincount(m), 1))[m[i[:, 0]]] < 100
        if keep.any(): cut(d, keep, f"wood_o{k[6:]}_01")
print("첫 칸의 구조물", len(glob.glob(B + "/*_01.npz")))
