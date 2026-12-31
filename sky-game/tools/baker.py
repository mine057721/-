"""bake.cpp 에 넘길 장면을 만들고 결과를 읽는다. 나무 모양은 plants.py 가 만든 npz 를 그대로 쓴다."""
import os, struct, subprocess, tempfile
import numpy as np
from PIL import Image

GROUND, TRUNK, CROWN, SHELL, LEDGE = 1, 2, 4, 8, 16
BAKE = os.environ.get("BAKE", "bake")


def ribbon_solid(d, sides=3, thick=0.0):
    """띠를 진짜 세모기둥으로 바꾼다"""
    v, t, i = d["r_v"][::2], d["r_d"][::2, :3], d["r_i"]; w = np.abs(d["r_d"][::2, 3]) + thick
    a = np.cross(t, np.where(np.abs(t[:, 1:2]) < .9, [[0, 1, 0]], [[1, 0, 0]])); a /= np.linalg.norm(a, axis=1, keepdims=True) + 1e-9; b = np.cross(t, a)
    th = np.arange(sides) * 2 * np.pi / sides; V = (v[:, None] + w[:, None, None] * (np.cos(th)[None, :, None] * a[:, None] + np.sin(th)[None, :, None] * b[:, None])).reshape(-1, 3)
    s = i[:, 0][(i[:, 1] == i[:, 0] + 1)] // 2; F = []
    for k in range(sides):
        q = [s * sides + k, s * sides + (k + 1) % sides, (s + 1) * sides + (k + 1) % sides, (s + 1) * sides + k]; F += [np.stack(q[:3], 1), np.stack([q[0], q[2], q[3]], 1)]
    return V, np.concatenate(F)


class Scene:
    def __init__(self, sun, radius_deg=.75):
        self.sun = np.asarray(sun, float); self.r = np.radians(radius_deg); self.tex = []; self.texid = {}; self.mesh = []; self.im = []; self.X = []; self.rects = []; self.pts = []

    def texture(self, path):
        if path not in self.texid: self.texid[path] = len(self.tex); self.tex.append(np.asarray(Image.open(path).convert("RGBA"))[..., 3])
        return self.texid[path]

    def add(self, v, i, mask, uv=None, tex=None, trans=0.0):
        self.mesh.append((np.asarray(v, "f4"), np.asarray(i, "i4"), mask, None if tex is None else np.asarray(uv, "f4"), -1 if tex is None else self.texture(tex), trans)); return len(self.mesh) - 1

    def put(self, m, X=None):
        """X: (n,12) 3x4 행렬 (행 우선)"""
        X = np.array([[1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0]], "f4") if X is None else np.asarray(X, "f4").reshape(-1, 12)
        self.im.append(np.full(len(X), m, "i4")); self.X.append(X)

    def plant(self, d, tex=None, trans=0.0, low=4.2):
        """식물 npz -> [메시 번호]. 굵은 아랫줄기만 TRUNK 이고 나머지는 CROWN"""
        out = []
        if "t_v" in d:
            f = d["t_i"]; k = (d["t_v"][f][:, :, 1].max(1) < low) & (d["t_c"][f][:, :, 3].min(1) > .45)
            for s, m in ((k, TRUNK), (~k, CROWN)):
                if s.any(): u, j = np.unique(f[s], return_inverse=True); out.append(self.add(d["t_v"][u], j.reshape(-1, 3), m))
        if "r_v" in d: v, f = ribbon_solid(d); out.append(self.add(v, f, CROWN))
        if "k_v" in d: out.append(self.add(d["k_v"], d["k_i"], CROWN, d["k_uv"], tex, trans))
        return out

    def rect(self, x0, z0, w, l, rx, ry, sun=32, crown=16, sky=64, div=2): self.rects.append((x0, z0, w, l, rx, ry, sun, crown, sky, div))
    def points(self, p, n, sun=64, sky=144, bounce=2, albedo=.35): self.pts.append((np.asarray(p, "f4"), np.asarray(n, "f4"), sun, sky, bounce, albedo))

    def run(self, threads=0):
        t = tempfile.mkdtemp(prefix="bake", dir=os.environ.get("WORK")); a, b = t + "/scene.bin", t + "/out.bin"; im = np.concatenate(self.im); X = np.concatenate(self.X)
        with open(a, "wb") as f:
            f.write(struct.pack("<4i4f", len(self.tex), len(self.mesh), len(im), 0, *self.sun, self.r))
            for q in self.tex: f.write(struct.pack("<2i", q.shape[1], q.shape[0])); f.write(q.tobytes())
            for v, i, mask, uv, tex, tr in self.mesh:
                f.write(struct.pack("<4if", len(v), len(i), tex, mask, tr)); f.write(v.tobytes())
                if tex >= 0: f.write(uv.tobytes())
                f.write(i.tobytes())
            f.write(im.tobytes()); f.write(X.tobytes()); f.write(struct.pack("<i", len(self.rects)))
            for r in self.rects: f.write(struct.pack("<4d6i", *r))
            f.write(struct.pack("<i", len(self.pts)))
            for p, n, ss, sk, bo, al in self.pts: f.write(struct.pack("<4if", len(p), ss, sk, bo, al)); f.write(p.tobytes()); f.write(n.tobytes())
        subprocess.run([BAKE, a, b, str(threads or os.cpu_count())], check=True); R = []; P = []
        with open(b, "rb") as f:
            for r in self.rects:
                rx, ry, d = r[4], r[5], r[9]; A = np.frombuffer(f.read(rx * ry * 3), "u1").reshape(ry, rx, 3); G = np.frombuffer(f.read((rx // d) * (ry // d)), "u1").reshape(ry // d, rx // d); R.append((A[..., 0], A[..., 2], G))      # 해, 윗가지, 하늘(d 배 성김)
            for q in self.pts: P.append(np.frombuffer(f.read(len(q[0]) * 12), "f4").reshape(-1, 3))
        os.remove(a); os.remove(b); os.rmdir(t); return R, P
