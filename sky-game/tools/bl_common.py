"""Blender 쪽에서 같이 쓰는 함수. Godot 좌표 (x,y,z) 를 Blender 좌표 (x,-z,y) 로 바꾼다."""
import bpy, os
import numpy as np


def conv(v):
    return np.stack([v[:, 0], -v[:, 2], v[:, 1]], 1)


def reset(samples, denoise=True, bounces=0):
    bpy.ops.wm.read_factory_settings(use_empty=True); sc = bpy.context.scene
    sc.render.engine = "CYCLES"; sc.cycles.device = "CPU"; sc.cycles.samples = samples; sc.cycles.use_denoising = denoise
    sc.cycles.max_bounces = bounces; sc.cycles.diffuse_bounces = bounces; sc.cycles.transparent_max_bounces = 12; sc.cycles.use_adaptive_sampling = False
    sc.world = bpy.data.worlds.new("w"); sc.world.use_nodes = True; sc.render.image_settings.file_format = "PNG"; sc.render.use_persistent_data = True
    return sc


def mesh(name, v, f, mat, uv=None, col=None, smooth=True):
    me = bpy.data.meshes.new(name); v = conv(v); f = np.asarray(f, "i4")
    me.vertices.add(len(v)); me.vertices.foreach_set("co", v.astype("f4").ravel())
    me.loops.add(f.size); me.loops.foreach_set("vertex_index", f.ravel()); n = len(f)
    me.polygons.add(n); me.polygons.foreach_set("loop_start", np.arange(n, dtype="i4") * f.shape[1])
    if smooth: me.polygons.foreach_set("use_smooth", np.ones(n, bool))
    me.update(calc_edges=True)
    if uv is not None:
        l = me.uv_layers.new(name="uv"); q = uv[f.ravel()].astype("f4").copy(); q[:, 1] = 1 - q[:, 1]; l.data.foreach_set("uv", q.ravel())
    if col is not None:
        a = me.color_attributes.new("c", "FLOAT_COLOR", "POINT"); a.data.foreach_set("color", col.astype("f4").ravel())
    me.materials.append(mat); return me


def ribbon_solid(d, sides=3, thick=0.0):
    """띠를 진짜 세모기둥으로 바꾼다. thick 만큼 굵게 해서 잔가지가 더 빽빽해 보이게 할 수 있다"""
    v, t, i = d["r_v"][::2], d["r_d"][::2, :3], d["r_i"]; w = np.abs(d["r_d"][::2, 3]) + thick
    a = np.cross(t, np.where(np.abs(t[:, 1:2]) < .9, [[0, 1, 0]], [[1, 0, 0]])); a /= np.linalg.norm(a, axis=1, keepdims=True) + 1e-9; b = np.cross(t, a)
    th = np.arange(sides) * 2 * np.pi / sides; V = (v[:, None] + w[:, None, None] * (np.cos(th)[None, :, None] * a[:, None] + np.sin(th)[None, :, None] * b[:, None])).reshape(-1, 3)
    s = i[: , 0][(i[:, 1] == i[:, 0] + 1)] // 2; F = []
    for k in range(sides): F.append(np.stack([s * sides + k, s * sides + (k + 1) % sides, (s + 1) * sides + (k + 1) % sides, (s + 1) * sides + k], 1))
    return V, np.concatenate(F), np.repeat(d["r_c"][::2], sides, 0)


def matrix(m):
    """Godot 3x4 (행 우선) -> Blender 4x4"""
    G = np.eye(4); G[:3] = np.asarray(m, float).reshape(3, 4); C = np.array([[1, 0, 0, 0], [0, 0, -1, 0], [0, 1, 0, 0], [0, 0, 0, 1.]]); return C @ G @ C.T


def place(me, m, coll):
    from mathutils import Matrix
    o = bpy.data.objects.new("o", me); o.matrix_world = Matrix(matrix(m).tolist()); coll.objects.link(o); return o


def ortho(sc, x0, z0, w, l, rx, ry, top=150):
    """위에서 내려다보는 카메라. x0,z0 은 가장 작은 좌표"""
    c = bpy.data.cameras.new("c"); c.type = "ORTHO"; c.ortho_scale = max(w, l); c.clip_end = 1000; o = bpy.data.objects.new("c", c)
    o.location = (x0 + w / 2, -(z0 + l / 2), top); sc.collection.objects.link(o); sc.camera = o; sc.render.resolution_x = rx; sc.render.resolution_y = ry


def shot(sc, path, raw=True, alpha=False):
    sc.view_settings.view_transform = "Raw" if raw else "Standard"; sc.render.film_transparent = alpha; sc.render.image_settings.color_mode = "RGBA" if alpha else "RGB"
    sc.render.filepath = path; bpy.ops.render.render(write_still=True)
