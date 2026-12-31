"""멀리 있는 나무에 쓸 그림을 찍는다. 실행: blender -b --python render_trees.py -- <식물 폴더> <그림 폴더> <a|n> <나눠 찍기 0/2 1/2>   (a 는 색, n 은 면의 방향)
나무 16종 x 4칸을 256x512 칸에 담아 2048x4096 한 장으로 만든다. 늘푸른나무는 방향 넷(45도씩), 잎나무는 방향 둘(90도) x (새잎, 잎눈)."""
import sys, os, math, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy, numpy as np
from bl_common import *

GEO, TEX, WHAT, PART = sys.argv[sys.argv.index("--") + 1:][:4]; PART, OF = map(int, PART.split("/"))
from plants import KINDS as names, LOOK
sc = reset(32, False); sc.world.node_tree.nodes["Background"].inputs[1].default_value = 0
LEAFY = ("oak", "dwarf")


def mat(kind, what):
    m = bpy.data.materials.new(kind + what); m.use_nodes = True; nt = m.node_tree; nt.nodes.clear(); N = nt.nodes.new; L = nt.links.new
    out = N("ShaderNodeOutputMaterial"); em = N("ShaderNodeEmission"); im = None; a = N("ShaderNodeAttribute"); a.attribute_name = "c"
    if what == "a":
        mul = N("ShaderNodeMix"); mul.data_type = "RGBA"; mul.blend_type = "MULTIPLY"; mul.inputs[0].default_value = 1
        if kind == "twig": L(a.outputs["Color"], em.inputs[0])
        else:
            im = N("ShaderNodeTexImage"); im.image = bpy.data.images.load(os.path.join(TEX, {"oak": "oak_a", "pine": "pine_a"}.get(kind, kind) + ".png")); L(im.outputs[0], mul.inputs[6]); L(a.outputs["Color"], mul.inputs[7]); L(mul.outputs[2], em.inputs[0])
            if kind == "pine":                       # 소나무는 위로 갈수록 붉다
                g = N("ShaderNodeNewGeometry"); s = N("ShaderNodeSeparateXYZ"); L(g.outputs["Position"], s.inputs[0]); r = N("ShaderNodeMapRange"); r.inputs[1].default_value = 2; r.inputs[2].default_value = 6.5; L(s.outputs[2], r.inputs[0])
                t = N("ShaderNodeMix"); t.data_type = "RGBA"; t.inputs[6].default_value = (1, 1, 1, 1); t.inputs[7].default_value = (1.75, 1.02, .66, 1); L(r.outputs[0], t.inputs[0]); m2 = N("ShaderNodeMix"); m2.data_type = "RGBA"; m2.blend_type = "MULTIPLY"; m2.inputs[0].default_value = 1; m2.clamp_result = False
                L(mul.outputs[2], m2.inputs[6]); L(t.outputs[2], m2.inputs[7]); L(m2.outputs[2], em.inputs[0])
    else:                                            # 카메라 기준 방향을 0..1 로
        g = N("ShaderNodeNewGeometry"); src = g.outputs["Normal"]
        if kind[-2:] == "_a": src = N("ShaderNodeAttribute"); src.attribute_name = "nn"; src = src.outputs["Vector"]
        v = N("ShaderNodeVectorTransform"); v.vector_type = "NORMAL"; v.convert_from = "WORLD"; v.convert_to = "CAMERA"; L(src, v.inputs[0])
        ad = N("ShaderNodeVectorMath"); ad.operation = "MULTIPLY_ADD"; ad.inputs[1].default_value = (.5, .5, -.5); ad.inputs[2].default_value = (.5, .5, .5); L(v.outputs[0], ad.inputs[0]); L(ad.outputs[0], em.inputs[0])
    if kind[-2:] == "_a":
        if not im: im = N("ShaderNodeTexImage"); im.image = bpy.data.images.load(os.path.join(TEX, kind + ".png"))
        t = N("ShaderNodeBsdfTransparent"); mx = N("ShaderNodeMixShader"); L(im.outputs["Alpha"], mx.inputs[0]); L(t.outputs[0], mx.inputs[1]); L(em.outputs[0], mx.inputs[2]); L(mx.outputs[0], out.inputs[0])
    else: L(em.outputs[0], out.inputs[0])
    return m


M = {(k, w): mat(k, w) for k in ("oak", "pine", "twig", "needles_a", "young_a", "bloom_a", "fir_a") for w in WHAT}
size = []; objs = []; GAP = 40.0
for i, nme in enumerate(names):
    d = np.load(f"{GEO}/{nme}_0.npz" if os.path.exists(f"{GEO}/{nme}_0.npz") else f"{GEO}/{nme}.npz"); V, F, C = ribbon_solid(d, thick=.0016); P = [V] + [d[k] for k in ("t_v", "k_v") if k in d]; A = np.concatenate(P)
    h = A[:, 1].max() + .15; w = 2 * (np.hypot(A[:, 0], A[:, 2]).max() + .1); size.append([float(w), float(h)]); kind = nme[:-1]; bark, leaf = LOOK[kind]
    for q in range(4):
        if i % OF != PART: continue
        a = q * math.pi / 4 if kind not in LEAFY else (q % 2) * math.pi / 2; grow = 1 if kind not in LEAFY or q < 2 else .42; c, s = math.cos(a), math.sin(a); R = np.array([[c, 0, s], [0, 1, 0], [-s, 0, c]]); cx, cz = (i * 4 + q) % 8, (i * 4 + q) // 8
        def put(v): return v @ R.T
        for part, v, f, uv, col, mk in ([("t", d["t_v"], d["t_i"], d["t_uv"], d["t_c"], bark)] if bark else []) + [("r", V, F, None, C, "twig")] + ([("k", d["k_v"] - d["k_b"] * (1 - grow), d["k_i"], d["k_uv"], d["k_c"], leaf)] if leaf else []):
            for what in WHAT:
                me = mesh(f"{nme}{q}{part}{what}", put(v), f, M[(mk, what)], uv=uv, col=col, smooth=part == "t")
                if part == "k":
                    at = me.attributes.new("nn", "FLOAT_VECTOR", "POINT"); at.data.foreach_set("vector", conv(d["k_n"] @ R.T).astype("f4").ravel())
                o = bpy.data.objects.new("o", me); o.location = (i * GAP, q * GAP, 0); sc.collection.objects.link(o); objs.append((o, i, q, what))
cam = bpy.data.cameras.new("c"); cam.type = "ORTHO"; cam.clip_start = .1; cam.clip_end = 38; co = bpy.data.objects.new("c", cam); sc.collection.objects.link(co); sc.camera = co; co.rotation_euler = (math.pi / 2, 0, 0)
sc.render.resolution_x = 256; sc.render.resolution_y = 512; atlas = {w: np.zeros((4096, 2048, 4), "f4") for w in WHAT}
for what in WHAT:
    for o, i, q, w in objs: o.hide_render = True
    for i in range(PART, len(names), OF):
        w, h = size[i]; a = w / (h / 2)       # 칸의 가로세로 비율을 나무에 맞춘다
        sc.render.pixel_aspect_x = a if a > 1 else 1; sc.render.pixel_aspect_y = 1 if a > 1 else 1 / a
        for q in range(4):
            for o, ii, qq, ww in objs: o.hide_render = not (ii == i and qq == q and ww == what)
            co.location = (i * GAP, q * GAP - 18, h / 2); cam.ortho_scale = h; cam.sensor_fit = "VERTICAL"; p = f"/tmp/_imp_{os.getpid()}.png"; sc.view_settings.view_transform = "Standard" if what == "a" else "Raw"; sc.render.film_transparent = True; sc.render.image_settings.color_mode = "RGBA"; sc.render.filepath = p; bpy.ops.render.render(write_still=True)
            im = bpy.data.images.load(p); px = np.empty(256 * 512 * 4, "f4"); im.colorspace_settings.name = "Non-Color"; im.pixels.foreach_get(px); px = px.reshape(512, 256, 4)[::-1]; bpy.data.images.remove(im); os.remove(p)
            k = i * 4 + q; atlas[what][(k // 8) * 512:(k // 8 + 1) * 512, (k % 8) * 256:(k % 8 + 1) * 256] = px
np.save(f"{TEX}/trees_raw_{WHAT}{PART}.npy", atlas[WHAT].astype("f2")); json.dump(size, open(f"{TEX}/trees_size.json", "w")); print("SIZES", size)
