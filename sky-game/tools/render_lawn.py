"""빽빽한 풀 그림. 풀잎 하나하나를 세워 놓고 24도 위에서 내려다보며 찍어 카드에 쓴다. 땅은 그림 아래에서 3cm 위. 실행: blender -b --python render_lawn.py -- <그림 폴더> [0/2 처럼 나눠 찍기]
한 칸이 가로 40cm, 세로 20cm (512 x 256). 4칸 x 4줄: 잔디 넷 | 긴 풀 둘, 마른 풀 둘 | 노란 꽃 둘, 흰 꽃 둘 | 보라 꽃, 얼레지 둘, 섞인 꽃"""
import sys, os, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy, numpy as np
from bl_common import *
import plants as P

A = sys.argv[sys.argv.index("--") + 1:]; TEX = A[0]; PART, OF = map(int, A[1].split("/")) if len(A) > 1 else (0, 1); W, H, PX = .40, .20, (512, 256)
sc = reset(96, True, 2); bg = sc.world.node_tree.nodes["Background"]; bg.inputs[0].default_value = (1, 1, 1, 1); bg.inputs[1].default_value = 1.0
sc.cycles.transparent_max_bounces = 16; sc.cycles.transmission_bounces = 2


def leaf_mat(name, tex=None):
    m = bpy.data.materials.new(name); m.use_nodes = True; nt = m.node_tree; nt.nodes.clear(); N, L = nt.nodes.new, nt.links.new; out = N("ShaderNodeOutputMaterial"); a = N("ShaderNodeAttribute"); a.attribute_name = "c"; col = a.outputs["Color"]
    if tex:
        im = N("ShaderNodeTexImage"); im.image = bpy.data.images.load(os.path.join(TEX, tex + ".png")); mu = N("ShaderNodeMix"); mu.data_type = "RGBA"; mu.blend_type = "MULTIPLY"; mu.inputs[0].default_value = 1; L(im.outputs[0], mu.inputs[6]); L(col, mu.inputs[7]); col = mu.outputs[2]
    d, t, mx = N("ShaderNodeBsdfDiffuse"), N("ShaderNodeBsdfTranslucent"), N("ShaderNodeMixShader"); mx.inputs[0].default_value = .38; L(col, d.inputs[0]); L(col, t.inputs[0]); L(d.outputs[0], mx.inputs[1]); L(t.outputs[0], mx.inputs[2]); o = mx.outputs[0]
    if tex: tr, m2 = N("ShaderNodeBsdfTransparent"), N("ShaderNodeMixShader"); L(im.outputs["Alpha"], m2.inputs[0]); L(tr.outputs[0], m2.inputs[1]); L(o, m2.inputs[2]); o = m2.outputs[0]
    L(o, out.inputs[0]); return m


BLADE, FLOWER = leaf_mat("blade"), leaf_mat("flower", "bloom_a"); soil = bpy.data.materials.new("soil"); soil.use_nodes = True; soil.node_tree.nodes["Principled BSDF"].inputs[0].default_value = (.045, .05, .018, 1)
G0, G1, ST = np.array([.060, .115, .020]), np.array([.150, .250, .050]), np.array([.360, .285, .150])


def blades(r, n, lo, hi, wide, straw, droop):
    """풀잎: 가운데가 접힌 띠. 뿌리는 어둡고 끝은 밝다"""
    V, F, C, k = [], [], [], 0; m = 9; t = np.linspace(0, 1, m)
    for i in range(n):
        x = np.clip(r.normal(0, W * .30) if r.random() < .55 else r.uniform(-.5, .5) * W, -W * .47, W * .47); y = r.uniform(-.05, .05); a = r.uniform(0, 6.28); o = np.array([math.cos(a), 0, math.sin(a)]); L = r.uniform(lo, hi) * (1 - .35 * (abs(x) / (W / 2)) ** 3); w = r.uniform(.6, 1.15) * wide; dry = r.random() < straw
        if dry: L *= r.uniform(.6, 1.0)
        th = r.uniform(.02, .32) + droop * r.uniform(.3, 1.4) * t ** 1.6; d = np.stack([np.sin(th) * o[0], np.cos(th), np.sin(th) * o[2]], 1); p = np.array([x, -.004, y]) + np.concatenate([np.zeros((1, 3)), np.cumsum((d[1:] + d[:-1]) / 2 * L / (m - 1), 0)]); p[:, 0] = np.clip(p[:, 0], -W * .497, W * .497)
        s = np.array([-o[2], 0, o[0]]); q = r.uniform(-.9, .9); s = s * math.cos(q) + o * math.sin(q); f = np.cross(s, d); ww = (w * np.clip(1.0 - t ** 2.2, .04, 1) * (.75 + .25 * np.sin(np.minimum(t * 3, 1) * 1.57)))[:, None]
        base = (ST * r.uniform(.65, 1.2) * np.array([1, r.uniform(.92, 1.05), r.uniform(.8, 1.1)]) if dry else (G0 + (G1 - G0) * r.beta(2, 2)) * r.uniform(.85, 1.15) * np.array([r.uniform(.80, 1.45), 1, r.uniform(.8, 1.2)])); c = base[None] * (.62 + .62 * t[:, None]) * np.stack([1 + .25 * t ** 3, 1 + 0 * t, 1 - .1 * t], 1)
        V.append(np.stack([p - s * ww, p + f * ww * .55, p + s * ww], 1).reshape(-1, 3)); C.append(np.repeat(c * np.array([1.0]), 3, 0) * np.tile([[.93], [1.12], [1.0]], (m, 1))); j = np.arange(m - 1)[:, None] * 3 + k
        F += [np.concatenate([j, j + 1, j + 4, j + 3], 1), np.concatenate([j + 1, j + 2, j + 5, j + 4], 1)]; k += m * 3
    return np.concatenate(V), np.concatenate(F), np.concatenate(C)


CELLS = [(330, .055, .115, .0019, .05, .7), (330, .060, .130, .0020, .10, .8), (300, .050, .105, .0020, .04, .6), (300, .065, .140, .0021, .14, .9),
         (270, .080, .175, .0021, .22, .9), (250, .090, .185, .0022, .30, 1.0), (260, .080, .180, .0018, .72, .8), (240, .070, .165, .0018, .62, .9)] + [(280, .050, .110, .0020, .08, .8)] * 8
FL = {8: [("gold", 15)], 9: [("gold", 9), ("star", 2)], 10: [("star", 17)], 11: [("star", 10), ("violet", 3)], 12: [("violet", 14)], 13: [("erythro", 9)], 14: [("erythro", 5), ("star", 6)], 15: [("gold", 5), ("star", 5), ("violet", 4)]}
coll = sc.collection; g = mesh("g", np.array([[-2, 0, -2], [2, 0, -2], [2, 0, 2], [-2, 0, 2.]]), [[0, 1, 2, 3]], soil); go = bpy.data.objects.new("g", g); coll.objects.link(go); go.visible_camera = False
cam = bpy.data.cameras.new("c"); cam.type = "ORTHO"; cam.ortho_scale = W; cam.clip_end = 10; co = bpy.data.objects.new("c", cam); coll.objects.link(co); sc.camera = co; T_ = math.radians(24); m_ = H / 2 - .03; co.location = (0, -3 * math.cos(T_) + m_ * math.sin(T_), 3 * math.sin(T_) + m_ * math.cos(T_)); co.rotation_euler = (math.pi / 2 - T_, 0, 0); sc.render.resolution_x, sc.render.resolution_y = PX
atlas = np.zeros((1024, 2048, 4), "f4")
for i, q in enumerate(CELLS):
    if i % OF != PART: continue
    r = np.random.default_rng(700 + i); v, f, c = blades(r, *q); os_ = [bpy.data.objects.new("b", mesh(f"b{i}", v, f, BLADE, col=np.concatenate([c, np.ones((len(c), 1))], 1)))]
    for kind, n in FL.get(i, []):
        for j in range(n):
            d = P.flowers(int(r.integers(1e6)), kind, 1, .01).pack(); x = ((j + r.random()) / n - .5) * W * .84; k = r.uniform(.56, .74) if kind == "erythro" else r.uniform(1.10, 1.6); o = np.array([x, 0, r.uniform(-.05, .055)])
            if "r_v" in d: d["r_v"] = d["r_v"] * k; d["r_d"][:, 3] *= .55; sv, sf, scol = ribbon_solid(d); os_.append(bpy.data.objects.new("s", mesh(f"s{i}{kind}{j}", sv + o, sf, BLADE, col=scol)))
            if "k_v" in d: os_.append(bpy.data.objects.new("k", mesh(f"k{i}{kind}{j}", d["k_v"] * k + o, d["k_i"], FLOWER, uv=d["k_uv"], col=d["k_c"], smooth=False)))
    for o in os_: coll.objects.link(o)
    p = f"/tmp/_lawn_{os.getpid()}.png"; shot(sc, p, raw=False, alpha=True); im = bpy.data.images.load(p); im.colorspace_settings.name = "Non-Color"; px = np.empty(PX[0] * PX[1] * 4, "f4"); im.pixels.foreach_get(px); atlas[i // 4 * 256:(i // 4 + 1) * 256, i % 4 * 512:(i % 4 + 1) * 512] = px.reshape(PX[1], PX[0], 4)[::-1]; bpy.data.images.remove(im); os.remove(p)
    for o in os_: bpy.data.objects.remove(o)
np.save(f"{TEX}/lawn_raw{PART}.npy", atlas.astype("f2")); print("LAWN", PART)
