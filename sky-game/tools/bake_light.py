"""나무 그늘을 미리 계산한다. 실행: blender -b --python bake_light.py -- <geo 폴더> <tex 폴더> <near|far> <sun|crown|sky> [배율] [x0,z0,x1,z1]
 끝에 범위를 주면 그 부분만 다시 구워 조각으로 저장한다. pack_textures.py light 가 큰 그림에 끼워 넣는다.
 sun : 해가 직접 닿는 정도,  crown : 줄기를 뺀 윗가지만의 그늘(나무줄기, 돌에 씀),  sky : 하늘이 보이는 정도"""
import sys, os, math, glob
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy, numpy as np
from bl_common import *
from mathutils import Vector

GEO, TEX, WHERE, WHAT = sys.argv[sys.argv.index("--") + 1:][:4]
_a = sys.argv[sys.argv.index("--") + 5:]; SCALE = float((_a + ["1"])[0]); PATCH = [float(v) for v in _a[1].split(",")] if len(_a) > 1 else None
SUN = np.array([.77, .62, .20]); SUN /= np.linalg.norm(SUN); BS = Vector((SUN[0], -SUN[2], SUN[1]))
NEAR = (-20.3, -204, 40.625, 208, 800, 4096); FAR = (-75, -237, 168, 336, 512, 1024)

sc = reset({"sun": 28, "crown": 20, "sky": 40}[WHAT])
bg = sc.world.node_tree.nodes["Background"]
if WHAT == "sky":                                    # 위쪽 반구만 하얀 하늘
    nt = sc.world.node_tree; tc = nt.nodes.new("ShaderNodeTexCoord"); sp = nt.nodes.new("ShaderNodeSeparateXYZ"); gt = nt.nodes.new("ShaderNodeMath"); gt.operation = "GREATER_THAN"; gt.inputs[1].default_value = 0
    nt.links.new(tc.outputs["Generated"], sp.inputs[0]); nt.links.new(sp.outputs[2], gt.inputs[0]); nt.links.new(gt.outputs[0], bg.inputs[0]); bg.inputs[1].default_value = 1
else:
    bg.inputs[1].default_value = 0; l = bpy.data.lights.new("s", "SUN"); l.energy = math.pi; l.angle = math.radians(.9); o = bpy.data.objects.new("s", l); o.rotation_euler = BS.to_track_quat("Z", "Y").to_euler(); sc.collection.objects.link(o)


def mat(name, facing=False, alpha=None):
    m = bpy.data.materials.new(name); m.use_nodes = True; nt = m.node_tree; nt.nodes.clear(); out = nt.nodes.new("ShaderNodeOutputMaterial"); d = nt.nodes.new("ShaderNodeBsdfDiffuse"); d.inputs[0].default_value = (1, 1, 1, 1)
    if facing:
        v = nt.nodes.new("ShaderNodeCombineXYZ")
        for i in range(3): v.inputs[i].default_value = BS[i]
        nt.links.new(v.outputs[0], d.inputs["Normal"])
    if alpha:
        im = nt.nodes.new("ShaderNodeTexImage"); im.image = bpy.data.images.load(alpha); t = nt.nodes.new("ShaderNodeBsdfTransparent"); mx = nt.nodes.new("ShaderNodeMixShader")
        nt.links.new(im.outputs["Alpha"], mx.inputs[0]); nt.links.new(t.outputs[0], mx.inputs[1]); nt.links.new(d.outputs[0], mx.inputs[2]); nt.links.new(mx.outputs[0], out.inputs[0])
    else: nt.links.new(d.outputs[0], out.inputs[0])
    return m


GM = mat("ground", WHAT != "sky"); TM = mat("tree"); NM = mat("needle", alpha=os.path.join(TEX, "needles_a.png"))
ground = bpy.data.collections.new("ground"); trees = bpy.data.collections.new("trees"); sc.collection.children.link(ground); sc.collection.children.link(trees)
for f in glob.glob(GEO + "/terrain_*.npz") + glob.glob(GEO + "/wood_*.npz"):
    d = np.load(f); o = bpy.data.objects.new("g", mesh("g", d["v"], d["i"], GM, smooth="terrain" in f)); ground.objects.link(o)
I = np.load(GEO + "/instances.npz")
B = NEAR if WHERE == "near" else FAR; A = B              # A 는 전체 범위, B 는 구울 범위
if PATCH:
    k = B[4] * SCALE / B[2]; i0, j0, i1, j1 = [int(round((v - o) * k)) for v, o in zip(PATCH, (B[0], B[1]) * 2)]; i0, j0 = max(i0, 0), max(j0, 0)
    B = (A[0] + i0 / k, A[1] + j0 / k, (i1 - i0) / k, (j1 - j0) / k, (i1 - i0) / SCALE, (j1 - j0) / SCALE)


def load(name, cut=False):
    """[줄기 아랫부분, 나머지, 잎] 메시"""
    d = np.load(f"{GEO}/{name}.npz"); out = []
    if "t_v" in d:
        f = d["t_i"]; low = d["t_v"][f][:, :, 1].max(1) < 4.2; big = d["t_c"][f][:, :, 3].min(1) > .45; low &= big
        for k in (low, ~low):
            if k.any(): out.append(("trunk" if k is low else "crown", mesh(name, d["t_v"], f[k], TM)))
    if "r_v" in d: V, F, C = ribbon_solid(d); out.append(("crown", mesh(name + "r", V, F, TM, smooth=False)))
    if "k_v" in d: out.append(("crown", mesh(name + "k", d["k_v"], d["k_i"], NM if "pine" in name else TM, uv=d["k_uv"], smooth=False)))
    return out


names = ["oak0", "oak1", "oak2", "oak3", "pine0", "pine1", "pine2"]; lib = {(k, l): load(f"{k}_{l}") for k in names for l in (0, 1)}; n = 0
for m in I["trees"]:
    x, z = m[3], m[11]
    if not (B[0] - 26 < x < B[0] + B[2] + 26 and B[1] - 20 < z < B[1] + B[3] + 20): continue
    lod = 0 if WHERE == "near" and A[0] - 10 < x < A[0] + A[2] + 14 else 1
    for part, me in lib[(names[int(m[14])], lod)]:
        if WHAT == "crown" and part == "trunk": continue
        o = place(me, m[:12], trees); o.visible_camera = False; n += 1
for k in I.files:
    if k[:4] in ("rock", "ston"):
        d = np.load(f"{GEO}/{k}.npz"); me = mesh(k, d["t_v"], d["t_i"], GM)
        for m in I[k]:
            if WHERE == "far" and k[:4] == "ston": continue
            if WHAT == "crown": continue
            place(me, m[:12], ground)
    elif k[:4] in ("sapl", "shru") and WHERE == "near":
        for _, me in load(k):
            for m in I[k]: o = place(me, m[:12], trees); o.visible_camera = False
print("objects", n, len(bpy.data.objects))
ortho(sc, B[0], B[1], B[2], B[3], int(round(B[4] * SCALE)), int(round(B[5] * SCALE)))
shot(sc, f"{TEX}/light_{WHERE}_{WHAT}" + (f"_at_{i0}_{j0}" if PATCH else "") + ".png")
