"""낙엽 바닥, 흙, 자갈, 낙엽 낱장, 솔잎 텍스처를 Blender로 렌더한다.
실행: blender -b --python render_ground.py -- <출력 폴더> <litter|soil|pebble|leaves|needles> [크기]
위에서 수직으로 내려다본 타일을 색(그늘 포함), 노멀, 높이로 뽑는다. 타일 경계에 걸친 물체는 반대편에도 놓아서 이음매가 없다."""
import bpy, sys, os, math
import numpy as np
from mathutils import Matrix, Euler, Vector

OUT, WHAT = sys.argv[sys.argv.index("--") + 1:][:2]
RES = int((sys.argv[sys.argv.index("--") + 1:] + ["1024"])[2])
rng = np.random.default_rng({"litter": 1, "soil": 2, "pebble": 3, "leaves": 4, "needles": 5}[WHAT])

bpy.ops.wm.read_factory_settings(use_empty=True)
sc = bpy.context.scene
sc.render.engine = "CYCLES"
sc.cycles.device = "CPU"
sc.cycles.use_denoising = True
sc.cycles.max_bounces = 3
sc.view_settings.view_transform = "Standard"
sc.world = bpy.data.worlds.new("w")
sc.world.use_nodes = True
sc.world.node_tree.nodes["Background"].inputs[0].default_value = (1, 1, 1, 1)
sc.render.image_settings.file_format = "PNG"


def material(name, mode="color"):
    """정점색 'c' × 물체별 색(object color) 을 쓰는 재질"""
    m = bpy.data.materials.new(name); m.use_nodes = True
    nt = m.node_tree; nt.nodes.clear()
    out = nt.nodes.new("ShaderNodeOutputMaterial")
    if mode == "color":
        a = nt.nodes.new("ShaderNodeAttribute"); a.attribute_name = "c"
        o = nt.nodes.new("ShaderNodeObjectInfo")
        mul = nt.nodes.new("ShaderNodeMix"); mul.data_type = "RGBA"; mul.blend_type = "MULTIPLY"; mul.inputs[0].default_value = 1
        nt.links.new(a.outputs["Color"], mul.inputs[6]); nt.links.new(o.outputs["Color"], mul.inputs[7])
        d = nt.nodes.new("ShaderNodeBsdfDiffuse"); nt.links.new(mul.outputs[2], d.inputs[0]); nt.links.new(d.outputs[0], out.inputs[0])
    else:
        g = nt.nodes.new("ShaderNodeNewGeometry"); e = nt.nodes.new("ShaderNodeEmission")
        v = nt.nodes.new("ShaderNodeVectorMath"); v.operation = "MULTIPLY_ADD"
        if mode == "normal":
            nt.links.new(g.outputs["Normal"], v.inputs[0]); v.inputs[1].default_value = (.5, .5, .5); v.inputs[2].default_value = (.5, .5, .5)
        else:
            sep = nt.nodes.new("ShaderNodeSeparateXYZ"); com = nt.nodes.new("ShaderNodeCombineXYZ")
            nt.links.new(g.outputs["Position"], sep.inputs[0])
            for i in range(3): nt.links.new(sep.outputs[2], com.inputs[i])
            nt.links.new(com.outputs[0], v.inputs[0]); v.inputs[1].default_value = (1 / ZR,) * 3; v.inputs[2].default_value = (ZO,) * 3
        nt.links.new(v.outputs[0], e.inputs[0]); nt.links.new(e.outputs[0], out.inputs[0])
    return m


def mesh(name, v, f, c, smooth=True):
    me = bpy.data.meshes.new(name)
    me.from_pydata([tuple(p) for p in v], [], [tuple(q) for q in f])
    at = me.color_attributes.new("c", "FLOAT_COLOR", "POINT")
    cc = np.ones((len(v), 4)); cc[:, :3] = c
    at.data.foreach_set("color", cc.ravel().astype("f4"))
    if smooth: me.shade_smooth()
    me.materials.append(MAT)
    return me


def put(me, x, y, z, rot, s, color, r=0.12, tile=None):
    xs = [0]; ys = [0]
    if tile:
        if x < r: xs.append(tile)
        if x > tile - r: xs.append(-tile)
        if y < r: ys.append(tile)
        if y > tile - r: ys.append(-tile)
    for dx in xs:
        for dy in ys:
            o = bpy.data.objects.new("o", me)
            o.matrix_world = Matrix.LocRotScale(Vector((x + dx, y + dy, z)), rot, Vector((s, s, s)) if np.isscalar(s) else Vector(s))
            o.color = (*color, 1)
            sc.collection.objects.link(o)


def leaf_shape(kind, nu=44, nv=10, seed=0, curl=1.0):
    """잎 한 장. 길이 1 기준, 잎자루가 -x 쪽."""
    r = np.random.default_rng(1000 + seed)
    u = np.linspace(0, 1, nu); v = np.linspace(-1, 1, nv * 2 + 1)
    ph = r.uniform(0, 6)
    if kind == "mongol":       # 신갈나무: 끝이 넓고 가장자리가 물결
        w = .30 * np.sin(np.pi * u ** 1.55) ** .75 * (1 + .13 * np.sin(u * 2 * np.pi * 7.5 + ph)); w[0] = .012
    elif kind == "acut":       # 상수리나무: 길쭉
        w = .155 * np.sin(np.pi * u ** .95) ** .8 * (1 + .06 * np.sin(u * 2 * np.pi * 13 + ph))
    elif kind == "serr":       # 졸참나무
        w = .215 * np.sin(np.pi * u ** 1.25) ** .85 * (1 + .07 * np.sin(u * 2 * np.pi * 10 + ph))
    else:                      # 둥근 잡목 잎
        w = .31 * np.sin(np.pi * u ** .8) ** .9 * (1 + .02 * np.sin(u * 2 * np.pi * 16 + ph))
    U, V = np.meshgrid(u, v, indexing="ij")
    X = U - .5; Y = V * w[:, None]
    a = r.uniform(-.3, 1.5) * curl; b = r.uniform(-.9, .9) * curl; t = r.uniform(-1.0, 1.0) * curl
    e = r.uniform(0, 1) * curl
    Z = a * Y ** 2 * 1.6 + b * X ** 2 * .7 + t * X * Y + .035 * curl * np.sin(U * 9 + ph + V * 2) * np.abs(V) + e * .22 * np.maximum(X, 0) ** 2
    vein = np.abs(((U * 9.5 - np.abs(V) * 1.1 * (w[:, None] / .3)) % 1) - .5)
    Z += -.0035 * (vein < .12) + .010 * np.exp(-(Y / .012) ** 2)
    noise = sum(np.sin(U * fu + V * fv + r.uniform(0, 6)) for fu, fv in r.uniform(3, 26, (7, 2))) / 7
    c = np.ones((nu, nv * 2 + 1, 3)) * (1 + .28 * noise)[..., None]
    c *= 1 - .20 * (vein[..., None] < .10)
    c = np.where((np.abs(Y) < .011)[..., None], c * np.array([1.35, 1.3, 1.2]), c)
    c *= (1 - .30 * np.abs(V) ** 6)[..., None]
    idx = np.arange(nu * (nv * 2 + 1)).reshape(nu, -1)
    q = np.stack([idx[:-1, :-1], idx[1:, :-1], idx[1:, 1:], idx[:-1, 1:]], -1).reshape(-1, 4)
    v3 = np.stack([X, Y, Z], -1).reshape(-1, 3); c = c.reshape(-1, 3)
    m = 6; k = len(v3)                              # 잎자루
    sx = np.linspace(-.5, -.68, m); sy = .02 * np.sin(np.linspace(0, 2, m)) * r.uniform(-1, 1)
    st = np.concatenate([np.stack([sx, sy - .006, np.full(m, .004)], 1), np.stack([sx, sy + .006, np.full(m, .004)], 1)])
    q = q.tolist() + [[k + i, k + i + 1, k + m + i + 1, k + m + i] for i in range(m - 1)]
    return np.concatenate([v3, st]), q, np.concatenate([c, np.full((2 * m, 3), .8)])


LEAF_COL = np.array([[.300, .178, .092], [.375, .245, .140], [.240, .142, .078], [.430, .300, .180], [.185, .122, .078], [.330, .165, .080], [.270, .200, .140]])
LEAF_P = np.array([.22, .22, .17, .13, .12, .06, .08])


def pebble_mesh(seed, n=2):
    import bmesh
    bm = bmesh.new(); bmesh.ops.create_icosphere(bm, subdivisions=n + 1, radius=1)
    r = np.random.default_rng(seed)
    v = np.array([p.co[:] for p in bm.verts]); f = [[q.index for q in p.verts] for p in bm.faces]; bm.free()
    d = v / np.linalg.norm(v, axis=1, keepdims=True)
    s = sum(np.sin(d @ r.normal(size=3) * k + r.uniform(0, 6)) / k for k in (1.5, 2.2, 3.5, 5)) * .22
    v = d * (1 + s[:, None]) * np.array([1, r.uniform(.6, .95), r.uniform(.45, .8)])
    c = (1 + .25 * np.sin(d @ r.normal(size=3) * 6))[:, None] * np.ones(3)
    return v, f, c


def ground(tile, n, amp, c0, c1, seed):
    """이음매 없는 흙바닥"""
    g = np.random.default_rng(seed)
    k = np.fft.fftfreq(n, 1 / n)[:, None]; l = np.fft.fftfreq(n, 1 / n)[None]
    kk = np.hypot(k, l); kk[0, 0] = 1
    def fld(beta, lo):
        s = np.where(kk >= lo, kk ** -beta, 0) * np.exp(2j * np.pi * g.random((n, n)))
        x = np.fft.ifft2(s).real; return x / x.std()
    z = fld(1.7, 1) * amp + fld(1.0, 24) * amp * .35
    t = fld(1.5, 2)[..., None]; f = fld(.6, 30)[..., None]
    c = np.array(c0) + (np.array(c1) - np.array(c0)) * np.clip(.5 + .32 * t, 0, 1); c = c * (1 + .13 * f) * (1 + 6 * (z / amp / 40))[..., None]
    i = np.arange(n + 1) % n
    Z = z[np.ix_(i, i)]; C = c[np.ix_(i, i)]
    x = np.linspace(0, tile, n + 1); X, Y = np.meshgrid(x, x, indexing="ij")
    idx = np.arange((n + 1) ** 2).reshape(n + 1, n + 1)
    q = np.stack([idx[:-1, :-1], idx[1:, :-1], idx[1:, 1:], idx[:-1, 1:]], -1).reshape(-1, 4)
    o = bpy.data.objects.new("g", mesh("g", np.stack([X, Y, Z], -1).reshape(-1, 3), q.tolist(), C.reshape(-1, 3)))
    sc.collection.objects.link(o)


def euler(tilt): return Euler((rng.normal(0, tilt), rng.normal(0, tilt), rng.uniform(0, 2 * math.pi)), "XYZ").to_quaternion()


ZR, ZO = .06, .3
MAT = material("color")
KINDS = ["mongol", "mongol", "acut", "serr", "serr", "round"]
transparent = False

if WHAT in ("litter", "soil", "pebble"):
    T = {"litter": 1.5, "soil": 1.5, "pebble": 1.5}[WHAT]
    variants = [mesh("l%d" % i, *leaf_shape(KINDS[i % 6], seed=i)) for i in range(30)]
    peb = [mesh("p%d" % i, *pebble_mesh(i)) for i in range(14)]
    twig = []
    for i in range(6):
        r = np.random.default_rng(i); m = 9; x = np.linspace(-.5, .5, m); y = np.cumsum(r.normal(0, .02, m)); z = np.zeros(m); a = np.linspace(0, 2 * np.pi, 6)[:-1]
        v = [(x[j], y[j] + math.cos(t) * .016, z[j] + math.sin(t) * .016) for j in range(m) for t in a]
        f = [[j * 5 + k, j * 5 + (k + 1) % 5, (j + 1) * 5 + (k + 1) % 5, (j + 1) * 5 + k] for j in range(m - 1) for k in range(5)]
        twig.append(mesh("t%d" % i, v, f, np.ones((len(v), 3))))

    def leaves(n, z0, z1, size=(.075, .150), tilt=.22, dull=0.0):
        for i in range(n):
            q = i / n
            c = LEAF_COL[rng.choice(7, p=LEAF_P)] * rng.uniform(.75, 1.2)
            if dull: c = c * (1 - dull) + np.array([.105, .078, .055]) * dull
            put(variants[rng.integers(30)], *rng.uniform(0, T, 2), z0 + (z1 - z0) * q, euler(tilt), rng.uniform(*size), c, .13, T)

    def pebbles(n, lo, hi, z, pal, power=3.0):
        for _ in range(n):
            s = lo + (hi - lo) * rng.random() ** power
            c = np.array(pal[rng.integers(len(pal))]) * rng.uniform(.75, 1.2)
            put(peb[rng.integers(14)], *rng.uniform(0, T, 2), z + s * rng.uniform(.0, .45), euler(.5), s, c, .08, T)

    def twigs(n, z, lo=.06, hi=.22):
        for _ in range(n):
            put(twig[rng.integers(6)], *rng.uniform(0, T, 2), z, euler(.06), rng.uniform(lo, hi), np.array([.13, .10, .078]) * rng.uniform(.7, 1.6), .15, T)

    GR = [(.40, .37, .33), (.30, .28, .25), (.47, .42, .35), (.24, .21, .18), (.36, .30, .23), (.52, .49, .45)]
    if WHAT == "litter":
        ground(T, 200, .004, (.050, .036, .025), (.085, .060, .040), 3)
        leaves(700, .000, .010, dull=.55); twigs(26, .012)
        leaves(1050, .008, .030, dull=.12); twigs(14, .030)
        leaves(330, .028, .040, tilt=.32)
    elif WHAT == "soil":
        ground(T, 420, .0050, (.150, .108, .070), (.265, .205, .145), 5)
        pebbles(5200, .0012, .009, .000, GR, 3.5); pebbles(170, .008, .022, -.002, GR, 2)
        twigs(26, .004, .03, .12)
        leaves(26, .004, .012, (.05, .10), .16, .45); leaves(120, .001, .006, (.012, .035), .2, .5)
    else:
        ground(T, 200, .004, (.120, .095, .070), (.190, .155, .115), 7)
        pebbles(2600, .004, .020, .000, GR, 1.8); pebbles(620, .014, .042, .006, GR, 1.6); pebbles(60, .035, .070, .008, GR, 1.4)
        leaves(24, .030, .045, (.06, .12), .25, .3)
    cam_size, cam_c = T, T / 2
    top = 1.0
elif WHAT == "leaves":                              # 낱장 낙엽 8장 (4x2)
    transparent = True
    ks = ["mongol", "acut", "serr", "round", "mongol", "serr", "acut", "mongol"]
    for i, k in enumerate(ks):
        me = mesh("l%d" % i, *leaf_shape(k, 80, 18, seed=40 + i, curl=.25))
        put(me, .5 + i % 4 + .06, .5 + i // 4, .2, Euler((0, 0, 0)).to_quaternion(), .74, LEAF_COL[[1, 0, 3, 2, 5, 6, 1, 4][i]] * 1.05)
    cam_size, cam_c, top = 4, None, 3
else:                                               # 솔잎 뭉치 2x2
    transparent = True
    for cell in range(4):
        cx, cy = cell % 2 + .5, cell // 2 + .5
        V, F, C = [], [], []
        def strip(p0, p1, w, c0, c1, sag):
            d = p1 - p0; n = np.array([-d[1], d[0], 0]); n /= np.linalg.norm(n) + 1e-9
            k = len(V); m = 5
            for j in range(m):
                t = j / (m - 1); p = p0 + d * t + np.array([0, -sag * t * t, 0]); ww = w * (1 - .75 * t ** 3)
                for s in (-1, 1): V.append(p + n * ww * s); C.append(c0 + (c1 - c0) * t)
            for j in range(m - 1): F.append([k + 2 * j, k + 2 * j + 1, k + 2 * j + 3, k + 2 * j + 2])
        for tw in range(rng.integers(5, 7)):         # 잔가지마다 붓처럼 모인 솔잎
            a = math.pi / 2 + (tw - 2.5) * .42 + rng.normal(0, .08); L = rng.uniform(.18, .30)
            b = np.array([cx + rng.normal(0, .02), cy - .34, .1]); tip = b + np.array([math.cos(a) * L * 1.15, math.sin(a) * L, 0])
            strip(b, tip, .0065, np.array([.12, .075, .045]), np.array([.16, .095, .055]), 0)
            for i in range(95):
                t = rng.uniform(.35, 1.05); q = b + (tip - b) * t + np.array([0, 0, rng.uniform(-.05, .1)])
                aa = a + rng.normal(0, .62) + (rng.random() < .5) * rng.normal(0, .5); l = rng.uniform(.10, .19)
                g = rng.uniform(.65, 1.25); y = rng.random() < .05
                c0 = np.array([.040, .075, .028]) * g; c1 = np.array([.085, .135, .045]) * g
                if y: c0 = c1 = np.array([.23, .16, .06])
                strip(q, q + np.array([math.cos(aa) * l, math.sin(aa) * l, rng.uniform(-.03, .06)]), .0021, c0, c1, .02)
        me = mesh("n%d" % cell, np.array(V), F, np.array(C), False)
        put(me, 0, 0, 0, Euler((0, 0, 0)).to_quaternion(), 1, (1, 1, 1))
    cam_size, cam_c, top = 2, 1, 3

cam = bpy.data.cameras.new("c"); cam.type = "ORTHO"; cam.ortho_scale = cam_size
co = bpy.data.objects.new("c", cam); sc.collection.objects.link(co); sc.camera = co
if WHAT == "leaves":
    co.location = (2, 1, top); sc.render.resolution_x = RES; sc.render.resolution_y = RES // 2
else:
    co.location = (cam_c, cam_c, top); sc.render.resolution_x = sc.render.resolution_y = RES
sc.render.film_transparent = transparent
sc.render.image_settings.color_mode = "RGBA" if transparent else "RGB"
sc.cycles.filter_width = 1.2


def shot(name, samples, mat=None, raw=False):
    sc.cycles.samples = samples
    sc.cycles.use_denoising = not raw
    sc.view_settings.view_transform = "Raw" if raw else "Standard"
    if mat:
        for me in bpy.data.meshes: me.materials[0] = mat
    sc.render.filepath = os.path.join(OUT, name + ".png")
    bpy.ops.render.render(write_still=True)


shot(WHAT + "_a", 40)
shot(WHAT + "_n", 12, material("n", "normal"), True)
if not transparent:
    shot(WHAT + "_h", 8, material("h", "height"), True)
