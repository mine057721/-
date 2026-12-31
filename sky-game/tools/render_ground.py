"""낙엽 바닥, 흙, 자갈, 솔잎 바닥, 풀밭, 마사토, 이끼와 낙엽 낱장, 솔잎, 새잎, 꽃, 전나무 가지 텍스처를 Blender로 렌더한다.
실행: blender -b --python render_ground.py -- <출력 폴더> <litter|soil|pebble|needle|turf|gravel|moss|leaves|needles|young|bloom|fir> [크기]
위에서 수직으로 내려다본 타일을 색(그늘 포함), 노멀, 높이로 뽑는다. 타일 경계에 걸친 물체는 반대편에도 놓아서 이음매가 없다."""
import bpy, sys, os, math
import numpy as np
from mathutils import Matrix, Euler, Vector

OUT, WHAT = sys.argv[sys.argv.index("--") + 1:][:2]
RES = int((sys.argv[sys.argv.index("--") + 1:] + ["1024"])[2])
rng = np.random.default_rng({"litter": 1, "soil": 2, "pebble": 3, "leaves": 4, "needles": 5, "needle": 6, "turf": 7, "gravel": 8, "moss": 9, "young": 10, "bloom": 11, "fir": 12}[WHAT])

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
    sc.collection.objects.link(o); return lambda x, y: z[int(x / tile * n) % n, int(y / tile * n) % n]


class Strips:
    """가느다란 띠(솔잎, 풀잎, 줄기)를 모아 그물 하나로"""
    def __init__(self): self.V, self.F, self.C = [], [], []

    def add(self, pts, w, c0, c1, taper=.85, side=None):
        pts = np.asarray(pts, float); m = len(pts); k = len(self.V); d = np.gradient(pts, axis=0); n = np.stack([-d[:, 1], d[:, 0], np.zeros(m)], 1) if side is None else np.cross(d, side); n /= np.linalg.norm(n, axis=1, keepdims=True) + 1e-9
        for j in range(m):
            t = j / (m - 1); ww = w * (1 - taper * t ** 2.5); c = np.asarray(c0) + (np.asarray(c1) - np.asarray(c0)) * t
            for s in (-1, 1): self.V.append(pts[j] + n[j] * ww * s); self.C.append(c)
        for j in range(m - 1): self.F.append([k + 2 * j, k + 2 * j + 1, k + 2 * j + 3, k + 2 * j + 2])

    def mesh(self, name): return mesh(name, np.array(self.V), self.F, np.array(self.C), False)


def petal(L, W, c0, c1, peak=1.3, cup=.25, curl=.0, notch=0., wave=.0, vein=.10, seed=0, nu=22, nv=6, spots=0., point=None):
    """꽃잎 한 장. 밑이 원점이고 +x 로 뻗는다. peak 이 크면 끝이 넓다"""
    r = np.random.default_rng(seed); u = np.linspace(0, 1, nu); v = np.linspace(-1, 1, nv * 2 + 1); U, V = np.meshgrid(u, v, indexing="ij"); k0 = .5 + .16 * (peak - .85) / .35; w = W * np.where(u < k0, .20 + .80 * np.sin(np.pi / 2 * np.clip(u / k0, 0, 1)) ** 1.25, np.sqrt(np.maximum(1 - (np.clip(u - k0, 0, 1) / (1 - k0)) ** (2.0 if point is None else point), 0))); w[-1] = W * .05
    ph = r.uniform(0, 6); X = U * L * (1 - notch * np.exp(-(V / .28) ** 2) * U ** 6) ; Y = V * w[:, None]; Z = cup * w[:, None] * V ** 2 * 1.2 + curl * L * U ** 2 + wave * W * np.sin(U * 9 + V * 2.4 + ph) * np.abs(V) ** 1.5 * U
    k = U ** 1.1; c = np.asarray(c0) * (1 - k[..., None]) + np.asarray(c1) * k[..., None]; c = c * (1 - vein * (np.abs(((V * 4.5) % 1) - .5) < .14)[..., None] * (1 - .5 * U)[..., None]) * (1 + .10 * np.sin(U * 3 + V * 2 + ph))[..., None]
    if spots: c = np.where(((np.sin(U * 46 + V * 7) * np.sin(V * 21 + U * 9) > .52) & (U > .12) & (U < .62) & (np.abs(V) < .55))[..., None], c * (1 - spots), c)
    i = np.arange(nu * (nv * 2 + 1)).reshape(nu, -1); q = np.stack([i[:-1, :-1], i[1:, :-1], i[1:, 1:], i[:-1, 1:]], -1).reshape(-1, 4); return np.stack([X, Y, Z], -1).reshape(-1, 3), q.tolist(), c.reshape(-1, 3)


def join(name, parts):
    """[(그물, 회전 행렬 3x3, 옮김, 크기)] 를 하나로"""
    V, F, C, k = [], [], [], 0
    for (v, f, c), R, t, s in parts: V.append(v @ np.asarray(R).T * s + np.asarray(t)); F += [[a + k for a in q] for q in f]; C.append(c); k += len(v)
    return np.concatenate(V), F, np.concatenate(C)


def smooth_(x): x = np.clip(x, 0, 1); return x * x * (3 - 2 * x)
def rot(ax, a): return np.array(Matrix.Rotation(a, 3, ax))


def euler(tilt): return Euler((rng.normal(0, tilt), rng.normal(0, tilt), rng.uniform(0, 2 * math.pi)), "XYZ").to_quaternion()


ZR, ZO = .06, .3
MAT = material("color")
KINDS = ["mongol", "mongol", "acut", "serr", "serr", "round"]
transparent = False

if WHAT in ("litter", "soil", "pebble", "needle", "turf", "gravel", "moss"):
    T = 1.5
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
    elif WHAT == "needle":                          # 솔잎이 쌓인 바닥
        ground(T, 200, .005, (.055, .036, .024), (.095, .062, .040), 11); PC = np.array([[.340, .190, .098], [.265, .148, .082], [.410, .265, .150], [.185, .118, .080], [.450, .310, .190], [.300, .160, .078]]); leaves(26, .000, .006, (.05, .10), .2, .35)
        def patch(seed, n=70):
            r = np.random.default_rng(seed); S = Strips()
            for _ in range(n):
                p = r.normal(0, .052, 2); a = r.uniform(0, 6.283); l = r.uniform(.055, .100); b = r.normal(0, .55); c = PC[r.integers(6)] * r.uniform(.7, 1.25); z = r.uniform(0, .008); up = r.uniform(-.004, .010)
                for sd in (-1, 1):
                    aa = a + sd * r.uniform(.02, .20); t = np.linspace(0, 1, 6); h = aa + b * t * .6; S.add(np.stack([p[0] + np.cumsum(np.cos(h)) * l / 6, p[1] + np.cumsum(np.sin(h)) * l / 6, z + up * np.sin(t * 3.1)], 1), .00095, c * .8, c * 1.1, .6)
            return S.mesh("n%d" % seed)
        ps = [patch(i) for i in range(30)]
        for i in range(2300): put(ps[rng.integers(30)], *rng.uniform(0, T, 2), .002 + .020 * i / 2300, euler(.07), rng.uniform(.85, 1.15), np.ones(3) * rng.uniform(.62, 1.15) * (.55 + .45 * i / 2300), .17, T)
        twigs(20, .020, .04, .16); leaves(12, .020, .026, (.06, .11), .25, .15)
    elif WHAT == "turf":                            # 봄 풀밭: 묵은 풀 사이로 새 풀이 올라온다
        ground(T, 200, .006, (.075, .060, .040), (.135, .108, .070), 13); ST_ = np.array([[.430, .345, .205], [.520, .435, .285], [.340, .265, .160], [.470, .360, .200]]); GN = np.array([[.150, .245, .055], [.195, .300, .075], [.110, .190, .048], [.235, .330, .085]])
        def tuft(seed, n, l0, l1, w, cols, lean):
            r = np.random.default_rng(seed); S = Strips()
            for _ in range(n):
                a = r.uniform(0, 6.283); l = r.uniform(l0, l1); k = r.uniform(*lean); t = np.linspace(0, 1, 6); d = l * (k * t + (1 - k) * t ** 2 * .8); z = l * (1 - k * .75) * (t - .55 * t ** 2); h = a + r.normal(0, .35) * t; c = cols[r.integers(len(cols))] * r.uniform(.7, 1.25); o = r.normal(0, .012, 2); S.add(np.stack([o[0] + np.cos(h) * d, o[1] + np.sin(h) * d, z], 1), w * r.uniform(.7, 1.2), c * .55, c * 1.1, .9)
            return S.mesh("g%d" % seed)
        dry = [tuft(i, 34, .05, .13, .0016, ST_, (.75, 1.0)) for i in range(16)]; new = [tuft(40 + i, 26, .035, .085, .0017, GN, (.35, .85)) for i in range(16)]
        for i in range(1500): put(dry[rng.integers(16)], *rng.uniform(0, T, 2), .001 + .006 * i / 1500, euler(.08), rng.uniform(.8, 1.3), np.ones(3) * rng.uniform(.55, 1.1), .17, T)
        for i in range(1700): put(new[rng.integers(16)], *rng.uniform(0, T, 2), .004, euler(.08), rng.uniform(.75, 1.3), np.ones(3) * rng.uniform(.75, 1.2), .12, T)
        for i in range(260): put(dry[rng.integers(16)], *rng.uniform(0, T, 2), .010, euler(.08), rng.uniform(.8, 1.2), np.ones(3) * rng.uniform(.8, 1.15), .17, T)
    elif WHAT == "gravel":                          # 마사토: 화강암이 삭은 굵은 모래
        G2 = [(.560, .520, .455), (.470, .420, .350), (.640, .590, .520), (.360, .310, .255), (.520, .430, .330), (.250, .225, .200)]; ground(T, 420, .0055, (.235, .188, .135), (.375, .310, .235), 15)
        pebbles(7600, .0016, .0070, .000, G2, 2.0); pebbles(420, .006, .015, -.001, G2, 2); pebbles(46, .014, .030, -.004, G2, 1.6); twigs(10, .004, .03, .09); leaves(40, .002, .006, (.010, .028), .2, .4)
    elif WHAT == "moss":                            # 이끼 방석
        hz = ground(T, 300, .011, (.030, .036, .014), (.060, .066, .026), 17); MC = np.array([[.092, .150, .030], [.130, .200, .042], [.066, .108, .026], [.190, .250, .062]])
        def sprigs(seed, n=70):
            r = np.random.default_rng(seed); S = Strips()
            for _ in range(n):
                p = r.normal(0, .020, 2); c = MC[r.choice(4, p=[.35, .35, .2, .1])] * r.uniform(.7, 1.3); z = r.uniform(0, .007)
                for a in np.arange(7) * .8976 + r.uniform(0, 6): l = r.uniform(.0032, .0062); t = np.linspace(0, 1, 3); S.add(np.stack([p[0] + np.cos(a) * l * t, p[1] + np.sin(a) * l * t, z + l * .6 * np.sin(t * 2.2)], 1), .00085, c * .55, c * 1.15, .8)
            return S.mesh("m%d" % seed)
        ms = [sprigs(i) for i in range(24)]
        for i in range(5200): x, y = rng.uniform(0, T, 2); put(ms[rng.integers(24)], x, y, hz(x, y) + .001, euler(.15), rng.uniform(.8, 1.35), np.ones(3) * rng.uniform(.7, 1.2), .06, T)
        leaves(18, .016, .028, (.05, .11), .25, .2); twigs(16, .018, .03, .12)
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
elif WHAT == "young":                               # 새잎 뭉치 2x2: 참나무 둘, 잔잎 떨기, 붉은 어린잎
    transparent = True; ks = [["mongol", "serr"], ["serr", "acut"], ["round"], ["serr"]]
    CL = [np.array([[.245, .345, .070], [.310, .410, .105], [.205, .295, .060], [.350, .360, .120]]), np.array([[.270, .370, .085], [.330, .420, .110], [.225, .310, .065], [.360, .300, .120]]), np.array([[.230, .345, .075], [.290, .410, .100], [.190, .290, .060]]), np.array([[.330, .195, .090], [.380, .245, .110], [.300, .285, .095], [.270, .150, .080]])]
    vs = {k: [mesh(k + str(i), *leaf_shape(k, 40, 10, seed=70 + i, curl=.55)) for i in range(6)] for k in ("mongol", "serr", "acut", "round")}
    for cell in range(4):
        cx, cy = cell % 2 + .5, cell // 2 + .5; S = Strips(); nodes = []; br = np.array([.115, .082, .052])
        def twig_(p, a, l, w, depth):
            t = np.linspace(0, 1, 6); h = a + rng.normal(0, .25) * t; q = np.stack([p[0] + np.cumsum(np.cos(h)) * l / 6, p[1] + np.cumsum(np.sin(h)) * l / 6, p[2] + 0 * t], 1); S.add(q, w, br, br * 1.3 + [.02, .04, 0], .5); nodes.append((q[-1], h[-1], depth))
            if depth: [twig_(q[j], a + sd * rng.uniform(.5, .95), l * rng.uniform(.5, .8), w * .7, depth - 1) for j, sd in ((2, 1), (3, -1), (4, 1))[: 2 + (cell > 1)]]
            elif cell > 1: nodes.append((q[3], h[3], 0))
        twig_(np.array([cx, cy - .46, .1]), math.pi / 2, .40 if cell < 2 else .46, .0070, 1)
        for p, a, dep in nodes:
            m = rng.integers(5, 8) if cell < 2 else rng.integers(4, 7)
            for j in range(m):
                aa = a + (j - (m - 1) / 2) * (2.3 / m) + rng.normal(0, .16); sz = rng.uniform(.20, .32) * (1 if cell < 2 else .56) * (1 if dep == 0 else .85); R = Matrix.Rotation(aa, 3, "Z") @ Matrix.Rotation(rng.normal(0, .45), 3, "X") @ Matrix.Rotation(rng.normal(.1, .35), 3, "Y"); q = R @ Vector((.60 * sz, 0, 0)); k = ks[cell]; c = CL[cell][rng.integers(len(CL[cell]))] * rng.uniform(.82, 1.18)
                x, y = p[0] + q.x, p[1] + q.y
                if abs(x - cx) < .47 - sz * .28 and abs(y - cy) < .47 - sz * .28: put(vs[k[rng.integers(len(k))]][rng.integers(6)], x, y, .16 + rng.uniform(0, .25), R.to_quaternion(), sz, c)
            if cell < 2 and rng.random() < .8:      # 참나무 꽃이삭
                for _ in range(rng.integers(2, 4)):
                    l = rng.uniform(.10, .19); t = np.linspace(0, 1, 9); x = p[0] + rng.normal(0, .02) + .02 * np.sin(t * 4 + rng.uniform(0, 6)); S.add(np.stack([x, p[1] - t * l, .5 + 0 * t], 1), .0050, (.36, .37, .12), (.42, .40, .15), .3)
        o = bpy.data.objects.new("t", S.mesh("t%d" % cell)); o.color = (1, 1, 1, 1); sc.collection.objects.link(o)
    cam_size, cam_c, top = 2, 1, 3
elif WHAT == "fir":                                 # 전나무 가지 둘, 잣나무 솔 둘
    transparent = True
    for cell in range(4):
        cx, cy = cell % 2 + .5, cell // 2 + .5; S = Strips(); wood_ = np.array([.105, .072, .046])
        if cell < 2:
            def spray(p, a, l, w, dep):
                n = max(8, int(l / .0075)); t = np.linspace(0, 1, n); h = a + rng.normal(0, .12) * t; q = np.stack([p[0] + np.cumsum(np.cos(h)) * l / n, p[1] + np.cumsum(np.sin(h)) * l / n, np.full(n, p[2])], 1); S.add(q, w, wood_, wood_ * 1.2, .5); new = rng.random() < .8
                for j in range(1, n):
                    for sd in (-1, 1, rng.choice([-1, 1])):
                        tip = t[j] > .74 and new; aa = h[j] + sd * rng.uniform(.75, 1.25) * (1 - .4 * t[j]); ln = rng.uniform(.036, .056) * (1 - .25 * t[j]); g = rng.uniform(.65, 1.2); c = np.array([.024, .052, .026]) * g if not tip else np.array([.120, .190, .050]) * g
                        S.add(q[j] + np.array([0, 0, .02 * rng.random()]) + np.linspace(0, 1, 4)[:, None] * np.array([math.cos(aa) * ln, math.sin(aa) * ln, .008]), .0034, c, c * 1.5, .55)
                if dep:
                    for j in range(int(n * .16), int(n * .92), max(1, n // 7)):
                        for sd in (-1, 1): spray(q[j], h[j] + sd * rng.uniform(.75, .95), l * (.62 - .42 * t[j]) * rng.uniform(.8, 1.05), w * .6, dep - 1)
            spray(np.array([cx, cy - .46, .1]), math.pi / 2, .88, .0075, 1)
        else:
            tw = [(np.array([cx, cy - .46, .1]), math.pi / 2, .52)] + [(np.array([cx, cy - .46 + h, .1]), math.pi / 2 + sd * rng.uniform(.55, .8), rng.uniform(.30, .38)) for h, sd in ((.12, 1), (.20, -1), (.30, 1), (.36, -1))]
            for p, a, l in tw:
                tip = p + np.array([math.cos(a) * l, math.sin(a) * l, 0]); S.add(np.linspace(p, tip, 6), .0075, wood_, wood_ * 1.3, .3)
                for i in range(260):
                    t = rng.uniform(.30, 1.03); q = p + (tip - p) * t + np.array([0, 0, rng.uniform(-.05, .1)]); aa = a + rng.normal(0, .55) + rng.choice([-1, 1]) * .35 * (1.1 - t); ln = rng.uniform(.10, .17); g = rng.uniform(.65, 1.25); c = np.array([.030, .064, .036]) * g; m = np.linspace(0, 1, 5); S.add(q + np.stack([np.cos(aa) * ln * m, np.sin(aa) * ln * m - .020 * m ** 2, .02 * m], 1), .0019, c, np.array([.080, .135, .078]) * g, .7)
        o = bpy.data.objects.new("t", S.mesh("t%d" % cell)); o.color = (1, 1, 1, 1); sc.collection.objects.link(o)
    cam_size, cam_c, top = 2, 1, 3
elif WHAT == "bloom":                               # 꽃 4x4. 위 줄부터: 진달래 / 벚꽃, 생강, 조팝 / 제비꽃, 양지꽃, 얼레지, 할미꽃 / 개별꽃, 고사리, 심장 잎, 얼레지 잎
    transparent = True; I3 = np.eye(3); S = Strips(); br = np.array([.130, .095, .070]); gr = np.array([.150, .230, .060])
    def flower(n, pet, open_, seed, extra=None):
        r = np.random.default_rng(seed); parts = []
        for i in range(n): parts.append((pet(i, r), rot("Z", i * 2 * math.pi / n + r.normal(0, .06)) @ rot("Y", -open_ + r.normal(0, .06)), (0, 0, 0), 1))
        if extra: parts += extra(r)
        return parts
    def thread(p, w, c0, c1, taper=0.): q = Strips(); q.add(p, w, c0, c1, taper, side=np.array([0, 0, 1.]) if np.ptp(np.asarray(p)[:, 2]) < 1e-6 else np.array([.3, 1, .2])); return np.array(q.V), q.F, np.array(q.C)
    def dot_(p, s, c): v, f, cc = pebble_mesh(3, 0); return (v, f, np.ones_like(cc) * np.asarray(c)), I3, p, s
    PK, PK2, DK = np.array([.660, .170, .420]), np.array([.780, .360, .590]), np.array([.420, .055, .200])
    def azalea(seed, op=.62):
        def st(r): return [(thread(np.stack([np.linspace(0, .30, 7) * math.cos(a) * .55, np.linspace(0, .30, 7) * math.sin(a) * .55, .10 + .42 * np.linspace(0, 1, 7) - .10 * np.linspace(0, 1, 7) ** 2], 1), .006, PK2, PK, 0), I3, (0, 0, 0), 1) for a in r.uniform(0, 6.28, 8)] + [dot_((math.cos(a) * .17, math.sin(a) * .17, .43), .016, (.16, .05, .10)) for a in r.uniform(0, 6.28, 8)]
        return join("z", flower(5, lambda i, r: petal(.50, .205, PK * .95, PK2 * r.uniform(.9, 1.06), 1.15, .20, -.10, .0, .22, .12, seed * 7 + i, spots=.45 if i == 0 else 0), op, seed, st))
    def cherry(seed): return join("c", flower(5, lambda i, r: petal(.46, .185, np.array([.80, .52, .60]), np.array([.93, .80, .84]) * r.uniform(.95, 1.03), 1.1, .16, -.02, .22, .06, .05, seed * 7 + i), .35, seed, lambda r: [(thread(np.stack([np.linspace(0, .2, 4) * math.cos(a), np.linspace(0, .2, 4) * math.sin(a), .02 + .14 * np.linspace(0, 1, 4)], 1), .006, (.85, .6, .65), (.9, .75, .6), 0), I3, (0, 0, 0), 1) for a in r.uniform(0, 6.28, 14)] + [dot_((math.cos(a) * .2, math.sin(a) * .2, .17), .018, (.70, .50, .12)) for a in r.uniform(0, 6.28, 14)]))
    def five(c0, c1, W, notch, seed, op=.25, mid=(.70, .48, .05), n=5, L=.46): return join("f", flower(n, lambda i, r: petal(L, W, c0, np.asarray(c1) * r.uniform(.93, 1.05), 1.1, .15, -.02, notch, .04, .08, seed * 7 + i), op, seed, lambda r: [dot_((*(r.normal(0, .05, 2)), .05), .035, mid) for _ in range(9)]))
    AZ = [mesh("az%d" % i, *azalea(i)) for i in range(4)]; CH = [mesh("ch%d" % i, *cherry(i)) for i in range(4)]; BUD = mesh("bud", *join("b", [(petal(.42, .10, DK, PK * .8, .8, 1.6, .0, 0, 0, 0, 3), rot("X", a), (0, 0, 0), 1) for a in (0, 2.1, 4.2)])); W1 = (1, 1, 1)
    def P(i): return i % 4 + .5, 3 - i // 4 + .5
    def face(tilt, yaw, spin): return (Matrix.Rotation(yaw, 3, "Z") @ Matrix.Rotation(tilt, 3, "Y") @ Matrix.Rotation(spin, 3, "Z")).to_quaternion()
    # 진달래 네 가지
    for i, (n, sz) in enumerate(((1, .92), (3, .56), (6, .50), (7, .46))):
        cx, cy = P(i); b = np.array([cx, cy - .47, 0]); c = np.array([cx, cy, .05]); S.add(np.linspace(b, c, 5), .012, br, br * 1.2, .3)
        for j in range(n):
            a = j * 2.4 + rng.uniform(-.3, .3); d = 0 if n == 1 else .23 * math.sqrt((j + .4) / n) * 1.35; x, y = cx + math.cos(a) * d, cy + math.sin(a) * d * .95 + .02; put(AZ[j % 4], x, y, .3 + .05 * j, face(rng.uniform(.15, .75) if n > 1 else .12, a, rng.uniform(0, 6)), sz * rng.uniform(.88, 1.08), np.ones(3) * rng.uniform(.88, 1.08))
        if n > 1:
            for j in range(3): a = rng.uniform(.4, 2.7); q = Matrix.Rotation(a, 3, "Z").to_quaternion(); put(BUD, cx + math.cos(a) * .20, cy + math.sin(a) * .20, .2, q, .42, W1)
    # 벚꽃 둘
    for i in (4, 5):
        cx, cy = P(i); S.add(np.linspace([cx, cy - .47, 0], [cx, cy - .12, 0], 5), .011, br, br * 1.1, .2)
        for j in range(9):
            a = j * 2.4 + rng.uniform(-.2, .2); d = .33 * math.sqrt((j + .3) / 9); x, y = cx + math.cos(a) * d, cy + .02 + math.sin(a) * d; S.add(np.linspace([cx, cy - .14, .1], [x, y, .2], 5), .0055, gr * [1.6, .9, .8], gr * [1.5, .9, .8], 0); put(CH[j % 4], x, y, .35 + .03 * j, face(rng.uniform(.1, .8), a, rng.uniform(0, 6)), .34 * rng.uniform(.88, 1.1), np.ones(3) * rng.uniform(.92, 1.03))
        lf = mesh("cl%d" % i, *leaf_shape("serr", 36, 9, seed=90 + i, curl=.7))
        for a in (.5, 2.5, 1.3): q = Matrix.Rotation(a, 3, "Z") @ Matrix.Rotation(rng.normal(0, .5), 3, "X"); put(lf, cx + math.cos(a) * .27, cy - .12 + math.sin(a) * .22, .28, q.to_quaternion(), .30, (.36, .21, .10))
    # 생강나무: 마른 가지에 노란 방울
    cx, cy = P(6); q = np.stack([cx + .05 * np.sin(np.linspace(0, 3, 9)), np.linspace(cy - .48, cy + .40, 9), np.zeros(9)], 1); S.add(q, .012, br, br * 1.3, .4)
    for j in (1, 3, 5, 6, 8):
        for sd in ((-1, 1) if j < 8 else (0,)):
            o = q[j] + np.array([sd * .075, .02, .05])
            for _ in range(42): d = rng.normal(0, 1, 3); d /= np.linalg.norm(d); e = o + d * rng.uniform(.06, .105); S.add(np.linspace(o, e, 3), .0035, (.55, .52, .08), (.72, .58, .06), 0); (v, f, c), _, _, _ = dot_((0, 0, 0), 1, (.80, .62, .050)); k = len(S.V); S.V += list(v * .014 + e); S.F += [[a + k for a in t] for t in f]; S.C += list(c * rng.uniform(.8, 1.15))
    # 조팝나무: 줄기를 따라 잔꽃
    cx, cy = P(7); TW = [mesh("tw%d" % i, *five((.80, .82, .74), (.90, .90, .86), .19, .0, 20 + i, .22, (.62, .60, .22))) for i in range(3)]; q = np.stack([cx + .10 * np.sin(np.linspace(-.6, 2.4, 13)), np.linspace(cy - .48, cy + .43, 13), np.zeros(13)], 1); S.add(q, .010, br, gr, .5)
    for j in range(1, 13):
        for _ in range(4): d = rng.normal(0, .075, 2); x, y = q[j, 0] + d[0], q[j, 1] + d[1] * .6; put(TW[rng.integers(3)], x, y, .1 + rng.uniform(0, .2), face(rng.uniform(0, .7), rng.uniform(0, 6), rng.uniform(0, 6)), rng.uniform(.125, .165), W1)
        if j % 2: a = rng.choice([.4, 2.7]) + rng.normal(0, .2); put(mesh("jl%d" % j, *leaf_shape("acut", 24, 6, seed=j, curl=.4)), q[j, 0] + math.cos(a) * .10, q[j, 1] + math.sin(a) * .08, .08, Matrix.Rotation(a, 3, "Z").to_quaternion(), .17, (.24, .36, .09))
    # 제비꽃 얼굴: 위 둘, 옆 둘, 아래 하나
    cx, cy = P(8); VI, VD = np.array([.200, .070, .440]), np.array([.300, .130, .560])
    for a, l, w in ((1.95, .40, .155), (1.19, .40, .155), (2.95, .42, .135), (.19, .42, .135), (-1.571, .46, .185)): put(mesh("v%f" % a, *petal(l, w, VI * (.35 if a != -1.571 else 1) + (np.array([.75, .72, .70]) * .4 if a == -1.571 else 0), VD, 1.15, .1, 0, 0, .05, .30, int(a * 10) + 50)), cx, cy + .02, .2 + .01 * a, Matrix.Rotation(a, 3, "Z").to_quaternion(), 1, W1)
    put(mesh("yel", *five((.72, .42, .01), (.90, .62, .02), .185, .10, 31, .18, (.70, .42, .02))), *P(9), .2, face(.1, 0, 0), .98, W1)
    # 얼레지: 고개 숙인 꽃. 꽃잎이 뒤로 말려 올라간다
    cx, cy = P(10); t = np.linspace(0, 1, 10); S.add(np.stack([cx - .22 + .30 * np.sin(t * 1.9), cy - .48 + .74 * t - .10 * np.maximum(t - .75, 0) * 4, 0 * t], 1), .012, (.20, .16, .07), (.30, .17, .12), .2); hx, hy = cx + .075, cy + .185
    for a in (-.95, -.45, .0, .45, .95, 1.35): v, f, c = petal(.52, .075, np.array([.80, .62, .74]) if False else np.array([.36, .10, .26]), np.array([.690, .300, .560]), .85, .3, 0, 0, .05, .15, int(a * 9) + 70, point=1.05); x = v[:, 0] / .52; ang = -1.45 + 3.15 * smooth_(x); r_ = .07 + .16 * np.sin(np.clip(x, 0, 1) * 2.4); v = np.stack([math.sin(a) * (.05 + .30 * x ** 1.2) + v[:, 1] * math.cos(a), -.16 * np.sin(x * 3.0) + .36 * x ** 2, .10 * math.cos(a) + v[:, 1] * math.sin(a)], 1); put(mesh("er%f" % a, v, f, c), hx, hy, .2, Matrix.Identity(3).to_quaternion(), 1, W1)
    (v, f, c), _, _, _ = dot_((0, 0, 0), 1, (.42, .14, .32)); k = len(S.V); S.V += list(v * [.075, .050, .05] + [hx, hy + .01, .42]); S.F += [[b + k for b in q_] for q_ in f]; S.C += list(c)
    for a in (-.08, -.03, .02, .06, .0): S.add(np.stack([hx + a * np.linspace(.3, 1, 4), hy - np.linspace(.05, .27, 4), np.full(4, .5)], 1), .007, (.55, .30, .45), (.55, .30, .45), 0); k = len(S.V); (v, f, c), _, _, _ = dot_((0, 0, 0), 1, (.10, .035, .09)); S.V += list(v * [.012, .034, .012] + [hx + a, hy - .285, .5]); S.F += [[b + k for b in q_] for q_ in f]; S.C += list(c)
    # 할미꽃: 솜털에 싸인 검붉은 종
    cx, cy = P(11); S.add(np.stack([cx - .20 + .27 * np.sin(t * 2.0), cy - .48 + .76 * t - .30 * np.maximum(t - .7, 0) ** 1.2, 0 * t], 1), .020, (.30, .33, .20), (.36, .34, .25), .1); hx, hy = cx + .065, cy + .155
    for a in (-1.1, -.6, -.1, .4, .9, 1.3): v, f, c = petal(.44, .125, np.array([.24, .10, .13]), np.array([.190, .022, .070]), .95, .5, 0, 0, .05, .2, int(a * 9) + 90, point=1.3); x = v[:, 0] / .44; v = np.stack([math.sin(a) * (.04 + .15 * np.sin(np.clip(x, 0, 1) * 2.2)) + v[:, 1] * math.cos(a) * .9, .06 - .42 * x, .15 * math.cos(a) + v[:, 1] * math.sin(a)], 1); put(mesh("pu%f" % a, v, f, c), hx, hy, .2, Matrix.Identity(3).to_quaternion(), 1, W1)
    for _ in range(230): a = rng.uniform(-1, 1); y = rng.uniform(-.28, .10); S.add(np.linspace([hx + a * .15, hy + y, .55], [hx + a * .15 + a * .05 + rng.normal(0, .02), hy + y - rng.uniform(.03, .07), .55], 3), .0013, (.42, .34, .34), (.62, .56, .52), .5)
    for _ in range(16): S.add(np.linspace([hx + rng.normal(0, .05), hy - .28, .3], [hx + rng.normal(0, .07), hy - .39, .3], 3), .008, (.75, .55, .06), (.80, .60, .08), 0)
    put(mesh("wh", *five((.86, .88, .82), (.93, .93, .91), .135, .30, 41, .15, (.36, .06, .10), 5)), *P(12), .2, face(.1, 0, 0), .98, W1)
    # 고사리 잎
    cx, cy = P(13); n = 26; t = np.linspace(0, 1, n); q = np.stack([cx + .02 * np.sin(t * 3), cy - .48 + .95 * t, 0 * t], 1); S.add(q, .009, (.22, .24, .08), (.20, .32, .08), .7)
    for j in range(5, n):
        L = .37 * min(1, max(1.015 - t[j], 0) / .66) ** .9 * (.62 + .38 * smooth_((t[j] - .16) / .2))
        for sd in (-1, 1):
            a = math.pi / 2 - sd * 1.18; m = max(4, int(L / .024)); e = q[j] + np.array([math.cos(a), math.sin(a), 0]) * L; S.add(np.linspace(q[j], e, 4), .0035, (.18, .30, .07), (.20, .34, .08), .4)
            for k in range(m):
                p = q[j] + (e - q[j]) * (k + .6) / m; l = .042 * (1 - .75 * (k / m) ** 1.5) * (L / .36) ** .4
                for s2 in (-1, 1): aa = a + s2 * 1.15; g = rng.uniform(.85, 1.15); S.add(np.linspace(p, p + np.array([math.cos(aa), math.sin(aa), .02]) * l, 4), .0105 * (L / .36) ** .3, np.array([.135, .250, .050]) * g, np.array([.190, .330, .075]) * g, .75)
    # 심장 모양 잎(제비꽃), 얼레지의 얼룩 잎
    cx, cy = P(14); v, f, c = petal(.74, .28, (.115, .205, .045), (.165, .275, .060), .50, .12, 0, 0, .04, .22, 5, 26, 10, point=1.15); v[:, 0] -= .10 * np.exp(-(v[:, 0] / .10) ** 2) * (np.abs(v[:, 1]) > .06); put(mesh("he", v, f, c), cx, cy - .30, .2, Matrix.Rotation(math.pi / 2, 3, "Z").to_quaternion(), 1, W1); S.add(np.linspace([cx, cy - .48, .1], [cx, cy - .28, .1], 3), .014, gr, gr, 0)
    cx, cy = P(15); v, f, c = petal(.92, .19, (.150, .225, .075), (.175, .265, .085), .75, .10, 0, 0, .02, .12, 6, 60, 16, point=1.25); sp = sum(np.sin(v @ rng.normal(0, 28, 3) + rng.uniform(0, 6)) for _ in range(7)); c = np.where((sp > 1.6)[:, None], c * np.array([1.05, .52, .75]), c); put(mesh("el", v, f, c), cx, cy - .46, .2, Matrix.Rotation(math.pi / 2, 3, "Z").to_quaternion(), 1, W1)
    o = bpy.data.objects.new("s", S.mesh("s")); o.color = (1, 1, 1, 1); sc.collection.objects.link(o); cam_size, cam_c, top = 4, 2, 3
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
