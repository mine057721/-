"""그림마다 Godot 가져오기 설정을 정한다: 밉맵을 켜고, 용량을 줄이도록 손실 압축. ground_a, ground_n 은 여덟 겹짜리 그림(4 x 2 로 붙인 것)이다."""
import glob, re, sys, os
Q = {"trees_a": .86, "clumps_a": .86, "needles_a": .86, "leaves_a": .86, "young_a": .86, "bloom_a": .86, "fir_a": .86, "lawn_a": .88, "water_n": .9, "masks": .8, "map_b": .9, "map_a": .88, "map_g": 0, "cliff_n": .93, "crag_n": .90}
LAYERS = {"ground_a": (4, 2), "ground_n": (4, 2)}
if __name__ == "__main__":
    for n, (a, b) in LAYERS.items():
        f = os.path.join(sys.argv[1], n + ".png.import")
        if not os.path.exists(f) or "2d_array_texture" not in open(f).read(): open(f, "w").write(f'[remap]\n\nimporter="2d_array_texture"\ntype="CompressedTexture2DArray"\n\n[deps]\n\nsource_file="res://mountain/tex/{n}.png"\n\n[params]\n\ncompress/mode=1\ncompress/high_quality=false\ncompress/lossy_quality=0.86\ncompress/hdr_compression=1\ncompress/channel_pack=0\nmipmaps/generate=true\nmipmaps/limit=-1\nslices/horizontal={a}\nslices/vertical={b}\n')
    for f in glob.glob(os.path.join(sys.argv[1], "*.import")):
        n = os.path.basename(f).split(".")[0]; s = open(f, encoding="utf-8").read(); q = Q.get(n, .82 if n.endswith("_a") else .86)      # 0 은 손실 없이
        if n in LAYERS: continue
        def put(k, v):
            global s
            s = re.sub(rf"(?m)^{re.escape(k)}=.*$", f"{k}={v}", s)
        put("compress/mode", 1 if q else 0); put("compress/lossy_quality", q or .9); put("mipmaps/generate", "true"); put("compress/normal_map", 2)
        put("process/fix_alpha_border", "false"); put("detect_3d/compress_to", 0); open(f, "w", encoding="utf-8").write(s)
