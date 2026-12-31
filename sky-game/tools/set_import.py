"""그림마다 Godot 가져오기 설정을 정한다: 밉맵을 켜고, 용량을 줄이도록 손실 압축."""
import glob, re, sys, os
Q = {"light_near": 0, "light_far": 0, "trees_a": .86, "needles_a": .86, "leaves_a": .86, "water_n": .9, "masks": .8}
if __name__ == "__main__":
    for f in glob.glob(os.path.join(sys.argv[1], "*.import")):
        n = os.path.basename(f).split(".")[0]; s = open(f, encoding="utf-8").read(); q = Q.get(n, .82 if n.endswith("_a") else .86)
        def put(k, v):
            global s
            s = re.sub(rf"(?m)^{re.escape(k)}=.*$", f"{k}={v}", s)
        put("compress/mode", 1 if q else 0); put("compress/lossy_quality", q or .9); put("mipmaps/generate", "true"); put("compress/normal_map", 2)
        put("process/fix_alpha_border", "false"); put("detect_3d/compress_to", 0); open(f, "w", encoding="utf-8").write(s)
