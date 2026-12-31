shader_type spatial;
render_mode unshaded, skip_vertex_transform, cull_disabled, depth_draw_never, blend_mix;
// 멀리 있는 나무: 미리 찍어 둔 그림 한 장. 가까워지면 진짜 나무로 바뀐다.
// INSTANCE_CUSTOM = (난수, 밝기, 나무 종류 0~6, 길에서의 거리)
#include "common.gdshaderinc"

uniform sampler2D trees_a : source_color, repeat_disable, filter_linear_mipmap;
uniform sampler2D trees_n : repeat_disable, filter_linear_mipmap;
uniform vec2 size[7];
uniform float near_from = 33.0;    // 이 거리부터 나타나서
uniform float near_to = 41.0;      // 여기서 완전히 보인다
uniform float mesh_max_u = 28.0;   // 길에서 이보다 먼 나무는 늘 그림으로 그린다

varying vec3 wp;
varying vec3 right;
varying vec3 fwd;
varying vec3 vis;    // 해, 하늘, 투명도
varying float bright;
varying flat vec4 cell;

void vertex() {
	vec3 o = MODEL_MATRIX[3].xyz;
	vec3 to = CAMERA_POSITION_WORLD - o;
	float d = length(to);
	float s = length(MODEL_MATRIX[1].xyz);
	int k = int(INSTANCE_CUSTOM.z + 0.5);
	vec2 wh = size[k] * s;
	fwd = normalize(vec3(to.x, 0.0, to.z));
	right = vec3(fwd.z, 0.0, -fwd.x);
	// 나무가 놓인 방향에 맞는 그림(45도 간격, 반대편은 좌우를 뒤집어 쓴다)
	vec3 lx = normalize(MODEL_MATRIX[0].xyz), lz = normalize(MODEL_MATRIX[2].xyz);
	float q = mod(floor(atan(-dot(fwd, lx), dot(fwd, lz)) / 0.78539816 + 0.5) + 16.0, 8.0);
	float flip = q > 3.5 ? -1.0 : 1.0;
	float i = float(k) * 4.0 + mod(q, 4.0);
	cell = vec4(mod(i, 8.0) / 8.0, floor(i / 8.0) / 4.0, flip, float(k));
	float show = max(smoothstep(near_from, near_to, d), step(mesh_max_u, INSTANCE_CUSTOM.w));
	vec2 v = vec2(VERTEX.x, VERTEX.y);            // x -0.5..0.5, y 0..1
	vec3 up = normalize(MODEL_MATRIX[1].xyz);
	vec3 p = o + right * v.x * wh.x + up * v.y * wh.y;
	if (show < 0.01) p = vec3(0.0, -1e5, 0.0);
	wp = p;
	float h = v.y * wh.y;
	vec3 L = light_far_at(shadow_foot(p, h));
	vis = vec3(mix(L.b, 1.0, smoothstep(0.35, 0.9, v.y) * 0.65), mix(L.g, 1.0, smoothstep(0.1, 0.8, v.y) * 0.75), show);
	bright = INSTANCE_CUSTOM.y;
	UV = vec2(v.x * flip + 0.5, 1.0 - v.y);
	VERTEX = (VIEW_MATRIX * vec4(p, 1.0)).xyz;
}

void fragment() {
	vec2 uv = clamp(UV, vec2(0.008, 0.004), vec2(0.992, 0.998)) * vec2(0.125, 0.25) + cell.xy;
	vec4 t = texture(trees_a, uv);
	if (t.a < 0.012) discard;
	vec3 m = texture(trees_n, uv).rgb * 2.0 - 1.0;
	vec3 n = normalize(right * m.x * cell.z + vec3(0.0, m.y, 0.0) + fwd * max(m.z, 0.05));
	vec3 a = t.rgb * bright * mix(vec3(1.0), vec3(0.72, 0.70, 0.80), step(3.5, cell.w));
	vec3 col = lit(a, n, vis.x, vis.y);
	col += a * g_sun * vis.x * 0.12;
	ALBEDO = fogged(col, wp, CAMERA_POSITION_WORLD);
	ALPHA = min(t.a * 1.15, 1.0) * vis.z;
}
