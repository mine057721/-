shader_type spatial;
render_mode unshaded, skip_vertex_transform, cull_disabled, depth_draw_never, blend_mix;
// 멀리 있는 나무: 미리 찍어 둔 그림 한 장. 가까워지면 진짜 나무로, 아주 멀면 나무 떼 그림(clump)으로 바뀐다.
// INSTANCE_CUSTOM = (난수, 밝기, 나무 종류, 잎이 자란 정도. 10 을 더한 것은 늘 그림으로 그리는 나무)
#include "common.gdshaderinc"

uniform sampler2D trees_a : source_color, repeat_disable, filter_linear_mipmap;
uniform sampler2D trees_n : repeat_disable, filter_linear_mipmap;
uniform vec2 size[16];
uniform float near_from = 27.0;    // 이 거리부터 나타나서
uniform float near_to = 34.0;      // 여기서 완전히 보인다
uniform float far_from = 190.0;    // 여기서부터 사라져서
uniform float far_to = 230.0;      // 여기서 없어진다

varying vec3 wp;
varying vec3 right;
varying vec3 fwd;
varying vec3 vis;    // 해, 하늘, 투명도
varying float bright;
varying flat vec4 cell;      // 새잎 칸 xy, 좌우 뒤집기, 잎눈 칸까지의 거리(칸 두 개면 .25, 없으면 0)
varying flat float leaf;
varying flat float pink;

void vertex() {
	vec3 o = MODEL_MATRIX[3].xyz;
	vec3 to = CAMERA_POSITION_WORLD - o;
	float d = length(to);
	float s = length(MODEL_MATRIX[1].xyz);
	int k = int(INSTANCE_CUSTOM.z + 0.5);
	bool always = INSTANCE_CUSTOM.w > 5.0;
	leaf = clamp(INSTANCE_CUSTOM.w - (always ? 10.0 : 0.0), 0.0, 1.0);
	vec2 wh = size[k] * s;
	fwd = normalize(vec3(to.x, 0.0, to.z));
	right = vec3(fwd.z, 0.0, -fwd.x);
	// 나무가 놓인 방향에 맞는 그림(45도 간격, 반대편은 좌우를 뒤집어 쓴다). 잎나무는 90도 간격 두 장에 새잎과 잎눈
	vec3 lx = normalize(MODEL_MATRIX[0].xyz), lz = normalize(MODEL_MATRIX[2].xyz);
	bool two = k < 4 || k == 10 || k == 11;
	float a = atan(-dot(fwd, lx), dot(fwd, lz)), q = two ? mod(floor(a / 1.5707963 + 0.5) + 8.0, 4.0) : mod(floor(a / 0.78539816 + 0.5) + 16.0, 8.0);
	float n = two ? 2.0 : 4.0, flip = q > n - 0.5 ? -1.0 : 1.0;
	float i = float(k) * 4.0 + mod(q, n);
	cell = vec4(mod(i, 8.0) / 8.0, floor(i / 8.0) / 8.0, flip, two ? 0.25 : 0.0);
	float az = k == 15 ? 11.0 : 0.0;                    // 진달래는 조금 더 멀리까지 진짜로 그린다
	float show = max(smoothstep(near_from + az, near_to + az, d), always ? 1.0 : 0.0) * (1.0 - smoothstep(far_from, far_to, d));
	vec2 v = vec2(VERTEX.x, VERTEX.y);            // x -0.5..0.5, y 0..1
	vec3 up = normalize(MODEL_MATRIX[1].xyz);
	vec3 p = o + right * v.x * wh.x + up * v.y * wh.y;
	if (show < 0.01) p = vec3(0.0, -1e5, 0.0);
	wp = p;
	float h = v.y * wh.y;
	vec3 L = light_far_at(shadow_foot(p, h));
	float hi = clamp(h / 9.0, 0.0, 1.0);
	float dense = k == 8 || k == 9 ? 1.0 : 0.0;          // 빽빽한 전나무 숲은 우듬지만 환하고 아래쪽은 어둡다
	vis = vec3(mix(L.b, 1.0, smoothstep(mix(0.35, 0.62, dense), mix(0.9, 1.0, dense), v.y) * 0.65 * hi), mix(L.g, 1.0, smoothstep(mix(0.1, 0.38, dense), mix(0.8, 1.0, dense), v.y) * 0.75), show);
	bright = INSTANCE_CUSTOM.y;
	pink = k == 15 ? 1.0 : 0.0;
	UV = vec2(v.x * flip + 0.5, 1.0 - v.y);
	VERTEX = (VIEW_MATRIX * vec4(p, 1.0)).xyz;
}

void fragment() {
	vec2 uv = clamp(UV, vec2(0.008, 0.004), vec2(0.992, 0.998)) * vec2(0.125, 0.125) + cell.xy;
	vec4 t = texture(trees_a, uv, -0.6 - 0.4 * pink);      // 조금 또렷하게 읽는다. 납작한 진달래는 그냥 두면 옆으로 번져 보인다
	vec3 m = texture(trees_n, uv).rgb;
	if (cell.w > 0.0) {                          // 덜 자란 잎: 잎눈 그림과 섞는다
		vec2 u = uv + vec2(cell.w, 0.0), g = vec2(smoothstep(0.42, 0.95, leaf), 0.0);
		vec4 b = texture(trees_a, u, -0.6);
		float al = mix(b.a, t.a, g.x);
		t = vec4(mix(b.rgb * b.a, t.rgb * t.a, g.x) / max(al, 1e-3), al);
		m = mix(texture(trees_n, u).rgb, m, g.x);
	}
	if (t.a < 0.012) discard;
	m = m * 2.0 - 1.0;
	vec3 n = normalize(right * m.x * cell.z + vec3(0.0, m.y, 0.0) + fwd * max(m.z, 0.05));
	float thin = smoothstep(0.02, 0.10, t.g - t.r * 0.75);      // 잎이 있는 곳은 빛이 비쳐 나온다
	vec3 a = t.rgb * bright * mix(mix(vec3(1.0, 0.96, 0.80), vec3(0.70, 0.80, 0.50), thin), vec3(0.92, 0.76, 0.80), pink);
	vec3 col = lit(a, n, vis.x, vis.y);
	vec3 v = normalize(wp - CAMERA_POSITION_WORLD);
	col += a * (g_sun * vis.x * (0.10 + thin * (0.12 + 0.45 * pow(max(dot(v, g_sun_dir), 0.0), 4.0))) + g_sky * vis.y * 0.22 * thin);
	ALBEDO = fogged(col, wp, CAMERA_POSITION_WORLD);
	ALPHA = min(t.a * 1.15, 1.0) * vis.z;
}
