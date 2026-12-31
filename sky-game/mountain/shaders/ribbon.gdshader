shader_type spatial;
render_mode unshaded, skip_vertex_transform, cull_disabled;
// 잔가지와 마른 풀. 띠 한 장을 늘 카메라 쪽으로 돌리고 둥근 막대처럼 빛을 받게 한다.
// NORMAL = 뻗은 방향, UV2 = (굵기 +-, 가지마다 다른 난수)
#include "common.gdshaderinc"

uniform float thick = 0.0;        // 잔가지를 조금 굵게
uniform float min_px = 0.85;      // 이보다 가늘어지면 굵기는 지키고 개수를 줄인다
uniform float fade_from = 1000.0;
uniform float fade_to = 1001.0;
uniform float sway = 0.0;
uniform float soft = 0.0;         // 풀잎처럼 빛이 비쳐 나오는 정도
uniform float ground = 0.0;       // 1 이면 땅에 붙은 풀: 땅 그늘을 그대로 읽는다

varying vec3 wp;
varying vec3 ax;
varying vec3 c;
varying vec2 vis;
varying float side;

void vertex() {
	vec3 p = (MODEL_MATRIX * vec4(VERTEX, 1.0)).xyz;
	float s = length(MODEL_MATRIX[1].xyz);
	float h = VERTEX.y * s;
	vec3 t = normalize(mat3(MODEL_MATRIX) * NORMAL);
	if (sway > 0.0) {
		float w = sin(g_air.w * 1.3 + p.x * 0.7 + p.z * 0.5) * 0.6 + sin(g_air.w * 3.1 + p.x * 2.3 + UV2.y * 6.0) * 0.4;
		p.xz += vec2(0.8, 0.45) * w * sway * h * h;
	}
	vec3 v = CAMERA_POSITION_WORLD - p;
	float d = length(v);
	v /= d;
	float px = d * 2.0 / (PROJECTION_MATRIX[1][1] * VIEWPORT_SIZE.y);
	float r = (abs(UV2.x) + thick) * s, lo = 0.5 * min_px * px, w = max(r, lo);
	float keep = r / w * (1.0 - smoothstep(fade_from, fade_to, d));
	if (UV2.y > keep) w = 0.0;
	side = sign(UV2.x);
	vec3 a = normalize(cross(t, v) + vec3(1e-5));
	p += a * side * w;
	wp = p;
	ax = t;
	c = COLOR.rgb * INSTANCE_CUSTOM.y;
	if (ground > 0.5) {
		vec3 L = light_low_at(INSTANCE_CUSTOM.z > 0.5 ? MODEL_MATRIX[3].xz + vec2(0.0, 0.3) : p.xz);
		vis = vec2(L.r, L.g * mix(0.45, 1.0, clamp(h * 4.0, 0.0, 1.0)));
	} else {
		vec3 L = light_far_at(shadow_foot(p, h));
		vis = vec2(mix(L.b, 1.0, smoothstep(4.0, 11.0, h) * 0.6), mix(L.g, 1.0, smoothstep(1.0, 9.0, h) * 0.7));
	}
	VERTEX = (VIEW_MATRIX * vec4(p, 1.0)).xyz;
}

void fragment() {
	vec3 v = normalize(CAMERA_POSITION_WORLD - wp), t = normalize(ax);
	vec3 a = normalize(cross(t, v)), f = cross(a, t);
	float x = clamp(side, -1.0, 1.0);
	vec3 n = normalize(a * x + f * sqrt(max(1.0 - x * x, 0.02)));
	vec3 col = lit(c, mix(n, normalize(n + vec3(0.0, 1.2, 0.0)), soft), vis.x, vis.y);
	col += c * g_sun * vis.x * soft * (0.25 + 0.5 * pow(max(dot(-v, g_sun_dir), 0.0), 3.0));
	ALBEDO = fogged(col, wp, CAMERA_POSITION_WORLD);
}
