shader_type spatial;
render_mode unshaded, skip_vertex_transform, blend_mix, depth_draw_never;
// 저수지. 물 아래에 뒤집어 둔 카메라가 찍은 화면을 비친 모습으로 쓴다.
// 꼭짓점 색 = (깊이/2.5m, 물가 0.5 를 지나 물속으로)
#include "common.gdshaderinc"

uniform sampler2D water_n : repeat_enable, filter_linear_mipmap;
uniform sampler2D mirror : source_color, repeat_disable, filter_linear;
uniform float has_mirror = 0.0;

varying vec3 wp;

void vertex() {
	vec4 p = MODEL_MATRIX * vec4(VERTEX, 1.0);
	wp = p.xyz;
	VERTEX = (VIEW_MATRIX * p).xyz;
}

void fragment() {
	float t = g_air.w;
	vec2 n1 = texture(water_n, wp.xz / 5.5 + vec2(t * 0.012, t * 0.008)).xy * 2.0 - 1.0;
	vec2 n2 = texture(water_n, wp.zx / 1.9 + vec2(-t * 0.020, t * 0.017)).xy * 2.0 - 1.0;
	float dist = distance(wp, CAMERA_POSITION_WORLD);
	vec2 r = (n1 * 0.65 + n2 * 0.35);
	vec3 v = (CAMERA_POSITION_WORLD - wp) / dist;
	vec3 n = normalize(vec3(r.x, 9.0, r.y));
	float fr = 0.05 + 0.95 * pow(1.0 - max(dot(n, v), 0.0), 3.4);
	vec3 rv = reflect(-v, n);
	// 비친 모습을 찍지 않는 먼 곳에서는: 낮게 비치는 쪽은 건너편 산, 높은 쪽은 하늘
	vec3 sky = mix(g_fog * 0.20 + g_sky * 0.05, mix(air_color(rv), g_sky * 1.1, 0.6), smoothstep(0.34, 0.62, rv.y + r.y * 0.4));
	vec2 su = vec2(1.0 - SCREEN_UV.x, SCREEN_UV.y) + vec2(-r.x, abs(r.y) * 1.5) * vec2(0.010, 0.022);
	vec3 refl = mix(sky, texture(mirror, su).rgb * 2.0, has_mirror);
	float deep = COLOR.r;
	vec3 L = light_far_at(wp.xz);
	vec3 body = mix(vec3(0.060, 0.058, 0.032), vec3(0.012, 0.020, 0.017), smoothstep(0.0, 0.5, deep)) * (g_sky * 0.9 + g_sun * L.r * 0.5);
	vec3 h = normalize(v + g_sun_dir);
	vec3 col = mix(body, refl, fr);
	col += g_sun * L.r * pow(max(dot(normalize(vec3(r.x, 4.0, r.y)), h), 0.0), 300.0) * 1.1;
	ALBEDO = fogged(col, wp, CAMERA_POSITION_WORLD);
	ALPHA = clamp(mix(0.35, 1.0, smoothstep(0.02, 0.30, deep)) + fr, 0.0, 1.0) * smoothstep(0.50, 0.62, COLOR.g);
}
