shader_type spatial;
render_mode unshaded, skip_vertex_transform, blend_mix, depth_draw_never, cull_disabled;
// 개울과 샘. 꼭짓점 색 = (흰 물살, 가장자리 투명도, 저수지로 녹아드는 정도, 깊이), UV.y = 물길을 거슬러 잰 거리
#include "common.gdshaderinc"

uniform sampler2D water_n : repeat_enable, filter_linear_mipmap;
uniform sampler2D masks : repeat_enable, filter_linear_mipmap;
uniform float speed = 1.0;

varying vec3 wp;
varying vec3 wn;

void vertex() {
	vec4 p = MODEL_MATRIX * vec4(VERTEX, 1.0);
	wp = p.xyz;
	wn = NORMAL;
	VERTEX = (VIEW_MATRIX * p).xyz;
}

void fragment() {
	float t = g_air.w * speed;
	float fast = COLOR.r;
	vec2 u = vec2(UV.x, UV.y);
	vec2 n1 = texture(water_n, u * vec2(1.6, 0.55) + vec2(0.0, t * 0.22)).xy * 2.0 - 1.0;
	vec2 n2 = texture(water_n, u * vec2(2.9, 1.10) + vec2(0.4, t * 0.41)).xy * 2.0 - 1.0;
	vec3 n = normalize(normalize(wn) + vec3(n1.x + n2.x, 0.0, n1.y + n2.y) * mix(0.16, 0.5, fast));
	vec3 v = normalize(CAMERA_POSITION_WORLD - wp), h = normalize(v + g_sun_dir);
	vec3 L = light_at(wp.xz);
	float fr = 0.05 + 0.95 * pow(1.0 - max(dot(n, v), 0.0), 3.2);
	float f1 = texture(masks, u * vec2(3.1, 0.62) + vec2(0.0, t * 0.62)).b, f2 = texture(masks, u * vec2(5.3, 1.25) + vec2(0.3, t * 1.05)).g;
	float f3 = texture(masks, u * vec2(1.3, 0.33) + vec2(0.7, t * 0.30)).b;
	float foam = smoothstep(0.55, 1.15, f1 * 0.55 + f2 * 0.40 + f3 * 0.25 + fast * 0.55 - 0.22) * smoothstep(0.05, 0.6, fast);
	// 물에 비친 숲: 낮은 쪽은 나무, 높은 쪽은 하늘. 나무줄기 사이로 하늘이 샌다
	vec3 r = reflect(-v, n);
	float tr = texture(masks, vec2(atan(r.x, r.z) * 1.9, r.y * 0.30)).b * 0.6 + texture(masks, vec2(atan(r.x, r.z) * 5.3, r.y * 0.55)).g * 0.4;
	vec3 refl = mix(g_sky * 0.05 + g_fog * 0.05, mix(g_fog, g_sky, 0.45), smoothstep(0.34, 0.64, r.y * 0.55 + tr * 0.62)) * (0.45 + 0.55 * L.g);
	vec3 deep = vec3(0.020, 0.026, 0.020) * (g_sky * L.g + g_sun * L.r * 0.4);
	vec3 col = mix(deep, refl, fr);
	col += g_sun * L.r * pow(max(dot(n, h), 0.0), 220.0) * 3.0;
	vec3 white = vec3(0.50, 0.54, 0.56) * (g_sun * L.r * 0.7 + g_sky * L.g);
	float a = mix(mix(0.30 + 0.42 * COLOR.a, 0.94, fr), 0.86, foam);
	col = mix(col / max(a, 0.05) * mix(0.5, 1.0, a), white, foam);
	ALBEDO = fogged(col, wp, CAMERA_POSITION_WORLD);
	ALPHA = a * smoothstep(0.0, 0.35, COLOR.g) * COLOR.b;
}
