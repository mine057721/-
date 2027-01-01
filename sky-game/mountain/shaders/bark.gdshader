shader_type spatial;
render_mode unshaded, skip_vertex_transform;
// 나무줄기와 굵은 가지
#include "common.gdshaderinc"

uniform sampler2D bark_a : source_color, repeat_enable, filter_linear_mipmap_anisotropic;
uniform sampler2D bark_n : repeat_enable, filter_linear_mipmap;
uniform sampler2D masks : repeat_enable, filter_linear_mipmap;
uniform float pine = 0.0;
uniform float stretch = 0.5;
uniform vec3 tint = vec3(1.0);    // 나무마다 다른 껍질 빛깔

varying vec3 wp;
varying vec3 wn;
varying flat vec4 cu;
varying float hh;

void vertex() {
	vec4 p = MODEL_MATRIX * vec4(VERTEX, 1.0);
	wp = p.xyz;
	wn = normalize(mat3(MODEL_MATRIX) * NORMAL);
	hh = VERTEX.y * length(MODEL_MATRIX[1].xyz);
	cu = INSTANCE_CUSTOM;
	VERTEX = (VIEW_MATRIX * p).xyz;
}

void fragment() {
	vec2 uv = vec2(UV.x, -UV.y * mix(1.0, stretch, 1.0 - pine)) + cu.x * vec2(3.1, 7.7);
	vec3 a = texture(bark_a, uv).rgb;
	float fine = dot(texture(bark_a, uv.yx * 3.7 + 0.2).rgb, vec3(0.333));      // 가까이서 볼 때의 잔결
	a *= mix(1.0, 0.55 + fine * 3.2, 0.45 * COLOR.a);
	vec3 m = texture(masks, vec2(UV.x * 0.5, UV.y * 0.35) + cu.x * 5.0).rgb;
	float up = pine * smoothstep(1.6, 6.0, hh + (m.g - 0.5) * 2.0);
	a *= mix(vec3(1.0), vec3(1.75, 1.02, 0.66), up);
	a = mix(a * COLOR.rgb, vec3(0.185, 0.158, 0.132), (1.0 - pine) * (1.0 - COLOR.a) * 0.6) * cu.y * tint;
	vec3 n = bump(normalize(wn), wp, uv, texture(bark_n, uv).rgb, mix(0.25, 1.0, COLOR.a));
	// 밑동: 해가 안 드는 쪽에 이끼, 흙이 튄 자국
	float low = smoothstep(1.5, 0.0, hh + (m.b - 0.5) * 1.3);
	float shade_side = smoothstep(0.1, -0.7, dot(wn, g_sun_dir));
	a = mix(a, vec3(0.055, 0.075, 0.022) * (0.6 + m.b), low * shade_side * smoothstep(0.35, 0.7, m.g) * 0.75);
	a *= mix(1.0, 0.55, smoothstep(0.35, -0.05, hh));
	// 회색 지의류
	a = mix(a, vec3(0.30, 0.33, 0.28) * cu.y * mix(vec3(1.0), tint, 0.6), (1.0 - pine) * smoothstep(0.66, 0.80, m.b) * 0.40 * COLOR.a);
	vec3 L = light_at(shadow_foot(wp, hh));
	float sky = mix(light_at(wp.xz + wn.xz * 0.35).g, 1.0, smoothstep(1.0, 9.0, hh) * 0.7) * mix(0.55, 1.0, smoothstep(0.0, 0.8, hh));
	vec3 col = lit(a, n, mix(L.b, 1.0, smoothstep(5.0, 11.0, hh) * 0.6), sky);
	ALBEDO = fogged(col, wp, CAMERA_POSITION_WORLD);
}
