shader_type spatial;
render_mode unshaded, skip_vertex_transform;
// 길 양옆 판자와 가운데 통나무 계단
#include "common.gdshaderinc"

uniform sampler2D wood_a : source_color, repeat_enable, filter_linear_mipmap_anisotropic;
uniform sampler2D wood_n : repeat_enable, filter_linear_mipmap;
uniform sampler2D masks : repeat_enable, filter_linear_mipmap;
uniform vec3 tint : source_color = vec3(1.0);
uniform float gray = 0.35;

varying vec3 wp;
varying vec3 wn;

void vertex() {
	vec4 p = MODEL_MATRIX * vec4(VERTEX, 1.0);
	wp = p.xyz;
	wn = NORMAL;
	VERTEX = (VIEW_MATRIX * p).xyz;
}

void fragment() {
	vec3 a = texture(wood_a, UV).rgb;
	vec3 m1 = texture(masks, wp.xz / 5.3).rgb, m2 = texture(masks, wp.xz / 1.3).rgb;
	a = mix(a, vec3(dot(a, vec3(0.33))) * vec3(1.02, 1.0, 0.96), gray) * tint * COLOR.rgb;
	a *= mix(0.62, 1.1, smoothstep(0.25, 0.75, m1.g * 0.6 + m2.b * 0.4));          // 오래 젖고 마른 얼룩
	a = mix(a, a * vec3(0.72, 0.92, 0.50), smoothstep(0.62, 0.90, m1.b) * 0.38);   // 물때와 이끼
	vec3 n = bump(normalize(wn), wp, UV, texture(wood_n, UV).rgb, 0.8);
	vec3 L = light_at(wp.xz);
	vec3 v = normalize(CAMERA_POSITION_WORLD - wp), h = normalize(v + g_sun_dir);
	vec3 col = lit(a, n, L.r, L.g);
	col += g_sun * L.r * 0.035 * pow(max(dot(n, h), 0.0), 14.0);
	ALBEDO = fogged(col, wp, CAMERA_POSITION_WORLD);
}
