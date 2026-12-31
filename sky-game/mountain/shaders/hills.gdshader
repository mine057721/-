shader_type spatial;
render_mode unshaded, skip_vertex_transform;
// 먼 산. 꼭짓점 색 R = 소나무가 많은 정도
#include "common.gdshaderinc"

uniform sampler2D masks : repeat_enable, filter_linear_mipmap;

varying vec3 wp;
varying vec3 wn;

void vertex() {
	vec4 p = MODEL_MATRIX * vec4(VERTEX, 1.0);
	wp = p.xyz;
	wn = NORMAL;
	VERTEX = (VIEW_MATRIX * p).xyz;
}

void fragment() {
	vec3 m1 = texture(masks, wp.xz / 90.0).rgb, m2 = texture(masks, wp.zx / 23.0).rgb;
	float pine = smoothstep(0.35, 0.65, COLOR.r + (m1.g - 0.5) * 0.9 + (m2.b - 0.5) * 0.4);
	vec3 a = mix(vec3(0.150, 0.118, 0.088), vec3(0.060, 0.066, 0.036), pine * 0.7);
	a *= 0.65 + 0.7 * m2.b;                        // 우듬지의 얼룩
	vec3 n = normalize(normalize(wn) + vec3((m2.g - 0.5) * 1.6, 0.0, (m1.b - 0.5) * 1.6));
	ALBEDO = fogged(lit(a, n, 0.75, 0.8), wp, CAMERA_POSITION_WORLD);
}
