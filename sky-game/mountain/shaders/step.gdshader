shader_type spatial;
render_mode unshaded, skip_vertex_transform;
// 돌 계단과 징검돌, 밧줄, 드러난 뿌리: 자리에 박아 둔 것들. 꼭짓점 색 = (밝기 rgb, 돌마다 다른 난수)
#include "common.gdshaderinc"

uniform int kind = 0;             // 0 돌, 1 밧줄, 2 뿌리
uniform sampler2D rock_a : source_color, repeat_enable, filter_linear_mipmap_anisotropic;
uniform sampler2D rock_n : repeat_enable, filter_linear_mipmap;
uniform sampler2D oak_a : source_color, repeat_enable, filter_linear_mipmap;
uniform sampler2D oak_n : repeat_enable, filter_linear_mipmap;
uniform sampler2D masks : repeat_enable, filter_linear_mipmap;
uniform sampler2D crag_n : repeat_enable, filter_linear_mipmap;

varying vec3 wp;
varying vec3 wn;

void vertex() {
	wp = (MODEL_MATRIX * vec4(VERTEX, 1.0)).xyz;
	wn = NORMAL;
	VERTEX = (VIEW_MATRIX * vec4(wp, 1.0)).xyz;
}

void fragment() {
	vec3 g = normalize(wn), n = g, a;
	vec3 m = texture(masks, wp.xz / 1.7).rgb;
	float gloss = 0.012;
	if (kind == 0) {
		vec3 w = pow(abs(g), vec3(5.0));
		w /= w.x + w.y + w.z;
		vec3 q = wp / 1.5 + COLOR.a * vec3(3.7, 5.1, 9.3);
		a = texture(rock_a, q.zy).rgb * w.x + texture(rock_a, q.xz).rgb * w.y + texture(rock_a, q.xy).rgb * w.z;
		vec2 nx = texture(rock_n, q.zy).xy * 2.0 - 1.0, ny = texture(rock_n, q.xz).xy * 2.0 - 1.0, nz = texture(rock_n, q.xy).xy * 2.0 - 1.0;
		n = normalize(g + (vec3(0.0, nx.y, nx.x) * w.x + vec3(ny.x, 0.0, ny.y) * w.y + vec3(nz.x, nz.y, 0.0) * w.z) * 0.7);
		// 깨진 결과 금
		vec3 c = q * 0.80, cx = texture(crag_n, c.zy).xyz, cy = texture(crag_n, c.xz).xyz, cz = texture(crag_n, c.xy).xyz;
		float hollow = cx.z * w.x + cy.z * w.y + cz.z * w.z;
		cx = cx * 2.0 - 1.0;
		cy = cy * 2.0 - 1.0;
		cz = cz * 2.0 - 1.0;
		n = normalize(n + (vec3(0.0, cx.y, cx.x) * w.x + vec3(cy.x, 0.0, -cy.y) * w.y + vec3(cz.x, cz.y, 0.0) * w.z) * 0.6);
		float fine = dot(texture(rock_a, q.xz * 4.1 + q.y).rgb + texture(rock_a, q.xy * 4.1).rgb, vec3(0.1667));
		a *= COLOR.rgb * 0.86 * (0.50 + fine * 1.35) * mix(0.50, 1.06, smoothstep(0.10, 0.70, hollow)) * mix(vec3(0.72, 0.66, 0.58), vec3(0.97, 0.93, 0.86), smoothstep(0.1, 0.8, g.y + (m.b - 0.5) * 0.5)) * mix(0.75, 1.08, m.g);
		a = mix(a, vec3(0.070, 0.088, 0.034) * (0.6 + m.b), smoothstep(0.55, 0.80, m.b * 0.7 + m.g * 0.4) * 0.45);
	} else if (kind == 1) {
		float k = sin((UV.y * 1.0 + UV.x * 2.0) * 25.13) * 0.5 + 0.5;             // 꼬인 결
		a = mix(vec3(0.10, 0.085, 0.060), vec3(0.34, 0.29, 0.21), k) * COLOR.rgb;
		gloss = 0.0;
	} else {
		a = texture(oak_a, UV * vec2(1.0, 1.3)).rgb * COLOR.rgb;
		n = bump(g, wp, UV, texture(oak_n, UV * vec2(1.0, 1.3)).rgb, 0.7);
		a *= mix(vec3(0.62, 0.52, 0.42), vec3(1.05, 0.95, 0.84), smoothstep(0.0, 0.9, g.y)) * mix(0.8, 1.1, m.g);       // 사람 발에 닳은 위쪽이 밝다
	}
	vec3 L = light_at(wp.xz + g.xz * 0.04);
	vec3 v = normalize(CAMERA_POSITION_WORLD - wp), h = normalize(v + g_sun_dir);
	vec3 col = lit(a, n, L.r, L.g * mix(0.5, 1.0, clamp(g.y * 0.7 + 0.5, 0.0, 1.0)));
	col += g_sun * L.r * pow(max(dot(n, h), 0.0), 16.0) * gloss;
	ALBEDO = fogged(col, wp, CAMERA_POSITION_WORLD);
}
