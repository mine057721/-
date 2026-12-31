shader_type spatial;
render_mode unshaded, skip_vertex_transform;
// 화강암 바위와 개울돌. 세 방향에서 무늬를 입힌다.
#include "common.gdshaderinc"

uniform sampler2D rock_a : source_color, repeat_enable, filter_linear_mipmap;
uniform sampler2D rock_n : repeat_enable, filter_linear_mipmap;
uniform sampler2D masks : repeat_enable, filter_linear_mipmap;
uniform sampler2D crag_n : repeat_enable, filter_linear_mipmap;
uniform float crag = 0.0;         // 깨져서 거친 정도 (개울돌은 0)
uniform float fade_from = 1000.0;
uniform float fade_to = 1001.0;

varying vec3 wp;
varying vec3 wn;
varying vec3 op;
varying flat vec4 cu;
varying float ao;

void vertex() {
	float k = 1.0 - smoothstep(fade_from, fade_to, distance(CAMERA_POSITION_WORLD, MODEL_MATRIX[3].xyz));
	vec4 p = MODEL_MATRIX * vec4(VERTEX * k, 1.0);
	wp = p.xyz;
	vec3 s = vec3(dot(MODEL_MATRIX[0].xyz, MODEL_MATRIX[0].xyz), dot(MODEL_MATRIX[1].xyz, MODEL_MATRIX[1].xyz), dot(MODEL_MATRIX[2].xyz, MODEL_MATRIX[2].xyz));
	wn = normalize(mat3(MODEL_MATRIX) * (NORMAL / s));
	op = wp - MODEL_MATRIX[3].xyz;
	cu = INSTANCE_CUSTOM;
	ao = COLOR.r;
	VERTEX = (VIEW_MATRIX * p).xyz;
}

void fragment() {
	vec3 n = normalize(wn), w = pow(abs(n), vec3(4.0));
	w /= w.x + w.y + w.z;
	vec3 q = op / 1.7 + cu.x * vec3(3.7, 5.1, 9.3);
	vec3 a = texture(rock_a, q.zy).rgb * w.x + texture(rock_a, q.xz).rgb * w.y + texture(rock_a, q.xy).rgb * w.z;
	vec2 nx = texture(rock_n, q.zy).xy * 2.0 - 1.0, ny = texture(rock_n, q.xz).xy * 2.0 - 1.0, nz = texture(rock_n, q.xy).xy * 2.0 - 1.0;
	n = normalize(n + (vec3(0.0, nx.y, nx.x) * w.x + vec3(ny.x, 0.0, ny.y) * w.y + vec3(nz.x, nz.y, 0.0) * w.z) * 0.8);
	float hollow = 0.72;
	if (crag > 0.0) {
		vec3 c = q * 0.72, cx = texture(crag_n, c.zy).xyz, cy = texture(crag_n, c.xz).xyz, cz = texture(crag_n, c.xy).xyz;
		hollow = mix(0.72, cx.z * w.x + cy.z * w.y + cz.z * w.z, min(crag * 1.6, 1.0));
		cx = cx * 2.0 - 1.0;
		cy = cy * 2.0 - 1.0;
		cz = cz * 2.0 - 1.0;
		n = normalize(n + (vec3(0.0, cx.y, cx.x) * w.x + vec3(cy.x, 0.0, -cy.y) * w.y + vec3(cz.x, cz.y, 0.0) * w.z) * crag);
	}
	vec3 m = texture(masks, q.xz * 0.9).rgb;
	float fine = dot(texture(rock_a, q.xz * 4.3 + q.y).rgb + texture(rock_a, q.zy * 4.3).rgb, vec3(0.1667));
	a *= cu.y * ao * 0.86 * (0.50 + fine * 1.45) * mix(0.34, 1.06, smoothstep(0.10, 0.76, hollow));
	vec3 m2 = texture(masks, q.zy * 2.7 + 0.4).rgb;
	float moss = smoothstep(0.40, 0.95, m.b * 0.6 + m2.g * 0.45 + n.y * 0.28 - 0.20) * (1.0 - cu.z);
	a = mix(a, vec3(0.070, 0.082, 0.034) * (0.6 + m2.b), moss * 0.55);
	a *= vec3(0.94, 0.90, 0.84) * mix(0.78, 1.05, m2.b) * mix(0.55, 1.0, smoothstep(-0.55, 0.15, n.y));   // 아래쪽은 흙이 묻어 어둡다
	float wet = cu.z * smoothstep(0.10, -0.02, op.y - 0.02);
	a *= mix(1.0, 0.45, wet);
	vec3 L = light_at(wp.xz + n.xz * 0.12);
	vec3 col = lit(a, n, min(L.b, mix(L.r, 1.0, 0.55)), L.g * mix(0.45, 1.0, n.y * 0.5 + 0.5));
	vec3 v = normalize(CAMERA_POSITION_WORLD - wp), h = normalize(v + g_sun_dir);
	col += g_sun * L.b * pow(max(dot(n, h), 0.0), mix(12.0, 50.0, wet)) * mix(0.012, 0.25, wet);
	ALBEDO = fogged(col, wp, CAMERA_POSITION_WORLD);
}
