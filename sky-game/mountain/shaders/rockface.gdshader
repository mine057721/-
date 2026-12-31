shader_type spatial;
render_mode unshaded, skip_vertex_transform;
// 동굴과 절벽. 빛은 꼭짓점마다 셈해 둔 것을 쓴다: UV = (해, 하늘), UV2.x = 되튄 빛
// 꼭짓점 색 = (흙바닥, 이끼, 굴 속, 마른 정도)
#include "common.gdshaderinc"

uniform sampler2D rock_a : source_color, repeat_enable, filter_linear_mipmap_anisotropic;
uniform sampler2D rock_n : repeat_enable, filter_linear_mipmap;
uniform sampler2DArray ground_a : source_color, repeat_enable, filter_linear_mipmap_anisotropic;
uniform sampler2DArray ground_n : repeat_enable, filter_linear_mipmap;
uniform sampler2D masks : repeat_enable, filter_linear_mipmap;

varying vec3 wp;
varying vec3 wn;
varying vec3 L;

void vertex() {
	wp = (MODEL_MATRIX * vec4(VERTEX, 1.0)).xyz;
	wn = NORMAL;
	L = vec3(UV, UV2.x);
	VERTEX = (VIEW_MATRIX * vec4(wp, 1.0)).xyz;
}

void fragment() {
	vec3 g = normalize(wn), w = pow(abs(g), vec3(5.0));
	w /= w.x + w.y + w.z;
	vec3 q = wp / 2.1, r = wp.yzx / 9.7;
	vec3 a = texture(rock_a, q.zy).rgb * w.x + texture(rock_a, q.xz).rgb * w.y + texture(rock_a, q.xy).rgb * w.z;
	vec2 nx = texture(rock_n, q.zy).xy * 2.0 - 1.0, ny = texture(rock_n, q.xz).xy * 2.0 - 1.0, nz = texture(rock_n, q.xy).xy * 2.0 - 1.0;
	vec3 n = normalize(g + (vec3(0.0, nx.y, nx.x) * w.x + vec3(ny.x, 0.0, ny.y) * w.y + vec3(nz.x, nz.y, 0.0) * w.z) * 0.9);
	// 큰 얼룩: 세로로 흘러내린 물 자국과 넓은 색 차이
	vec2 al = abs(g.x) > abs(g.z) ? wp.zy : wp.xy;
	vec3 big = texture(masks, vec2(al.x / 11.0, al.y / 26.0)).rgb, run = texture(masks, vec2(al.x / 2.6, al.y / 31.0) + 0.37).rgb, mid = texture(masks, al / 3.3).rgb;
	float fine = dot(texture(rock_a, q.zy * 3.9).rgb * w.x + texture(rock_a, q.xz * 3.9).rgb * w.y + texture(rock_a, q.xy * 3.9).rgb * w.z, vec3(0.3333));
	a *= (0.50 + fine * 1.25) * mix(0.62, 1.16, big.g) * mix(0.80, 1.05, mid.b) * vec3(0.93, 0.89, 0.82);
	a = mix(a, a * vec3(1.18, 0.98, 0.78), smoothstep(0.55, 0.8, big.b) * 0.55);                 // 쇳물이 밴 누런 자리
	float wall = 1.0 - smoothstep(0.35, 0.75, g.y), wet = (1.0 - COLOR.a) * 1.5 * smoothstep(0.35, 0.65, run.g + (mid.g - 0.5) * 0.3) * wall;
	a *= mix(1.0, 0.36, clamp(wet, 0.0, 1.0));
	float lich = smoothstep(0.62, 0.78, mid.g * 0.5 + big.b * 0.5) * (1.0 - COLOR.b);
	a = mix(a, vec3(0.24, 0.27, 0.22) * (0.6 + fine), lich * 0.45);
	float moss = smoothstep(0.35, 0.85, COLOR.g + (mid.b - 0.5) * 0.9 + g.y * 0.25 - 0.2);
	vec2 u = wp.xz / 1.5, ux = dFdx(u), uy = dFdy(u);
	if (moss > 0.02) {
		vec4 s = textureGrad(ground_a, vec3(u, 7.0), ux, uy);
		a = mix(a, mix(a * vec3(0.7, 0.95, 0.42), s.rgb * vec3(1.0, 0.95, 0.68), 0.6), moss * 0.85);
	}
	if (COLOR.r > 0.02) {                          // 굴 바닥: 흙과 마른 부스러기
		vec4 s = textureGrad(ground_a, vec3(u, 6.0), ux, uy);
		vec2 b = textureGrad(ground_n, vec3(u, 6.0), ux, uy).xy * 2.0 - 1.0;
		float k = smoothstep(0.25, 0.55, COLOR.r + (mid.b - 0.5) * 0.35);
		a = mix(a, s.rgb * vec3(0.66, 0.60, 0.52) * mix(0.75, 1.05, mid.g), k);
		n = normalize(mix(n, normalize(g + vec3(b.x, 0.0, -b.y)), k));
	}
	vec3 col = lit(a, n, L.x, L.y) + a * (g_sky * 0.35 + g_sun * 0.10) * L.z * (0.6 + 0.4 * dot(n, g));
	col *= mix(1.0, 0.80, COLOR.b);
	vec3 v = normalize(CAMERA_POSITION_WORLD - wp), h = normalize(v + g_sun_dir);
	col += g_sun * L.x * pow(max(dot(n, h), 0.0), mix(12.0, 46.0, clamp(wet, 0.0, 1.0))) * mix(0.012, 0.16, clamp(wet, 0.0, 1.0));
	ALBEDO = fogged(col, wp, CAMERA_POSITION_WORLD);
}
