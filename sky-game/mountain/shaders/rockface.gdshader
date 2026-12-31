shader_type spatial;
render_mode unshaded, skip_vertex_transform;
// 동굴과 절벽. 빛은 꼭짓점마다 셈해 둔 것을 쓴다: UV = (해, 하늘), UV2.x = 되튄 빛
// 꼭짓점 색 = (흙바닥, 이끼, 굴 속, 마른 정도)
// CUSTOM0 = 절벽만의 요철 그림(cliff_n)에서의 자리 x, y 와 절벽이 바라보는 쪽의 각도. 동굴은 x 가 음수다
#include "common.gdshaderinc"

uniform sampler2D rock_a : source_color, repeat_enable, filter_linear_mipmap_anisotropic;
uniform sampler2D crag_n : repeat_enable, filter_linear_mipmap_anisotropic;
uniform sampler2D cliff_n : repeat_disable, filter_linear_mipmap_anisotropic;
uniform sampler2DArray ground_a : source_color, repeat_enable, filter_linear_mipmap_anisotropic;
uniform sampler2DArray ground_n : repeat_enable, filter_linear_mipmap;
uniform sampler2D masks : repeat_enable, filter_linear_mipmap;

varying vec3 wp;
varying vec3 wn;
varying vec3 L;
varying vec3 at;

void vertex() {
	wp = (MODEL_MATRIX * vec4(VERTEX, 1.0)).xyz;
	wn = NORMAL;
	L = vec3(UV, UV2.x);
	at = CUSTOM0.xyz;
	VERTEX = (VIEW_MATRIX * vec4(wp, 1.0)).xyz;
}

void fragment() {
	vec3 g = normalize(wn);
	vec4 m = texture(cliff_n, max(at.xy, vec2(0.0)));
	float on = at.x < -0.5 ? 0.0 : smoothstep(0.004, 0.02, at.y);
	{                                              // 절벽: 갈라진 금과 벗겨진 켜
		vec2 k = m.rg * 2.0 - 1.0;
		vec3 o = vec3(sin(at.z), 0.0, cos(at.z));
		g = normalize(mix(g, normalize(vec3(o.z, 0.0, -o.x) * k.x + vec3(0.0, k.y, 0.0) + o * sqrt(max(1.0 - dot(k, k), 0.02))), on));
	}
	float hollow = mix(0.72, m.b, on), wet = (1.0 - m.a) * on;
	vec3 w = pow(abs(g), vec3(5.0));
	w /= w.x + w.y + w.z;
	vec3 q = wp / 2.1, c = wp / 3.0;
	vec3 a = texture(rock_a, q.zy).rgb * w.x + texture(rock_a, q.xz).rgb * w.y + texture(rock_a, q.xy).rgb * w.z;
	vec3 cx = texture(crag_n, c.zy).xyz, cy = texture(crag_n, c.xz).xyz, cz = texture(crag_n, c.xy).xyz;
	hollow += (cx.z * w.x + cy.z * w.y + cz.z * w.z - 0.72) * mix(0.62, 0.50, on);
	cx = cx * 2.0 - 1.0;
	cy = cy * 2.0 - 1.0;
	cz = cz * 2.0 - 1.0;
	vec3 n = normalize(g + (vec3(0.0, cx.y, cx.x) * w.x + vec3(cy.x, 0.0, -cy.y) * w.y + vec3(cz.x, cz.y, 0.0) * w.z) * mix(0.60, 0.48, on));
	// 큰 얼룩: 넓은 색 차이와 쇳물
	vec2 al = abs(g.x) > abs(g.z) ? wp.zy : wp.xy;
	vec3 big = texture(masks, vec2(al.x / 13.0, al.y / 24.0)).rgb, mid = texture(masks, al / 3.3).rgb;
	float fine = dot(texture(rock_a, q.zy * 3.9).rgb * w.x + texture(rock_a, q.xz * 3.9).rgb * w.y + texture(rock_a, q.xy * 3.9).rgb * w.z, vec3(0.3333));
	a *= (0.50 + fine * 1.25) * mix(0.66, 1.12, big.g) * mix(0.82, 1.05, mid.b) * vec3(0.90, 0.865, 0.805);
	a = mix(a, a * vec3(1.20, 0.97, 0.74), smoothstep(0.50, 0.8, big.b) * 0.6);
	a *= mix(0.30, 1.10, smoothstep(0.10, 0.82, hollow));                                        // 금과 옴폭한 곳에는 때가 낀다
	float lich = smoothstep(0.60, 0.76, mid.g * 0.5 + big.b * 0.5) * (1.0 - COLOR.b);
	a = mix(a, vec3(0.21, 0.235, 0.18) * (0.6 + fine), lich * 0.5);
	wet *= 0.75 + 0.5 * mid.g;
	a *= mix(vec3(1.0), vec3(0.235, 0.24, 0.235), clamp(wet, 0.0, 1.0));                           // 물이 흘러내린 검은 자국
	vec2 u = wp.xz / 1.5, ux = dFdx(u), uy = dFdy(u);
	float shelf = on * smoothstep(0.42, 0.74, g.y) * smoothstep(0.25, 0.60, mid.g * 0.6 + big.r * 0.2 + 0.25);
	float moss = max(smoothstep(0.35, 0.85, COLOR.g + (mid.b - 0.5) * 0.9 + g.y * 0.25 - 0.2), shelf);
	if (moss > 0.02) {                             // 턱에 쌓인 흙과 풀, 이끼
		vec4 s = textureGrad(ground_a, vec3(u, 7.0), ux, uy), d = textureGrad(ground_a, vec3(u, 4.0), ux, uy);
		vec3 k = mix(s.rgb * vec3(0.92, 0.78, 0.62), d.rgb * vec3(0.80, 0.86, 0.52), smoothstep(0.35, 0.65, mid.r * 0.4 + big.g * 0.6)) * mix(0.55, 1.0, fine * 1.6);
		a = mix(a, mix(a * vec3(0.60, 0.68, 0.40), k, 0.62), moss * 0.85);
	}
	if (COLOR.r > 0.02) {                          // 굴 바닥: 흙과 마른 부스러기
		vec4 s = textureGrad(ground_a, vec3(u, 6.0), ux, uy);
		vec2 b = textureGrad(ground_n, vec3(u, 6.0), ux, uy).xy * 2.0 - 1.0;
		float k = smoothstep(0.25, 0.55, COLOR.r + (mid.b - 0.5) * 0.35);
		a = mix(a, s.rgb * vec3(1.18, 1.06, 0.90) * mix(0.75, 1.05, mid.g), k);
		n = normalize(mix(n, normalize(g + vec3(b.x, 0.0, -b.y)), k));
	}
	float open = mix(0.55, 1.0, smoothstep(0.05, 0.75, hollow));
	vec3 back = at.x < -0.5 ? vec3(L.z * (2.2 + 2.0 * COLOR.r) + 0.05 + 0.03 * COLOR.r) : vec3(L.z);                                  // 굴 속은 벽끼리 되튄 빛이 여러 번 돈다
	vec3 col = lit(a, n, L.x, L.y * open) + a * (g_sky * 0.35 + g_sun * 0.10) * back * open * (0.6 + 0.4 * dot(n, g));
	vec3 v = normalize(CAMERA_POSITION_WORLD - wp), h = normalize(v + g_sun_dir);
	col += g_sun * L.x * pow(max(dot(n, h), 0.0), mix(12.0, 40.0, clamp(wet, 0.0, 1.0))) * mix(0.012, 0.07, clamp(wet, 0.0, 1.0));
	ALBEDO = fogged(col, wp, CAMERA_POSITION_WORLD);
}
