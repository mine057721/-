shader_type spatial;
render_mode unshaded, skip_vertex_transform;
// 산바닥. 꼭짓점 색 = (흙, 자갈, 젖음, 이끼)
#include "common.gdshaderinc"

uniform sampler2D litter_a : source_color, repeat_enable, filter_linear_mipmap_anisotropic;
uniform sampler2D litter_n : repeat_enable, filter_linear_mipmap;
uniform sampler2D soil_a : source_color, repeat_enable, filter_linear_mipmap_anisotropic;
uniform sampler2D soil_n : repeat_enable, filter_linear_mipmap;
uniform sampler2D pebble_a : source_color, repeat_enable, filter_linear_mipmap_anisotropic;
uniform sampler2D pebble_n : repeat_enable, filter_linear_mipmap;
uniform sampler2D masks : repeat_enable, filter_linear_mipmap;

varying vec3 wp;
varying vec3 wn;

void vertex() {
	vec4 p = MODEL_MATRIX * vec4(VERTEX, 1.0);
	wp = p.xyz;
	wn = NORMAL;
	VERTEX = (VIEW_MATRIX * p).xyz;
}

vec3 flat_bump(vec3 n, vec2 t) {   // 위에서 내려 입힌 노멀맵 (u=x, v=z)
	return normalize(n + vec3(t.x, 0.0, -t.y));
}

void fragment() {
	vec2 p = wp.xz;
	vec3 m1 = texture(masks, p / 13.0).rgb, m2 = texture(masks, p.yx / 3.7 + 0.31).rgb;

	// 낙엽: 같은 무늬가 되풀이돼 보이지 않게 두 방향으로 깔고 섞는다
	const mat2 R = mat2(vec2(0.78, 0.6258), vec2(-0.6258, 0.78));
	vec2 u1 = p / 1.5, u2 = (R * p) / 1.62 + 0.37;
	vec4 l1 = texture(litter_a, u1), l2 = texture(litter_a, u2);
	float k = smoothstep(-0.12, 0.12, (m1.g - 0.5) * 1.6 + (m2.g - 0.5) * 0.8 + (l2.a - l1.a) * 0.5);
	vec4 c = mix(l1, l2, k);
	vec2 nn = mix(texture(litter_n, u1).xy * 2.0 - 1.0, (texture(litter_n, u2).xy * 2.0 - 1.0), k);
	c.rgb *= vec3(0.80, 0.765, 0.69) * mix(0.72, 1.16, smoothstep(0.2, 0.8, m1.b * 0.6 + m2.g * 0.4));
	c.rgb = mix(c.rgb, c.rgb * vec3(0.86, 0.90, 0.95), smoothstep(0.5, 0.8, m1.g) * 0.7);

	// 흙
	if (COLOR.r > 0.01) {
		vec4 s = texture(soil_a, p / 1.5 + m1.gb * 0.12);
		float a = smoothstep(-0.16, 0.16, COLOR.r * 1.35 - 0.12 - c.a * 0.72 - (m2.b - 0.5) * 0.35);
		c = mix(c, vec4(s.rgb * vec3(0.88, 0.77, 0.63) * mix(0.70, 1.08, m2.g), s.a), a);
		nn = mix(nn, texture(soil_n, p / 1.5 + m1.gb * 0.12).xy * 2.0 - 1.0, a);
	}
	// 자갈
	if (COLOR.g > 0.01) {
		vec4 s = texture(pebble_a, p / 1.35);
		float a = smoothstep(-0.14, 0.14, COLOR.g * 1.3 - 0.45 + (s.a - c.a) * 0.55);
		c = mix(c, vec4(s.rgb * vec3(0.82, 0.76, 0.68), s.a), a);
		nn = mix(nn, texture(pebble_n, p / 1.35).xy * 2.0 - 1.0, a);
	}
	vec3 n = flat_bump(normalize(wn), nn);
	// 깎인 비탈은 옆에서 본 흙으로 덮는다 (위에서 내려 입힌 무늬는 길게 늘어진다)
	float st = smoothstep(0.86, 0.74, wn.y + (m2.b - 0.5) * 0.08);
	if (st > 0.01) {
		vec2 q = (abs(wn.x) > abs(wn.z) ? wp.zy : wp.xy) / 1.5;
		vec4 s = texture(soil_a, q);
		vec2 b = texture(soil_n, q).xy * 2.0 - 1.0;
		c = mix(c, vec4(s.rgb * vec3(0.84, 0.72, 0.58) * mix(0.62, 1.05, m2.g), s.a), st);
		n = normalize(mix(n, normalize(normalize(wn) + (abs(wn.x) > abs(wn.z) ? vec3(0.0, b.y, b.x) : vec3(b.x, b.y, 0.0)) * 0.9), st));
	}
	// 이끼와 물기
	float moss = COLOR.a * smoothstep(0.35, 0.75, m2.b + n.y * 0.25 - 0.1);
	c.rgb = mix(c.rgb, c.rgb * vec3(0.75, 1.05, 0.42), moss * 0.7);
	float wet = COLOR.b;
	c.rgb *= mix(1.0, 0.42, wet);

	vec3 L = light_at(p);
	vec3 v = normalize(CAMERA_POSITION_WORLD - wp);
	vec3 col = lit(c.rgb, n, L.r, L.g);
	if (wet > 0.02) {
		float f = 0.03 + 0.45 * pow(1.0 - max(dot(n, v), 0.0), 5.0);
		vec3 h = normalize(v + g_sun_dir);
		col += wet * (g_fog * f * L.g + g_sun * L.r * pow(max(dot(n, h), 0.0), 60.0) * 0.35);
	}
	ALBEDO = fogged(col, wp, CAMERA_POSITION_WORLD);
}
