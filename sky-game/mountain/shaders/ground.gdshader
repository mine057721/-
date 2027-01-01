shader_type spatial;
render_mode unshaded, skip_vertex_transform;
// 산바닥. 꼭짓점 색 = (흙, 자갈, 젖음, 이끼), UV 와 UV2 = (솔잎, 풀), (암반, 마사토)
#include "common.gdshaderinc"

uniform sampler2DArray ground_a : source_color, repeat_enable, filter_linear_mipmap_anisotropic;   // 0 낙엽 1 흙 2 자갈 3 솔잎 4 풀 5 암반 6 마사토 7 이끼
uniform sampler2DArray ground_n : repeat_enable, filter_linear_mipmap;
uniform sampler2D masks : repeat_enable, filter_linear_mipmap;
uniform sampler2D crag_n : repeat_enable, filter_linear_mipmap_anisotropic;                       // 바위의 금 (R, G 기울기, B 패인 곳)

varying vec3 wp;
varying vec3 wn;
varying vec4 c2;

void vertex() {
	vec4 p = MODEL_MATRIX * vec4(VERTEX, 1.0);
	wp = p.xyz;
	wn = NORMAL;
	c2 = vec4(UV, UV2);
	VERTEX = (VIEW_MATRIX * p).xyz;
}

vec4 col(float i, vec2 uv, vec2 dx, vec2 dy) { return textureGrad(ground_a, vec3(uv, i), dx, dy); }
vec2 nor(float i, vec2 uv, vec2 dx, vec2 dy) { return textureGrad(ground_n, vec3(uv, i), dx, dy).xy * 2.0 - 1.0; }

// 낙엽과 잔돌이 정말 솟아 보이게 한다: 눈길을 따라 조금씩 내려가며 높이 그림(알파)과 처음 만나는 곳을 찾는다. 돌려주는 값은 옆으로 옮길 거리
vec2 relief(vec2 p, vec2 dir, float amp, float ndv, float layer, mat2 M, float pixel) {
	float n = floor(mix(15.0, 5.0, clamp(ndv * 1.6, 0.0, 1.0)));
	float lod = clamp(log2(max(pixel, amp * length(dir) / n * 0.5) * 683.0), 0.0, 6.0);
	float q0 = 1.0, e0 = 0.0, q = 1.0;
	for (float i = 0.0; i <= n; i += 1.0) {
		q = 1.0 - i / n;
		float e = q - textureLod(ground_a, vec3(M * (p + dir * amp * (q - 0.6)), layer), lod).a;
		if (e <= 0.0) {
			q = mix(q0, q, e0 / max(e0 - e, 1e-4));
			break;
		}
		q0 = q;
		e0 = e;
	}
	return dir * amp * (q - 0.6);
}

void fragment() {
	vec2 p = wp.xz, dx = dFdx(p), dy = dFdy(p);
	vec3 v = normalize(CAMERA_POSITION_WORLD - wp), gn = normalize(wn), fn = normalize(cross(dFdx(wp), dFdy(wp)));
	fn *= sign(dot(fn, v));
	float bl = mix(1.5, 1.0, smoothstep(0.03, 0.14, abs(dot(gn, v))));       // 스치듯 보이는 비탈에서 무늬가 길게 끌리지 않게 부드럽게 읽는다
	dx *= bl;
	dy *= bl;
	vec3 m1 = texture(masks, p / 13.0).rgb, m2 = texture(masks, p.yx / 3.7 + 0.31).rgb;
	const mat2 R = mat2(vec2(0.78, 0.6258), vec2(-0.6258, 0.78));
	float mixk = (m1.g - 0.5) * 1.6 + (m2.g - 0.5) * 0.8, pin = smoothstep(0.30, 0.70, c2.x + (m2.b - 0.5) * 0.5);

	// 가까운 땅은 가장 많이 덮은 것 하나의 높이로 솟아 보이게 한다
	float ndv = max(dot(gn, v), 0.0), close = g_relief < 0.5 ? 0.0 : smoothstep(17.0, 8.0, distance(CAMERA_POSITION_WORLD, wp));
	if (close > 0.0) {
		float layer = 0.0, amp = mix(0.036, 0.018, step(0.5, pin));
		mat2 M = mixk > 0.0 ? R * (1.0 / 1.62) : mat2(vec2(1.0 / 1.5, 0.0), vec2(0.0, 1.0 / 1.5));
		vec2 o = vec2(mixk > 0.0 ? 0.37 : 0.0);
		layer = pin > 0.5 ? 3.0 : 0.0;
		amp *= smoothstep(0.55, 0.30, COLOR.r);
		if (COLOR.r > 0.55) {
			layer = 1.0;
			amp = 0.014 * smoothstep(0.55, 0.75, COLOR.r);
		}
		amp *= smoothstep(0.50, 0.25, max(COLOR.g, c2.w));
		if (COLOR.g > 0.5) {
			layer = 2.0;
			amp = 0.030 * smoothstep(0.50, 0.70, COLOR.g);
			M = mat2(vec2(1.0 / 1.35, 0.0), vec2(0.0, 1.0 / 1.35));
			o = vec2(0.0);
		} else if (c2.w > 0.5) {
			layer = 6.0;
			amp = 0.014 * smoothstep(0.50, 0.70, c2.w);
			M = R * (1.0 / 1.62);
			o = vec2(0.37);
		}
		amp *= close * smoothstep(0.50, 0.25, max(c2.y, c2.z)) * smoothstep(0.74, 0.86, gn.y) * smoothstep(0.02, 0.10, ndv);
		if (amp > 0.001) {
			vec2 dir = v.xz / max(ndv, 0.10) - gn.xz, al = normalize(dir);
			p += relief(p + inverse(M) * o, dir, amp, ndv, layer, M, min(length(dx), length(dy)));
			// 솟은 잎은 비스듬히 봐도 덜 눌려 보인다. 그만큼 또렷하게 읽는다
			float s = mix(1.0, clamp(ndv / 0.42, 0.22, 1.0), min(amp / 0.012, 1.0));
			dx -= al * dot(dx, al) * (1.0 - s);
			dy -= al * dot(dy, al) * (1.0 - s);
		}
	}
	vec2 u1 = p / 1.5, d1x = dx / 1.5, d1y = dy / 1.5, u2 = (R * p) / 1.62 + 0.37, d2x = (R * dx) / 1.62, d2y = (R * dy) / 1.62;
	float stain = mix(0.72, 1.16, smoothstep(0.2, 0.8, m1.b * 0.6 + m2.g * 0.4));

	// 바닥은 낙엽이거나 솔잎. 같은 무늬가 되풀이돼 보이지 않게 두 방향으로 깔고 섞는다
	vec4 c = vec4(0.0);
	vec2 nn = vec2(0.0);
	if (pin < 0.99) {
		vec4 l1 = vec4(0.0), l2 = vec4(0.0);                        // 한쪽만 보이는 곳에서는 그쪽만 읽는다
		if (mixk < 0.62) l1 = col(0.0, u1, d1x, d1y);
		if (mixk > -0.62) l2 = col(0.0, u2, d2x, d2y);
		float k = smoothstep(-0.12, 0.12, mixk + (l2.a - l1.a) * 0.5);
		c = mix(l1, l2, k);
		if (k < 0.99) nn += nor(0.0, u1, d1x, d1y) * (1.0 - k);
		if (k > 0.01) nn += nor(0.0, u2, d2x, d2y) * k;
		c.rgb *= vec3(0.80, 0.765, 0.69) * stain;
		c.rgb = mix(c.rgb, c.rgb * vec3(0.86, 0.90, 0.95), smoothstep(0.5, 0.8, m1.g) * 0.7);
	}
	if (pin > 0.01) {
		float k = smoothstep(-0.25, 0.25, mixk);
		vec4 s = mix(col(3.0, u1, d1x, d1y), col(3.0, u2, d2x, d2y), k);
		vec2 b = mix(nor(3.0, u1, d1x, d1y), nor(3.0, u2, d2x, d2y), k);
		s.rgb *= vec3(1.02, 0.92, 0.84) * stain;
		c = pin > 0.99 ? s : mix(c, s, pin);
		nn = mix(nn, b, pin);
	}
	// 풀
	if (c2.y > 0.02) {
		vec4 s = mix(col(4.0, u1, d1x, d1y), col(4.0, u2, d2x, d2y), smoothstep(-0.25, 0.25, mixk));
		float a = smoothstep(-0.16, 0.16, c2.y * 1.3 - 0.48 + (s.a - c.a) * 0.35 + (m2.b - 0.5) * 0.35);
		float under = mix(1.0, mix(0.60, 1.0, smoothstep(12.0, 50.0, distance(CAMERA_POSITION_WORLD, wp))), smoothstep(0.45, 0.8, c2.y));      // 풀을 세워 둔 가까운 땅은 풀뿌리 사이라 어둡다
		c = mix(c, vec4(s.rgb * mix(vec3(0.62, 0.74, 0.36), vec3(0.58, 0.86, 0.34), m1.g) * mix(0.76, 1.02, m2.g) * under, s.a), a);
		nn = mix(nn, nor(4.0, u1, d1x, d1y), a);
	}
	// 흙
	if (COLOR.r > 0.01) {
		float k = smoothstep(-0.16, 0.16, mixk + (m2.r - 0.5) * 0.3);
		vec4 s = vec4(0.0);
		vec2 b = vec2(0.0);
		if (k < 0.99) {
			s += col(1.0, u1, d1x, d1y) * (1.0 - k);
			b += nor(1.0, u1, d1x, d1y) * (1.0 - k);
		}
		if (k > 0.01) {
			s += col(1.0, u2, d2x, d2y) * k;
			b += nor(1.0, u2, d2x, d2y) * k;
		}
		float a = smoothstep(-0.16, 0.16, COLOR.r * 1.35 - 0.12 - c.a * 0.72 - (m2.b - 0.5) * 0.35);
		c = mix(c, vec4(s.rgb * vec3(0.88, 0.77, 0.63) * mix(0.70, 1.08, m2.g), s.a), a);
		nn = mix(nn, b, a);
	}
	// 마사토
	if (c2.w > 0.01) {
		vec4 s = col(6.0, u2, d2x, d2y);
		float a = smoothstep(-0.18, 0.18, c2.w * 1.4 - 0.45 - (c.a - 0.4) * 0.5 - (m2.b - 0.5) * 0.45);
		c = mix(c, vec4(s.rgb * vec3(0.98, 0.90, 0.78) * mix(0.78, 1.08, m2.g), s.a), a);
		nn = mix(nn, nor(6.0, u2, d2x, d2y), a);
	}
	// 자갈
	if (COLOR.g > 0.01) {
		vec2 u = p / 1.35;
		vec4 s = col(2.0, u, dx / 1.35, dy / 1.35);
		float a = smoothstep(-0.14, 0.14, COLOR.g * 1.3 - 0.45 + (s.a - c.a) * 0.55);
		c = mix(c, vec4(s.rgb * vec3(0.82, 0.76, 0.68), s.a), a);
		nn = mix(nn, nor(2.0, u, dx / 1.35, dy / 1.35), a);
	}
	// 드러난 암반
	float slab = 0.0;
	if (c2.z > 0.02) {
		vec2 u = p / 2.3, v = (R * p) / 7.1;
		vec4 s = col(5.0, u, dx / 2.3, dy / 2.3);
		float big = dot(col(5.0, v, (R * dx) / 7.1, (R * dy) / 7.1).rgb, vec3(0.3333));
		slab = smoothstep(-0.10, 0.10, c2.z * 1.25 - 0.55 + (m2.g - 0.5) * 0.5 + (m1.b - 0.5) * 0.3);
		vec3 m3 = texture(masks, p / 29.0 + 0.13).rgb;
		s.rgb *= vec3(0.64, 0.605, 0.55) * (0.38 + big * 1.45) * mix(0.70, 1.05, m2.b) * mix(0.62, 1.06, smoothstep(0.25, 0.70, m3.g * 0.65 + m1.r * 0.35));
		s.rgb = mix(s.rgb, vec3(0.105, 0.110, 0.088) * (0.6 + big), smoothstep(0.56, 0.76, m1.b * 0.55 + m2.r * 0.45) * 0.62);      // 바위옷
		vec3 k1 = textureGrad(crag_n, (R * p) / 4.3 + 0.2, (R * dx) / 4.3, (R * dy) / 4.3).rgb;
		float far_ = smoothstep(30.0, 6.0, distance(CAMERA_POSITION_WORLD, wp));
		s.rgb *= mix(1.0, mix(0.46, 1.06, smoothstep(0.10, 0.60, k1.b)), 0.45 + 0.4 * far_);
		c = mix(c, vec4(s.rgb, 0.6), slab);
		nn = mix(nn, nor(5.0, u, dx / 2.3, dy / 2.3) * 0.8 + (transpose(R) * (k1.rg * 2.0 - 1.0)) * 0.8, slab);
	}
	vec3 n = normalize(gn + vec3(nn.x, 0.0, -nn.y));
	// 깎인 비탈과 계단 앞면은 옆에서 본 무늬로 덮는다 (위에서 내려 입힌 무늬는 길게 늘어진다)
	// 계단 앞면은 둘레의 땅보다 훨씬 가파른 좁은 면이다. 넓게 가파른 비탈은 부드러운 기울기(gn)로만 가린다
	float riser = smoothstep(0.48, 0.30, abs(fn.y)) * smoothstep(0.08, 0.30, gn.y - abs(fn.y)) * smoothstep(0.25, 0.55, max(COLOR.r, UV2.y)) * (1.0 - slab), st = max(smoothstep(0.79, 0.65, wn.y + (m2.b - 0.5) * 0.10), riser);
	if (st > 0.01) {
		vec3 sn = riser > 0.5 ? fn : gn;
		bool ex = abs(sn.x) > abs(sn.z);
		vec2 q = (ex ? wp.zy : wp.xy) * mat2(vec2(0.42, -0.21), vec2(0.21, 0.42)), qx = dFdx(q), qy = dFdy(q);
		float hard = step(0.5, slab) * (1.0 - riser);
		vec4 s = col(mix(1.0, 5.0, hard), q, qx, qy);
		vec2 b = nor(mix(1.0, 5.0, hard), q, qx, qy);
		c = mix(c, vec4(s.rgb * mix(vec3(0.84, 0.72, 0.58), vec3(0.58, 0.55, 0.50), hard) * mix(0.62, 1.05, m2.g) * mix(1.0, 0.72, riser), s.a), st);
		n = normalize(mix(n, normalize(sn + (ex ? vec3(0.0, b.y, b.x) : vec3(b.x, b.y, 0.0)) * 0.55), st));
	}
	// 이끼와 물기
	float moss = COLOR.a * smoothstep(0.35, 0.75, m2.b + n.y * 0.25 - 0.1);
	if (moss > 0.02) {
		vec4 s = col(7.0, u1, d1x, d1y);
		float a = smoothstep(0.30, 0.62, moss + (s.a - c.a) * 0.30);
		c.rgb = mix(c.rgb, c.rgb * vec3(0.75, 1.05, 0.42), moss * 0.6);
		c.rgb = mix(c.rgb, s.rgb * vec3(1.05, 1.0, 0.70) * mix(0.55, 1.0, m1.b), a * 0.85);
		n = normalize(mix(n, normalize(gn + vec3(nor(7.0, u1, d1x, d1y) * vec2(1.0, -1.0), 0.0).xzy), a * 0.85));
	}
	float wet = COLOR.b;
	c.rgb *= mix(1.0, 0.42, wet);

	vec3 L = light_at(p);
	vec3 o = lit(c.rgb, n, L.r, L.g);
	if (wet > 0.02) {
		float f = 0.03 + 0.45 * pow(1.0 - max(dot(n, v), 0.0), 5.0);
		vec3 h = normalize(v + g_sun_dir);
		o += wet * (g_fog * f * L.g + g_sun * L.r * pow(max(dot(n, h), 0.0), 60.0) * 0.35);
	}
	ALBEDO = fogged(o, wp, CAMERA_POSITION_WORLD);
}
