shader_type spatial;
render_mode unshaded, skip_vertex_transform;
// 먼 산비탈. 가까운 비탈은 나무 사이로 보이는 땅의 색(map_g)을 입히고, 멀어지면 위에서 내려다본 숲의 색(map_a)으로 바꾸면서
// 땅을 우듬지 높이까지 들어 올려 숲이 비어 보이지 않게 한다
#include "common.gdshaderinc"

uniform sampler2D map_a : source_color, repeat_disable, filter_linear_mipmap;
uniform sampler2D map_g : source_color, repeat_disable, filter_linear_mipmap;
uniform sampler2D masks : repeat_enable, filter_linear_mipmap;
uniform sampler2DArray ground_a : source_color, repeat_enable, filter_linear_mipmap;
uniform float lift_from = 150.0;
uniform float lift_to = 300.0;

varying vec3 wp;
varying vec3 wn;
varying vec2 far;      // 들어 올린 정도, 숲이 빽빽한 정도

void vertex() {
	vec3 p = (MODEL_MATRIX * vec4(VERTEX, 1.0)).xyz;
	vec2 uv = (p.xz - MAP_RECT.xy) / MAP_RECT.zw, e = min(uv, 1.0 - uv);
	float inside = smoothstep(0.0, 0.03, min(e.x, e.y)), tall = mix(7.6, textureLod(map_a, uv, 1.0).a * 20.0, inside);
	float k = smoothstep(lift_from, lift_to, distance(p, CAMERA_POSITION_WORLD));
	p.y += tall * k * 0.92;
	far = vec2(k, inside);
	wp = p;
	wn = NORMAL;
	VERTEX = (VIEW_MATRIX * vec4(p, 1.0)).xyz;
}

// 산줄기 사이의 골: 그물의 삼각형이 커서 못 담는 주름을 그림에서 읽는다. (기울기 xz, 골짜기일수록 1)
vec3 folds(vec2 p, float size, float tall) {
	const vec2 e = vec2(0.012, 0.0);
	vec2 u = p / size;
	vec3 q = vec3(texture(masks, u).g, texture(masks, u + e).g, texture(masks, u + e.yx).g);
	q = abs(q * 2.0 - 1.0) * 1.6;                        // 뾰족한 골과 둥근 등
	return vec3((q.y - q.x) / e.x, (q.z - q.x) / e.x, 0.0) * tall / size + vec3(0.0, 0.0, 1.0 - clamp(q.x * 1.6, 0.0, 1.0));
}

void fragment() {
	vec2 uv = (wp.xz - MAP_RECT.xy) / MAP_RECT.zw;
	vec3 m1 = texture(masks, wp.xz / 90.0).rgb, m2 = texture(masks, wp.zx / 23.0).rgb, m3 = texture(masks, wp.xz / 340.0).rgb;
	float d = distance(wp, CAMERA_POSITION_WORLD);
	// 그림 바깥의 먼 산: 잎나무와 소나무가 얼룩덜룩
	float pine = smoothstep(0.42, 0.62, m3.g * 0.6 + m1.g * 0.4 + (m2.b - 0.5) * 0.25);
	vec3 wild = mix(mix(vec3(0.115, 0.130, 0.048), vec3(0.100, 0.085, 0.062), smoothstep(120.0, 330.0, wp.y + (m1.b - 0.5) * 80.0)), vec3(0.030, 0.045, 0.022), pine * 0.85);
	vec4 t = texture(map_a, uv);
	vec3 a = mix(wild, t.rgb, far.y);
	float wood = mix(1.0, smoothstep(0.05, 0.25, t.a), far.y);
	a *= mix(1.0, 0.62 + 0.76 * m2.b, wood);
	// 멀리서도 산줄기마다 볕 드는 쪽과 그늘진 쪽이 갈린다
	float wide = smoothstep(120.0, 420.0, d) * mix(1.0, wood, far.y);
	vec3 f1 = folds(wp.xz, 1500.0, 46.0), f2 = folds(wp.zx + 311.0, 560.0, 15.0);
	vec3 base = normalize(wn);
	base = normalize(vec3(base.x / max(base.y, 0.25) + (f1.x + f2.y) * wide, 1.0, base.z / max(base.y, 0.25) + (f1.y + f2.x) * wide));
	a = mix(a, a * mix(vec3(1.22, 1.08, 0.92), vec3(0.62, 0.80, 0.62), clamp(f1.z * 0.6 + f2.z * 0.6, 0.0, 1.0)), wide * 0.8);
	float fine = 1.0 - smoothstep(700.0, 3200.0, d);
	vec3 n = normalize(base + vec3((m2.g - 0.5) * 1.7, 0.0, (texture(masks, wp.xz / 17.0).b - 0.5) * 1.7) * wood * fine);
	vec3 b = texture(map_b, uv).rgb;
	float sun = mix(0.9, b.r, far.y), sky = mix(0.85, b.g, far.y);
	vec3 c = lit(a, n, sun * mix(1.0, 0.85, wood), sky * mix(1.0, 0.8, wood));
	float lift = max(far.x, 1.0 - far.y);
	if (lift < 1.0) {                              // 나무 사이의 땅. 자세한 땅(ground.gdshader)과 색과 빛이 같아서 이어지는 자리가 티 나지 않는다
		vec3 g = texture(map_g, uv).rgb * mix(0.72, 1.16, smoothstep(0.2, 0.8, texture(masks, wp.xz / 13.0).b * 0.6 + texture(masks, wp.zx / 3.7 + 0.31).g * 0.4)) / 0.94;
		vec3 leaf = vec3(wp.xz / 1.5, 0.0);
		if (d < 160.0) g *= mix(texture(ground_a, leaf).g / textureLod(ground_a, leaf, 9.0).g, 1.0, smoothstep(60.0, 160.0, d));      // 낙엽 무늬는 밝기만, 평균은 1
		vec3 L = light_map_at(wp.xz);
		c = mix(lit(g, normalize(wn + vec3(m2.g - 0.5, 0.0, m1.b - 0.5) * 0.3), L.r, L.g), c, lift);
	}
	ALBEDO = fogged(c, wp, CAMERA_POSITION_WORLD);
}
