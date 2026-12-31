shader_type spatial;
render_mode unshaded, skip_vertex_transform;
// 먼 산비탈. 색과 숲의 높이는 위에서 내려다본 그림(map_a)에서 읽고, 멀어지면 땅을 우듬지 높이까지 들어 올려 숲이 비어 보이지 않게 한다
#include "common.gdshaderinc"

uniform sampler2D map_a : source_color, repeat_disable, filter_linear_mipmap;
uniform sampler2D masks : repeat_enable, filter_linear_mipmap;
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
	a = mix(mix(a, vec3(0.105, 0.075, 0.052), wood * 0.75), a, max(far.x, 0.15));         // 가까우면 나무 사이의 낙엽 바닥
	a *= mix(1.0, 0.62 + 0.76 * m2.b, wood);
	float fine = 1.0 - smoothstep(500.0, 2200.0, d);
	vec3 n = normalize(normalize(wn) + vec3((m2.g - 0.5) * 1.7, 0.0, (texture(masks, wp.xz / 17.0).b - 0.5) * 1.7) * wood * fine);
	vec3 b = texture(map_b, uv).rgb;
	float sun = mix(0.9, b.r, far.y), sky = mix(0.85, b.g, far.y);
	ALBEDO = fogged(lit(a, n, sun * mix(1.0, 0.85, wood), sky * mix(1.0, 0.8, wood)), wp, CAMERA_POSITION_WORLD);
}
