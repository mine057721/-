// 빽빽한 풀. 풀잎마다의 밝고 어두움은 그림에 들어 있으니, 카드 전체는 땅과 같은 쪽의 빛을 받는다.
// lawn.gdshader 는 또렷한 곳을, lawn_edge.gdshader 는 흐린 가장자리를 그린다
#include "common.gdshaderinc"

uniform sampler2D tex : source_color, repeat_disable, filter_linear_mipmap_anisotropic;
uniform sampler2D masks : repeat_enable, filter_linear_mipmap;
uniform float cut = 0.42;
uniform float fade_from = 1000.0;
uniform float fade_to = 1001.0;
uniform vec3 tint = vec3(0.98, 1.12, 0.92);
uniform float sway = 0.8;
uniform float foot = 0.98;        // 밑동을 또렷하게 그리기 시작하는 진하기. 가장자리를 따로 그리지 않는 먼 풀은 0.5

varying vec3 wp;
varying vec3 wn;
varying vec3 c;
varying vec2 vis;
varying float hh;                 // 땅에서의 높이

void vertex() {
	vec3 up = MODEL_MATRIX[1].xyz, p = (MODEL_MATRIX * vec4(VERTEX, 1.0)).xyz;
	float d = distance(CAMERA_POSITION_WORLD, MODEL_MATRIX[3].xyz) * (0.93 + 0.14 * INSTANCE_CUSTOM.x), k = max(smoothstep(fade_from, fade_to, d), (1.0 - COLOR.a) * smoothstep(7.5, 12.0, d)), h = VERTEX.y * length(up);
	p -= up * (VERTEX.y * k + 0.04 * k);                      // 멀어지면 땅으로 가라앉는다
	float w = sin(g_air.w * 1.1 + p.x * 0.35 + p.z * 0.22) * 0.6 + sin(g_air.w * 2.7 + p.x * 1.9 + p.z * 1.3) * 0.25;
	p.xz += vec2(0.8, 0.45) * w * sway * h * h;
	wp = p;
	hh = h;
	wn = normalize(mat3(MODEL_MATRIX) * NORMAL);
	vec3 m1 = textureLod(masks, p.xz / 13.0, 1.0).rgb, m2 = textureLod(masks, p.zx / 3.7 + 0.31, 1.0).rgb;       // 땅의 풀빛 얼룩과 같은 자리
	c = COLOR.rgb * INSTANCE_CUSTOM.y * mix(vec3(1.13, 0.94, 0.98), vec3(0.92, 1.07, 1.02), smoothstep(0.25, 0.75, m1.g)) * mix(0.84, 1.16, m2.g);
	vis = light_low_at(p.xz).rg * vec2(1.0, mix(0.70, 1.0, clamp(h * 9.0, 0.0, 1.0)));
	VERTEX = (VIEW_MATRIX * vec4(p, 1.0)).xyz;
}

// 풀포기의 밑동. 손가락 두 마디 너비의 포기마다 가운데는 땅에 닿고 양옆은 조금 들려서, 카드의 밑이 한 줄로 잘려 보이지 않는다.
// 0 은 비어 있음, 1 은 풀. 땅에 닿는 데서 부드럽게 옅어진다
float root(vec2 uv) {
	float x = uv.x * 46.0, i = floor(x), r = fract(sin(i * 12.9898) * 43758.5453), f = fract(x) - 0.5 + (r - 0.5) * 0.35;
	float g = abs(fract(uv.x * 171.0 + r) - 0.5);                               // 포기 안의 잔가닥
	return smoothstep(0.0, max(0.012, fwidth(hh) * 1.5), hh + 0.006 - 0.012 * r - f * f * 0.15 - g * 0.014);
}

vec3 shade(vec3 a, vec3 cam) {
	vec3 v = normalize(wp - cam);
	a *= c * tint;
	a *= mix(0.55, 1.0, smoothstep(-0.005, 0.07, hh));                            // 풀뿌리 쪽은 서로 가려서 어둡다
	vec3 col = lit(a, normalize(wn), vis.x, vis.y);
	col += a * g_sun * vis.x * 0.55 * pow(max(dot(v, g_sun_dir), 0.0), 3.0);      // 해를 마주 보면 풀잎이 비친다
	return fogged(col, wp, cam);
}
