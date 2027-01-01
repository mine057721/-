// 모든 재질이 같이 쓰는 빛과 안개.
// 그늘은 tools/light.py 가 미리 셈해 둔 조각 그림을 읽는다. 걷는 사람 둘레의 조각만 올라와 있고(light_tiles.gd),
// 어느 조각이 어느 층에 있는지는 light_ix 가 알려 준다.
//   R = 해가 닿는 정도   G = 하늘이 보이는 정도   B = 윗가지만의 그늘(줄기와 돌에 쓴다)

global uniform vec3 g_sun_dir;   // 해(밤에는 달)가 있는 쪽
global uniform vec3 g_sun;       // 햇빛 색과 세기
global uniform vec3 g_sky;       // 위에서 오는 하늘빛
global uniform vec3 g_gnd;       // 바닥에서 되튀는 빛
global uniform vec3 g_fog;       // 먼 곳의 공기 색
global uniform float g_relief;   // 1 이면 가까운 땅의 잎과 돌이 솟아 보이게 그린다 (느린 기기에서는 0)
global uniform vec4 g_air;       // x 안개 짙기, y 해 쪽 번짐, z 밤(1)과 낮(0), w 시간

uniform sampler2DArray light_near : repeat_disable, filter_linear_mipmap;   // 25.6m, 한 점이 5cm
uniform sampler2DArray light_mid : repeat_disable, filter_linear_mipmap;    // 102.4m, 한 점이 20cm
uniform sampler2D light_ix : repeat_disable, filter_nearest;                            // 64x64: (가까운 층 + 1, 먼 층 + 1, 이웃이 없는 쪽)
uniform sampler2D map_b : repeat_disable, filter_linear_mipmap;                         // 산 전체: (산그늘, 하늘, 나무가 드리운 그늘)

const float CELL_M = 25.6;
const vec4 MAP_RECT = vec4(-700.0, -2100.0, 2200.0, 2700.0);

// 그림 한 장에 셋을 담은 것을 푼다 (tools/light.py 의 pack 과 짝)
vec3 light_unpack(vec3 c) {
	float y = dot(c, vec3(0.299, 0.587, 0.114));
	return clamp(vec3((y - 0.25) * 2.0, (c.r - y) * 2.02632 + 0.5, (c.b - y) * 2.00117 + 0.5), 0.0, 1.0);
}

// 조각이 없는 먼 곳: 산그늘과, 나무 그늘의 평균
vec3 light_map_at(vec2 p) {
	vec3 b = textureLod(map_b, (p - MAP_RECT.xy) / MAP_RECT.zw, 0.0).rgb;
	return vec3(b.r * (1.0 - b.b), b.g * (1.0 - 0.85 * b.b), b.r * (1.0 - 0.9 * b.b));
}

vec4 light_cell(vec2 p) {
	ivec2 c = ivec2(floor(p / CELL_M)) & ivec2(63);
	return floor(texelFetch(light_ix, c, 0) * 255.0 + 0.5);
}

// 꼭짓점 셰이더에서: 넓은 조각만 읽는다
vec3 light_far_at(vec2 p) {
	float m = light_cell(p).g;
	if (m < 0.5) return light_map_at(p);
	return light_unpack(textureLod(light_mid, vec3((fract(p / (CELL_M * 4.0)) * 504.0 + 4.0) / 512.0, m - 1.0), 0.0).rgb);
}

// 땅에 붙은 풀과 꽃의 꼭짓점: 촘촘한 조각이 있으면 그것을 읽는다
vec3 light_low_at(vec2 p) {
	float m = light_cell(p).r;
	if (m < 0.5) return light_far_at(p);
	return light_unpack(textureLod(light_near, vec3((fract(p / CELL_M) * 504.0 + 4.0) / 512.0, m - 1.0), 0.0).rgb);
}

// 땅에 붙은 것이 받는 (해, 하늘). 절벽에 매달린 것은 위에서 내려다본 그늘 그림에 제 자리가 없어서,
// 심을 때 뿌리내린 바위의 빛을 INSTANCE_CUSTOM.z 에 적어 둔다: 1 + 해(0~31) + 하늘(0~0.98)
vec2 light_root(vec2 p, float z) {
	return z > 0.5 ? vec2(floor(z - 1.0) / 31.0, fract(z)) : light_low_at(p).rg;
}

// 화면 점마다: 가까운 곳은 촘촘한 조각, 먼 곳과 조각이 끊기는 곳은 넓은 조각.
// 흐린 정도(lod)를 직접 정한다. 조각이 바뀌는 자리에서 기기마다 다르게 어림해 금이 보이는 일이 없다
vec3 light_at(vec2 p) {
	vec4 x = light_cell(p);
	vec2 dx = dFdx(p), dy = dFdy(p), f = fract(p / CELL_M);
	float l = max(length(dx), length(dy));
	float s = max(abs(dx.x * dy.y - dx.y * dy.x) / max(l, 1e-6), l / 9.0);      // 비스듬히 보면 한쪽으로 길어진다. 긴 쪽과 짧은 쪽의 사이로
	float lod = 0.5 * log2(max(l * s, 1e-8)) + 4.3;                             // 0 이면 화면 한 점이 그림 한 점(5cm)
	float k = 0.0;
	if (x.r > 0.5) {
		int b = int(x.b);
		k = smoothstep(3.2, 2.2, lod);
		if ((b & 1) != 0) k = min(k, f.x * 12.0);
		if ((b & 2) != 0) k = min(k, (1.0 - f.x) * 12.0);
		if ((b & 4) != 0) k = min(k, f.y * 12.0);
		if ((b & 8) != 0) k = min(k, (1.0 - f.y) * 12.0);
	}
	vec3 c = vec3(0.0);
	if (k < 1.0) c = x.g < 0.5 ? light_map_at(p) : light_unpack(textureLod(light_mid, vec3((fract(p / (CELL_M * 4.0)) * 504.0 + 4.0) / 512.0, x.g - 1.0), max(lod - 2.0, 0.0)).rgb);
	if (k > 0.0) c = mix(c, light_unpack(textureLod(light_near, vec3((f * 504.0 + 4.0) / 512.0, x.r - 1.0), max(lod, 0.0)).rgb), k);
	return c;
}

// 땅에서 h 만큼 위에 있는 점의 그늘: 햇빛을 따라 땅까지 내려간 자리를 읽는다
vec2 shadow_foot(vec3 p, float h) {
	return p.xz - g_sun_dir.xz * (max(h, 0.0) / g_sun_dir.y);
}

vec3 lit(vec3 albedo, vec3 n, float sun_vis, float sky_vis) {
	float nl = max(dot(n, g_sun_dir), 0.0);
	sky_vis = 0.16 + 0.84 * sky_vis;                    // 막힌 곳에도 여기저기서 되튄 빛이 조금은 든다
	return albedo * (g_sun * (nl * sun_vis) + mix(g_gnd, g_sky, n.y * 0.5 + 0.5) * sky_vis);
}

vec3 air_color(vec3 v) {
	float s = max(dot(v, g_sun_dir), 0.0);
	return g_fog * (1.0 + g_air.y * pow(s, 6.0));
}

// 안개는 골짜기에 고이고 위로 갈수록 옅다. 숲속의 뿌연 기운은 가까운 데서 빨리 쌓이고 멀리서는 천천히 쌓인다
float fog_amount(vec3 p, vec3 cam) {
	const float H = 130.0;
	float l = distance(p, cam), a = max(cam.y, 0.0) / H, b = max(p.y, 0.0) / H;
	float m = abs(b - a) > 0.01 ? (exp(-a) - exp(-b)) / (b - a) : exp(-0.5 * (a + b));
	float t = ((min(l, 160.0) + max(l - 160.0, 0.0) * 0.20) * m + l * 0.040) * g_air.x;
	return 1.0 - exp(-pow(t, 1.25));
}

// 달빛 아래에서는 색이 잘 안 보인다
vec3 moonlit(vec3 c) {
	return mix(c, dot(c, vec3(0.25, 0.60, 0.15)) * vec3(0.78, 0.96, 1.22), g_air.z * 0.62);
}

// 먼 하늘가로 갈수록 공기가 환해진다 (sky.gdshader 의 하늘가와 같은 값)
const vec2 HORIZON = vec2(1.42, 1.38);     // 낮, 밤

vec3 fogged(vec3 c, vec3 p, vec3 cam) {
	float far = smoothstep(150.0, 1800.0, distance(p, cam));
	return moonlit(mix(c, air_color(normalize(p - cam)) * mix(1.0, mix(HORIZON.x, HORIZON.y, g_air.z), far), fog_amount(p, cam)));
}

// 접선 없이 화면 미분으로 노멀맵을 입힌다
vec3 bump(vec3 n, vec3 p, vec2 uv, vec3 t, float k) {
	vec3 dp1 = dFdx(p), dp2 = dFdy(p);
	vec2 du1 = dFdx(uv), du2 = dFdy(uv);
	vec3 a = cross(dp2, n), b = cross(n, dp1);
	vec3 T = a * du1.x + b * du2.x, B = a * du1.y + b * du2.y;
	float m = inversesqrt(max(max(dot(T, T), dot(B, B)), 1e-12));
	t.xy = (t.xy * 2.0 - 1.0) * k;
	return normalize(T * m * t.x - B * m * t.y + n * max(t.z * 2.0 - 1.0, 0.2));
}
