// 모든 재질이 같이 쓰는 빛과 안개.
// 그림자는 tools/bake_light.py 가 미리 계산해 둔 지도(light_near, light_far)를 읽는다.
//   R = 해가 닿는 정도   G = 하늘이 보이는 정도   B = 윗가지만의 그늘(줄기와 돌에 쓴다)

global uniform vec3 g_sun_dir;   // 해(밤에는 달)가 있는 쪽
global uniform vec3 g_sun;       // 햇빛 색과 세기
global uniform vec3 g_sky;       // 위에서 오는 하늘빛
global uniform vec3 g_gnd;       // 바닥에서 되튀는 빛
global uniform vec3 g_fog;       // 먼 곳의 공기 색
global uniform vec4 g_air;       // x 안개 짙기, y 해 쪽 번짐, z 밤(1)과 낮(0), w 시간

uniform sampler2D light_near : repeat_disable, filter_linear_mipmap_anisotropic;
uniform sampler2D light_far : repeat_disable, filter_linear_mipmap_anisotropic;

const vec4 NEAR_RECT = vec4(-20.3, -204.0, 40.625, 208.0);
const vec4 FAR_RECT = vec4(-75.0, -237.0, 168.0, 336.0);

vec3 light_at(vec2 p) {
	vec2 a = (p - NEAR_RECT.xy) / NEAR_RECT.zw;
	vec3 f = texture(light_far, (p - FAR_RECT.xy) / FAR_RECT.zw).rgb;
	vec2 e = min(a, 1.0 - a) * NEAR_RECT.zw;
	float k = clamp(min(e.x, e.y) * 0.5, 0.0, 1.0);
	return mix(f, texture(light_near, a).rgb, k);
}

vec3 light_far_at(vec2 p) {
	return texture(light_far, (p - FAR_RECT.xy) / FAR_RECT.zw).rgb;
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

vec3 fogged(vec3 c, vec3 p, vec3 cam) {
	vec3 d = p - cam;
	float l = length(d);
	float f = 1.0 - exp(-pow(l * g_air.x, 1.25));
	c = mix(c, air_color(d / l), f);
	// 달빛 아래에서는 색이 잘 안 보인다
	return mix(c, dot(c, vec3(0.25, 0.60, 0.15)) * vec3(0.78, 0.96, 1.22), g_air.z * 0.62);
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
