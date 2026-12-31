shader_type sky;
// 구름 없는 하늘. 낮에는 맑은 파랑, 밤에는 남색에 별과 달.
global uniform vec3 g_sun_dir;
global uniform vec3 g_fog;
global uniform vec4 g_air;
uniform vec3 top_day : source_color = vec3(0.10, 0.27, 0.62);
uniform vec3 mid_day : source_color = vec3(0.32, 0.53, 0.84);
uniform vec3 top_night : source_color = vec3(0.095, 0.125, 0.225);
uniform vec3 mid_night : source_color = vec3(0.17, 0.225, 0.36);
uniform float bright = 1.0;

float hash(vec3 p) {
	p = fract(p * vec3(0.1031, 0.1030, 0.0973));
	p += dot(p, p.yxz + 33.33);
	return fract((p.x + p.y) * p.z);
}

// 별 한 겹. 화면의 한 점보다 작아지면 어둡게 번지게 해서, 고개를 돌려도 깜박거리지 않는다
vec3 stars(vec3 d, float scale, float keep, float r0, float px, float power) {
	vec3 q = d * scale, i = floor(q), f = fract(q) - 0.5;
	if (hash(i) < keep) return vec3(0.0);
	vec3 o = (vec3(hash(i + 7.0), hash(i + 13.0), hash(i + 29.0)) - 0.5) * 0.5;
	float r = max(r0, px * scale * 0.8), l = smoothstep(r, 0.0, length(f - o)) * (r0 * r0) / (r * r);
	float twinkle = 0.86 + 0.14 * sin(g_air.w * (1.5 + 2.5 * hash(i + 11.0)) + 40.0 * hash(i + 17.0));
	return mix(vec3(0.72, 0.84, 1.0), vec3(1.0, 0.88, 0.72), hash(i + 3.0)) * l * twinkle * (0.12 + pow(hash(i + 5.0), power));
}

void sky() {
	float night = g_air.z, y = max(EYEDIR.y, 0.0), s = max(dot(EYEDIR, g_sun_dir), 0.0);
	vec3 c = mix(mix(mid_day, top_day, smoothstep(0.0, 0.75, y)) * bright, mix(mid_night, top_night, smoothstep(0.0, 0.6, y)), night);
	c = mix(g_fog * (1.0 + g_air.y * pow(s, 6.0)) * mix(1.42, 1.38, night), c, pow(smoothstep(-0.02, 0.34, EYEDIR.y), 0.8));      // common.gdshaderinc 의 HORIZON 과 같게
	if (night < 0.5) {
		c += vec3(1.0, 0.93, 0.80) * (pow(s, 900.0) * 1.6 + pow(s, 24.0) * 0.16);
		c = mix(c, vec3(9.0, 8.6, 7.6), smoothstep(0.99989, 0.99994, s));
	} else {
		// 별: 밝은 것 조금, 보통 것, 희미한 것 많이. 달 가까이와 하늘가에서는 희미한 별부터 묻힌다
		float px = length(dFdx(EYEDIR)), high = smoothstep(0.02, 0.32, EYEDIR.y), moon = smoothstep(0.985, 0.80, s);
		float band = exp(-pow(dot(EYEDIR, normalize(vec3(0.62, -0.34, 0.71))) * 3.6, 2.0));           // 은하수가 지나가는 띠
		c += stars(EYEDIR, 61.0, 0.978, 0.085, px, 2.0) * 7.0 * high;
		c += stars(EYEDIR, 150.0, 0.955, 0.17, px, 4.0) * 3.4 * high * mix(0.6, 1.0, moon);
		c += stars(EYEDIR, 240.0, 0.93 - 0.10 * band, 0.24, px, 3.0) * 1.15 * high * high * moon;
		c += vec3(0.020, 0.024, 0.034) * band * high * moon;
		// 달
		float a = acos(clamp(dot(EYEDIR, g_sun_dir), -1.0, 1.0));
		c += vec3(0.55, 0.65, 0.85) * (0.22 * exp(-a * 7.0) + 0.8 * exp(-a * 45.0));
		vec3 mx = normalize(cross(g_sun_dir, vec3(0.0, 1.0, 0.0))), my = cross(mx, g_sun_dir);
		vec2 mp = vec2(dot(EYEDIR, mx), dot(EYEDIR, my)) / 0.0125;
		float disc = smoothstep(1.03, 0.97, length(mp));
		float sea = smoothstep(0.2, 0.9, sin(mp.x * 2.3 + 1.0) * cos(mp.y * 2.9 - 0.6) * 0.5 + 0.5 + 0.2 * sin(mp.x * 7.0 + mp.y * 5.0));
		c = mix(c, vec3(5.5, 5.4, 5.0) * mix(1.0, 0.62, sea), disc);
	}
	COLOR = c;
}
