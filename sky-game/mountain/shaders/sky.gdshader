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

void sky() {
	float night = g_air.z, y = max(EYEDIR.y, 0.0), s = max(dot(EYEDIR, g_sun_dir), 0.0);
	vec3 c = mix(mix(mid_day, top_day, smoothstep(0.0, 0.75, y)) * bright, mix(mid_night, top_night, smoothstep(0.0, 0.6, y)), night);
	c = mix(g_fog * (1.0 + g_air.y * pow(s, 6.0)) * mix(1.42, 1.0, night), c, pow(smoothstep(-0.02, 0.34, EYEDIR.y), 0.8));      // 1.42 = common.gdshaderinc 의 HORIZON
	if (night < 0.5) {
		c += vec3(1.0, 0.93, 0.80) * (pow(s, 900.0) * 1.6 + pow(s, 24.0) * 0.16);
		c = mix(c, vec3(9.0, 8.6, 7.6), smoothstep(0.99989, 0.99994, s));
	} else {
		// 별
		vec3 q = EYEDIR * 150.0, i = floor(q), f = fract(q) - 0.5;
		float h = hash(i);
		vec3 o = (vec3(hash(i + 7.0), hash(i + 13.0), hash(i + 29.0)) - 0.5) * 0.55;
		float st = smoothstep(0.20, 0.0, length(f - o)) * step(0.972, h);
		c += st * mix(vec3(0.75, 0.85, 1.0), vec3(1.0, 0.9, 0.75), hash(i + 3.0)) * (0.10 + pow(hash(i + 5.0), 5.0)) * 5.0 * smoothstep(0.03, 0.3, EYEDIR.y);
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
