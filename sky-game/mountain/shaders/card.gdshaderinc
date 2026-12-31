// 솔잎 뭉치, 새잎, 꽃, 땅에 떨어진 낙엽. card.gdshader 는 또렷한 곳을, card_edge.gdshader 는 흐린 가장자리를 그린다.
// CUSTOM0 = 가지에 붙은 자리에서부터의 벡터. 덜 자란 잎은 그만큼 줄여 그린다
#include "common.gdshaderinc"

uniform sampler2D tex : source_color, repeat_disable, filter_linear_mipmap;
uniform float cut = 0.42;
uniform float through = 0.4;      // 잎을 통과하는 빛
uniform float fallen = 0.0;       // 1 이면 낙엽 낱장: INSTANCE_CUSTOM.x 가 잎 그림 번호
uniform float fade_from = 1000.0;
uniform float fade_to = 1001.0;
uniform float sway = 0.0;
uniform float bud = 0.0;          // 1 이면 INSTANCE_CUSTOM.w 만큼만 자란 잎
uniform float ground = 0.0;       // 1 이면 땅에 붙은 풀꽃: 땅 그늘을 그대로 읽는다
uniform float edge = 0.0;         // 1 이면 옆에서 본 종이 같은 조각을 지운다
uniform vec3 tint = vec3(1.0);
uniform vec4 open = vec4(1.0, 8.0, 4.0, 10.0);      // 땅에서 이만큼 올라가면 하늘이 트인다 (하늘빛 처음, 끝, 햇빛 처음, 끝)

varying vec3 wp;
varying vec3 wn;
varying vec3 c;
varying vec2 vis;

void vertex() {
	vec3 q = VERTEX;
	float d0 = distance(CAMERA_POSITION_WORLD, MODEL_MATRIX[3].xyz);
	if (bud > 0.5) q -= CUSTOM0.xyz * (1.0 - clamp(INSTANCE_CUSTOM.w - 10.0 * step(5.0, INSTANCE_CUSTOM.w), 0.0, 1.0));
	if (fallen > 0.5 || ground > 0.5) q *= 1.0 - smoothstep(fade_from, fade_to, d0);
	vec3 p = (MODEL_MATRIX * vec4(q, 1.0)).xyz;
	float h = VERTEX.y * length(MODEL_MATRIX[1].xyz);
	if (sway > 0.0) p.xz += vec2(0.8, 0.45) * sin(g_air.w * 1.1 + p.x * 0.6 + p.z * 0.4) * sway * h * h;
	wp = p;
	wn = normalize(mat3(MODEL_MATRIX) * NORMAL);
	c = COLOR.rgb * INSTANCE_CUSTOM.y;
	if (fallen > 0.5) {
		float i = floor(INSTANCE_CUSTOM.x + 0.5);
		UV = (UV * 0.98 + 0.01 + vec2(mod(i, 4.0), floor(i / 4.0))) / vec2(4.0, 2.0);
		wn = wn.y < 0.0 ? -wn : wn;
		vis = light_low_at(p.xz).rg;
	} else if (ground > 0.5) {
		wn = normalize(wn + vec3(0.0, 0.8, 0.0));
		vis = light_low_at(INSTANCE_CUSTOM.z > 0.5 ? MODEL_MATRIX[3].xz + vec2(0.0, 0.3) : p.xz).rg * vec2(1.0, mix(0.55, 1.0, clamp(h * 5.0, 0.0, 1.0)));
	} else {
		vec3 L = light_far_at(shadow_foot(p, h));
		vis = vec2(mix(L.b, 1.0, smoothstep(-0.5, open.z, h) * 0.35 + 0.4 * smoothstep(open.z, open.w, h)), mix(L.g, 1.0, smoothstep(open.x, open.y, h) * 0.7));
	}
	VERTEX = (VIEW_MATRIX * vec4(p, 1.0)).xyz;
}

// 옆으로 누워 종잇장처럼 보이는 정도 (0 이면 지운다)
float side_on(vec3 cam) {
	return edge < 0.5 ? 1.0 : smoothstep(0.05, 0.26, abs(dot(normalize(cross(dFdx(wp), dFdy(wp))), normalize(cam - wp))));
}

vec3 shade(vec3 a, vec3 cam) {
	vec3 n = normalize(wn), v = normalize(wp - cam);
	vec3 col = lit(a, n, vis.x, vis.y);
	col += a * g_sky * vis.y * through * 1.2;                  // 잎 사이로 스며든 빛
	col += a * g_sun * vis.x * through * (0.30 + 0.9 * pow(max(dot(v, g_sun_dir), 0.0), 4.0));
	return fogged(col, wp, cam);
}
