shader_type spatial;
render_mode unshaded, skip_vertex_transform, cull_disabled, blend_mix, depth_draw_never;
// card.gdshader 가 잘라 버린 흐린 가장자리를 반투명으로 한 번 더 그린다 (솔잎이 톱니처럼 보이지 않게)
#include "common.gdshaderinc"

uniform sampler2D tex : source_color, repeat_disable, filter_linear_mipmap;
uniform float cut = 0.42;
uniform float through = 0.4;      // 잎을 통과하는 빛
uniform float fallen = 0.0;       // 1 이면 낙엽 낱장: INSTANCE_CUSTOM.x 가 잎 그림 번호
uniform float fade_from = 1000.0;
uniform float fade_to = 1001.0;
uniform float sway = 0.0;
uniform vec3 tint = vec3(1.0);

varying vec3 wp;
varying vec3 wn;
varying vec3 c;
varying vec2 vis;

void vertex() {
	vec3 q = VERTEX;
	float d0 = distance(CAMERA_POSITION_WORLD, MODEL_MATRIX[3].xyz);
	if (fallen > 0.5) q *= 1.0 - smoothstep(fade_from, fade_to, d0);
	vec3 p = (MODEL_MATRIX * vec4(q, 1.0)).xyz;
	float h = VERTEX.y * length(MODEL_MATRIX[1].xyz);
	if (sway > 0.0) p.xz += vec2(0.8, 0.45) * sin(g_air.w * 1.1 + p.x * 0.6 + p.z * 0.4) * sway * h * h;
	wp = p;
	wn = normalize(mat3(MODEL_MATRIX) * NORMAL);
	c = COLOR.rgb * INSTANCE_CUSTOM.y;
	if (fallen > 0.5) {
		float i = floor(INSTANCE_CUSTOM.x + 0.5);
		UV = (UV * 0.98 + 0.01 + vec2(mod(i, 4.0), floor(i / 4.0))) / vec2(4.0, 2.0);
		vec3 L = light_at(p.xz);
		vis = L.rg;
		wn = wn.y < 0.0 ? -wn : wn;
	} else {
		vec3 L = light_far_at(shadow_foot(p, h));
		vis = vec2(mix(L.b, 1.0, 0.35 + 0.4 * smoothstep(4.0, 10.0, h)), mix(L.g, 1.0, smoothstep(1.0, 8.0, h) * 0.7));
	}
	VERTEX = (VIEW_MATRIX * vec4(p, 1.0)).xyz;
}

void fragment() {
	vec4 t = texture(tex, UV);
	if (t.a >= cut || t.a < 0.03) discard;
	vec3 a = t.rgb * c * tint;
	vec3 n = normalize(wn), v = normalize(wp - CAMERA_POSITION_WORLD);
	vec3 col = lit(a, n, vis.x, vis.y);
	col += a * g_sky * vis.y * through * 1.2;                  // 잎 사이로 스며든 빛
	col += a * g_sun * vis.x * through * (0.30 + 0.9 * pow(max(dot(v, g_sun_dir), 0.0), 4.0));
	ALBEDO = fogged(col, wp, CAMERA_POSITION_WORLD);
	ALPHA = t.a / cut;
}
