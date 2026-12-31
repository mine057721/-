shader_type spatial;
render_mode unshaded, skip_vertex_transform, cull_disabled, depth_draw_never, blend_mix;
// 아주 먼 숲: 나무 여남은 그루를 그림 한 장으로.  INSTANCE_CUSTOM = (난수, 밝기, 숲의 종류 0~4, -)
#include "common.gdshaderinc"

uniform sampler2D clumps_a : source_color, repeat_disable, filter_linear_mipmap;
uniform sampler2D clumps_n : repeat_disable, filter_linear_mipmap;
uniform float near_from = 170.0;
uniform float near_to = 215.0;
uniform float far_from = 1300.0;
uniform float far_to = 1500.0;

varying vec3 wp;
varying vec3 right;
varying vec3 fwd;
varying vec3 vis;
varying float bright;
varying flat vec3 cell;

void vertex() {
	vec3 o = MODEL_MATRIX[3].xyz, to = CAMERA_POSITION_WORLD - o;
	float d = length(to), s = length(MODEL_MATRIX[1].xyz);
	fwd = normalize(vec3(to.x, 0.0, to.z));
	right = vec3(fwd.z, 0.0, -fwd.x);
	float i = floor(INSTANCE_CUSTOM.z + 0.5) * 2.0 + step(0.5, INSTANCE_CUSTOM.x), flip = fract(INSTANCE_CUSTOM.x * 7.0) > 0.5 ? -1.0 : 1.0;
	cell = vec3(mod(i, 5.0) / 5.0, floor(i / 5.0) / 2.0, flip);
	float show = smoothstep(near_from, near_to, d) * (1.0 - smoothstep(far_from, far_to, d));
	vec3 p = o + right * VERTEX.x * 20.0 * s + vec3(0.0, (VERTEX.y * 20.0 - 2.2) * s, 0.0);
	if (show < 0.01) p = vec3(0.0, -1e5, 0.0);
	wp = p;
	vec3 L = light_map_at(o.xz);
	vis = vec3(clamp(L.r * 2.2, 0.0, 1.0) * mix(0.45, 1.0, smoothstep(0.15, 0.6, VERTEX.y)), mix(0.45, 1.0, smoothstep(0.1, 0.65, VERTEX.y)) * clamp(L.g * 1.5, 0.0, 1.0), show);
	bright = INSTANCE_CUSTOM.y;
	UV = vec2(VERTEX.x * flip + 0.5, 1.0 - VERTEX.y);
	VERTEX = (VIEW_MATRIX * vec4(p, 1.0)).xyz;
}

void fragment() {
	vec2 uv = clamp(UV, vec2(0.01), vec2(0.99)) * vec2(0.2, 0.5) + cell.xy;
	vec4 t = texture(clumps_a, uv);
	if (t.a < 0.02) discard;
	vec3 m = texture(clumps_n, uv).rgb * 2.0 - 1.0;
	vec3 n = normalize(right * m.x * cell.z + vec3(0.0, m.y + 0.25, 0.0) + fwd * max(m.z, 0.05));
	vec3 a = t.rgb * bright * vec3(0.90, 0.98, 0.76), col = lit(a, n, vis.x, vis.y);
	col += a * g_sun * vis.x * 0.16;
	ALBEDO = fogged(col, wp, CAMERA_POSITION_WORLD);
	ALPHA = min(t.a * 1.25, 1.0) * vis.z;
}
