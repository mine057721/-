shader_type spatial;
render_mode unshaded, skip_vertex_transform, cull_disabled, blend_mix, depth_draw_never;
#include "lawn.gdshaderinc"

void fragment() {
	vec4 t = texture(tex, UV);
	float r = root(UV), a = min(t.a / cut, 1.0) * r;
	if ((t.a >= cut && r >= foot) || a < 0.04) discard;
	ALBEDO = shade(t.rgb, CAMERA_POSITION_WORLD);
	ALPHA = a;
}
