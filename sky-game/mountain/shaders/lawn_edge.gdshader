shader_type spatial;
render_mode unshaded, skip_vertex_transform, cull_disabled, blend_mix, depth_draw_never;
#include "lawn.gdshaderinc"

void fragment() {
	vec4 t = texture(tex, UV);
	if (t.a >= cut || t.a < 0.04 || !rooted(UV)) discard;
	ALBEDO = shade(t.rgb, CAMERA_POSITION_WORLD);
	ALPHA = t.a / cut;
}
