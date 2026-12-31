shader_type spatial;
render_mode unshaded, skip_vertex_transform, cull_disabled;
#include "lawn.gdshaderinc"

void fragment() {
	vec4 t = texture(tex, UV);
	if (t.a < cut || root(UV) < foot) discard;
	ALBEDO = shade(t.rgb, CAMERA_POSITION_WORLD);
}
