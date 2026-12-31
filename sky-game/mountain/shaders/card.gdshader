shader_type spatial;
render_mode unshaded, skip_vertex_transform, cull_disabled;
#include "card.gdshaderinc"

void fragment() {
	vec4 t = texture(tex, UV);
	if (t.a * side_on(CAMERA_POSITION_WORLD) < cut) discard;
	ALBEDO = shade(t.rgb * c * tint, CAMERA_POSITION_WORLD);
}
