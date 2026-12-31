shader_type spatial;
render_mode unshaded, skip_vertex_transform, cull_disabled, blend_mix, depth_draw_never;
// card.gdshader 가 잘라 버린 흐린 가장자리를 반투명으로 한 번 더 그린다 (잎이 톱니처럼 보이지 않게)
#include "card.gdshaderinc"

void fragment() {
	vec4 t = texture(tex, UV);
	t.a *= side_on(CAMERA_POSITION_WORLD);
	if (t.a >= cut || t.a < 0.03) discard;
	ALBEDO = shade(t.rgb * c * tint, CAMERA_POSITION_WORLD);
	ALPHA = t.a / cut;
}
