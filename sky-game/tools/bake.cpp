// 숲 그늘을 미리 셈한다. 광선을 쏘아 땅의 점마다 해가 닿는 정도, 윗가지만의 그늘, 하늘이 보이는 정도를 잰다 (Embree 4).
// 실행: bake <scene.bin> <out.bin> [스레드]      scene.bin 은 bake.py 가 만든다
// 만들기: g++ -O3 -march=native -std=c++17 bake.cpp -I<embree>/include -L<embree>/lib -lembree4 -ltbb -lpthread -o bake
#include <embree4/rtcore.h>
#include <atomic>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <thread>
#include <vector>
using namespace std;
typedef unsigned int uint;
enum { GROUND = 1, TRUNK = 2, CROWN = 4, SHELL = 8, LEDGE = 16 };      // SHELL: 그늘은 만들지만 위에서 볼 때는 건너뛰는 것(동굴 지붕)  LEDGE: 절벽. 밑의 땅이 훨씬 깊이 묻혀 있으면 절벽을 땅으로 친다
struct V3 { float x, y, z; };
static V3 operator+(V3 a, V3 b) { return {a.x + b.x, a.y + b.y, a.z + b.z}; }
static V3 operator-(V3 a, V3 b) { return {a.x - b.x, a.y - b.y, a.z - b.z}; }
static V3 operator*(V3 a, float k) { return {a.x * k, a.y * k, a.z * k}; }
static float dot(V3 a, V3 b) { return a.x * b.x + a.y * b.y + a.z * b.z; }
static V3 cross(V3 a, V3 b) { return {a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x}; }
static V3 norm(V3 a) { float l = sqrtf(dot(a, a)) + 1e-20f; return a * (1 / l); }
struct Tex { int w, h; vector<uint8_t> a; };
struct Mesh { int nv, nt, tex, mask; float trans; vector<float> v, uv; vector<int> i; };
static vector<Tex> T; static vector<Mesh> M; static V3 SUN; static float SUN_R;
static uint hsh(uint a) { a ^= a >> 16; a *= 0x7feb352du; a ^= a >> 15; a *= 0x846ca68bu; a ^= a >> 16; return a; }
struct Rng { uint s; float f() { s = s * 1664525u + 1013904223u; return (hsh(s) >> 8) * (1.f / 16777216.f); } };

static void filt(const RTCFilterFunctionNArguments *a) {      // 잎 그림의 뚫린 곳은 지나가고, 얇은 잎은 빛을 조금 통과시킨다
	if (a->valid[0] != -1) return;
	const Mesh &m = *(const Mesh *)a->geometryUserPtr; RTCHit *h = (RTCHit *)a->hit; RTCRay *r = (RTCRay *)a->ray; uint p = RTCHitN_primID(a->hit, 1, 0); float u = RTCHitN_u(a->hit, 1, 0), v = RTCHitN_v(a->hit, 1, 0); (void)h;
	if (m.tex >= 0) {
		const int *i = &m.i[p * 3]; const Tex &t = T[m.tex]; float w = 1 - u - v, U = m.uv[i[0] * 2] * w + m.uv[i[1] * 2] * u + m.uv[i[2] * 2] * v, W = m.uv[i[0] * 2 + 1] * w + m.uv[i[1] * 2 + 1] * u + m.uv[i[2] * 2 + 1] * v;
		int x = min(t.w - 1, max(0, int(U * t.w))), y = min(t.h - 1, max(0, int(W * t.h))); if (t.a[y * t.w + x] < 110) { a->valid[0] = 0; return; }
	}
	if (m.trans > 0 && (hsh(p * 9781u + r->id) & 0xffff) < uint(m.trans * 65536)) a->valid[0] = 0;
}
static bool occluded(RTCScene s, V3 o, V3 d, uint mask, uint id, float tmax = 1e6f) {
	RTCRay r; r.org_x = o.x; r.org_y = o.y; r.org_z = o.z; r.tnear = 0; r.dir_x = d.x; r.dir_y = d.y; r.dir_z = d.z; r.time = 0; r.tfar = tmax; r.mask = mask; r.id = id; r.flags = 0;
	rtcOccluded1(s, &r); return r.tfar < 0;
}
static bool hit(RTCScene s, V3 o, V3 d, uint mask, V3 &p, V3 &n, uint id) {
	RTCRayHit q; RTCRay &r = q.ray; r.org_x = o.x; r.org_y = o.y; r.org_z = o.z; r.tnear = 0; r.dir_x = d.x; r.dir_y = d.y; r.dir_z = d.z; r.time = 0; r.tfar = 1e6f; r.mask = mask; r.id = id; r.flags = 0; q.hit.geomID = RTC_INVALID_GEOMETRY_ID; q.hit.instID[0] = RTC_INVALID_GEOMETRY_ID;
	rtcIntersect1(s, &q); if (q.hit.geomID == RTC_INVALID_GEOMETRY_ID) return false;
	V3 g = {q.hit.Ng_x, q.hit.Ng_y, q.hit.Ng_z};
	if (q.hit.instID[0] != RTC_INVALID_GEOMETRY_ID) { float X[16]; rtcGetGeometryTransformEx(rtcGetGeometry(s, q.hit.instID[0]), 0, 0, RTC_FORMAT_FLOAT3X4_ROW_MAJOR, X); V3 a = {X[0], X[4], X[8]}, b = {X[1], X[5], X[9]}, c = {X[2], X[6], X[10]}; g = cross(b, c) * g.x + cross(c, a) * g.y + cross(a, b) * g.z; if (dot(cross(a, b), c) < 0) g = g * -1; }
	n = norm(g); if (dot(n, d) > 0) n = n * -1; p = o + d * r.tfar; return true;
}
static bool below(RTCScene s, V3 o, V3 &p, V3 &n) {      // 바로 밑의 땅
	const V3 d = {0, -1, 0}; bool a = hit(s, o, d, GROUND, p, n, 0); V3 q, m;
	if (hit(s, o, d, GROUND | LEDGE, q, m, 0) && (!a || q.y > p.y + 2.5f)) { p = q; n = m; return true; }
	return a;
}
static void basis(V3 n, V3 &a, V3 &b) { a = norm(cross(n, fabsf(n.y) < .9f ? V3{0, 1, 0} : V3{1, 0, 0})); b = cross(n, a); }
static V3 sunray(V3 a, V3 b, float u, float v) { float r = SUN_R * sqrtf(u), t = 6.2831853f * v; return norm(SUN + a * (r * cosf(t)) + b * (r * sinf(t))); }
static V3 cosray(V3 n, V3 a, V3 b, float u, float v) { float r = sqrtf(u), t = 6.2831853f * v; return norm(a * (r * cosf(t)) + b * (r * sinf(t)) + n * sqrtf(max(0.f, 1 - u))); }

struct Rect { double x0, z0, w, l; int rx, ry, ss, sc, sk, div; };
struct Pts { int n, ss, sk, bounce; float albedo; vector<float> p, nn, out; };
template <class A> static void rd(FILE *f, A *p, size_t n = 1) { if (fread(p, sizeof(A), n, f) != n) { fprintf(stderr, "scene.bin 이 짧다\n"); exit(1); } }
template <class F> static void par(int n, int nt, F fn) { atomic<int> k{0}; vector<thread> t; for (int i = 0; i < nt; i++) t.emplace_back([&] { for (int j; (j = k++) < n;) fn(j); }); for (auto &x : t) x.join(); }

int main(int c, char **v) {
	FILE *f = fopen(v[1], "rb"); if (!f) return 1; int NT = c > 3 ? atoi(v[3]) : thread::hardware_concurrency(); int h[4]; rd(f, h, 4); float s[4]; rd(f, s, 4); SUN = norm({s[0], s[1], s[2]}); SUN_R = tanf(s[3]);
	T.resize(h[0]); for (auto &t : T) { rd(f, &t.w); rd(f, &t.h); t.a.resize(size_t(t.w) * t.h); rd(f, t.a.data(), t.a.size()); }
	M.resize(h[1]); for (auto &m : M) { rd(f, &m.nv); rd(f, &m.nt); rd(f, &m.tex); rd(f, &m.mask); rd(f, &m.trans); m.v.resize(m.nv * 3 + 1); rd(f, m.v.data(), m.nv * 3); if (m.tex >= 0) { m.uv.resize(m.nv * 2); rd(f, m.uv.data(), m.nv * 2); } m.i.resize(m.nt * 3); rd(f, m.i.data(), m.nt * 3); }
	RTCDevice D = rtcNewDevice(nullptr); vector<RTCScene> S(M.size());
	par(M.size(), NT, [&](int k) {
		Mesh &m = M[k]; RTCGeometry g = rtcNewGeometry(D, RTC_GEOMETRY_TYPE_TRIANGLE);
		rtcSetSharedGeometryBuffer(g, RTC_BUFFER_TYPE_VERTEX, 0, RTC_FORMAT_FLOAT3, m.v.data(), 0, 12, m.nv); rtcSetSharedGeometryBuffer(g, RTC_BUFFER_TYPE_INDEX, 0, RTC_FORMAT_UINT3, m.i.data(), 0, 12, m.nt);
		rtcSetGeometryMask(g, m.mask); rtcSetGeometryUserData(g, &m); if (m.tex >= 0 || m.trans > 0) { rtcSetGeometryOccludedFilterFunction(g, filt); rtcSetGeometryIntersectFilterFunction(g, filt); }
		rtcCommitGeometry(g); S[k] = rtcNewScene(D); rtcSetSceneFlags(S[k], RTC_SCENE_FLAG_ROBUST); rtcAttachGeometry(S[k], g); rtcReleaseGeometry(g); rtcCommitScene(S[k]);
	});
	vector<int> im(h[2]); vector<float> X(size_t(h[2]) * 12); rd(f, im.data(), im.size()); rd(f, X.data(), X.size()); RTCScene W = rtcNewScene(D); rtcSetSceneFlags(W, RTC_SCENE_FLAG_ROBUST);
	for (int k = 0; k < h[2]; k++) { RTCGeometry g = rtcNewGeometry(D, RTC_GEOMETRY_TYPE_INSTANCE); rtcSetGeometryInstancedScene(g, S[im[k]]); rtcSetGeometryTransform(g, 0, RTC_FORMAT_FLOAT3X4_ROW_MAJOR, &X[size_t(k) * 12]); rtcSetGeometryMask(g, M[im[k]].mask); rtcCommitGeometry(g); rtcAttachGeometry(W, g); rtcReleaseGeometry(g); }
	rtcCommitScene(W); V3 sa, sb; basis(SUN, sa, sb);
	int nr; rd(f, &nr); vector<Rect> R(nr); for (auto &r : R) { rd(f, &r.x0, 4); rd(f, &r.rx, 6); }
	int np; rd(f, &np); vector<Pts> P(np); for (auto &p : P) { rd(f, &p.n); rd(f, &p.ss, 3); rd(f, &p.albedo); p.p.resize(p.n * 3); p.nn.resize(p.n * 3); p.out.resize(p.n * 3); rd(f, p.p.data(), p.n * 3); rd(f, p.nn.data(), p.n * 3); }
	fclose(f); FILE *o = fopen(v[2], "wb");
	const uint ALL = GROUND | TRUNK | CROWN | SHELL | LEDGE;
	for (auto &r : R) {
		vector<uint8_t> A(size_t(r.rx) * r.ry * 3); int gx = r.rx / r.div, gy = r.ry / r.div; vector<uint8_t> G(size_t(gx) * gy); double px = r.w / r.rx, pz = r.l / r.ry;
		par(r.ry, NT, [&](int j) { for (int i = 0; i < r.rx; i++) {
			Rng g{hsh(uint(j) * 73856093u ^ uint(i) * 19349663u ^ uint(int(r.x0 * 7 + r.z0 * 131)))}; float a = 0, b = 0; uint8_t *q = &A[(size_t(j) * r.rx + i) * 3]; V3 p, n; int m = max(r.ss, r.sc), side = max(1, int(sqrtf(m)));
			// 한 점이 아니라 픽셀 안의 네 자리에서 재어 가장자리가 톱니처럼 보이지 않게 한다
			V3 pp[4]; bool ok[4]; for (int k = 0; k < 4; k++) { V3 org = {float(r.x0 + (i + .25 + .5 * (k & 1)) * px), 900, float(r.z0 + (j + .25 + .5 * (k >> 1)) * pz)}; ok[k] = below(W, org, p, n); pp[k] = p + V3{0, .02f, 0}; }
			for (int k = 0; k < m; k++) { int e = k & 3; if (!ok[e]) continue; V3 d = sunray(sa, sb, ((k % side) + g.f()) / side, ((k / side) + g.f()) / side); uint id = g.s; if (k < r.ss && !occluded(W, pp[e], d, ALL, id)) a++; if (k < r.sc && !occluded(W, pp[e], d, CROWN, id)) b++; }
			q[0] = uint8_t(a / r.ss * 255 + .5f); q[2] = uint8_t(b / max(1, r.sc) * 255 + .5f); } });
		par(gy, NT, [&](int j) { for (int i = 0; i < gx; i++) {
			Rng g{hsh(uint(j) * 83492791u ^ uint(i) * 2971215073u ^ 77u)}; V3 p, n, a, b; float e = 0; bool got = false; for (int k = 0; k < 4 && !got; k++) { V3 org = {float(r.x0 + (i + .3 + .4 * g.f()) * px * r.div), 900, float(r.z0 + (j + .3 + .4 * g.f()) * pz * r.div)}; got = below(W, org, p, n); } if (!got) { G[size_t(j) * gx + i] = 255; continue; }
			basis(n, a, b); p = p + n * .03f; int side = max(1, int(sqrtf(r.sk))), m = side * side; for (int k = 0; k < m; k++) { V3 d = cosray(n, a, b, ((k % side) + g.f()) / side, ((k / side) + g.f()) / side); if (d.y > 0 && !occluded(W, p, d, ALL, g.s)) e++; }
			G[size_t(j) * gx + i] = uint8_t(min(1.f, e / m) * 255 + .5f); } });
		fwrite(A.data(), 1, A.size(), o); fwrite(G.data(), 1, G.size(), o); fflush(o);
	}
	for (auto &q : P) {                                  // 절벽, 동굴의 꼭짓점: 해, 하늘, 되튄 빛
		par((q.n + 255) / 256, NT, [&](int bl) { for (int i = bl * 256; i < min(q.n, bl * 256 + 256); i++) {
			Rng g{hsh(uint(i) * 2654435761u)}; V3 p0 = {q.p[i * 3], q.p[i * 3 + 1], q.p[i * 3 + 2]}, n0 = norm({q.nn[i * 3], q.nn[i * 3 + 1], q.nn[i * 3 + 2]}); float a = 0, e = 0, bo = 0; V3 o0 = p0 + n0 * .06f, t, b; basis(n0, t, b); int ss = max(1, int(sqrtf(q.ss)));
			for (int k = 0; k < ss * ss; k++) if (!occluded(W, o0, sunray(sa, sb, ((k % ss) + g.f()) / ss, ((k / ss) + g.f()) / ss), ALL, g.s)) a++;
			int sk = max(1, int(sqrtf(q.sk))); for (int k = 0; k < sk * sk; k++) {
				V3 o1 = o0, n = n0, d = cosray(n, t, b, ((k % sk) + g.f()) / sk, ((k / sk) + g.f()) / sk); float w = 1; 
				for (int z = 0;; z++) {
					if (z == q.bounce) { if (d.y > 0 && !occluded(W, o1, d, ALL, g.s)) (z ? bo : e) += w; break; }
					V3 hp, hn; if (!hit(W, o1, d, ALL, hp, hn, g.s)) { if (d.y > 0) (z ? bo : e) += w; break; }
					w *= q.albedo; o1 = hp + hn * .05f; n = hn; float nl = dot(n, SUN); if (nl > 0 && !occluded(W, o1, sunray(sa, sb, g.f(), g.f()), ALL, g.s)) bo += w * nl * 2.2f; V3 ta, tb; basis(n, ta, tb); d = cosray(n, ta, tb, g.f(), g.f()); } }
			q.out[i * 3] = a / (ss * ss); q.out[i * 3 + 1] = e / (sk * sk); q.out[i * 3 + 2] = bo / (sk * sk); } });
		fwrite(q.out.data(), 4, q.out.size(), o);
	}
	fclose(o);
}
