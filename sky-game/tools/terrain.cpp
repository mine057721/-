// 큰 산줄기를 깎는 프로그램: 물이 흐르며 골짜기를 파는 과정을 흉내 낸다 (stream power + 비탈 흐름).
// 실행: terrain <in.f32> <out.f32> <가로> <세로> <격자 m> <횟수> <K> <D> [uplift.f32] [soft.f32]
//  in 은 높이, uplift 는 한 번마다 더할 높이, soft 는 0(안 깎임)..1
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <queue>
#include <vector>
using namespace std;
static vector<float> rd(const char *p, size_t n) { vector<float> a(n); FILE *f = fopen(p, "rb"); if (!f || fread(a.data(), 4, n, f) != n) { fprintf(stderr, "read %s\n", p); exit(1); } fclose(f); return a; }

int main(int c, char **v) {
	int W = atoi(v[3]), H = atoi(v[4]), it = atoi(v[6]); double dx = atof(v[5]), K = atof(v[7]), D = atof(v[8]); size_t n = size_t(W) * H;
	vector<float> h = rd(v[1], n), up(n, 0.f), soft(n, 1.f); if (c > 9 && v[9][0] != '-') up = rd(v[9], n); if (c > 10) soft = rd(v[10], n);
	vector<int> rec(n), order(n); vector<float> dist(n), area(n); vector<char> seen(n);
	const int DX[8] = {1, 1, 0, -1, -1, -1, 0, 1}, DZ[8] = {0, 1, 1, 1, 0, -1, -1, -1};
	unsigned rs = 12345; auto rnd = [&]() { rs = rs * 1664525u + 1013904223u; return (rs >> 8) * (1.0f / 16777216.0f); };
	vector<float> jit(n * 8); for (auto &j : jit) j = .78f + .44f * rnd();      // 물길이 격자를 따라 곧게 나지 않게
	for (int k = 0; k < it; k++) {
		// 가장자리에서부터 차오르며 물길을 정한다. 웅덩이가 있어도 물이 넘쳐 나가게 된다
		priority_queue<pair<float, int>, vector<pair<float, int>>, greater<pair<float, int>>> q; fill(seen.begin(), seen.end(), 0); size_t m = 0;
		for (int z = 0; z < H; z++) for (int x = 0; x < W; x++) if (!x || !z || x == W - 1 || z == H - 1) { int i = z * W + x; q.push({h[i], i}); seen[i] = 1; rec[i] = i; dist[i] = dx; }
		while (!q.empty()) {
			auto [e, i] = q.top(); q.pop(); order[m++] = i; int x = i % W, z = i / W;
			for (int d = 0; d < 8; d++) { int a = x + DX[d], b = z + DZ[d]; if (a < 0 || b < 0 || a >= W || b >= H) continue; int j = b * W + a; if (seen[j]) continue; seen[j] = 1; rec[j] = i; dist[j] = dx * (d & 1 ? 1.41421356 : 1); q.push({max(h[j], e + 1e-3f), j}); }
		}
		// 더 가파른 이웃이 있으면 그쪽으로 (차오른 순서가 뒤집히지 않는 이웃만)
		vector<int> rank(n); for (size_t t = 0; t < n; t++) rank[order[t]] = t;
		for (size_t t = 0; t < n; t++) { int i = order[t]; if (rec[i] == i) continue; int x = i % W, z = i / W; float best = (h[i] - h[rec[i]]) / dist[i]; for (int d = 0; d < 8; d++) { int a = x + DX[d], b = z + DZ[d]; if (a < 0 || b < 0 || a >= W || b >= H) continue; int j = b * W + a; if (rank[j] > (int)t) continue; float l = dx * (d & 1 ? 1.41421356 : 1), s = (h[i] - h[j]) / l * jit[size_t(i) * 8 + d]; if (s > best) { best = s; rec[i] = j; dist[i] = l; } } }
		fill(area.begin(), area.end(), dx * dx); for (size_t t = n; t-- > 0;) { int i = order[t]; if (rec[i] != i) area[rec[i]] += area[i]; }
		for (size_t t = 0; t < n; t++) { int i = order[t]; if (rec[i] == i) continue; double f = K * soft[i] * pow(area[i], .45) / dist[i]; double e = h[i] + up[i], r = h[rec[i]]; if (e > r) h[i] = (e + f * r) / (1 + f); }
		if (D > 0) { vector<float> g = h; for (int z = 1; z < H - 1; z++) for (int x = 1; x < W - 1; x++) { int i = z * W + x; g[i] = h[i] + D * soft[i] * ((h[i - 1] + h[i + 1] + h[i - W] + h[i + W]) * .25f - h[i]); } h.swap(g); }
	}
	FILE *f = fopen(v[2], "wb"); fwrite(h.data(), 4, n, f); fwrite(area.data(), 4, n, f); fclose(f);
}
