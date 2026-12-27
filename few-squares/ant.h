// ant.h: the referee's own simulator of Langton's ant. Written from the text of the rules only; nothing is taken from cover.cpp, lanes.h or four.cpp.
// white: turn right, black: turn left, flip, step. Headings 0 north, 1 east, 2 south, 3 west. The ant begins on (0,0) and looks north.
#pragma once
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <random>
#include <set>
#include <string>
#include <utility>
#include <vector>
namespace ref {
struct Pt { int x, y; bool operator==(const Pt& o) const { return x == o.x && y == o.y; } bool operator<(const Pt& o) const { return x != o.x ? x < o.x : y < o.y; } };
inline int A(int ax, int x, int y) { return ax == 0 ? x + y : x - y; }   // the two axes of the text: a = x + y, b = x - y
#ifndef REFN
#define REFN 4096
#endif
constexpr int N = REFN, O = N / 2;                                       // board of 4096 x 4096 squares, or larger
struct Walk {
    std::vector<int16_t> x, y; std::vector<uint8_t> d, c, nw;             // before step t: place, heading; colour that is read; first visit?
    long T = 0; int ex = 0, ey = 0, ed = 0;                               // the state behind the last step
    long lastNew = -1;                                                    // moment of the first visit to the last black square of the start
    int seen = 0; bool order = true; bool edge = false;
    long te = -1; int wx = 0, wy = 0;                                     // the highway is known from this moment on
};
struct World {
    std::vector<uint8_t> col, vis; std::vector<int> touched;
    World() : col(size_t(N) * N), vis(size_t(N) * N) {}
    static int id(int x, int y) { return (y + O) * N + (x + O); }
    void clear() { for (int i : touched) col[size_t(i)] = vis[size_t(i)] = 0; touched.clear(); }
};
// Walk of the start `sq`. It ends `more` steps behind the moment at which (my own exit rule) the last 520 steps have period 104 with a diagonal shift and the ant is further out than everything that was touched before
// these 520 steps, all black squares of the start included, by more than 20 values. (Deliberately more cautious than the rule of the text.) most: give up.
inline bool run(World& w, const std::vector<Pt>& sq, Walk& r, long most, long more, bool ordered = true) {
    w.clear(); r = Walk{}; std::map<Pt, int> at; for (size_t i = 0; i < sq.size(); i++) { if (std::abs(sq[i].x) > O - 3 || std::abs(sq[i].y) > O - 3) { r.edge = true; return false; } at[sq[i]] = int(i); const int k = World::id(sq[i].x, sq[i].y); w.col[size_t(k)] = 1; w.touched.push_back(k); }
    int x = 0, y = 0, d = 0; long eq = 0; int lo[2] = {1 << 30, 1 << 30}, hi[2] = {-(1 << 30), -(1 << 30)}; for (auto& p : sq) for (int k = 0; k < 2; k++) lo[k] = std::min(lo[k], A(k, p.x, p.y)), hi[k] = std::max(hi[k], A(k, p.x, p.y));
    std::vector<int> mlo[2], mhi[2]; (void)mlo; (void)mhi; long stop = most; static const int dx[4] = {0, 1, 0, -1}, dy[4] = {1, 0, -1, 0}; std::vector<int> pre[4]; // extremes before the moment t
    for (long t = 0; t < stop; t++) {
        if (std::abs(x) > O - 3 || std::abs(y) > O - 3) { r.edge = true; break; }
        const int k = World::id(x, y); const uint8_t c = w.col[size_t(k)]; const bool first = !w.vis[size_t(k)]; if (first) { w.vis[size_t(k)] = 1; w.touched.push_back(k); if (c) { const int i = at.at({x, y}); if (i != r.seen) r.order = false; r.seen++; r.lastNew = t; } }
        r.x.push_back(int16_t(x)), r.y.push_back(int16_t(y)), r.d.push_back(uint8_t(d)), r.c.push_back(c), r.nw.push_back(first);
        for (int q = 0; q < 2; q++) lo[q] = std::min(lo[q], A(q, x, y)), hi[q] = std::max(hi[q], A(q, x, y));
        pre[0].push_back(lo[0]), pre[1].push_back(hi[0]), pre[2].push_back(lo[1]), pre[3].push_back(hi[1]);
        w.col[size_t(k)] ^= 1; d = c ? (d + 3) % 4 : (d + 1) % 4; x += dx[d], y += dy[d]; r.T = t + 1;
        if (r.te >= 0) continue;
        if (t + 1 >= 104) { const size_t q = size_t(t + 1 - 104); const int ux = x - r.x[q], uy = y - r.y[q]; if (r.d[q] == d && std::abs(ux) == 2 && std::abs(uy) == 2 && (eq == 0 || (ux == r.wx && uy == r.wy))) eq++, r.wx = ux, r.wy = uy; else eq = (r.d[q] == d && std::abs(ux) == 2 && std::abs(uy) == 2) ? (r.wx = ux, r.wy = uy, 1) : 0;
            if (eq >= 520 && r.seen == int(sq.size())) { const int ax = r.wx == r.wy ? 0 : 1; const size_t b = size_t(t + 1 - 520 - 104); const int v = A(ax, x, y); int sqlo = 1 << 30, sqhi = -(1 << 30); for (auto& p : sq) sqlo = std::min(sqlo, A(ax, p.x, p.y)), sqhi = std::max(sqhi, A(ax, p.x, p.y));
                    // extremes of the walk before the stretch (squares of the start are in lo/hi from the beginning)
                    if (r.wx > 0 ? v - 20 > pre[2 * ax + 1][b] : v + 20 < pre[2 * ax][b]) { r.te = t + 1; stop = std::min(most, t + 1 + more); } } } }
    r.ex = x, r.ey = y, r.ed = d; return r.te >= 0 && !r.edge && (!ordered || r.order); }
}
