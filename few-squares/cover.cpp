// cover K: every start with at most K black squares ends on the highway (a proof by cases, the cases are done here).
//
// The squares that are black at the start are named in the order in which the ant meets them. Behind each of them the ant wanders for a while and then
// runs on the highway for ever, unless it meets the next one. So the next one stands on a square of the finite part, or far out on the highway:
// p + j w, j = 0, 1, 2, ... (22 places per period, w = the shift of a period). Infinitely many starts, but the far ones behave alike:
//
// Surgery. Let v = (2,2) and a = x + y (or v = (2,-2) and a = x - y). Let every step of a walk with a value a in the zone lo..hi belong to a highway
// passage along +v or -v (that is: position(t + 104) = position(t) + w during the whole passage, 104 steps to spare at both ends). If hi - lo >= 18 + 4k,
// then the start in which the side a > hi is moved by -k v has the same walk, only that 104 k steps are missing in every passage. The same with +k v for every k.
// (On the highway the ant goes back by at most 9 values of a, so what it reads around the cut is read within the passage.)
// Zones on the two axes do not disturb each other: a passage along one axis spoils the zone of the other one.
//
// No contact. Let the walk behind the last black square stay on one side of a line inside such a zone: it reads no value below e, and the zone reaches down to lo <= e. What stands
// in the zone looks the same from the last square in every start of the family, so the start may be shortened by (e - lo) / 4 periods without any change of this walk.
//
// Lines. The general rule behind it. Every step changes the value by one, so it crosses one line between two values. Write down, for the line w between the values w - 1 and w, all its crossings in their order: where (the other value)
// and with which heading. If the lines w and w' = w + 4 k have the same list, and the strip w..w' - 1 contains no black square of the start and not the ant's first square, then
//   the start without this strip (the far side moved by -k v) has the walk that is made of the pieces of the old walk below w and above w', in turn; and the start in which the strip is repeated m times has the walk with m copies of its pieces.
//   Proof: a side of a line only answers what comes in, and the ant is always on one side only; by induction over the crossings all lines between two copies see the same list. Highway passages, slow rides along an old trail, turns: it does not matter what the ant does.
// Typical: a ride along an old trail with position(t + P) = position(t) + j v (P = 1780, j = 6). Then w and w + 4 j have the same list, and the starts are sorted by their length modulo a unit u: one of each kind is walked.
// Gaps on both axes: a piece may come earlier than before. The number of complete passages is written into the list too, and no step may cross lines of the zones of two gaps at once; then the lists of the other gap do not change:
//   let s1 < s2 be two steps outside of the gap, below and above. All crossings of w before s1 have numbers up to that of s1, so w' has as many, and they come before s2; so the order of s1 and s2 stays. The same for above and below.
// For a parent the number of the visit to the gap is written into the list. Then the lists agree at every moment when the ant is outside of the gap, and the zone (all lines w, w + 4 u in it have the same list) can be used for all its last squares.
//   If the last square itself lies in the zone, the lines closer to it than the largest step backwards ("back") are left out.
//
// So a far start stands for all longer ones, and for the shorter ones as far as its zone is clean. The rest is a finite number of cases.
#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <mutex>
#include <numeric>
#include <set>
#include <string>
#include <thread>
#include <vector>
using std::max; using std::min;
constexpr int DX[4] = {0, 1, 0, -1}, DY[4] = {1, 0, -1, 0}, PER = 104, BACK = 9, NEED = 18, SWING = 4 + BACK;
int K = 2, M = 40, LIMIT = 30000000, FAR = 600, HALF = 0; // HALF: how many periods both parts of a gap get around a new square, if the steps are longer than one period
inline int half_of(int unit) { return HALF && unit > 1 ? HALF : unit > 1 ? M + 2 * unit : M; }
struct P2 { int x, y; };
std::vector<P2> BG; // background squares, black at the start and without a name: the ant may meet them at any time or never. They count as touched, so no zone contains one, and no new square stands on one
inline int val(int ax, int x, int y) { return ax ? x - y : x + y; }
struct Gap { int ax, lo, hi, kfam, unit = 1, back = 0, id = -1, more = 0; int need() const { return NEED + (back ? 4 * unit : 0); } int swing() const { return back ? back + 4 : SWING; } }; // axis, values lo..hi known to be clean for the parent, the gap may be shortened by up to kfam periods, in steps of unit; need: how long a clean zone must be; back: 0 if the parent crosses the zone only on the plain highway, else the zone comes from the rule of the lines and this is the largest step backwards in it; id: its number in the book; more: by how many periods it has been made longer since it was made
struct Con { unsigned mask; int lim; };               // the gaps of the mask together may be shortened by up to lim periods
struct Book; struct Node { int l = 0, ng = 0, nc = 0; P2 p[6]; Gap g[6]; Con c[6]; int L[6] = {0, 0, 0, 0, 0, 0}, fam = -1; Book* book = nullptr; }; // L, fam, book: coordinates for the book, see book.h
// as text: the squares, the gaps [axis lowest..highest value -periods that it may lose /step ~largest step backwards] and the common limits (mask<=periods)
std::string show(const Node& n) { std::string s; char b[64]; for (int i = 0; i < n.l; i++) std::snprintf(b, 64, "%s%d,%d", i ? " " : "", n.p[i].x, n.p[i].y), s += b;
    for (int i = 0; i < n.ng; i++) { const Gap& g = n.g[i]; std::snprintf(b, 64, " [%c %d..%d -%d", g.ax ? 'b' : 'a', g.lo, g.hi, g.kfam), s += b; if (g.unit > 1) std::snprintf(b, 64, " /%d", g.unit), s += b; if (g.back) std::snprintf(b, 64, " ~%d", g.back), s += b; s += "]"; }
    for (int j = 0; j < n.nc; j++) std::snprintf(b, 64, " (%u<=%d)", n.c[j].mask, n.c[j].lim), s += b; return s; }
int kmax(const Node& n, int i) { int k = n.g[i].kfam; for (int j = 0; j < n.nc; j++) if (n.c[j].mask >> i & 1) k = min(k, n.c[j].lim); return k; }
Node shorten(const Node& n, int i, int k) { // gap i by k periods (k < 0: longer); the side of the ant's first square stays
    Node m = n; const int ax = n.g[i].ax, cut = n.g[i].lo; const bool up = 0 < cut; const int s = up ? -2 * k : 2 * k; auto far = [&](int v) { return up ? v >= cut : v < cut; };
    for (int q = 0; q < m.l; q++) if (far(val(ax, m.p[q].x, m.p[q].y))) m.p[q].x += s, m.p[q].y += ax ? -s : s;
    for (int j = 0; j < m.ng; j++) if (j != i && m.g[j].ax == ax && far(m.g[j].lo)) m.g[j].lo += 2 * s, m.g[j].hi += 2 * s;
    if (up) m.g[i].hi += 2 * s; else m.g[i].lo += 2 * s;
    m.g[i].kfam -= k, m.g[i].more -= k; if (m.g[i].id >= 0) m.L[m.g[i].id] -= k; for (int j = 0; j < m.nc; j++) if (m.c[j].mask >> i & 1) m.c[j].lim -= k;
    return m; }
Node drop(const Node& n, int i) { Node m = n; for (int j = i; j + 1 < m.ng; j++) m.g[j] = m.g[j + 1]; m.ng--; int q = 0; for (int j = 0; j < m.nc; j++) { unsigned k = m.c[j].mask; k = (k & ((1u << i) - 1)) | (k >> (i + 1) << i); if (k) m.c[q].mask = k, m.c[q].lim = m.c[j].lim, q++; } m.nc = q; return m; }

// FAIR: for every common limit and every gap of it, the other gaps of this limit together may lose no more than the limit. Then every length of a gap down to its own limit kfam occurs in the family without any other gap being longer;
// so the special lengths can be taken one after the other, up to kfam, and what is left when one of them is fixed is fair again (if gap i loses q <= kfam_i, the limit and the sums of the others both go down, the limit by not more).
// Without this rule a gap may lose more than the common limit if another gap is longer. The versions 1 to 3 overlooked these lengths (found by the second referee). lack: so many periods gap i is too short for the rule; if every gap gets what it lacks, the node is fair.
int lack(const Node& n, int i) { int d = 0; for (int j = 0; j < n.nc; j++) if (n.c[j].mask >> i & 1) { int s = -n.c[j].lim; for (int q = 0; q < n.ng; q++) if (q != i && (n.c[j].mask >> q & 1)) s += n.g[q].kfam; d = max(d, s); } return d; }
bool fair(const Node& n) { for (int i = 0; i < n.ng; i++) if (n.g[i].kfam < 0 || lack(n, i) > 0) return false; return true; }
Node widen(Node n) { int d[6]; for (int i = 0; i < n.ng; i++) d[i] = lack(n, i); for (int i = 0; i < n.ng; i++) if (d[i] > 0) { const int u = n.g[i].unit; n = shorten(n, i, -((d[i] + u - 1) / u * u)); } return n; }

std::vector<uint8_t> WORD; // the turns of one period of the highway, twice in a row
std::map<int, std::array<long, 3>> units; // for the slow rides: unit -> how often, how many kinds of lengths, largest step backwards
std::atomic<long> cnt_less{0}, steps_kind[2], cnt_ride, cnt_node[8], cnt_quick, cnt_slow, cnt_exc, steps_quick, steps_slow, cnt_bad, cnt_enl, longest, cnt_unfair, cnt_wrong; std::mutex mu; int BOOKS = 1; // BOOKS: every node and every case gets a book (book.h)
void note(const char* what, const Node& n, long a = 0, long b = 0) { std::lock_guard<std::mutex> l(mu); if (++cnt_bad < 2000) std::printf("OPEN %s | %s | %ld %ld\n", what, show(n).c_str(), a, b), std::fflush(stdout); }
void record(long s, const Node& n, int x, int y) { long o = longest.load(); while (s > o && !longest.compare_exchange_weak(o, s)) {} if (s > o) { std::lock_guard<std::mutex> l(mu); std::printf("longest %ld steps behind the last square: %s + %d,%d\n", s, show(n).c_str(), x, y); std::fflush(stdout); } }

std::atomic<long> cnt_short{0}, cnt_newbad{0}, cnt_other{0}; // zones without contact with fewer than four values; how often the wider guard forbids a line that was allowed
const char* const VERSION = "version 5 of 26 December 2026: fair limits, the growth of a gap is counted, a book for every node, at least four values without contact";
#ifndef PLANE
#define PLANE 8192
#endif
constexpr int S = PLANE, OF = 2 * S;
uint64_t ROT[PER][2]; std::atomic<long> cnt_words{0}; // the 104 rotations of the word of the highway: 64 turns, 40 turns; how many passages have been compared with them
struct St { int s1, s2, wx, wy; };
struct Sim { std::vector<int> X, Y; std::vector<uint8_t> D, F; std::vector<St> st; std::vector<uint8_t> irr[2]; int T, tl, te, wx, wy, old[4]; bool ok, less; }; // less: the ant ends on the highway without having met all squares
#if PLANE > 16384
// a board in blocks for very long gaps: blocks are made when the ant comes, and they are empty again after the walk
struct Blocks { static constexpr int B = 7, N = 1 << B, TOP = S >> B; std::vector<uint8_t*> top; Blocks() : top(size_t(TOP) * TOP, nullptr) {} ~Blocks() { for (uint8_t* p : top) std::free(p); }
    uint8_t& at(int x, int y) { uint8_t*& p = top[size_t((y + S / 2) >> B) * TOP + size_t((x + S / 2) >> B)]; if (!p) p = (uint8_t*)std::calloc(1, size_t(N) * N); return p[size_t(y & (N - 1)) << B | size_t(x & (N - 1))]; } };
thread_local Blocks blocks;
#else
thread_local std::vector<uint8_t> big;
#endif
// the whole walk of a start: positions, first visits, passages; it stops `more` periods behind the point where the ant is on the highway beyond everything else
bool simulate(const Node& n, Sim& s, int more) {
    s.st.clear(); s.ok = s.less = false; s.te = -1; s.tl = -1; const int H = S / 2;
#if PLANE > 16384
    Blocks& bl = blocks; auto at = [&](int x, int y) -> uint8_t& { return bl.at(x, y); };
#else
    if (big.empty()) big.assign(size_t(S) * S, 0);
    uint8_t* const board = big.data(); auto at = [&](int x, int y) -> uint8_t& { return board[size_t(y + H) * S + x + H]; };
#endif
    for (int i = 0; i < n.l; i++) if (std::abs(n.p[i].x) > H - 4 || std::abs(n.p[i].y) > H - 4) { note("outside", n); return false; }
    for (const P2& q : BG) at(q.x, q.y) = 5; for (int i = 0; i < n.l; i++) { if (at(n.p[i].x, n.p[i].y)) { note("on a background square", n); for (const P2& q : BG) at(q.x, q.y) = 0; for (int j = 0; j < i; j++) at(n.p[j].x, n.p[j].y) = 0; return false; } at(n.p[i].x, n.p[i].y) = 1; }
    size_t cap = s.X.capacity() < 65536 ? 65536 : s.X.capacity(); int *X, *Y; uint8_t *D, *F; auto room = [&] { s.X.resize(cap), s.Y.resize(cap), s.D.resize(cap), s.F.resize(cap); X = s.X.data(), Y = s.Y.data(), D = s.D.data(), F = s.F.data(); }; room();
    int x = 0, y = 0, d = 0, run = 0, wx = 0, wy = 0, seen = 0, end = LIMIT; bool order = true; int e[4] = {1 << 30, -(1 << 30), 1 << 30, -(1 << 30)}, f[4] = {0, 0, 0, 0}; const char* why = nullptr; for (const P2& q : BG) e[0] = min(e[0], q.x + q.y), e[1] = max(e[1], q.x + q.y), e[2] = min(e[2], q.x - q.y), e[3] = max(e[3], q.x - q.y);
    int other = -1; auto highway = [&](const uint8_t* d) { if (WORD.empty()) return true; uint64_t h[2] = {0, 0}; for (int i = 0; i < PER; i++) h[i >= 64] = h[i >= 64] << 1 | uint64_t(((d[i] + 1 - d[i + 1]) & 3) != 0); cnt_words++; for (auto& r : ROT) if (r[0] == h[0] && r[1] == h[1]) return true; return false; }; // is this passage the known highway?
    int t = 0; for (;; t++) { if (size_t(t) >= cap) cap *= 2, room();
        const int a = x + y, b = x - y;
        if (t >= PER) { const int ux = x - X[t - PER], uy = y - Y[t - PER]; const bool good = (D[t - PER] == d) & (ux == 2 || ux == -2) & (uy == 2 || uy == -2);
            if (good | (run != 0)) { if (good && run && ux == wx && uy == wy) run++; else { if (run >= 2 * PER) { s.st.push_back({t - run - PER, t - 1, wx, wy}); if (!highway(D + t - run - PER)) other = t - run - PER; } run = good ? 1 : 0, wx = ux, wy = uy; if (good) std::memcpy(f, e, sizeof f); }
                if (s.te < 0 && run >= 3 * PER) { const int ax = wx == wy ? 0 : 1, v = ax ? b : a, up = wx > 0; if (up ? v - BACK > f[2 * ax + 1] : v + BACK < f[2 * ax]) {
                    // beyond everything touched before. If it is also beyond the squares that the ant has not met, it never meets them: a start with fewer squares
                    if (seen < n.l) { bool past = true; for (int i = 0; i < n.l && past; i++) if (!(at(n.p[i].x, n.p[i].y) & 2)) { const int q = val(ax, n.p[i].x, n.p[i].y); past = up ? v - BACK > q : v + BACK < q; } if (past) { s.less = true; break; } }
                    else s.te = t, end = t + more * PER; } } } }
        if (t >= end) break;
        if (s.te < 0) e[0] = min(e[0], a), e[1] = max(e[1], a), e[2] = min(e[2], b), e[3] = max(e[3], b);
        if ((unsigned(x + H - 4) > unsigned(2 * H - 8)) | (unsigned(y + H - 4) > unsigned(2 * H - 8))) { why = "board"; break; }
        uint8_t& q = at(x, y); X[t] = x, Y[t] = y, D[t] = uint8_t(d), F[t] = uint8_t((q & 6) == 0);
        if ((q & 7) == 1) { int i = 0; while (i < n.l && (n.p[i].x != x || n.p[i].y != y)) i++; if (i != seen) order = false; seen++; s.tl = t; }
        const int c = q & 1; q = uint8_t((q ^ 1) | 2); d = (d + 1 + 2 * c) & 3; x += DX[d], y += DY[d]; }
    s.T = t; s.wx = wx, s.wy = wy; if (!why && s.te < 0 && !s.less) why = "long";
    for (int i = 0; i < t; i++) at(X[i], Y[i]) = 0; for (int i = 0; i < n.l; i++) at(n.p[i].x, n.p[i].y) = 0; for (const P2& q : BG) at(q.x, q.y) = 0;
    steps_slow += t; if (why) { note(why, n, t, seen); return false; }
    if (s.less) { if (n.ng) note("fewer squares", n, t, seen); else cnt_less++; return false; } // a single start: the same walk as with at most K - 1 squares, done there. A family with gaps should never come here
    if (!order || seen != n.l) { note("order", n, seen); return false; }
    if (other >= 0) { note("ANOTHER WORD IN A PASSAGE", n, other); return false; }
    s.st.push_back({t + 1 - run - PER, 1 << 30, wx, wy});
    if (!WORD.empty()) { uint8_t w[PER]; for (int i = 0; i < PER; i++) w[i] = uint8_t(((D[s.te - PER + i] + 1 - (s.te - PER + i + 1 < t ? D[s.te - PER + i + 1] : d)) & 3) != 0); bool hit = false; for (int r = 0; r < PER && !hit; r++) hit = !std::memcmp(w, WORD.data() + r, PER); if (!hit) { note("ANOTHER HIGHWAY", n); return false; } }
    // which values of a and of b are touched by a step outside of the passages along this axis
    for (auto& v : s.irr) v.assign(2 * OF, 0); s.old[0] = s.old[2] = 1 << 30, s.old[1] = s.old[3] = -(1 << 30); uint8_t *i0 = s.irr[0].data() + OF, *i1 = s.irr[1].data() + OF;
    for (int u = 0; u < s.te; u++) { const int a = X[u] + Y[u], b = X[u] - Y[u]; s.old[0] = min(s.old[0], a), s.old[1] = max(s.old[1], a), s.old[2] = min(s.old[2], b), s.old[3] = max(s.old[3], b); }
    for (const P2& q : BG) { const int a = q.x + q.y, b = q.x - q.y; s.old[0] = min(s.old[0], a), s.old[1] = max(s.old[1], a), s.old[2] = min(s.old[2], b), s.old[3] = max(s.old[3], b); i0[a] = i1[b] = 1; }
    int u = 0; for (const St& q : s.st) { const int from = min(q.s1 + PER, t), to = q.s2 == 1 << 30 ? t : min(q.s2 - PER + 1, t), ax = q.wx == q.wy ? 0 : 1; if (to <= from) continue; for (; u < from; u++) i0[X[u] + Y[u]] = i1[X[u] - Y[u]] = 1; if (ax) for (; u < to; u++) i0[X[u] + Y[u]] = 1; else for (; u < to; u++) i1[X[u] - Y[u]] = 1; } for (; u < t; u++) i0[X[u] + Y[u]] = i1[X[u] - Y[u]] = 1;
    s.ok = true; return true; }
// the lists of the crossings as hashes, for the lines lo..hi + 1 of one axis. mode 0: only places and headings; 1: with the number of complete passages through lo..hi; 2: with the number of the visit to lo..hi
struct H2 { uint64_t a, b; bool operator==(const H2& o) const { return a == o.a && b == o.b; } };
// the same lists written out: whenever two hashes are equal, the lists themselves are compared
struct Raw { std::vector<uint32_t> at, line; std::vector<uint64_t> all, c; std::vector<uint8_t> ever; // ever: crossed by the last highway for ever
    void sort(size_t n) { at.assign(n + 1, 0); for (uint32_t l : line) at[l + 1]++; for (size_t l = 0; l < n; l++) at[l + 1] += at[l]; std::vector<uint32_t> p(at.begin(), at.end() - 1); c.resize(all.size()); for (size_t i = 0; i < all.size(); i++) c[p[line[i]]++] = all[i]; }
    bool same(size_t a, size_t b) const { const size_t n = at[a + 1] - at[a]; return !ever[a] && !ever[b] && n == at[b + 1] - at[b] && (!n || !std::memcmp(&c[at[a]], &c[at[b]], n * sizeof c[0])); } };
std::atomic<long> cnt_exact{0}, cnt_clash{0}, cnt_share{0}, cnt_two{0}, cnt_beyond{0}, cnt_lost{0}; // beyond: lengths beyond cut with a pair of lines; lost: special lengths that the first version walked with too few lengths of an earlier gap
void crossings(const Sim& s, int ax, int lo, int hi, int mode, std::vector<H2>& H, Raw* raw = nullptr) {
    const int n = hi - lo + 2; H.assign(size_t(n), H2{0x9e3779b97f4a7c15ull, 0xc2b2ae3d27d4eb4full}); if (raw) raw->all.clear(), raw->line.clear(), raw->ever.assign(size_t(n), 0); int num = 0, side = 0 < lo ? -1 : 1; bool in = false; int a = val(ax, s.X[0], s.Y[0]);
    for (int t = 1; t < s.T; t++) { const int b = val(ax, s.X[t], s.Y[t]); if (mode == 2) { const bool now = b >= lo && b <= hi; if (now && !in) num++; in = now; } else if (mode == 1) { if (b < lo && side > 0) side = -1, num++; else if (b > hi && side < 0) side = 1, num++; }
        const int l = max(a, b) - lo; a = b; if (l < 0 || l >= n) continue; const uint64_t c = uint64_t(uint32_t(val(1 - ax, s.X[t], s.Y[t]) + (1 << 20))) << 2 | s.D[t] | uint64_t(uint32_t(num)) << 32; H2& h = H[size_t(l)]; if (raw) raw->all.push_back(c), raw->line.push_back(uint32_t(l));
        h.a = (h.a ^ c) * 0xff51afd7ed558ccdull, h.a ^= h.a >> 32; h.b = (h.b + c) * 0xc4ceb9fe1a85ec53ull, h.b ^= h.b >> 29; }
    if ((s.wx == s.wy ? 0 : 1) != ax) for (int t = max(s.te, 1); t < s.T; t++) { const int l = max(val(ax, s.X[t - 1], s.Y[t - 1]), val(ax, s.X[t], s.Y[t])) - lo; if (l >= 0 && l < n) { H[size_t(l)] = {uint64_t(l), 0}; if (raw) raw->ever[size_t(l)] = 1; } }
    if (raw) raw->sort(size_t(n)); } // the last highway crosses these lines for ever
// the largest step backwards during a visit to x..y (the strip whose visits are counted in the lists) that touches lo..hi, the part of it that is kept as the zone. Found by the referee: it is not enough to look at the visits to lo..hi.
//   Let r be this number, let the new square q lie at the value v in x..y above hi, and let l be a line of the zone with l <= v - r. If the ant came from below, it does not go below v - r any more in this visit, so all crossings of l in it lie before q is met.
//   If it came from above, it has not been below v - r in this visit, so all of them lie behind. So two such lines have been crossed equally often when q is met.
int retreat(const Sim& s, int ax, int x, int y, int lo, int hi) { int most = 0, top = 0, dir = 0; int a = val(ax, s.X[0], s.Y[0]); for (int t = 1; t < s.T; t++) { const int b = val(ax, s.X[t], s.Y[t]); if (b < x || b > y) dir = 0; else { if (!dir) dir = a < x ? 1 : -1, top = dir * b; top = max(top, dir * b); const int from = dir * b, l = dir > 0 ? lo : -hi, h = dir > 0 ? hi : -lo; if (top >= l && from <= h) most = max(most, top - from); } a = b; } return most; }
// the longest clean run of values inside the zone of a gap
void clean(const Sim& s, const Gap& g, int& lo, int& hi) { lo = 0, hi = -1; int from = g.lo; for (int v = g.lo; v <= g.hi + 1; v++) if (v > g.hi || s.irr[g.ax][v + OF]) { if (v - 1 - from > hi - lo) lo = from, hi = v - 1; from = v + 1; } }

constexpr int BO = 4096, BW = 128; // values of a and b from -4096 to 4095 as bits
struct Bits { uint64_t w[BW]; void clear() { std::memset(w, 0, sizeof w); } bool get(int v) const { v += BO; return v < 0 || v >= 64 * BW || (w[v >> 6] >> (v & 63) & 1); }
    void range(int a, int b) { a = max(a + BO, 0), b = min(b + BO, 64 * BW - 1); if (a > b) return; const int i = a >> 6, j = b >> 6; const uint64_t p = ~0ull << (a & 63), q = ~0ull >> (63 - (b & 63)); if (i == j) w[i] |= p & q; else { w[i] |= p; for (int k = i + 1; k < j; k++) w[k] = ~0ull; w[j] |= q; } } };
struct Leaf { long steps; int all[4], wx, wy; Bits irr[2]; }; // irr: the values of a and b that are touched outside of highway passages along that axis (rounded up), all: lowest and highest a and b
// a quick walk behind the last black square, in whole periods of 104 steps; pe: lowest and highest a and b of everything before
template <int LG> bool quick(uint8_t* w, int x0, int y0, int d, const int* pe, Leaf& L) {
    constexpr int Q = 1 << LG, QH = Q / 2;
    static const int ST[4] = {Q, 1, -Q, -1}; int pos = (y0 + QH) * Q + x0 + QH, run = 0; long t = 0; uint64_t p0 = 0, p1 = 0; int pd = -1; L.irr[0].clear(), L.irr[1].clear();
    int e[4], o[4], c[4], l[4]; { const int a = x0 + y0, b = x0 - y0; e[0] = e[1] = a, e[2] = e[3] = b; } std::memcpy(o, e, sizeof o); std::memcpy(l, e, sizeof l); bool waiting = false; bool ok = false; constexpr int SL = 4; // between two looks, 8 steps apart, the ant is at most 4 values further out
    while (t < 3000000) { { const int x = (pos & (Q - 1)) - QH, y = (pos >> LG) - QH, a = x + y, b = x - y; c[0] = c[1] = a, c[2] = c[3] = b; } const int d0 = d, from = pos; uint64_t h = 0, h0 = 0;
        for (int k = 0; k < 13; k++) { for (int j = 0; j < 8; j++) { const int q = w[pos]; w[pos] = uint8_t(q ^ 1); h = h << 1 | unsigned(q); d = (d + 1 + 2 * q) & 3; pos += ST[d]; } if (k == 7) h0 = h, h = 0;
            const int x = (pos & (Q - 1)) - QH, y = (pos >> LG) - QH, a = x + y, b = x - y; c[0] = min(c[0], a), c[1] = max(c[1], a), c[2] = min(c[2], b), c[3] = max(c[3], b); }
        t += PER; const int x = pos & (Q - 1), y = pos >> LG; const bool same = d0 == pd && h0 == p0 && h == p1 && d == d0; // the same period once more
        if (!same) { run = 0; std::memcpy(o, e, sizeof o); } else run++; // o: everything before the first of the equal periods
        const int f = pos - from; const bool diag = f == 2 * Q + 2 || f == 2 * Q - 2 || f == -2 * Q + 2 || f == -2 * Q - 2; const int dx = f == 2 * Q + 2 || f == -2 * Q + 2 ? 2 : -2, dy = f > 0 ? 2 : -2, ax = dx == dy ? 0 : 1;
        // the period before this one is a passage if it is equal to its two neighbours
        if (waiting) { const bool pass = run >= 2 && diag; if (!pass || ax != 0) L.irr[0].range(l[0] - SL, l[1] + SL); if (!pass || ax != 1) L.irr[1].range(l[2] - SL, l[3] + SL); }
        std::memcpy(l, c, sizeof l); waiting = true; for (int i = 0; i < 4; i += 2) e[i] = min(e[i], c[i]), e[i + 1] = max(e[i + 1], c[i + 1]); p0 = h0, p1 = h, pd = d0;
        if (x < 120 || x >= Q - 120 || y < 120 || y >= Q - 120) break;
        if (run >= 2 && diag) { const int v = val(ax, x - QH, y - QH); if (dx > 0 ? v - BACK > max(o[2 * ax + 1] + SL, pe[2 * ax + 1]) : v + BACK < min(o[2 * ax] - SL, pe[2 * ax])) { bool hit = false; for (int r = 0; r < PER && !hit; r++) hit = ROT[r][0] == h0 && ROT[r][1] == h; if (hit) { ok = true; L.wx = dx, L.wy = dy; L.irr[1 - ax].range(l[2 - 2 * ax] - SL, l[3 - 2 * ax] + SL); break; } } } }
    for (int i = 0; i < 4; i++) L.all[i] = e[i] + (i & 1 ? SL : -SL); L.steps = t; steps_quick += t; return ok; }

void explore(const Node& n, std::vector<Node>* out, int stop);
void write(FILE* f, const Node& n) { std::fprintf(f, "%d %d %d", n.l, n.ng, n.nc); for (int i = 0; i < n.l; i++) std::fprintf(f, " %d %d", n.p[i].x, n.p[i].y); for (int i = 0; i < n.ng; i++) std::fprintf(f, " %d %d %d %d %d %d", n.g[i].ax, n.g[i].lo, n.g[i].hi, n.g[i].kfam, n.g[i].unit, n.g[i].back); for (int i = 0; i < n.nc; i++) std::fprintf(f, " %u %d", n.c[i].mask, n.c[i].lim); std::fputc('\n', f); }
bool read(FILE* f, Node& n) { n = Node{}; if (std::fscanf(f, "%d %d %d", &n.l, &n.ng, &n.nc) != 3) return false; bool ok = n.l <= 6 && n.ng <= 6 && n.nc <= 6; for (int i = 0; i < n.l && ok; i++) ok = std::fscanf(f, "%d %d", &n.p[i].x, &n.p[i].y) == 2; for (int i = 0; i < n.ng && ok; i++) ok = std::fscanf(f, "%d %d %d %d %d %d", &n.g[i].ax, &n.g[i].lo, &n.g[i].hi, &n.g[i].kfam, &n.g[i].unit, &n.g[i].back) == 6; for (int i = 0; i < n.nc && ok; i++) ok = std::fscanf(f, "%u %d", &n.c[i].mask, &n.c[i].lim) == 2; if (!ok) std::printf("WRONG: a broken line\n"); return ok; }
// work for another program (rest.cpp), one line each. kind 0: all last squares behind the parent n; 1: the families `keys` of last squares in gap a; 2: the families of far last squares in the set a; 3: the start n with K squares, and what its gaps stand for
struct Case { int kind = 0, a = 0; std::vector<std::pair<int, int>> keys; Node n; };
void write(FILE* f, const Case& c) { std::fprintf(f, "%d %d %zu ", c.kind, c.a, c.keys.size()); for (auto& [x, y] : c.keys) std::fprintf(f, "%d %d ", x, y); write(f, c.n); }
bool read(FILE* f, Case& c) { size_t k; c = Case{}; if (std::fscanf(f, "%d %d %zu", &c.kind, &c.a, &k) != 3) return false; for (size_t i = 0; i < k; i++) { int x, y; if (std::fscanf(f, "%d %d", &x, &y) != 2) break; c.keys.push_back({x, y}); } if (c.keys.size() != k || !read(f, c.n)) { std::printf("WRONG: a broken line\n"); return false; } return true; }
thread_local std::vector<Sim*> sims; thread_local int depth = 0;
void (*settled)(const Node&) = nullptr; // for the tests: a family of starts with K squares that one walk settles
#include "book.h"
void report(const Node& c) { if (c.book) enter(*c.book, c); if (settled) settled(c); }
struct Own { Book* b = nullptr; ~Own() { release(b); } };
struct Lease { Sim* s; Lease() { if (depth == int(sims.size())) sims.push_back(new Sim); s = sims[depth++]; } ~Lease() { depth--; } };

int TEST = 0; std::atomic<long> cnt_test;
// the walk of shorten(m, i, k) must be the walk s without the strip w..w + 4 k - 1 (for k < 0 the other way round): the pieces of the longer walk on the two sides, in turn, are compared with the shorter walk, step by step, from the first step to the last
// apart: the rule without contact; then the walk behind the last square must be the same step by step, seen from that square
void same(const Node& m, const Sim& s, int i, int k, bool apart, int w = 0) { Lease ls; Sim& z = *ls.s; const Node c = shorten(m, i, k); cnt_test++; if (!simulate(c, z, 1)) { cnt_wrong++; note("TEST no walk", c, i, k); return; }
    if (apart) { const P2 p = m.p[m.l - 1], q = c.p[c.l - 1]; const int n = min(s.te - s.tl, z.te - z.tl); bool fine = z.wx == s.wx && z.wy == s.wy && z.st.back().s1 - z.tl == s.st.back().s1 - s.tl; /* the last highway begins at the same step; when it counts as known depends on what has been touched before */ for (int u = 0; u <= n && fine; u++) fine = z.X[z.tl + u] - q.x == s.X[s.tl + u] - p.x && z.Y[z.tl + u] - q.y == s.Y[s.tl + u] - p.y && z.D[z.tl + u] == s.D[s.tl + u]; if (!fine) { cnt_wrong++; note("TEST differs behind the last square", c, i, k); } return; }
    const Sim &L = k < 0 ? z : s, &Q = k < 0 ? s : z; const Gap g = m.g[i]; const int kk = std::abs(k), end = w + 4 * kk; const bool up = 0 < g.lo; if (!up && k < 0) w -= 4 * kk; const int w2 = !up && k < 0 ? end - 4 * kk : end; // the ant's side stays where it is; w..w2 - 1: the strip in the frame of the longer walk
    const int sx = up ? -2 * kk : 2 * kk, sy = g.ax ? -sx : sx; auto side = [&](int t) { const int v = val(g.ax, L.X[t], L.Y[t]); return v < w ? -1 : v >= w2 ? 1 : 0; }; const int near = up ? -1 : 1; int at[2] = {0, 0}, now = near, u = 0; bool fine = true;
    while (fine && u < Q.T) { int& t = at[now > 0]; while (t < L.T && side(t) != now) t++; if (t >= L.T) break; const bool far = now != near; for (; t < L.T && side(t) == now && u < Q.T && fine; t++, u++) fine = Q.X[u] == L.X[t] + (far ? sx : 0) && Q.Y[u] == L.Y[t] + (far ? sy : 0) && Q.D[u] == L.D[t]; now = -now; }
    if (!fine || u < Q.T - 40 * PER) { cnt_wrong++; note(fine ? "TEST ends early" : "TEST differs", c, i, k); } }
// the walk of n with its gaps long enough; m = n with the zones and with the shortenings that this walk covers; the others are done here as cases of their own (not for gap `skip`)
// 0: open, 1: done, 2: gap `skip` needs steps of several periods: sorted by the length modulo the step, everything has been done here
bool (*give)(const Node&) = nullptr; // another thread is free and takes this start with K squares
int settle(Node n, Node& m, Sim& s, int more, int skip, std::vector<Node>* out, int stop) {
    if (!fair(n)) { cnt_unfair++; n = widen(n); if (!fair(n)) { note("limits that are not fair", n); return 0; } }
    enum { APART, CLEAN, LINES }; int lo[6], hi[6], cut[6], how[6]; std::vector<H2> H[6]; Raw raw[6]; const bool leaf = n.l == K; // how: which rule; cut: by how many periods this walk may be shortened
    bool both = false; for (int i = 1; i < n.ng; i++) both |= n.g[i].ax != n.g[0].ax;
    auto equal = [&](int i, int a, int b) { if (!(H[i][size_t(a)] == H[i][size_t(b)])) return false; cnt_exact++; if (raw[i].same(size_t(a), size_t(b))) return true; cnt_clash++; return false; };
    auto pair = [&](int i, int k) { const int n1 = int(H[i].size()) - 4 * k; for (int w = 0; w < n1; w++) if (equal(i, w, w + 4 * k)) return w; return -1; }; // two lines with the same list, k periods apart
    // the lengths of gap i are sorted by their length modulo `all` periods: the other kinds are done here as cases of their own. false: this was gap `skip`, and everything is done
    auto sorted = [&](int i, int all) { Gap& g = n.g[i]; const int old = g.unit; if (all == old) return true; cnt_ride++; { std::lock_guard<std::mutex> l(mu); auto& c = units[all]; c[0]++, c[1] += all / old; }
        for (int q = i == skip ? 0 : old; q < all; q += old) { Node c = shorten(n, i, -q); c.g[i].unit = all; if (!(give && leaf && give(c))) explore(c, out, stop); } if (i == skip) return false; g.unit = all, m.g[i].unit = all; return true; };
    auto taken = [&](int i, int x, int y, int all) { lo[i] = x, hi[i] = y; int k = all; while (k <= kmax(n, i) && pair(i, k) >= 0) k += all; cut[i] = k - all; }; // a start with K squares: it may be shortened by k periods if two lines k periods apart have the same list
    bool share = false; // a parent with gaps on both axes, and the first choice of zones has failed: a gap leaves out the lines that long passages of the other axis use, so that both axes find room
    int rank[6]; // in which order the gaps are changed: ready ones, then those of one axis, then those of the other
    for (;;) { if (!simulate(n, s, more)) return s.less && !n.ng ? 1 : 0; bool again = false; m = n; int e[4] = {1 << 30, -(1 << 30), 1 << 30, -(1 << 30)}; if (n.ng) for (int t = max(s.tl, 0); t < s.T; t++) { const int a = s.X[t] + s.Y[t], b = s.X[t] - s.Y[t]; e[0] = min(e[0], a), e[1] = max(e[1], a), e[2] = min(e[2], b), e[3] = max(e[3], b); }
        int us1[6], us2[6], gu1[6], gu2[6]; bool ready[6]; // the values that a gap uses; gu: at least four values without contact, so that a period put in is a copy of protected steps
        // The rule without contact in a zone with a slow ride (back > 0): the walk may make more or fewer steps on the far side. That could change the lists of a gap on the other axis, so then the rule of the lines is used with the whole walk.
        // And not for a parent: its zone may be its own one (rest.cpp gives settled parents to explore() once more), not that of the start with one square less.
        for (int i = 0; i < n.ng; i++) { Gap& g = n.g[i]; how[i] = APART, ready[i] = true; const int v = val(g.ax, n.p[n.l - 1].x, n.p[n.l - 1].y), a = e[2 * g.ax], b = e[2 * g.ax + 1]; const bool away = (s.wx == s.wy ? 0 : 1) == g.ax, up = s.wx > 0, free = !g.back || (leaf && !both);
            if (free && v > g.hi && a >= g.lo && !(away && !up)) { lo[i] = g.lo, hi[i] = min(a - 1, g.hi), cut[i] = (min(a, g.hi + 1) - g.lo) / 4 / g.unit * g.unit, us1[i] = lo[i], us2[i] = hi[i], gu1[i] = us1[i], gu2[i] = max(us2[i], g.lo + 3); if (g.hi - g.lo < 3) gu1[i] = min(g.lo, g.hi - 3); continue; }
            if (free && v < g.lo && b <= g.hi && !(away && up)) { lo[i] = max(b + 1, g.lo), hi[i] = g.hi, cut[i] = (g.hi - max(b, g.lo - 1)) / 4 / g.unit * g.unit, us1[i] = lo[i], us2[i] = hi[i], gu2[i] = us2[i], gu1[i] = min(us1[i], g.hi - 3); if (g.hi - g.lo < 3) gu2[i] = max(g.hi, g.lo + 3); continue; }
            how[i] = CLEAN; clean(s, g, lo[i], hi[i]); if (!g.back && g.unit == 1 && hi[i] - lo[i] >= NEED) { cut[i] = (hi[i] - lo[i] - NEED) / 4, us1[i] = gu1[i] = lo[i], us2[i] = gu2[i] = hi[i]; continue; } ready[i] = false; }
        for (int i = 0; i < n.ng; i++) rank[i] = 0;
        // Gaps on both axes, a start with K squares: they are changed one after the other, first the ready ones, then the others of the axis `first`, then those of the other axis.
        // The middle group: a gap uses a run of lines x..y + 1 that no step crosses inside the zone of a ready gap of the other axis, and the number of complete passages through x..y is in its lists.
        //   So all steps outside of x..y keep their order when it is changed (see above). `most`: lines that are crossed together with more than 1 / most of the lines of a gap of the last group are left out, too: there is a long passage.
        // The last group: a gap may compare every line that no step crosses inside the zone of a gap of the other axis. All these are changed before it, and then the list of the line stays the same, as its steps keep their order.
        //   What happens between two such lines does not matter. An example is a wide ride: in every period the ant runs through the whole other gap and comes back.
        if (leaf && both) { bool all = true; int ax0 = 0; for (int i = n.ng; i-- > 0;) if (!ready[i]) all = false, ax0 = n.g[i].ax; if (all) break; struct { int x, y, unit; } z[6]; int z1[6], z2[6];
            auto line = [&](int ax, int t) { return max(val(ax, s.X[t - 1], s.Y[t - 1]), val(ax, s.X[t], s.Y[t])); }; // step t crosses this line
            auto plan = [&](int first, int most) { for (int j = 0; j < n.ng; j++) if (ready[j]) z1[j] = us1[j], z2[j] = us2[j];
                for (int group : {1, 2}) for (int i = 0; i < n.ng; i++) if (!ready[i] && (n.g[i].ax == first) == (group == 1)) { const Gap& g = n.g[i]; const int nl = g.hi - g.lo + 2; std::vector<uint8_t> bad(size_t(nl), 0); int x = g.lo, y = g.hi;
                    for (int j = 0; j < n.ng; j++) if (n.g[j].ax != g.ax) { const Gap& f = n.g[j];
                        if (ready[j] || group == 2) { for (int t = 1; t < s.T; t++) { const int q = line(f.ax, t), l = line(g.ax, t) - g.lo; if (q >= z1[j] && q <= z2[j] + 1 && l >= 0 && l < nl) bad[size_t(l)] = 1; } if (ready[j] && (gu1[j] < us1[j] || gu2[j] > us2[j])) { cnt_short++; if (f.hi - f.lo < 3) cnt_other++; bool hit = false; for (int t = 1; t < s.T; t++) { const int q = line(f.ax, t), l = line(g.ax, t) - g.lo; if (q >= gu1[j] && q <= gu2[j] + 1 && l >= 0 && l < nl && !bad[size_t(l)]) bad[size_t(l)] = 1, hit = true; } if (hit) { cnt_newbad++; if (cnt_newbad < 20) { std::lock_guard<std::mutex> l(mu); std::printf("GUARD plan %d %d: %s\n", i, j, show(n).c_str()); std::fflush(stdout); } } } }
                        else if (most) { const int W = f.hi - f.lo + 2; std::vector<uint8_t> grid(size_t(nl) * size_t(W), 0); std::vector<int> used(size_t(nl), 0);
                            for (int t = 1; t < s.T; t++) { const int q = line(f.ax, t) - f.lo, l = line(g.ax, t) - g.lo; if (q < 0 || q >= W || l < 0 || l >= nl) continue; uint8_t& b = grid[size_t(l) * size_t(W) + size_t(q)]; if (!b) b = 1, used[size_t(l)]++; }
                            for (int l = 0; l < nl; l++) if (used[size_t(l)] > W / most) bad[size_t(l)] = 1; } }
                    if (group == 1) { int from = 0, best = -1, at = 0; for (int l = 0; l <= nl; l++) if (l == nl || bad[size_t(l)]) { if (l - from > best) best = l - from, at = from; from = l + 1; } x = g.lo + at, y = x + best - 2; }
                    z1[i] = x, z2[i] = y; if (y - x < 4 * g.unit) return i; crossings(s, g.ax, x, y, group == 1 ? 1 : 0, H[i], &raw[i]); if (group == 2) for (int l = 0; l < nl; l++) if (bad[size_t(l)]) H[i][size_t(l)] = {uint64_t(l), 1}, raw[i].ever[size_t(l)] = 1;
                    int u = g.unit; const int N = int(H[i].size()); while (4 * u < N && pair(i, u) < 0) u += g.unit; if (4 * u >= N) return i; z[i] = {x, y, u}; }
                return -1; };
            int fail = -1, first = -1; auto len = [&](int i) { return (n.g[i].hi - n.g[i].lo) / 4; }; // fail: the shortest gap that has been too short
            for (int most : {0, 8, 5, 3, 2}) for (int f : {ax0, 1 - ax0}) if (first < 0) { const int i = plan(f, most); if (i < 0) first = f; else if (fail < 0 || len(i) < len(fail)) fail = i; if (i >= 0 && !most && f == ax0) cnt_share++; }
            if (first < 0) { if (len(fail) > FAR) { note("NOT CLEAN", n, fail, s.te); return 0; } const int u = n.g[fail].unit; n = shorten(n, fail, -(max(M, len(fail)) + u - 1) / u * u); cnt_enl++; continue; }
            for (int i = 0; i < n.ng; i++) if (!ready[i]) { how[i] = LINES, rank[i] = n.g[i].ax == first ? 1 : 2; if (!sorted(i, z[i].unit)) return 2; taken(i, z[i].x, z[i].y, z[i].unit); }
            break; }
        for (int i = 0; i < n.ng && !again; i++) if (!ready[i]) { Gap& g = n.g[i]; how[i] = LINES; const int len = (g.hi - g.lo) / 4; int x = g.lo, y = g.hi; // the crossings of the lines x..y + 1
            if (both) { std::vector<uint8_t> bad(size_t(y - x + 2), 0); for (int j = 0; j < n.ng; j++) if (ready[j] && n.g[j].ax != g.ax) { const int oa = n.g[j].ax; for (int t = 1; t < s.T; t++) { const int q = max(val(oa, s.X[t - 1], s.Y[t - 1]), val(oa, s.X[t], s.Y[t])); if (q < us1[j] || q > us2[j] + 1) continue; const int l = max(val(g.ax, s.X[t - 1], s.Y[t - 1]), val(g.ax, s.X[t], s.Y[t])) - g.lo; if (l >= 0 && l < int(bad.size())) bad[size_t(l)] = 1; } if (gu1[j] < us1[j] || gu2[j] > us2[j]) { cnt_short++; if (n.g[j].hi - n.g[j].lo < 3) cnt_other++; bool hit = false; for (int t = 1; t < s.T; t++) { const int q = max(val(oa, s.X[t - 1], s.Y[t - 1]), val(oa, s.X[t], s.Y[t])), l = max(val(g.ax, s.X[t - 1], s.Y[t - 1]), val(g.ax, s.X[t], s.Y[t])) - g.lo; if (q >= gu1[j] && q <= gu2[j] + 1 && l >= 0 && l < int(bad.size()) && !bad[size_t(l)]) bad[size_t(l)] = 1, hit = true; } if (hit) { cnt_newbad++; if (cnt_newbad < 20) { std::lock_guard<std::mutex> l(mu); std::printf("GUARD parent %d %d: %s\n", i, j, show(n).c_str()); std::fflush(stdout); } } } }
                else if (share && n.g[j].ax != g.ax) { const Gap& f = n.g[j]; const int W = f.hi - f.lo + 2; std::vector<uint8_t> grid(bad.size() * size_t(W), 0); std::vector<int> used(bad.size(), 0); // used: how many lines of the other gap are crossed together with this one
                    for (int t = 1; t < s.T; t++) { const int l = max(val(g.ax, s.X[t - 1], s.Y[t - 1]), val(g.ax, s.X[t], s.Y[t])) - g.lo, q = max(val(f.ax, s.X[t - 1], s.Y[t - 1]), val(f.ax, s.X[t], s.Y[t])) - f.lo; if (l < 0 || q < 0 || l >= int(bad.size()) || q >= W) continue;
                        uint8_t& z = grid[size_t(l) * size_t(W) + size_t(q)]; if (!z) z = 1, used[size_t(l)]++; }
                    for (size_t l = 0; l < bad.size(); l++) if (used[l] > W / 8) bad[l] = 1; }
                int from = 0, best = -1, at = 0; for (int l = 0; l <= int(bad.size()); l++) if (l == int(bad.size()) || bad[size_t(l)]) { if (l - from > best) best = l - from, at = from; from = l + 1; } x = g.lo + at, y = x + best - 2; } us1[i] = x, us2[i] = y, ready[i] = true;
            if (y - x >= 4 * g.unit) { crossings(s, g.ax, x, y, leaf ? 0 : 2, H[i], &raw[i]); const int nl = int(H[i].size()); int all = 0, w0 = 0, run = 0; // the smallest step, for a parent with a long enough zone
                for (int u = g.unit; 4 * u < nl && !all; u += g.unit) { int r = 0; run = 0; for (int w = 0; w + 4 * u <= nl; w++) { if (w + 4 * u < nl && equal(i, w, w + 4 * u)) { if (++r > run) run = r, w0 = w - r + 1; } else r = 0; } if (run >= (leaf ? 1 : 60)) all = u; }
                if (all) { if (!sorted(i, all)) return 2;
                    if (leaf) taken(i, x, y, all);
                    else { lo[i] = x + w0, hi[i] = lo[i] + run - 1 + 4 * all - 1, cut[i] = (hi[i] + 1 - lo[i]) / 4 / all * all; g.back = m.g[i].back = max(1, retreat(s, g.ax, x, y, lo[i], hi[i])); std::lock_guard<std::mutex> l(mu); units[all][2] = max(units[all][2], long(g.back)); }
                    continue; } }
            if (both && !share) { share = again = true; cnt_share++; continue; } // the same start once more, with shared room; whatever is chosen, equal() decides
            if (len > FAR) { note("NOT CLEAN", n, i, s.te); return 0; }
            share = false; n = shorten(n, i, -(max(M, len) + g.unit - 1) / g.unit * g.unit); again = true; cnt_enl++; }
        if (!again) break; }
    auto beyond = [&](int i) { int far = 0; if (how[i] == LINES && leaf) for (int q = cut[i] + m.g[i].unit; q <= kmax(m, i); q += m.g[i].unit) if (pair(i, q) >= 0) far = q; return far; };
    static std::atomic<unsigned long> tick{0}; if (TEST && n.ng && !(tick++ % TEST)) for (int i = 0; i < n.ng; i++) { const int u = m.g[i].unit, top = min(cut[i], kmax(m, i)) / u * u, far = beyond(i); for (int k : {top, (top + 1) / 2 / u * u, -3 * u, far}) if (k) { int w = lo[i] + (how[i] == CLEAN ? BACK : 0); if (how[i] == LINES && leaf) w = lo[i] + pair(i, k > 0 ? k : u); Node c = m; c.g[i].kfam = 1 << 20; same(c, s, i, k, how[i] == APART, w); }
        // two gaps on different axes at once: the walk of the start with gap i changed is changed again in gap j, at the same two lines
        if (leaf && both) for (int j = 0; j < n.ng; j++) if (j != i && m.g[j].ax != m.g[i].ax && rank[i] <= rank[j]) for (int k : {top, -2 * u, far}) for (int h : {min(cut[j], kmax(m, j)) / m.g[j].unit * m.g[j].unit, -2 * m.g[j].unit, beyond(j)}) if (k && h) {
            Node c = m; c.g[i].kfam = c.g[j].kfam = 1 << 20; c.nc = 0; c = shorten(c, i, k); Lease two; if (!simulate(c, *two.s, 1)) { cnt_wrong++; note("TEST no walk", c, i, k); continue; } cnt_two++;
            same(c, *two.s, j, h, how[j] == APART, how[j] == LINES ? lo[j] + pair(j, h > 0 ? h : m.g[j].unit) : lo[j] + (how[j] == CLEAN ? BACK : 0)); } }
    // Which lengths does this walk settle? A length of a gap is good if it is not shortened by more than cut, or (rule of the lines, K squares) if there is a pair of lines for it. A start is settled if the lengths of all its gaps are good.
    // Every other start is walked at the first gap whose length is not good; so there the gaps before it must keep all good lengths, also those beyond cut ("last"). The first version kept only those up to cut: found by the referee.
    int full[6]; for (int i = 0; i < n.ng; i++) full[i] = kmax(m, i);
    bool more_ = false; for (int i = 0; i < n.ng; i++) { const int u = m.g[i].unit, top = kmax(m, i); int last = cut[i]; if (i != skip) for (int q = cut[i] + u; q <= top; q += u) if (how[i] == LINES && leaf && pair(i, q) >= 0) last = q, cnt_beyond++; else { cnt_exc++; if (more_) cnt_lost++; const Node c = drop(shorten(m, i, q), i); if (!(give && leaf && give(c))) explore(c, out, stop); } m.g[i].kfam = min(m.g[i].kfam, last); more_ |= last > cut[i]; }
    for (int i = 0; i < n.ng; i++) m.g[i].lo = lo[i], m.g[i].hi = hi[i], m.g[i].kfam = min(m.g[i].kfam, cut[i]);
    if ((settled || m.book) && leaf) { // for the audit: the settled starts in which at least one gap has a length beyond cut (with a pair of lines); the caller tells the family up to cut
        std::vector<int> good[6]; for (int i = 0; i < n.ng; i++) if (how[i] == LINES && i != skip) for (int q = cut[i] + m.g[i].unit; q <= full[i]; q += m.g[i].unit) if (pair(i, q) >= 0) good[i].push_back(q);
        auto tell = [&](auto&& self, int i, const Node& c, bool any) -> void { for (int j = 0; j < c.nc; j++) if (c.c[j].lim < 0) return; if (i < 0) { if (any) report(c); return; } self(self, i - 1, c, any); for (int q : good[i]) self(self, i - 1, drop(shorten(c, i, q), i), true); }; tell(tell, n.ng - 1, m, false); }
    return 1; }

// ---- the last square: quick walks from the states of the parent ----
bool (*skip)(const Node&) = nullptr; // for the audit: branches that do not matter
Node child(const Node& m, P2 p) { Node c = m; c.p[c.l++] = p; return c; }
void slow(const Node& c) { cnt_slow++; explore(c, nullptr, 0); }
void alone(const Node& n) { Node a = n; Own own; if (BOOKS && !a.book) own.b = open_self(a); slow(a); } // a start with K squares and gaps, with a book of its own
// Names of the last squares for the book: the place in the frame of the parent -> the kind and the coordinates that belong to the last square (OUT: the period; IN: how many steps of the gap lie below and above)
struct Name { int fam = -1, j1 = 0, j2 = 0; }; using Names = std::map<std::pair<int, int>, Name>;
void baptize(Node& c, const Name& e) { if (!c.book) return; c.fam = e.fam; if (e.fam < 0) return; const Kin& f = c.book->kin[size_t(e.fam)]; const int D = c.book->D; if (f.type == OUT) c.L[D] = e.j1; if (f.type == IN) { const int u = c.book->base.g[f.gap].unit; c.L[f.gap] = e.j1 * u, c.L[D] = e.j2 * u; } }
Name name_of(const Node& m, P2 p, const Names& names) { if (!m.book) return {}; const auto it = names.find({p.x, p.y}); return it == names.end() ? Name{} : it->second; }
Node last(const Node& m, P2 p, const Names& names) { Node c = child(m, p); baptize(c, name_of(m, p, names)); return c; }
// f(t, ok, L) for every time t of the list: the walk that begins at the t-th position of the parent if that square is black
template <int LG, class F> void replay2(const Node& m, const Sim& s, const std::vector<int>& times, F&& f) {
    constexpr int Q = 1 << LG, QH = Q / 2; thread_local std::vector<uint8_t> par, wrk; if (par.empty()) par.assign(size_t(Q) * Q, 0), wrk.assign(size_t(Q) * Q, 0); if (times.empty()) return; const int last = times.back(); size_t n = 0; int pe[4] = {1 << 30, -(1 << 30), 1 << 30, -(1 << 30)}; auto at = [](int x, int y) { return (y + QH) * Q + x + QH; };
    for (int i = 0; i < m.l; i++) par[at(m.p[i].x, m.p[i].y)] = wrk[at(m.p[i].x, m.p[i].y)] = 1;
    for (const P2& q : BG) par[at(q.x, q.y)] = wrk[at(q.x, q.y)] = 1, pe[0] = min(pe[0], q.x + q.y), pe[1] = max(pe[1], q.x + q.y), pe[2] = min(pe[2], q.x - q.y), pe[3] = max(pe[3], q.x - q.y);
    Leaf L; for (int t = 0; t <= last; t++) { const int x = s.X[t], y = s.Y[t], o = at(x, y); pe[0] = min(pe[0], x + y), pe[1] = max(pe[1], x + y), pe[2] = min(pe[2], x - y), pe[3] = max(pe[3], x - y);
        if (n < times.size() && times[n] == t) { n++; wrk[o] = 1; const bool ok = quick<LG>(wrk.data(), x, y, s.D[t], pe, L); cnt_quick++; steps_kind[m.ng ? 1 : 0] += L.steps;
            const int x1 = max((L.all[0] + L.all[2]) / 2 - 1 + QH, 0), x2 = min((L.all[1] + L.all[3]) / 2 + 1 + QH, Q - 1), y1 = max((L.all[0] - L.all[3]) / 2 - 1 + QH, 0), y2 = min((L.all[1] - L.all[2]) / 2 + 1 + QH, Q - 1); for (int q = y1; q <= y2; q++) std::memcpy(wrk.data() + size_t(q) * Q + x1, par.data() + size_t(q) * Q + x1, size_t(x2 - x1 + 1));
            f(t, ok, L); }
        par[o] ^= 1; wrk[o] = par[o]; }
    for (int t = 0; t <= last; t++) { const int o = at(s.X[t], s.Y[t]); par[o] = wrk[o] = 0; } for (int i = 0; i < m.l; i++) par[at(m.p[i].x, m.p[i].y)] = wrk[at(m.p[i].x, m.p[i].y)] = 0; for (const P2& q : BG) par[at(q.x, q.y)] = wrk[at(q.x, q.y)] = 0; }
template <class F> void replay(const Node& m, const Sim& s, const std::vector<int>& times, F&& f) { if (times.empty()) return; int far = 0; for (int t = 0; t <= times.back(); t++) far = max(far, max(std::abs(s.X[t]), std::abs(s.Y[t]))); if (far <= 380) replay2<10>(m, s, times, f); else if (far <= 1900) replay2<12>(m, s, times, f); else note("parent too large", m); }
// by how many periods may the gap be shortened below this last walk? -1: neither rule applies at this length
int covers(const Gap& g, P2 p, const Leaf& L) { const int v = val(g.ax, p.x, p.y); const int* e = L.all + 2 * g.ax; int lo = g.lo, hi = g.hi; const bool away = L.wx == L.wy ? g.ax == 0 : g.ax == 1, up = L.wx > 0; // the last highway leaves along this axis, upwards or downwards
    if (v > hi && e[0] >= lo && !(away && !up)) return (min(e[0], hi + 1) - lo) / 4 / g.unit * g.unit; // no contact with the other side
    if (v < lo && e[1] <= hi && !(away && up)) return (hi - max(e[1], lo - 1)) / 4 / g.unit * g.unit;
    if (v < lo) lo = max(lo, v + g.swing() + 1); else hi = min(hi, v - g.swing() - 1); // surgery; the last 104 steps before the new square are no passage any more
    int best = -1, from = lo; for (int u = lo; u <= hi + 1; u++) if (u > hi || L.irr[g.ax].get(u)) { best = max(best, u - 1 - from), from = u + 1; } return best < g.need() ? -1 : (best - NEED) / 4 / g.unit * g.unit; }
// a start that belongs to a settled family: the ant must meet all its squares
bool known(const Node& n, Sim& s, int more) { if (simulate(n, s, more)) return true; if (s.less) note("a settled start does not meet its squares", n); return false; }
using Todo = std::map<std::pair<int, int>, std::vector<std::pair<P2, Name>>>; // (gap, periods taken away) -> places of the last square, still in the frame of the parent
// the outer gaps of the parent below a last walk; what is not covered goes on the list
// a slow ride in one of the gaps, and gaps on both axes (ax: the axis of one more gap): these starts go to settle(), which does not use the rule without contact then
bool mixed(const Node& m, int ax = -1) { bool ride = false; int on = ax < 0 ? 0 : 1 << ax; for (int i = 0; i < m.ng; i++) ride |= m.g[i].back > 0, on |= 1 << m.g[i].ax; return ride && on == 3; }
// named: the start with this last square; then the family that this walk settles is reported. The lengths of a gap that it does not cover go on the list, with all lengths of the other gaps.
bool outer(const Node& m, P2 p, const Leaf& L, Todo& todo, const Name& name, const Node* named, int except = -1) { if (mixed(m)) return false; int ks[6]; for (int i = 0; i < m.ng; i++) if (i != except) { const int k = covers(m.g[i], p, L), top = kmax(m, i); if (k < 0) return false; ks[i] = min(k, top); const int u = m.g[i].unit; for (int q = k + u; q <= top; q += u) todo[{i, q}].push_back({p, name}); }
    if (named && (settled || m.book)) { Node c = *named; for (int i = 0; i < m.ng; i++) c.g[i].kfam = ks[i]; report(c); } return true; }
void some(const Node& m, const Sim& s, const std::vector<int>& times, const Names& names);
void finish(const Node& m, const Todo& todo) { for (auto& [key, list] : todo) { const auto [i, q] = key; Names want; Node b; for (auto& [p, name] : list) { const Node c = drop(shorten(child(m, p), i, q), i); b = c, b.l--; want[{c.p[c.l - 1].x, c.p[c.l - 1].y}] = name; }
        cnt_exc += long(want.size()); Lease ls; if (!known(b, *ls.s, 2 * M + 10)) continue; const Sim& s = *ls.s; std::vector<int> times; for (int t = s.tl + 1; t < s.T; t++) if (s.F[t] && want.count({s.X[t], s.Y[t]})) times.push_back(t); if (times.size() != want.size()) note("a place is missing", b, i, q); some(b, s, times, want); } }
bool (*whole)(const Node&) = nullptr; // somebody else (the graphics chip) walks a start with K squares and no gap: does it end on the highway?
void some(const Node& m, const Sim& s, const std::vector<int>& times, const Names& names) { if (!fair(m)) { note("limits that are not fair", m); return; }
    if (whole && !m.ng && m.l == K - 1) { std::vector<int> mine; for (int t : times) { const Node c = last(m, {s.X[t], s.Y[t]}, names); if (whole(c)) report(c); else mine.push_back(t); } if (mine.size() < times.size()) { if (!mine.empty()) some(m, s, mine, names); return; } }
    Todo todo; replay(m, s, times, [&](int t, bool ok, const Leaf& L) { const P2 p{s.X[t], s.Y[t]}; if (ok) record(L.steps, m, p.x, p.y); const Node c = last(m, p, names); if (!ok || !outer(m, p, L, todo, name_of(m, p, names), &c)) slow(c); }); finish(m, todo); }
// new squares in a later passage through gap i: they cut it into two parts, J1 periods below and J2 above
using Keys = std::set<std::pair<int, int>>; // families of new squares in a gap: the value along the other axis, the place modulo the step
std::pair<int, int> key_of(const Gap& g, int x, int y) { const int W = 4 * g.unit, r = (val(g.ax, x, y) - g.lo) % W; return {val(1 - g.ax, x, y), r < 0 ? r + W : r}; }
// A book for the squares that the ant meets next behind the node n with the walk s: all of them, or only those in the gap `gap` (of the families `only`), or only the families `far` on the last highway. It is made from the walk alone.
struct Where { std::map<std::pair<int, int>, int> near; std::vector<int> out; std::map<std::array<int, 3>, int> in; }; // place, number on the last highway, (gap, value along the other axis, remainder) -> kind
thread_local std::vector<std::pair<Book*, Where>> wheres; // the open books of this thread
struct Open_ { Book* b = nullptr; ~Open_() { if (b) wheres.pop_back(), release(b); } };
void open_last(Open_& o, Node& n, const Sim& s, int gap, const Keys* only, unsigned far) {
    Book* const b = open_self(n); o.b = b; b->kin.clear(), b->l = n.l + 1, b->wx = s.wx, b->wy = s.wy; Where w; std::map<std::array<int, 3>, int> many; int number = 0;
    for (int t = s.tl + 1; t < s.te + PER; t++) if (s.F[t]) { const P2 p{s.X[t], s.Y[t]}; if (t >= s.te) { const bool mine = gap < 0 && (!far || far >> number & 1); w.out.push_back(mine ? int(b->kin.size()) : -1); number++; if (mine) b->kin.push_back({OUT, 0, 0, 0, 0, p}); continue; } if (far) continue;
        int zone = -1, zones = 0; for (int i = 0; i < n.ng; i++) { const int v = val(n.g[i].ax, p.x, p.y); if (v >= n.g[i].lo && v <= n.g[i].hi) zone = i, zones++; } if (zones > 1) { note("a new square in two gaps", n, p.x, p.y); continue; }
        if (zone < 0) { if (gap < 0) w.near[{p.x, p.y}] = int(b->kin.size()), b->kin.push_back({NEAR, 0, 0, 0, 0, p}); } else if (gap < 0 || gap == zone) { const auto k = key_of(n.g[zone], p.x, p.y); if (!only || only->count(k)) many[{zone, k.first, k.second}]++; } }
    for (auto& [k, c] : many) { const Gap& g = n.g[k[0]]; const int tot = (g.hi - g.lo - k[2]) / (4 * g.unit); if (c != tot + 1) note("a passage with holes", n, k[0], c); w.in[k] = int(b->kin.size()); b->kin.push_back({IN, k[0], k[1], k[2], tot}); }
    if (only && many.size() != only->size()) note("a family is missing", n, gap, long(only->size() - many.size())); b->sets.resize(b->kin.size()); wheres.push_back({b, std::move(w)}); }
const Where* where_of(const Node& m) { if (m.book) for (auto i = wheres.rbegin(); i != wheres.rend(); ++i) if (i->first == m.book) return &i->second; return nullptr; }
int fam_in(const Where* w, int gap, std::pair<int, int> k) { if (!w) return -1; const auto it = w->in.find({gap, k.first, k.second}); return it == w->in.end() ? -1 : it->second; }
P2 at_values(int ax, int along, int other) { const int a = ax ? other : along, b = ax ? along : other; return {(a + b) / 2, (a - b) / 2}; }
void middle(const Node& m0, const Sim& s, int i, const Keys* only = nullptr) { // only: these families, no others
    { const Gap& g = m0.g[i]; bool any = false; for (int t = s.tl + 1; t < s.te && !any; t++) if (s.F[t]) { const int v = val(g.ax, s.X[t], s.Y[t]); any = v >= g.lo && v <= g.hi; } if (!any) { if (only) note("no new square in this gap", m0, i); return; } }
    Node m = m0; Open_ own; if (BOOKS && !m.book) open_last(own, m, s, i, only, 0); const Where* const wh = where_of(m); if (!fair(m)) { note("limits that are not fair", m); return; }
    const int u = m.g[i].unit, W = 4 * u, half = half_of(u), top = kmax(m, i) / u, E = (max(0, 2 * half - (m.g[i].hi - m.g[i].lo) / 4) + u - 1) / u; // everything in steps of u periods
    const Node b = shorten(m, i, -E * u); Lease ls; Sim& z = *ls.s; if (!known(b, z, 1)) return; const Gap h = b.g[i]; const int ax = h.ax, D = m.book ? m.book->D : -1;
    struct Fam { std::map<int, int> at; int r = 0, c1 = 0, c2 = 0, tot = 0, id = -1; std::map<int, int> b2, b1; bool done = false; }; std::map<std::pair<int, int>, Fam> fam; auto key = [&](int x, int y) { return std::make_pair(val(1 - ax, x, y), (val(ax, x, y) - h.lo) % W); };
    for (int t = z.tl + 1; t < z.te; t++) if (z.F[t]) { const int v = val(ax, z.X[t], z.Y[t]); if (v < h.lo || v > h.hi) continue; Fam& f = fam[key(z.X[t], z.Y[t])]; f.at[(v - h.lo) / W] = t; f.r = (v - h.lo) % W; f.tot = (h.hi - h.lo - f.r) / W; }
    if (only) { for (auto it = fam.begin(); it != fam.end();) if (only->count(it->first)) ++it; else it = fam.erase(it); if (fam.size() != only->size()) { note("a family is missing", b, i, long(only->size() - fam.size())); return; } }
    for (auto& [k, f] : fam) { f.id = fam_in(wh, i, k); if (int(f.at.size()) != f.tot + 1) { note("a passage with holes", b, i, long(f.at.size())); return; } }
    // the start in which the square of step t stands in the gap: both parts are gaps now. Together they may lose top + E periods.
    auto parts = [&](int t) { Node c = child(b, {z.X[t], z.Y[t]}); const Fam& f = fam[key(z.X[t], z.Y[t])]; const int v = val(ax, z.X[t], z.Y[t]), J1 = (v - h.lo) / W, J2 = f.tot - J1; baptize(c, {f.id, J1, J2}); c.g[i] = {ax, h.lo, v - 1, J1 * u, u, h.back, h.id}; const int e = c.ng++; c.g[e] = {ax, v + 1, h.hi, J2 * u, u, h.back, D}; for (int q = 0; q < c.nc; q++) if (c.c[q].mask >> i & 1) c.c[q].mask |= 1u << e; c.c[c.nc++] = {1u << i | 1u << e, (top + E) * u}; return c; };
    auto walk = [&](std::vector<int> times, auto&& g) { std::sort(times.begin(), times.end()); replay(b, z, times, [&](int t, bool ok, const Leaf& L) { const P2 p{z.X[t], z.Y[t]}; Fam& f = fam[key(p.x, p.y)]; const int v = val(ax, p.x, p.y), J1 = (v - h.lo) / W; if (ok) record(L.steps, b, p.x, p.y); Todo todo; const bool fine = ok && outer(b, p, L, todo, {}, nullptr, i) && todo.empty(); auto cut = [&](const Gap& q) { const int k = fine ? covers(q, p, L) : -1; return k < 0 ? -1 : k / u; }; g(t, f, J1, f.tot - J1, cut({ax, h.lo, v - 1, 0, u, h.back}), cut({ax, v + 1, h.hi, 0, u, h.back})); }); };
    auto tell = [&](int t, int J1, int J2, int k1, int k2) { if (!settled && !m.book) return; Node c = parts(t); const int e = c.ng - 1; c.g[i].kfam = min(k1, J1) * u, c.g[e].kfam = min(k2, J2) * u; if (k2 < 0) c = drop(c, e); if (k1 < 0) c = drop(c, i); report(c); }; // for the book: what one walk covers
    std::vector<int> times; for (auto& [k, f] : fam) times.push_back(f.at[f.tot / 2]); // both parts long
    walk(times, [&](int t, Fam& f, int J1, int J2, int k1, int k2) { if (k1 < 0 || k2 < 0) { f.done = true; slow(parts(t)); } else f.c1 = max(0, J1 - k1), f.c2 = max(0, J2 - k2), tell(t, J1, J2, k1, k2); });
    times.clear(); for (auto& [k, f] : fam) if (!f.done) for (int j = 0; j < f.c1; j++) times.push_back(f.at[j]); // the lower part short
    walk(times, [&](int t, Fam& f, int J1, int J2, int, int k2) { if (k2 < 0) { slow(drop(parts(t), i)); f.b2[J1] = 0; } else f.b2[J1] = max(0, J2 - k2), tell(t, J1, J2, -1, k2); });
    times.clear(); for (auto& [k, f] : fam) if (!f.done) for (int j = 0; j < f.c2; j++) times.push_back(f.at[f.tot - j]); // the upper part short
    walk(times, [&](int t, Fam& f, int J1, int J2, int k1, int) { if (k1 < 0) { const Node c = parts(t); slow(drop(c, c.ng - 1)); f.b1[J2] = 0; } else f.b1[J2] = max(0, J1 - k1), tell(t, J1, J2, k1, -1); });
    for (int e = 0; e <= E + top; e++) { // both short: J1 + J2 = tot - e
        const bool up = 0 < h.lo; const int base = up ? 0 : W * e; // in the frame of the ant's side the lower end moves if the ant is above
        Names want; for (auto& [k, f] : fam) if (!f.done) for (int j = 0; j <= f.tot - e; j++) { const int j2 = f.tot - e - j; const bool covered = (j >= f.c1 && j2 >= f.c2) || (j < f.c1 && j2 >= f.b2[j]) || (j2 < f.c2 && j >= f.b1[j2]); if (!covered) { const P2 p = at_values(ax, h.lo + W * j + f.r + base, k.first); want[{p.x, p.y}] = {f.id, j, j2}; } }
        if (want.empty()) continue; const Node c = drop(shorten(b, i, e * u), i);
        cnt_exc += long(want.size()); Lease l2; if (!known(c, *l2.s, 1)) continue; const Sim& y = *l2.s; std::vector<int> tt; for (int t = y.tl + 1; t < y.te; t++) if (y.F[t] && want.count({y.X[t], y.Y[t]})) tt.push_back(t); if (tt.size() != want.size()) note("a place is missing in the middle", c, e, long(want.size() - tt.size())); some(c, y, tt, want); } }
// every place behind the last but one
void leaves(const Node& m0, const Sim& s, unsigned only = 0) { // only: a set of families of far places, nothing else is done then
    Node m = m0; Open_ own; if (BOOKS && !m.book) open_last(own, m, s, -1, nullptr, only); const Where* const wh = where_of(m); if (!fair(m)) { note("limits that are not fair", m); return; }
    const int ax = s.wx == s.wy ? 0 : 1, up = s.wx > 0; auto zone = [&](int x, int y) { for (int i = 0; i < m.ng; i++) { const int v = val(m.g[i].ax, x, y); if (v >= m.g[i].lo && v <= m.g[i].hi) return i; } return -1; };
    if (!only) for (int i = 0; i < m.ng; i++) middle(m, s, i);
    const int J = (s.T - s.te) / PER - 1; int w0 = up ? OF - 1 : -OF; while (!s.irr[ax][w0 + OF]) w0 += up ? -1 : 1; // the old side ends here
    int crit[PER], fam[PER]; std::fill(crit, crit + PER, 0), std::fill(fam, fam + PER, -1); std::vector<int> times; { size_t z = 0; for (int t = s.te + J * PER; t < s.te + (J + 1) * PER; t++) if (s.F[t]) { if (!only || only >> z & 1) times.push_back(t); if (wh && z < wh->out.size()) fam[(t - s.te) % PER] = wh->out[z]; z++; } }
    auto far = [&](int r, int j) { Node c = child(m, {s.X[s.te + r] + j * s.wx, s.Y[s.te + r] + j * s.wy}); baptize(c, {fam[r], j, 0}); return c; }; // the start with family r in period j
    replay(m, s, times, [&](int t, bool ok, const Leaf& L) { const int r = (t - s.te) % PER, x = s.X[t], y = s.Y[t], v = val(ax, x, y); const Gap g = up ? Gap{ax, w0 + 1, v - 1, J, 1, 0, m.book ? m.book->D : -1} : Gap{ax, v + 1, w0 - 1, J, 1, 0, m.book ? m.book->D : -1}; Todo todo; if (ok) record(L.steps, m, x, y); Node c = far(r, J); const int k = ok && !mixed(m, ax) && outer(m, {x, y}, L, todo, {}, nullptr) && todo.empty() ? covers(g, {x, y}, L) : -1;
        if (k >= 0) { crit[r] = max(0, J - k); if (settled || m.book) { c.g[c.ng] = g, c.g[c.ng++].kfam = min(J, k); report(c); } return; }
        Node q; const int i = c.ng++; c.g[i] = g; Lease ls; cnt_slow++; const int st = settle(c, q, *ls.s, 1, i, nullptr, 0); if (st == 1) { const int grown = q.g[i].more; if (std::abs(val(ax, q.p[c.l - 1].x, q.p[c.l - 1].y) - v) < 4 * grown) note("the gap has not grown as it was counted", q, grown); crit[r] = max(0, J + grown - q.g[i].kfam); record(ls.s->te - ls.s->tl, c, x, y); report(q); } else crit[r] = st ? 0 : J; });
    times.clear(); Names names; for (int t = s.tl + 1; t < s.te + J * PER; t++) if (s.F[t] && (t < s.te ? !only && zone(s.X[t], s.Y[t]) < 0 : (t - s.te) / PER < crit[(t - s.te) % PER])) { times.push_back(t); if (wh) { if (t >= s.te) names[{s.X[t], s.Y[t]}] = {fam[(t - s.te) % PER], (t - s.te) / PER, 0}; else { const auto it = wh->near.find({s.X[t], s.Y[t]}); if (it != wh->near.end()) names[{s.X[t], s.Y[t]}] = {it->second, 0, 0}; } } }
    some(m, s, times, names);
    for (int r = 0; r < PER; r++) for (int j = J; j < crit[r]; j++) slow(far(r, j)); }
void (*last_ones)(const Node&, const Sim&) = nullptr; // somebody else does the last squares behind a settled parent
bool only_free = false; bool (*take)(const Node&) = nullptr; // somebody else (the graphics chip) does all last squares behind a parent without gaps
void explore(const Node& n, std::vector<Node>* out, int stop) {
    if (skip && skip(n)) return;
    if (whole && n.l == K && !n.ng && whole(n)) { report(n); return; }
    if (out && n.l == stop) { out->push_back(n); return; }
    if (BOOKS && n.l < K && n.ng && !n.book) { Node a = n; Own own; own.b = open_self(a); explore(a, out, stop); return; } // the settled nodes that it falls into must contain all its starts
    if (take && n.l == K - 1 && !out && ((!n.ng && take(n)) || (n.ng && only_free))) { cnt_node[n.l]++; if (n.book) enter(*n.book, n); return; } // left to somebody else
    cnt_node[n.l]++; Lease ls; Sim& s = *ls.s; Node m; if (settle(n, m, s, M + 1, -1, out, stop) != 1) return; if (s.less) { if (n.book) enter(*n.book, n); return; } // less: a start by itself, done; and no start meets these squares first and then another one
    if (n.l == K) { record(s.te - s.tl, n, 0, 0); report(m); return; }
    if (m.book) enter(*m.book, m); m.book = nullptr;
    const int ax = s.wx == s.wy ? 0 : 1, up = s.wx > 0; auto zone = [&](int x, int y) { for (int i = 0; i < m.ng; i++) { const int v = val(m.g[i].ax, x, y); if (v >= m.g[i].lo && v <= m.g[i].hi) return i; } return -1; };
    if (n.l == K - 1 && !out) { if (last_ones) last_ones(m, s); else leaves(m, s); return; }
    // the next square. The book of m: the nodes that are made here must contain all places where it can stand
    Open_ own; if (BOOKS) open_last(own, m, s, -1, nullptr, 0); const Where* const wh = where_of(m); auto next = [&](Node c) { if (c.book) enter(*c.book, c); c.book = nullptr; explore(c, out, stop); };
    // squares in the middle of a later passage through a gap: both parts of the gap long, the short ones come out as cases of settle
    for (int t = s.tl + 1; t < s.te; t++) if (s.F[t]) { const int i = zone(s.X[t], s.Y[t]); if (i < 0) continue; const Gap g = m.g[i]; const int v = val(g.ax, s.X[t], s.Y[t]), mid = (g.lo + g.hi) / 2; if (mid + 4 * g.unit - 1 > g.hi) { note("a gap too short for one place of every kind", m, i); return; } if (v < mid || v >= mid + 4 * g.unit) continue;
        const int u = g.unit, W = 4 * u, half = half_of(u), E = (max(0, 2 * half - (g.hi - g.lo) / 4) + u - 1) / u * u, top = kmax(m, i); Node c = shorten(m, i, -E);
        const Gap h = c.g[i]; int px = s.X[t], py = s.Y[t]; // the square moves to the middle: in the frame of the ant's side
        const int j = ((h.lo + h.hi) / 2 - v) / W * u; px += 2 * j, py += g.ax ? -2 * j : 2 * j; const int nv = val(g.ax, px, py), J1 = (nv - h.lo) / W, J2 = (h.hi - nv) / W;
        c.p[c.l++] = {px, py}; baptize(c, {fam_in(wh, i, key_of(g, s.X[t], s.Y[t])), J1, J2}); c.g[i] = {g.ax, h.lo, nv - 1, J1 * u, u, h.back, h.id}; const int e = c.ng++; c.g[e] = {g.ax, nv + 1, h.hi, J2 * u, u, h.back, m.book ? m.book->D : -1};
        for (int q = 0; q < c.nc; q++) if (c.c[q].mask >> i & 1) c.c[q].mask |= 1u << e; c.c[c.nc++] = {1u << i | 1u << e, top + E}; next(c); }
    // squares of the finite part
    std::vector<Node> kids; for (int t = s.tl + 1; t < s.te; t++) if (s.F[t] && zone(s.X[t], s.Y[t]) < 0) { Node c = child(m, {s.X[t], s.Y[t]}); if (wh) { const auto it = wh->near.find({s.X[t], s.Y[t]}); if (it != wh->near.end()) c.fam = it->second; } kids.push_back(c); }
    // and the far ones: 22 families
    const int J = M, w0 = up ? s.old[2 * ax + 1] : s.old[2 * ax]; { size_t z = 0; for (int t = s.te + J * PER; t < s.te + (J + 1) * PER; t++) if (s.F[t]) { Node c = child(m, {s.X[t], s.Y[t]}); if (wh && z < wh->out.size()) baptize(c, {wh->out[z], J, 0}); z++; const int v = val(ax, s.X[t], s.Y[t]), id = m.book ? m.book->D : -1; c.g[c.ng++] = up ? Gap{ax, w0 + 1, v - 1, J, 1, 0, id} : Gap{ax, v + 1, w0 - 1, J, 1, 0, id}; kids.push_back(c); } }
    for (auto& c : kids) next(c); }
// the walk on the empty board: the turns of the highway
void first() {
    { Lease ls; Node n; simulate(n, *ls.s, 3); const Sim& s = *ls.s; for (int r = 0; r < 2 * PER; r++) WORD.push_back(((s.D[s.te + r] + 1 - s.D[s.te + r + 1]) & 3) != 0); for (int r = 0; r < PER; r++) { ROT[r][0] = ROT[r][1] = 0; for (int i = 0; i < PER; i++) ROT[r][i >= 64] = ROT[r][i >= 64] << 1 | WORD[r + i]; } int nw = 0, bl = 0; for (int i = 0; i < PER; i++) nw += s.F[s.te + i], bl += WORD[i]; std::printf("empty board: highway from step %d (known at %d), shift %d,%d, %d new squares and %d black ones read in a period\n", s.st.back().s1, s.te, s.wx, s.wy, nw, bl); }
}
void told() { std::printf("GUARD: short zones %ld, in gaps of fewer than four values %ld, lines newly forbidden in %ld plans; books: %ld for %ld kinds with %ld sets, %ld points looked at, largest box %ld, NOT COVERED %ld; limits made fair %ld\n", cnt_short.load(), cnt_other.load(), cnt_newbad.load(), cnt_books.load(), cnt_kin.load(), cnt_sets.load(), cnt_points.load(), max_box.load(), cnt_holes.load(), cnt_unfair.load()); std::printf("%s; passages compared with the word of the highway %ld; lengths beyond the first one without a pair %ld, special lengths that version 1 would have walked with too few lengths of another gap %ld\n", VERSION, cnt_words.load(), cnt_beyond.load(), cnt_lost.load()); if (cnt_bad >= 2000) std::printf("WRONG: only the first 2,000 open lines are printed\n"); }
FILE* dump = nullptr;
#ifndef NOMAIN
int main(int argc, char** argv) {
    if (argc < 2) return 1; K = std::atoi(argv[1]); if (argc > 2) M = std::atoi(argv[2]); const int part = argc > 4 ? std::atoi(argv[3]) : 0, parts = argc > 4 ? std::atoi(argv[4]) : 1; const char* th = std::getenv("THREADS"); const int NT = th ? std::atoi(th) : 1; if (std::getenv("FULLTEST")) TEST = 1; if (std::getenv("TEST")) TEST = std::atoi(std::getenv("TEST"));
    if (std::getenv("BOOKS")) BOOKS = std::atoi(std::getenv("BOOKS")); first(); only_free = std::getenv("ONLYFREE") != nullptr; if (const char* f = std::getenv("PARENTS"); f && *f == '1') last_ones = [](const Node&, const Sim&) {}; if (const char* f = std::getenv("DUMP")) { dump = std::fopen(f, "w"); take = [](const Node& n) { std::lock_guard<std::mutex> l(mu); for (int i = 0; i < n.l; i++) std::fprintf(dump, "%d %d ", n.p[i].x, n.p[i].y); std::fprintf(dump, "\n"); return true; }; }
    std::vector<Node> work; if (K >= 2) explore(Node{}, &work, min(K - 1, 2)); else work.push_back(Node{}); std::printf("K = %d, M = %d: %zu starts with %d squares to go on from\n", K, M, work.size(), min(K - 1, 2)); std::fflush(stdout);
    const char* only = std::getenv("ONLY"); std::atomic<size_t> next{0}; std::vector<std::thread> tt; for (int q = 0; q < NT; q++) tt.emplace_back([&] { for (;;) { const size_t i = next++; if (i >= work.size()) break; if (int(i % parts) != part || (only && show(work[i]).find(only) == std::string::npos)) continue; explore(work[i], nullptr, 0); } }); for (auto& t : tt) t.join();
    std::printf("part %d of %d: starts by number of squares:", part, parts); for (int i = 0; i <= K; i++) std::printf(" %ld", cnt_node[i].load()); std::printf("; quick walks %ld with %ld steps, slow %ld, special lengths %ld, gaps made longer %ld, sorted by length %ld, slow steps %ld; quick steps without gaps %ld, with gaps %ld; longest walk behind the last square %ld; tests %ld, wrong %ld; lists compared %ld, only the hash equal %ld; open %ld\n", cnt_quick.load(), steps_quick.load(), cnt_slow.load(), cnt_exc.load(), cnt_enl.load(), cnt_ride.load(), steps_slow.load(), steps_kind[0].load(), steps_kind[1].load(), longest.load(), cnt_test.load(), cnt_wrong.load(), cnt_exact.load(), cnt_clash.load(), cnt_bad.load()); for (auto& [u, e] : units) std::printf("part %d of %d: unit %d: %ld starts, %ld kinds of lengths, back %ld\n", part, parts, u, e[0], e[1], e[2]); told(); }
#endif
