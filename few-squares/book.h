// book.h: is everything done?  cover.cpp settles families of starts; this file checks, for one node at a time, that the settled families contain every start that the node stands for. It does not know how they were found.
//
// Coordinates. The base is a node with the gaps 0 .. D - 1. x[a] is the length of gap a in periods, counted from the shortest length that the base allows; so x[a] >= 0, and the base itself has x[a] = kfam.
// The last square belongs to one kind ("kin") of the list:
//   NEAR   it stands outside of all gaps at a fixed place
//   OUT    far out on the last highway: x[D] = number of the period, 0, 1, 2, ...
//   IN     inside of gap g: x[g] periods lie below it and x[D] above it
//   SELF   there is no last square: the starts of the base itself
// place() puts all squares on the board from the coordinates alone. Every settled node must have its squares exactly there, and its gaps must move them as the coordinates say; otherwise WRONG is printed.
//
// A settled node is a set of points: some coordinates are fixed, the others are x[a] = low + n * unit, n >= 0, and certain sums of coordinates must reach a limit. The points that a kind must have form a set of the same form (the region).
// Is the region contained in the union of the sets? It is enough to look at the points with x[a] < B[a] + U[a]. Here U[a] is a common multiple of all units, B[a] is larger than all fixed values, and at least as large as every low value and every limit of a sum with a in it.
//   Proof: let x be a point of the region with x[a] >= B[a] + U[a] for some a. Take away multiples of U[a] until B[a] <= x'[a] < B[a] + U[a]. The point x' lies in the region: the steps are right, and a sum with a in it reaches its limit by x'[a] alone. So a set S contains x'.
//   In S the coordinate a is not fixed, because x'[a] is larger than all fixed values. So S contains x, too: the steps are right, and again x[a] alone reaches the limits of the sums.
#pragma once
constexpr int DIM = 6; enum { NEAR, OUT, IN, SELF };
struct Kin { int type, gap = 0, c = 0, r = 0, tot = 0; P2 p{0, 0}; };  // NEAR, OUT: the place p at the base (OUT: in period 0). IN: the value c along the other axis, r + 4 unit n above the lower end of the gap, n = 0 .. tot
struct Least { unsigned mask; int sum; };                              // the coordinates of the mask together are at least `sum`
struct Set { int x[DIM] = {0}, unit[DIM] = {0}, n = 0; unsigned fixed = 0; Least s[8]; };
std::atomic<long> cnt_books{0}, cnt_kin{0}, cnt_sets{0}, cnt_points{0}, cnt_holes{0}, cnt_place{0}, max_box{0};
inline int up_to(int k, int unit) { return k / unit * unit; }          // the largest multiple of unit that is not above k >= 0

// is `region` contained in the union of the sets? dims: which coordinates there are. On a hole: false, and the point in `hole`
struct Cover {
    const std::vector<Set>& sets; const Set& region; std::vector<int> dims; int hole[DIM] = {0}; long points = 0; int B[DIM], U[DIM];
    struct Item { int i; int left[8]; bool operator<(const Item& o) const { if (i != o.i) return i < o.i; for (int q = 0; q < 8; q++) if (left[q] != o.left[q]) return left[q] < o.left[q]; return false; } };
    std::vector<std::map<std::vector<Item>, bool>> seen;
    Cover(const std::vector<Set>& s, const Set& r, std::vector<int> d) : sets(s), region(r), dims(std::move(d)) {
        for (int a : dims) { long u = region.unit[a]; int b = region.x[a]; auto look = [&](const Set& t) { if (t.fixed >> a & 1) b = max(b, t.x[a] + 1); else u = std::lcm(u, long(t.unit[a])), b = max(b, t.x[a]); for (int q = 0; q < t.n; q++) if (t.s[q].mask >> a & 1) b = max(b, t.s[q].sum); }; look(region); for (const Set& t : sets) look(t); B[a] = b, U[a] = int(min(u, 1L << 28)); max_box = max(max_box.load(), long(b) + u); }
        std::stable_sort(dims.begin(), dims.end(), [&](int a, int b) { return tied(a) < tied(b); }); seen.resize(dims.size() + 1); } // coordinates that stand in no sum come first
    int tied(int a) const { int n = 0; for (const Set& t : sets) for (int q = 0; q < t.n; q++) n += __builtin_popcount(t.s[q].mask) > 1 && (t.s[q].mask >> a & 1); return n; }
    // coordinate a gets the value v: does the set still contain such points? left: what is missing in the sums
    bool step(const Set& t, int a, int v, int* left, unsigned rest) const { if (t.fixed >> a & 1 ? t.x[a] != v : (v < t.x[a] || (v - t.x[a]) % t.unit[a])) return false;
        for (int q = 0; q < t.n; q++) { if (t.s[q].mask >> a & 1) left[q] = max(0, left[q] - v); if (left[q] > 0 && !(t.s[q].mask & rest)) return false; } return true; }
    bool go(size_t k, const std::vector<Item>& act, const int* need) { if (k == dims.size()) { points++; return !act.empty(); }
        std::vector<Item> key = act; Item own{-1, {0}}; for (int q = 0; q < region.n; q++) own.left[q] = need[q]; key.push_back(own); auto it = seen[k].find(key); if (it != seen[k].end()) return it->second;
        const int a = dims[k]; unsigned rest = 0; for (size_t z = k + 1; z < dims.size(); z++) rest |= 1u << dims[z]; bool fine = true; std::vector<Item> next;
        for (int v = region.x[a]; v < B[a] + U[a] && fine; v += region.unit[a]) { int now[8]; std::copy(need, need + 8, now); if (!step(region, a, v, now, rest)) continue; hole[a] = v; next.clear(); for (const Item& e : act) { Item f = e; if (step(sets[size_t(e.i)], a, v, f.left, rest)) next.push_back(f); } fine = go(k + 1, next, now); }
        return seen[k][key] = fine; }
    bool all() { std::vector<Item> act; for (size_t i = 0; i < sets.size(); i++) { Item e{int(i), {0}}; for (int q = 0; q < sets[i].n; q++) e.left[q] = max(0, sets[i].s[q].sum); act.push_back(e); } int need[8] = {0}; for (int q = 0; q < region.n; q++) need[q] = max(0, region.s[q].sum); return go(0, act, need); } };

struct Book { Node base; int D = 0, wx = 0, wy = 0, l = 0; std::vector<Kin> kin; std::vector<std::vector<Set>> sets; std::mutex m; std::atomic<int> hold{1}; };
// the squares of the starts with the coordinates x, from the base alone
void place(const Book& b, const Kin& f, const int* x, P2* out) {
    const Node& n = b.base; int longer[DIM] = {0}; for (int a = 0; a < b.D; a++) longer[a] = x[a] - n.g[a].kfam; if (f.type == IN) longer[f.gap] = x[f.gap] + x[b.D] - f.tot * n.g[f.gap].unit;
    // a square with these values at the base stands on the far side of gap a: it moves with it
    auto move = [&](P2 p, int along, int value, int other, int own) { for (int a = 0; a < b.D; a++) if (a != own) { const Gap& g = n.g[a]; const bool up = 0 < g.lo; const int v = g.ax == along ? value : other; if (up ? v >= g.lo : v < g.lo) { const int s = up ? 2 * longer[a] : -2 * longer[a]; p.x += s, p.y += g.ax ? -s : s; } } return p; };
    auto plain = [&](P2 p) { return move(p, 0, val(0, p.x, p.y), val(1, p.x, p.y), -1); };
    for (int i = 0; i < n.l; i++) out[i] = plain(n.p[i]); if (f.type == SELF) return;
    if (f.type == IN) { const Gap& g = n.g[f.gap]; const int v = g.lo + f.r + 4 * (0 < g.lo ? x[f.gap] : f.tot * g.unit - x[b.D]); out[n.l] = move(g.ax ? P2{(f.c + v) / 2, (f.c - v) / 2} : P2{(v + f.c) / 2, (v - f.c) / 2}, g.ax, g.lo, f.c, f.gap); return; } // counted from the side of the ant's first square; its own gap does not move it
    P2 p = plain(f.p); if (f.type == OUT) p.x += x[b.D] * b.wx, p.y += x[b.D] * b.wy; out[n.l] = p; }
// the kind of points that a node stands for; id: the number of the coordinate of each gap
Set points_of(const Node& c, const int* x, const int* id) { Set t; t.fixed = (1u << DIM) - 1; for (int a = 0; a < DIM; a++) t.x[a] = x[a], t.unit[a] = 1; for (int i = 0; i < c.ng; i++) { const int a = id[i]; t.fixed &= ~(1u << a), t.unit[a] = c.g[i].unit, t.x[a] = x[a] - up_to(c.g[i].kfam, c.g[i].unit); }
    for (int j = 0; j < c.nc; j++) { Least e{0, -c.c[j].lim}; for (int i = 0; i < c.ng; i++) if (c.c[j].mask >> i & 1) e.mask |= 1u << id[i], e.sum += x[id[i]]; if (t.n < 8) t.s[t.n++] = e; } return t; }
void wrong_place(const Node& c, const char* what) { cnt_wrong++; note(what, c); }
// a settled node is entered
void enter(Book& b, const Node& c) {
    if (c.fam < 0 || c.fam >= int(b.kin.size())) { wrong_place(c, "a node without a kind"); return; } const Kin& f = b.kin[size_t(c.fam)]; int id[6]; unsigned used = 0; for (int i = 0; i < c.ng; i++) { id[i] = c.g[i].id; if (id[i] < 0 || id[i] > b.D || (used >> id[i] & 1) || c.g[i].kfam < 0) { wrong_place(c, "a gap without a number"); return; } used |= 1u << id[i]; }
    P2 p[7]; place(b, f, c.L, p); cnt_place++; auto same = [&](const Node& n) { for (int i = 0; i < n.l; i++) if (n.p[i].x != p[i].x || n.p[i].y != p[i].y) return false; return n.l == b.l; }; if (!same(c)) { wrong_place(c, "squares at other places than its coordinates say"); return; }
    for (int i = 0; i < c.ng; i++) { const int u = c.g[i].unit; int x[DIM]; std::copy(c.L, c.L + DIM, x); x[id[i]] += u; place(b, f, x, p); if (!same(shorten(c, i, -u))) { wrong_place(c, "a gap that moves other squares than its coordinate"); return; } }
    const Set t = points_of(c, c.L, id); std::lock_guard<std::mutex> l(b.m); b.sets[size_t(c.fam)].push_back(t); cnt_sets++; }
// everything has been entered: is anything missing?
void check(const Book& b) {
    cnt_books++; const Node& n = b.base; int id[6], x[DIM] = {0}; for (int i = 0; i < n.ng; i++) id[i] = i, x[i] = n.g[i].kfam; const Set own = points_of(n, x, id);
    for (size_t k = 0; k < b.kin.size(); k++) { const Kin& f = b.kin[k]; Set r = own; std::vector<int> dims; for (int a = 0; a < b.D; a++) dims.push_back(a); r.fixed = 0; if (f.type == OUT || f.type == IN) dims.push_back(b.D), r.x[b.D] = 0, r.unit[b.D] = 1;
        if (f.type == IN) { // k_g = tot * unit - x[g] - x[D] periods are missing in gap g: at most kfam_g, and the common limits hold for this k_g
            const int u = n.g[f.gap].unit, full = f.tot * u; r.x[f.gap] = 0, r.unit[f.gap] = r.unit[b.D] = u; for (int q = 0; q < r.n; q++) if (r.s[q].mask >> f.gap & 1) r.s[q].mask |= 1u << b.D, r.s[q].sum += full - n.g[f.gap].kfam; r.s[r.n++] = {1u << f.gap | 1u << b.D, full - up_to(n.g[f.gap].kfam, u)}; }
        Cover c(b.sets[k], r, dims); const bool fine = c.all(); cnt_kin++, cnt_points += c.points; if (!fine) { cnt_holes++; char w[200]; int at = std::snprintf(w, 200, "NOT COVERED: kind %d (%d) of last squares at the lengths", int(k), f.type); for (int a : dims) at += std::snprintf(w + at, size_t(200 - at), " %d", c.hole[a]); note(w, n, long(k), long(b.sets[k].size())); } } }
void release(Book* b) { if (b && --b->hold == 0) { check(*b); delete b; } }
// a book for a node: SELF only
Book* open_self(Node& n) { Book* b = new Book; for (int i = 0; i < n.ng; i++) n.g[i].id = i, n.L[i] = n.g[i].kfam; n.fam = 0; n.book = nullptr; b->base = n, b->D = n.ng, b->l = n.l; b->kin.push_back({SELF}); b->sets.resize(1); n.book = b; return b; }
