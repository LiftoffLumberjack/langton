// complete deep 4 SECONDS SEED GAPS [MOST]: the last level for four squares (written on 26 December, 15:20, behind the referee's report; the referee's bookkeeping and simulator are unchanged): random nodes with THREE squares and GAPS to MOST gaps,
//   all cases of the program behind them, and all new squares of starts with random lengths of the gaps.
// complete tree|leaves K SECONDS SEED [GAPS]: is every start among the cases? The referee's own bookkeeping and own simulator (ant.h); from the program only its answers are used, by the hooks that it offers.
//   leaves: a random node of the tree with K - 1 squares (K = 4: with 2 squares, and the "cases" are then the parents with 3 squares), for this node all cases of the program; then for up to 8 choices of the lengths of its gaps ALL squares that the ant
//           enters for the first time behind the last square, up to 60 periods out on the last highway, must be covered. Nothing is drawn at random among the last squares: also those inside of gaps, at the ends of zones, on the first periods of the highway.
//   tree:   the same for the nodes of the tree themselves (K - 1 squares, K = 2, 3), below random starts with K - 2 squares.
// Also counted: "cases" that name a square which is not new behind S (then the claim about this start would be false).
// Compile with -DCHIP to test the logic of the chip (four.cpp and lanes.h, run by the processor).
#ifdef CHIP
#define AUDIT
#include "four.cpp"
#else
#define NOMAIN
#ifndef COVER
#define COVER "cover.cpp"
#endif
#include COVER
#include <chrono>
#endif
#include "ant.h"
#include <unordered_set>
using ref::Pt;
struct Mv { int ax, sg, low, unit; unsigned far; };                                           // the squares of `far` move by n * sg * (2,2) or (2,-2), n >= low, n a multiple of unit; n > 0: the gap is longer
struct Fact { int l = 0; Pt p[6]; std::vector<Mv> m; std::vector<std::pair<unsigned, int>> least; }; // least: the n of a set of movers together are at least so large
static bool beyond(int lo, int hi, int v) { return lo > 0 ? v > hi : v < lo; }
static Fact of(const Node& n) { Fact f; f.l = n.l; for (int i = 0; i < n.l; i++) f.p[i] = {n.p[i].x, n.p[i].y}; for (int j = 0; j < n.ng; j++) { const Gap& g = n.g[j]; Mv m{g.ax, g.lo > 0 ? 1 : -1, -g.kfam, g.unit, 0}; for (int i = 0; i < n.l; i++) if (beyond(g.lo, g.hi, ref::A(g.ax, f.p[i].x, f.p[i].y))) m.far |= 1u << i; f.m.push_back(m); } for (int j = 0; j < n.nc; j++) f.least.push_back({n.c[j].mask, -n.c[j].lim}); return f; }
// all places of the last square for which the first l - 1 squares are those of S
template <class F> void solve(const Fact& f, const std::vector<Pt>& S, int nmax, F&& out) { const int L = f.l - 1; if (int(S.size()) != L) return; int need[2][6]; for (int i = 0; i < L; i++) { const int dx = S[size_t(i)].x - f.p[i].x, dy = S[size_t(i)].y - f.p[i].y; if ((dx + dy) % 4 || (dx - dy) % 4) return; need[0][i] = (dx + dy) / 4, need[1][i] = (dx - dy) / 4; }
    int n[8]; auto go = [&](auto&& self, size_t j) -> void { if (j == f.m.size()) { for (int i = 0; i < L; i++) if (need[0][i] || need[1][i]) return; for (auto& [mask, lim] : f.least) { int s = 0; for (size_t q = 0; q < f.m.size(); q++) if (mask >> q & 1) s += n[q]; if (s < lim) return; } Pt q = f.p[L]; for (size_t k = 0; k < f.m.size(); k++) if (f.m[k].far >> L & 1) q.x += 2 * n[k] * f.m[k].sg, q.y += (f.m[k].ax ? -2 : 2) * n[k] * f.m[k].sg; out(q); return; }
        const Mv& m = f.m[j]; int lo = m.low, hi = nmax; if (!m.far) { n[j] = 0; self(self, j + 1); return; } for (int i = 0; i < L; i++) if (m.far >> i & 1) { bool other = false; for (size_t q = j + 1; q < f.m.size(); q++) other |= f.m[q].ax == m.ax && (f.m[q].far >> i & 1); if (!other) { const int w = need[m.ax][i] * m.sg; lo = std::max(lo, w), hi = std::min(hi, w); } }
        for (int c = lo; c <= hi; c++) { if (c % m.unit) continue; for (int i = 0; i < L; i++) if (m.far >> i & 1) need[m.ax][i] -= m.sg * c; n[j] = c; self(self, j + 1); for (int i = 0; i < L; i++) if (m.far >> i & 1) need[m.ax][i] += m.sg * c; } }; go(go, 0); }
static std::vector<Fact> facts; static long nfacts = 0;
#ifdef CHIP
void lanes::audit_leaf(const lanes::Lane&, const lanes::Cold& cd, u32 zones, bool lower, bool upper, bool trail) { const lanes::Task& t = cd.t; Fact f; f.l = t.k + 1; for (int i = 0; i < t.k; i++) { const u32 q = lanes::Lane::square(cd, i); f.p[i] = {int(q & 0xffff) - lanes::OFF, int(q >> 16) - lanes::OFF}; } f.p[t.k] = {int(cd.pp & 0xffff) - lanes::OFF, int(cd.pp >> 16) - lanes::OFF}; const Pt d = f.p[t.k];
    auto piece = [&](int ax, int lo, int hi) { Mv m{ax, lo > 0 ? 1 : -1, 0, 1, 0}; for (int i = 0; i < f.l; i++) if (beyond(lo, hi, ref::A(ax, f.p[i].x, f.p[i].y))) m.far |= 1u << i; f.m.push_back(m); };
    for (int z = 0; z < t.nz; z++) { const int ax = t.z[z].ax, v = ref::A(ax, d.x, d.y), a = cd.z.zl[z], b = cd.z.zh[z], mid = (a + b) >> 1; bool lo, up; if (z == 0 && (t.flags & 1)) lo = lower, up = upper; else { if (!(zones >> z & 1)) continue; lo = v > b || (v >= a && v >= mid - 2), up = v < a || (v <= b && v <= mid + 2); } if (lo) piece(ax, a, std::min(b, v - 1)); if (up) piece(ax, std::max(a, v + 1), b); }
    if (trail) { Mv m{t.dir & 1, t.dir & 2 ? 1 : -1, 0, 1, 1u << t.k}; f.m.push_back(m); } facts.push_back(f); }
#endif
static double sec() { return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count(); }
int main(int argc, char** argv) { if (argc < 5) return 1; const bool tree = argv[1][0] == 't', deep = argv[1][0] == 'd'; const int most_gaps = argc > 6 ? std::atoi(argv[6]) : 9; K = std::atoi(argv[2]); const double secs = std::atof(argv[3]); std::mt19937_64 rnd(uint64_t(std::atoi(argv[4])) * 7919u + uint64_t(K)); const int gaps = argc > 5 ? std::atoi(argv[5]) : 0; first();
    std::vector<Node> work; const int depth_ = std::min(K - 1, 2); const double t0 = sec(); explore(Node{}, &work, depth_); std::printf("%zu nodes with %d squares, %.0f s\n", work.size(), depth_, sec() - t0);
    ref::World w; ref::Walk wk; long nS = 0, need = 0, missing = 0, wrongplace = 0, badprefix = 0, nodes = 0, inzone = 0; int shown = 0; const int PERIODS = 60;
    auto text = [](const std::vector<Pt>& S) { std::string s; char b[40]; for (auto& p : S) std::snprintf(b, 40, "%d,%d ", p.x, p.y), s += b; return s; };
    auto check = [&](const std::vector<Pt>& S, const Node* n, auto&& each) { if (!ref::run(w, S, wk, 60000000, 104 * PERIODS)) { if (wk.edge) return; badprefix++; std::printf("THE SQUARES ARE NOT MET IN THIS ORDER, or no highway: %s\n", text(S).c_str()); return; }
        std::unordered_set<uint64_t> have; have.reserve(20000); auto id = [](Pt p) { return uint64_t(uint32_t(p.x)) << 32 | uint32_t(p.y); }; each([&](Pt p) { have.insert(id(p)); }); nS++; std::unordered_set<uint64_t> real; for (long t = wk.lastNew + 1; t < wk.T; t++) if (wk.nw[size_t(t)]) { const Pt p{wk.x[size_t(t)], wk.y[size_t(t)]}; real.insert(id(p)); need++; if (n) for (int i = 0; i < n->ng; i++) { const int v = ref::A(n->g[i].ax, p.x, p.y); if (v >= n->g[i].lo && v <= n->g[i].hi) { inzone++; break; } } if (!have.count(id(p))) { missing++; if (shown++ < 20) std::printf("NOT COVERED: %s+ %d,%d (step %ld of %ld)\n", text(S).c_str(), p.x, p.y, t, wk.te); } }
        // named, but not a new square? (far out on the last highway everything beyond the simulated part is left out)
        const int ax = wk.wx == wk.wy ? 0 : 1, end = ref::A(ax, wk.x[size_t(wk.T - 1)], wk.y[size_t(wk.T - 1)]); for (uint64_t k : have) if (!real.count(k)) { const Pt p{int(int32_t(k >> 32)), int(int32_t(k & 0xffffffffu))}; const int v = ref::A(ax, p.x, p.y); if (wk.wx > 0 ? v > end - 20 : v < end + 20) continue; wrongplace++; if (shown++ < 20) std::printf("NAMED BUT NOT NEW: %s+ %d,%d\n", text(S).c_str(), p.x, p.y); } };
    const double t1 = sec();
    if (tree) { // below random starts with depth_ - 1 squares: are all nodes there?
        std::map<Pt, std::vector<int>> bucket; std::vector<int> gapped; std::vector<Fact> fw; for (auto& n : work) fw.push_back(of(n)); for (size_t i = 0; i < fw.size(); i++) { bool m = false; for (auto& q : fw[i].m) m |= (q.far & ((1u << (fw[i].l - 1)) - 1)) != 0; if (depth_ == 1 || m) gapped.push_back(int(i)); else bucket[fw[i].p[0]].push_back(int(i)); }
        std::vector<Pt> ones; { ref::run(w, {}, wk, 1000000, 104 * 45); for (long t = 0; t < wk.T; t++) if (wk.nw[size_t(t)]) ones.push_back({wk.x[size_t(t)], wk.y[size_t(t)]}); }
        if (depth_ == 1) check({}, nullptr, [&](auto&& put) { for (auto& f : fw) solve(f, {}, 200, put); }); else { std::shuffle(ones.begin(), ones.end(), rnd); std::printf("%zu places of the first square, %zu nodes with a first square that can move\n", ones.size(), gapped.size()); for (Pt p : ones) { if (sec() - t1 > secs) break; check({p}, nullptr, [&](auto&& put) { auto it = bucket.find(p); if (it != bucket.end()) for (int i : it->second) solve(fw[size_t(i)], {p}, 200, put); for (int i : gapped) solve(fw[size_t(i)], {p}, 200, put); }); } }
        std::printf("tree, K = %d: %ld starts, %ld new squares, %ld NOT COVERED, %ld named but not new, %ld bad starts; open %ld; %.0f s\n", K, nS, need, missing, wrongplace, badprefix, cnt_bad.load(), sec() - t0); return 0; }
#ifdef CHIP
    const auto DEEP_LAST = emit; KEY = lanes::make_hash(&ROT[0][0], HASH); last_ones = emit; settled = [](const Node& m) { facts.push_back(of(m)); };
#else
    void (*const DEEP_LAST)(const Node&, const Sim&) = nullptr; settled = [](const Node& m) { facts.push_back(of(m)); }; if (K == 4) last_ones = [](const Node& m, const Sim&) { facts.push_back(of(m)); };
#endif
    if (deep) last_ones = DEEP_LAST;
    std::vector<size_t> pick; for (size_t i = 0; i < work.size(); i++) if (work[i].ng >= gaps - int(deep)) pick.push_back(i); if (pick.empty()) return 1; std::printf("%zu nodes with at least %d gaps\n", pick.size(), gaps - int(deep));
    std::vector<Node> queue; long by_gaps[8] = {0}, need_by[8] = {0}, miss_by[8] = {0};
    while (sec() - t1 < secs) { if (deep && queue.empty()) { std::vector<Node> three; auto keep = settled; settled = nullptr; explore(work[pick[rnd() % pick.size()]], &three, 3); settled = keep; std::vector<Node> good; for (auto& q : three) if (q.l == 3 && q.ng >= gaps && q.ng <= most_gaps) good.push_back(q); std::shuffle(good.begin(), good.end(), rnd); for (size_t i = 0; i < good.size() && i < 4; i++) queue.push_back(good[i]); if (queue.empty()) continue; }
        Node n; if (deep) n = queue.back(), queue.pop_back(); else n = work[pick[rnd() % pick.size()]]; nodes++; facts.clear(); const long need0 = need, miss0 = missing;
#ifdef CHIP
        for (int q : {0, 1}) slots[q] = fresh(q); explore(n, nullptr, 0); submit(0), submit(1);
#else
        explore(n, nullptr, 0);
#endif
        nfacts += long(facts.size()); std::set<std::vector<int>> did; const int tries = n.ng ? 8 : 1; for (int c = 0; c < tries; c++) { std::vector<int> k(size_t(n.ng), 0); for (int i = 0; i < n.ng; i++) { const int r = int(rnd() % 6); k[size_t(i)] = r == 0 ? n.g[i].kfam : r == 1 ? n.g[i].kfam - 1 : r == 2 ? 0 : r == 3 ? -int(rnd() % 30) : int(rnd() % uint64_t(n.g[i].kfam + 1)); } bool fine = true; for (int j = 0; j < n.nc; j++) { int s = 0; for (int i = 0; i < n.ng; i++) if (n.c[j].mask >> i & 1) s += k[size_t(i)]; fine &= s <= n.c[j].lim; } if (!fine || !did.insert(k).second) continue;
            const Fact f = of(n); std::vector<Pt> S; for (int i = 0; i < n.l; i++) { Pt p = f.p[i]; for (size_t j = 0; j < f.m.size(); j++) if (f.m[j].far >> i & 1) p.x -= 2 * k[j] * f.m[j].sg, p.y -= (f.m[j].ax ? -2 : 2) * k[j] * f.m[j].sg; S.push_back(p); }
            check(S, &n, [&](auto&& put) { for (auto& e : facts) solve(e, S, 200, put); }); if (sec() - t1 > 1.5 * secs) break; } by_gaps[n.ng]++, need_by[n.ng] += need - need0, miss_by[n.ng] += missing - miss0; }
    for (int i = 0; i < 8; i++) if (by_gaps[i]) std::printf("nodes with %d gaps: %ld, new squares %ld, NOT COVERED %ld\n", i, by_gaps[i], need_by[i], miss_by[i]);
    std::printf("leaves, K = %d%s: %ld nodes, %ld cases, %ld starts with %d squares, %ld new squares (%ld of them in a gap), %ld NOT COVERED, %ld named but not new, %ld bad starts; open %ld; %.0f s\n", K,
#ifdef CHIP
        " (chip)",
#else
        "",
#endif
        nodes, nfacts, nS, deep ? 3 : depth_, need, inzone, missing, wrongplace, badprefix, cnt_bad.load(), sec() - t0); }
