// four K [M=40] [PART PARTS]: every start with at most K black squares ends on the highway. The parents (up to K - 1 squares) come from cover.cpp, all walks behind the last square are done by the lanes of lanes.h:
// on a graphics chip (nvcc -x cu) or by processor threads. Env: THREADS, LANETEST (behind every n-th last square the answers "a longer gap is allowed" are tested step by step), TEST (the same for the parents, in cover.cpp), ONLY,
// EVERY (only every n-th parent: no proof, only an estimate); OLD=file (cases that the chip does not take or that may take the host too long are written there, rest.cpp does them); PARK=n (processor: the window is put away and taken back every n rounds, as between two slices on the chip); on the chip WARPS, SLOTS.
#define NOMAIN
#include "cover.cpp"
#include "lanes.h"
#include <chrono>
#include <condition_variable>
#include <deque>
#include <set>
static double now() { return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count(); }
static int env(const char* n, int x) { const char* s = std::getenv(n); return s ? std::atoi(s) : x; }
constexpr int SLOT = 1024, SHORT_ = 40, LONG_ = 64; constexpr size_t BYTES = 2u << 20, SPARE = 1u << 18; // tasks and bytes of a slot; so many periods the lanes get for a gap: once crossed, crossed again behind the last square
struct Slot { lanes::Task* task = nullptr; uint8_t* bytes = nullptr; size_t nb = 0; int n = 0; std::vector<Node> node; std::vector<lanes::Report> rep; std::vector<int> left; void clear() { nb = 0, n = 0, node.clear(), rep.clear(), left.clear(); } void put(int b) { bytes[nb++] = uint8_t(b); } };
FILE* OLD = nullptr; int EVERY = 1, LANETEST = 0; int GAPS = 0; std::atomic<long> most_len{0}, cnt_lim{0}, cnt_mixed{0}; /* GAPS=n: only tasks with at least n gaps; most_len: the most periods that a gap of a task may lose; cnt_lim: parents whose gaps had to be made longer to make their limits fair */ std::atomic<long> cnt_parent, cnt_gaps[7], cnt_task, cnt_chain, cnt_old, cnt_wide, cnt_left, cnt_case, cnt_rep[32], cnt_fam; std::mutex sum_mu; lanes::Sum total{}; double host_answer = 0; uint8_t HASH[1024]; uint64_t KEY;
std::vector<uint32_t> packed() { std::vector<uint32_t> g; for (const P2& q : BG) g.push_back(uint32_t(q.y + lanes::OFF) << 16 | uint32_t(q.x + lanes::OFF)); return g; }
uint32_t lane_test() { return LANETEST ? uint32_t(4294967295.0 / LANETEST) : 0; } // every LANETEST-th last walk on average
thread_local Slot* slots[2] = {nullptr, nullptr}; void submit(int which); Slot* fresh(int which); // two kinds of slots: single parents, which are done quickly, and chains

// ---- a parent as a task ----
void squares(lanes::Task& t, const Node& q) { t.k = uint8_t(q.l), t.nz = uint8_t(q.ng); for (int i = 0; i < q.l; i++) t.x[i] = int16_t(q.p[i].x), t.y[i] = int16_t(q.p[i].y); for (int i = 0; i < q.ng; i++) t.z[i] = {int16_t(q.g[i].lo), int16_t(q.g[i].hi), uint8_t(q.g[i].ax), {0, 0, 0}}; }
int steps(Slot& b, int d) { while (d > 249) b.put(255), d -= 250; return d; }
// the far leaves; last: the moment that the bytes have reached
bool put_far(Slot& b, const Sim& s, int last, lanes::Task& t) { int f = 0; for (int u = s.te; u < s.T && f < 23; u++) if (s.F[u]) { int d = u - last; if (!f) d = steps(b, d), t.mid = uint32_t(b.nb), t.fx = int16_t(s.X[u]), t.fy = int16_t(s.Y[u]); if (d > 249) return false; b.put(d); last = u, f++; }
    const int ax = s.wx == s.wy ? 0 : 1; const bool up = s.wx > 0; int w0 = up ? OF - 1 : -OF; while (!s.irr[ax][w0 + OF]) w0 += up ? -1 : 1; t.w0 = int16_t(w0), t.dir = uint8_t(ax | (up ? 2 : 0)); return f == 23; }
bool (*wanted)(const Node&) = nullptr; // for the audit
// The book of a parent with gaps: the starts of its tasks, of the lines that are put aside and of what another run does (GAPS) must be all starts of the parent.
void part_of(const Node& q) { if (q.book) enter(*q.book, q); }
Node plain(Node q) { q.book = nullptr, q.fam = -1; for (int i = 0; i < 6; i++) q.L[i] = 0; for (int i = 0; i < q.ng; i++) q.g[i].id = -1, q.g[i].more = 0; return q; } // a task lives longer than the book of its parent
void add(const Node& q, const lanes::Task& t, int which) { part_of(q); Slot& b = *slots[which]; if (wanted && !wanted(q)) { b.nb = t.from; return; } b.task[b.n++] = t; b.node.push_back(plain(q)); cnt_task++; if (b.n == SLOT || b.nb > BYTES - SPARE) submit(which), slots[which] = fresh(which); }
// the box of a parent up to its last near leaf must fit into the board of a lane; the others are done by the host (or go to the file for rest.cpp)
bool too_wide(const Node& q, const Sim& s) { int e[4] = {0, 0, 0, 0}; for (int i = 0; i < 4; i++) e[i] = s.old[i]; for (int i = 0; i < q.l; i++) { const int a = q.p[i].x + q.p[i].y, b = q.p[i].x - q.p[i].y; e[0] = min(e[0], a), e[1] = max(e[1], a), e[2] = min(e[2], b), e[3] = max(e[3], b); } return e[1] - e[0] + e[3] - e[2] > 2 * lanes::PWIDE; }
void aside(const Node& q0, std::atomic<long>& count) { part_of(q0); const Node q = plain(q0); if (q.ng < GAPS || (wanted && !wanted(q))) return; count++; if (OLD) { std::lock_guard<std::mutex> l(mu); write(OLD, Case{0, 0, {}, q}); } else { Lease ls; if (known(q, *ls.s, M + 1)) leaves(q, *ls.s); } }
void single(const Node& q, const Sim& s) { if (q.ng < GAPS) { part_of(q); return; } if (too_wide(q, s)) { aside(q, cnt_wide); return; } Slot& b = *slots[0]; const size_t start = b.nb; lanes::Task t{}; squares(t, q); t.base = uint32_t(max(s.tl, 0)), t.from = uint32_t(start); int last = max(s.tl, 0); for (int u = s.tl + 1; u < s.te; u++) if (s.F[u]) { const int d = steps(b, u - last); b.put(d); last = u; }
    if (!put_far(b, s, last, t)) { b.nb = start; note("the leaves do not fit", q); return; } add(q, t, 0); }
struct Cross { int t0, R; bool up; }; // a later passage through gap 0: R equal periods begin at the moment t0
// all lengths of gap 0; the other gaps are long and stay
void chain(const Node& q, const Sim& s) {
    const Gap g = q.g[0]; const int ax = g.ax, c = (g.lo + g.hi) / 2, full = kmax(q, 0); const bool above = 0 < g.lo; int top = full, n0 = 0, side = 0, out = -1; std::vector<Cross> cr; auto V = [&](int t) { return val(ax, s.X[t], s.Y[t]); };
    for (int t = 0; t < s.te; t++) { const int v = V(t), z = v < g.lo ? -1 : v > g.hi ? 1 : 0; if (!z) continue; if (side && z != side) { if (t <= s.tl) n0++; else { Cross x{0, 0, z > 0}; int tc = out + 1; while (x.up ? V(tc) < c : V(tc) > c) tc++;
                auto in = [&](int a) { for (int u = a; u < a + PER; u++) if (V(u) < g.lo || V(u) > g.hi) return false; return true; }; int p = 0, r = 0; while (tc - PER * (p + 1) > out && in(tc - PER * (p + 1))) p++; while (tc + PER * (r + 1) < t && in(tc + PER * r)) r++; x.t0 = tc - PER * p, x.R = p + r; cr.push_back(x); top = min(top, x.R); } } side = z, out = t; }
    if (too_wide(q, s)) { for (int k = 0; k <= full; k++) { Node e = k ? drop(shorten(q, 0, k), 0) : q; if (!k) e.g[0].kfam = 0; if (e.ng < GAPS) { part_of(e); continue; } Lease ls; if (known(e, *ls.s, k ? 3 : M + 1)) { if (k) single(e, *ls.s); else aside(e, cnt_wide); } } return; }
    for (int k = top + 1; k <= full; k++) { const Node e = drop(shorten(q, 0, k), 0); if (e.ng < GAPS) { part_of(e); continue; } Lease ls; if (known(e, *ls.s, 3)) single(e, *ls.s); }
    Slot& b = *slots[1]; const size_t start = b.nb; lanes::Task t{}; squares(t, q); t.base = uint32_t(max(s.tl, 0)), t.from = uint32_t(start), t.top = uint8_t(top), t.n0 = uint8_t(n0), t.flags = uint8_t(1 | (above ? 0 : 2)); auto fail = [&](const char* why) { b.nb = start; note(why, q); };
    int last = max(s.tl, 0), nf = 0; size_t i = 0; for (int u = s.tl + 1; u < s.te;) { // i: the next passage; before it the ant is on the side where it begins, behind the last one on the side where that ended
        if (i < cr.size() && u == cr[i].t0) { const Cross& x = cr[i++]; if (!x.R) continue; const int d = steps(b, u - last); if (d) b.put(250), b.put(d); int n = 0; for (int j = 0; j < PER; j++) n += s.F[u + j]; if (x.R > 250) return fail("a very long passage"); for (int j = 0; j < PER * x.R; j++) if (s.F[u + j] != s.F[u + j % PER]) return fail("a passage with holes");
            b.put(252), b.put(n | (x.up ? 0 : 128)), b.put(x.R), b.put(min(nf, 255)); int w = 0; for (int j = 0; j < PER; j++) if (s.F[u + j]) b.put(j - w), w = j; b.put(PER - w); nf += n, u += PER * x.R, last = u; continue; }
        if (s.F[u]) { const int d = steps(b, u - last), v = V(u); if (v >= g.lo && v <= g.hi) { if (cr.empty()) return fail("a leaf in the gap without a passage"); const bool lower = i < cr.size() ? cr[i].up : !cr[i - 1].up; b.put(lower ? 254 : 253); } b.put(d); last = u; } u++; }
    if (nf > 255 || n0 > 255 || top > 255 || !put_far(b, s, last, t)) return fail("the leaves do not fit"); t.nf = uint8_t(nf); cnt_fam += nf; cnt_chain++; auto far = [&](int v) { return above ? v >= g.lo : v < g.lo; };
    for (int j = 0; j < q.l; j++) if (far(val(ax, q.p[j].x, q.p[j].y))) t.move |= uint8_t(1 << j); if ((t.dir & 1) == ax && far(t.w0)) t.move |= 8; if (far(val(ax, t.fx, t.fy))) t.move |= 16; for (int j = 1; j < q.ng; j++) if (q.g[j].ax == ax && far(q.g[j].lo)) t.move |= uint8_t(16 << j);
    Node a = q; a.g[0].kfam = top; add(a, t, 1); }
void inner(const Node& q, const Sim* s, int i) { if (q.ng < GAPS) { part_of(q); return; } if (i == 0) { if (s) chain(q, *s); else { Lease ls; if (known(q, *ls.s, 3)) chain(q, *ls.s); } return; }
    const int top = kmax(q, i); { Node a = q; a.g[i].kfam = 0; inner(a, s, i - 1); } for (int k = 1; k <= top; k++) inner(drop(shorten(q, i, k), i), nullptr, i - 1); } // kfam = 0: the shorter lengths of gap i are tasks of their own
void emit(const Node& m0, const Sim& s) {
    if (EVERY > 1 && cnt_parent++ % EVERY) return; Node m = m0; Own own; if (BOOKS && m.ng) own.b = open_self(m); cnt_gaps[m.ng]++; if (mixed(m)) cnt_mixed++; bool ride = false; for (int i = 0; i < m.ng; i++) ride |= m.g[i].back > 0;
    if (ride) { cnt_old++; part_of(m); if (GAPS) return; if (OLD) { std::lock_guard<std::mutex> l(mu); write(OLD, Case{0, 0, {}, m}); } else leaves(plain(m), s); return; } // slow rides: done by rest.cpp; not again in a run with GAPS
    if (m.ng < GAPS) { part_of(m); return; } if (!m.ng) { single(m, s); return; } if (m.ng > 3) { note("too many gaps", m); return; }
    Node q = widen(m); if (!fair(q)) { note("limits that are not fair", q); return; } bool grown = false; for (int i = 0; i < m.ng; i++) if (q.g[i].kfam != m.g[i].kfam) grown = true; if (grown) cnt_lim++;
    for (int i = 0; i < m.ng; i++) { const Gap& g = m.g[i]; bool later = false; for (int t = s.tl + 1; t < s.te && !later; t++) { const int v = val(g.ax, s.X[t], s.Y[t]); later = v >= g.lo && v <= g.hi; } const int more = (later ? LONG_ : SHORT_) - (q.g[i].hi - q.g[i].lo) / 4; if (more > 0) q = shorten(q, i, -more), grown = true; long o = most_len.load(); const long len = q.g[i].kfam; while (len > o && !most_len.compare_exchange_weak(o, len)) {} }
    if (!grown) { inner(q, &s, m.ng - 1); return; } Lease ls; if (known(q, *ls.s, 3)) inner(q, ls.s, m.ng - 1); }

// ---- a sample of the answers "a longer gap is allowed" is tested with the slow simulation: the walks with 1 and with 3 more periods must be the same outside of the gap ----
std::atomic<long> cnt_apart;
void check_longer(const Node& q, P2 p, int code, int w0) { // w0: here the old side ends, for the trail behind a far leaf
    Lease ls; Sim& s = *ls.s; std::vector<std::pair<Node, int>> cases; Node c = child(q, p);
    if (code == 23) { Lease l2; if (!simulate(q, *l2.s, 1)) return; const int ax = l2.s->wx == l2.s->wy ? 0 : 1, v = val(ax, p.x, p.y); c.g[c.ng++] = l2.s->wx > 0 ? Gap{ax, w0 + 1, v - 1, 0} : Gap{ax, v + 1, w0 - 1, 0}; cases.push_back({c, c.ng - 1}); }
    else { const int z = code == 21 || code == 22 ? code - 20 : 0; const Gap g = q.g[z]; const int v = val(g.ax, p.x, p.y), mid = (g.lo + g.hi) >> 1; const bool in = v >= g.lo && v <= g.hi, half = code != 20 && code != 24;
        if (code == 24 || (half && (v > g.hi || (in && v >= mid - 2)))) { Node e = c; e.g[z].hi = min(g.hi, v - 1); cases.push_back({e, z}); } if (code == 20 || (half && (v < g.lo || (in && v <= mid + 2)))) { Node e = c; e.g[z].lo = max(g.lo, v + 1); cases.push_back({e, z}); } }
    for (auto& [n, i] : cases) { if (!simulate(n, s, 1)) return; Node m = n; Gap& g = m.g[i]; const int v = val(g.ax, p.x, p.y); int a = 1 << 30, b = -(1 << 30); for (int t = s.tl; t < s.T; t++) { const int u = val(g.ax, s.X[t], s.Y[t]); a = min(a, u), b = max(b, u); } const bool away = (s.wx == s.wy ? 0 : 1) == g.ax, up = s.wx > 0;
        const bool apart = (v > g.hi && a >= g.lo && !(away && !up)) || (v < g.lo && b <= g.hi && !(away && up)); int w = 0; if (apart) cnt_apart++; else { std::vector<H2> H; crossings(s, g.ax, g.lo, g.hi, 0, H); const int nl = int(H.size()) - 4; int best = -1; for (int l = 0; l < nl; l++) if (H[size_t(l)] == H[size_t(l + 4)] && (best < 0 || std::abs(2 * l - nl) < std::abs(2 * best - nl))) best = l; if (best < 0) { cnt_wrong++; note("TEST no two equal lines", n, i); continue; } w = g.lo + best; } // two lines one period apart with the same crossings: the strip between them is put in again
        for (int k : {-1, -3}) same(m, s, i, k, apart, w); } }
// ---- what the lanes could not do ----
// the moments when the parent of a chain (with its gap at full length) enters the first square of each family of its later passages: the bytes are read as in lanes.h
std::vector<int> family_times(const Slot& b, const lanes::Task& t) { std::vector<int> at; const uint8_t* const w = b.bytes; int now = int(t.base); for (uint32_t i = t.from; i < t.mid;) { const int c = w[i++]; if (c == 255) now += 250; else if (c == 254 || c == 253) continue; else if (c == 250) now += w[i++]; else if (c == 252) { const int n = w[i] & 127, R = w[i + 1]; i += 3; int u = now; for (int q = 0; q < n; q++) at.push_back(u += w[i++]); i++; now += PER * R; } else now += c; } return at; }
// All reports of a task together. Every length of the gap that is not reported has been walked, and nothing is wrong there; so for each last square the host does the longer lengths and those up to the shortest one with a report (tops), all at once.
struct Open { std::map<std::pair<int, int>, int> places; Keys keys[6]; int top[6] = {0, 0, 0, 0, 0, 0}, far_top = 0; unsigned far = 0; std::vector<int> fams; };
int PLACES = 0; double time_kind[4]; // places, families in the gaps, far families, parents given back
void answer(const Slot& b) {
    // left: tasks that the chip did not finish; their reports are gone
    const double t0 = now(); for (int i : b.left) aside(b.node[size_t(i)], cnt_left); std::map<int, Open> open; const double t1 = now();
    for (auto& r : b.rep) { cnt_rep[min(int(r.why), 31)]++; const int task = int(r.task % SLOT), kk = r.k & 255, kind = r.k >> 8; const Node& q0 = b.node[size_t(task)]; const lanes::Task& t = b.task[task]; if (r.why >= 20) { check_longer(kk ? shorten(q0, 0, kk) : q0, {r.x, r.y}, r.why, t.w0 + (t.move & 8 ? (t.flags & 2 ? 4 : -4) * kk : 0)); continue; }
        if (r.why == 10) { note("the parent is not where it should be", q0, r.x, kk); continue; } Open& o = open[task]; if (r.why == 8 || r.why == 9) { o.far |= r.why == 9 ? 1u << r.x : unsigned(r.x) | unsigned(r.y) << 15; o.far_top = max(o.far_top, kk); continue; } if (r.why == 11) { o.fams.push_back(r.x); continue; }
        P2 p{r.x, r.y}; const bool chain = t.flags & 1; if (chain && kind) { o.keys[0].insert(key_of(q0.g[0], p.x, p.y)); o.top[0] = max(o.top[0], kk); continue; } // in the gap itself
        if (chain && kk) { const Gap& g = q0.g[0]; const bool above = 0 < g.lo; const int v = val(g.ax, p.x, p.y); if (above ? v >= g.lo : v <= g.hi) { const int d = above ? 2 * kk : -2 * kk; p.x += d, p.y += g.ax ? -d : d; } } // the far side at full length
        int zone = -1; for (int i = 0; i < q0.ng; i++) { const int v = val(q0.g[i].ax, p.x, p.y); if (v >= q0.g[i].lo && v <= q0.g[i].hi) zone = i; } if (zone >= 0) o.keys[zone].insert(key_of(q0.g[zone], p.x, p.y)), o.top[zone] = max(o.top[zone], kk); else { int& k = o.places[{p.x, p.y}]; k = max(k, kk); } }
    double t2 = now(), k0 = 0, k1 = 0, k2 = 0;
    for (auto& [task, o] : open) { const Node& q = b.node[size_t(task)]; const bool chain = b.task[task].flags & 1; auto upto = [&](int k) { Node a = q; if (chain) a.g[0].kfam = min(a.g[0].kfam, k); return a; }; Lease ls; const Sim& s = *ls.s; const bool walk = !o.fams.empty() || (!OLD && (o.far || o.keys[0].size() || o.keys[1].size() || o.keys[2].size())); if (walk && !known(q, *ls.s, M + 1)) continue;
        if (!o.fams.empty()) { const std::vector<int> at = family_times(b, b.task[task]); for (int f : o.fams) if (f < int(at.size()) && at[size_t(f)] < s.T && s.F[size_t(at[size_t(f)])]) o.keys[0].insert(key_of(q.g[0], s.X[size_t(at[size_t(f)])], s.Y[size_t(at[size_t(f)])])); else note("a family without a place", q, f); }
        double u = now(); auto later = [&](int kind, int a, const Keys* keys, const Node& n) { if (!OLD) return false; Case c{kind, a, {}, n}; if (keys) c.keys.assign(keys->begin(), keys->end()); cnt_case++; std::lock_guard<std::mutex> l(mu); write(OLD, c); return true; }; // these may take minutes: rest.cpp does them, so that the chip need not wait
        for (int i = 0; i < q.ng; i++) if (!o.keys[i].empty() && !later(1, i, &o.keys[i], upto(o.top[i]))) middle(upto(o.top[i]), s, i, &o.keys[i]); double v = now(); k1 += v - u; if (o.far && !later(2, int(o.far), nullptr, upto(o.far_top))) leaves(upto(o.far_top), s, o.far); u = now(); k2 += u - v; for (auto& [p, k] : o.places) { const Node c = child(upto(k), {p.first, p.second}); if (!PLACES || !later(3, 0, nullptr, c)) alone(c); } // PLACES=1: the single starts go to the file too (kind 3), where rest.cpp gives them to all threads; otherwise one thread does all of a slot
        k0 += now() - u; }
    std::lock_guard<std::mutex> l(sum_mu); host_answer += now() - t2; time_kind[0] += k0, time_kind[1] += k1, time_kind[2] += k2, time_kind[3] += t1 - t0; }
void gather(const lanes::Cold& l) { std::lock_guard<std::mutex> z(sum_mu); total.leaves += l.leaves, total.steps += l.steps, total.parents += l.parents, total.far += l.fars, total.farsteps += l.farsteps, total.skipped += l.skipped, total.chains += l.chains; if (l.longest > total.longest) total.longest = l.longest; }
#ifndef __CUDACC__
struct Feed { const Slot* s; long long next = 0; const lanes::Task* get(long long& ticket, const uint8_t*& bytes) { if (ticket < 0) ticket = next++; if (ticket >= s->n) return nullptr; bytes = s->bytes; return s->task + ticket; } void over(long long) {} bool last() const { return true; } };
Slot* fresh(int which) { Slot*& s = slots[which]; if (!s) { s = new Slot; s->task = new lanes::Task[SLOT]; s->bytes = new uint8_t[BYTES]; } s->clear(); return s; }
void submit(int which) { Slot* const slot = slots[which]; if (!slot->n) return; thread_local std::vector<lanes::Blk> mem(2 * lanes::BLOCKS); thread_local std::vector<uint32_t> tags(2 * lanes::BLOCKS), aux(lanes::AUX), win(lanes::WINDOW); static const std::vector<uint32_t> bgs = packed(); thread_local lanes::Lane l; thread_local lanes::Cold c; thread_local bool ready = false; if (!ready) l.init(mem.data(), tags.data(), 1, win.data()), c.init(aux.data(), {&ROT[0][0], HASH, KEY, lane_test(), bgs.data(), int(bgs.size())}), ready = true;
    l.mode = 1, c.stage = 0, c.ticket = -1; Feed feed{slot}; auto say = [&](const lanes::Report& r) { slot->rep.push_back(r); }; static const int PARK = env("PARK", 0); long rounds = 0; while (l.mode != 2) { if (PARK && ++rounds % PARK == 0) { l.park(c.stage); std::fill(win.begin(), win.end(), 0xdeadbeefu); l.unpark(c.stage); } if (l.mode == 1) l.service(c, feed, say); else l.walk(c); } gather(c); c.counters(); answer(*slot); }
void drain() {}
#else
#include "chip.h"
#endif
#ifndef AUDIT
int main(int argc, char** argv) {
    if (argc < 2) return 1; K = std::atoi(argv[1]); if (argc > 2) M = std::atoi(argv[2]); const int part = argc > 4 ? std::atoi(argv[3]) : 0, parts = argc > 4 ? std::atoi(argv[4]) : 1, NT = env("THREADS", 1); TEST = env("TEST", 0), LANETEST = env("LANETEST", 0), EVERY = env("EVERY", 1); GAPS = env("GAPS", 0), PLACES = env("PLACES", 0), BOOKS = env("BOOKS", 1); const double t0 = now(); if (const char* f = std::getenv("OLD")) { OLD = std::fopen(f, "w"); if (!OLD) { std::printf("WRONG: no file %s\n", f); return 1; } } first(); KEY = lanes::make_hash(&ROT[0][0], HASH); last_ones = emit; if (const char* z = std::getenv("BG")) { int x, y, used; while (std::sscanf(z, " %d,%d%n", &x, &y, &used) == 2) BG.push_back({x, y}), z += used; } if (!BG.empty()) { std::printf("background: %zu squares", BG.size()); for (auto& q : BG) std::printf(" %d,%d", q.x, q.y); std::printf("\n"); std::fflush(stdout); } 
#ifdef __CUDACC__
    chip_start();
#endif
    std::vector<Node> work; if (K >= 2) explore(Node{}, &work, min(K - 1, 2)); else work.push_back(Node{}); uint64_t h = 14695981039346656037ull; for (auto& n : work) for (char c : show(n) + "\n") h = (h ^ uint8_t(c)) * 1099511628211ull; std::printf("K = %d, M = %d: %zu starts with %d squares to go on from, fingerprint of the list %016llx, %.0f s\n", K, M, work.size(), min(K - 1, 2), (unsigned long long)h, now() - t0); std::fflush(stdout);
    if (GAPS > 0) take = [](const Node&) { return true; }; // starts with K - 1 squares and no gap have nothing to do with these tasks: they are not even walked
    const char* only = std::getenv("ONLY"); std::atomic<size_t> next{0}; std::vector<std::thread> tt; for (int q = 0; q < NT; q++) tt.emplace_back([&] { for (int w : {0, 1}) slots[w] = fresh(w); for (;;) { const size_t i = next++; if (i >= work.size()) break; if (int(i % size_t(parts)) != part || (only && show(work[i]).find(only) == std::string::npos)) continue; explore(work[i], nullptr, 0); } submit(0), submit(1), drain(); }); for (auto& t : tt) t.join();
#ifdef __CUDACC__
    chip_stop();
#endif
    if (OLD && std::fclose(OLD)) std::printf("WRONG: the file is not complete\n");
    const double t1 = now() - t0; std::printf("part %d of %d, %.1f s: starts by number of squares:", part, parts, t1); for (int i = 0; i <= K; i++) std::printf(" %ld", cnt_node[i].load()); std::printf("; parents with 0, 1, ... gaps:"); for (int i = 0; i < 6; i++) std::printf(" %ld", cnt_gaps[i].load());
    std::printf("; tasks %ld (chains %ld, families in gaps %ld), put aside %ld (by lines %ld, too wide %ld, left over %ld, families %ld); lanes: parents walked %llu, walks %llu (far %llu) with %llu steps (far %llu), leaves skipped %llu, %.4g steps/s; reports:", cnt_task.load(), cnt_chain.load(), cnt_fam.load(), cnt_old + cnt_wide + cnt_left + cnt_case, cnt_old.load(), cnt_wide.load(), cnt_left.load(), cnt_case.load(), (unsigned long long)total.parents, (unsigned long long)total.leaves, (unsigned long long)total.far, (unsigned long long)total.steps, (unsigned long long)total.farsteps, (unsigned long long)total.skipped, double(total.steps) / t1);
    for (int i = 1; i < 32; i++) if (cnt_rep[i]) std::printf(" %d:%ld", i, cnt_rep[i].load()); std::printf("; host: %.1f s for them (places %.0f, in gaps %.0f, far %.0f, given back %.0f), quick walks %ld with %ld steps, slow %ld, special lengths %ld, sorted by length %ld, slow steps %ld; longest %ld; tests %ld (without contact %ld), wrong %ld; open %ld\n", host_answer, time_kind[0], time_kind[1], time_kind[2], time_kind[3], cnt_quick.load(), steps_quick.load(), cnt_slow.load(), cnt_exc.load(), cnt_ride.load(), steps_slow.load(), max(longest.load(), long(total.longest)), cnt_test.load(), cnt_apart.load(), cnt_wrong.load(), cnt_bad.load());
    std::printf("four, "); told(); std::printf("four: only tasks with at least %d gaps; a gap may lose at most %ld periods%s; parents made longer to have fair limits %ld; parents with a slow ride and gaps on both axes %ld\n", GAPS, most_len.load(), most_len > 255 ? " WRONG: more than 255" : "", cnt_lim.load(), cnt_mixed.load());
    if (cnt_task != long(total.chains)) std::printf("WRONG: %ld tasks, %llu done\n", cnt_task.load(), (unsigned long long)total.chains);
    std::printf("four: K %d, M %d, part %d of %d, %s\n", K, M, part, parts, EVERY == 1 && !only && !GAPS && BOOKS && OLD ? "everything" : "NOT EVERYTHING"); } // the last line of a complete run
#endif
