// lanes.h: the walks behind the last black square, done by many lanes of a graphics chip (or, with the same text, by a processor). The host program four.cpp prepares the tasks.
//
// A task is a parent: a start with up to three black squares with the list of the moments when the ant enters a new square behind the last black one (its leaves).
// The lane walks the parent from leaf to leaf. At every leaf a last walk begins in which this square is black. It must end on the highway beyond everything else.
// Behind its last near leaf the parent is on the highway for ever: 22 families of far leaves, one for every new square of a period; family r is walked at lengths 0, 1, 2, ... until one walk allows any longer length.
//
// Zones are pieces lo..hi of a = x + y or b = x - y that the parent crosses only in passages of the highway along the trail. A last walk ALLOWS A LONGER GAP at a zone if whole periods may be put in there without any other change:
//   (1) it stays on the side of its leaf and reads nothing behind the zone (the parent alone crosses it), or
//   (2) there is a piece of 19 values inside of the zone that it, too, crosses only in passages.
//
// A chain is a parent with a gap (zone 0) that takes every length: the task is walked with the gap shorter by top, top - 1, ... periods. What allows a longer gap is done for the rest of the chain:
//   a near leaf outside of the zone (or near one of its ends) by its number, a far family for all its longer lengths.
// If the parent crosses the gap again behind its last square, there are new squares in the middle of the zone: families with l periods of the gap below them and u above. If the part below allows more length, (l + n, u) is done for all n,
//   the same above, and if both do, (l + n, u + m) for all n and m. A family is closed if there is such a double leaf (l, u) and every smaller l is done upwards and every smaller u downwards.
// The chain ends as soon as everything is done, at the latest with the full length; what is open then is reported. At the other zones (long gaps, the host does the short ones) every leaf must allow a longer gap, a leaf inside of the zone in the longer part.
#pragma once
#include <cstdint>
#ifdef __CUDACC__
#define HD __device__ __forceinline__
#define HN __device__ __noinline__
#define HH __host__ __device__ __forceinline__
#define UNROLL _Pragma("unroll")
#else
#define HD inline
#define HN inline
#define HH inline
#define UNROLL
#endif
namespace lanes {
using u8 = uint8_t; using u32 = uint32_t; using u64 = uint64_t;
#ifdef __CUDACC__
constexpr int LANE = 32;
#else
constexpr int LANE = 1;
#endif
constexpr int SIDE = 1024, SL_ = 4, BACK_ = 9, SWING_ = 13, FAMS = 22, JCAP = 96, OFF = 1 << 14, WIDE = 900, PWIDE = 760, TILE = 19, MID = 64; // MID: most families of new squares in the later passages through gap 0
// The board of a lane is a torus of SIDE squares. Widths in x and y are estimated from above by half of the widths in a and b together. That of a last walk is looked at every 104 steps, so it must be smaller by 52 at least (WIDE). That of a parent must be at most PWIDE up to its last near leaf: the far ones lie up to 192 squares behind it. The host sees to that.
constexpr int BLOCKS = (SIDE / 32) * (SIDE / 32);
constexpr u32 FULL = (1u << FAMS) - 1;
// The big memory of a lane: 2 * BLOCKS blocks of 32 x 32 squares (first those of the parent, then those of the last walk), a tag for every block (which parent, which walk has written it) and AUX words for the rest of a chain.
// Block b of all lanes lies in one piece, so that lanes that do similar things use neighbouring memory: block b of lane j is number b * (number of lanes) + j.
constexpr int DONE = 0, CLOSE = DONE + 256, SIDES = CLOSE + 32, TWO = SIDES + MID * 8, AUX = TWO + MID, WINDOW = 128; // words of 32 bits; WINDOW: in the quick memory
// the bytes of a task: 0..249 so many steps to the next leaf; 250 b: b steps; 255: 250 steps; 254, 253: the next leaf lies in zone 0 and belongs to its lower, upper end;
// 252 n r f: a passage through the gap, r equal periods with n leaves each (families f, f + 1, ...; n + 128: it goes downwards), then the n + 1 steps between them; r - k of them are walked if the gap is shorter by k
struct Zone { int16_t lo, hi; u8 ax, pad[3]; };
struct Task { int16_t x[3], y[3]; u32 base, from, mid; int16_t w0, fx, fy; u8 k, nz, dir, top, n0, nf, flags, move; Zone z[3]; }; // k = 255: no task. fx, fy: the first far leaf; n0: passages through gap 0 before the last square
// dir: 1 the far leaves lie along b, otherwise along a; 2 x grows. flags: 1 chain, 2 the far side of gap 0 is the lower one. move: bit i: square i lies on the far side of gap 0, 3: w0, 4: fx fy, 5, 6: zones 1, 2
struct Report { u32 task; int16_t x, y, why, k; }; // k: the gap was shorter by so many periods (8 bits), and the kind of the leaf (see advance). why: 1 too long, 2 too wide, 3 another highway, 4 + z: no longer gap at zone z, 8 far families not finished (x: which ones, 15 bits; y: the others), 9 family x must be done by the host,
// 10 the parent is not where it should be or too wide for the board, 11 family x in the middle of the gap is open. Samples for the test: 20 + z a longer gap at zone z is allowed (zone 0: above the leaf), 23 the trail behind a far leaf, 24 zone 0 below the leaf
struct Sum { u64 leaves, steps, parents, far, farsteps, skipped, chains; u32 longest, pad; };
struct alignas(16) Blk { u32 w[32]; };
HH int imin(int a, int b) { return a < b ? a : b; }
HH int imax(int a, int b) { return a > b ? a : b; }
HH int go_x(int d) { return (d & 1) * (2 - d); }
HH int go_y(int d) { return (1 - (d & 1)) * (1 - d); }
HH int delta(int d) { return go_y(d) * 65536 + go_x(d); }
HH u32 block(u32 x, u32 y) { return ((y >> 5) & (SIDE / 32 - 1)) * (SIDE / 32) | ((x >> 5) & (SIDE / 32 - 1)); }
struct Last { u32 p, win, t, w0, w1, w2, w3; int d, e, pd, run, state, fin; int x[4], o[4]; }; // the last walk: place, window, steps, the turns of the last period, heading; extremes of a and b so far (x) and before the equal periods (o); fin: axis of the last highway | 2 if its value grows
struct Zones { int zl[4], zh[4], za[4], l[4]; u32 zd[4]; }; // the zones and which of their pieces the last walk touches outside of passages; 3: the trail behind a far leaf; l: extremes of the last period
#ifdef __CUDACC__
extern __shared__ u32 window[];
#define QUICK (window + ((threadIdx.x & ~31u) * lanes::WINDOW + (threadIdx.x & 31u))) // several warps share a block of threads, because every block costs a kilobyte of quick memory
#else
#define QUICK g
#endif
struct Word { const u64* rot; const u8* hash; u64 key; u32 test; const u32* bg = nullptr; int nbg = 0; }; /* bg: background squares, black at the start of every parent */ // test: so many of 2^32 last walks are samples for the test, chosen by task, place and length; hash: 1024 places for the 104 rotations of the word of the highway
// the state of a lane has two parts: Lane is needed at every step and stays in registers; Cold is needed only between two walks
struct alignas(16) Cold { const u8* bytes; u32* A; Word h; long long ticket; Task t; Zones z; Last f; // f: the finished walk, for judge(). Only constant indices are allowed in Lane, otherwise the compiler puts all of it on the stack
     u32 sp, pat, closed, all; int stage, kk, left, ord, cnt, o, cur, kind, fam, low, high, rep, reps, pi, pn, f0; bool farpart, down; u32 pp, pwin; int pd, pe; int zlo[3], zhi[3], w0;
    u64 leaves, steps, parents, fars, farsteps, skipped, chains; u32 longest; // stage: 0 next task, 1 next leaf, 2 on the way to a leaf, 3 behind a last walk, 4 on the way to the last square of the parent
    HD void counters() { leaves = steps = parents = fars = farsteps = skipped = chains = 0; longest = 0; }
    HD void init(u32* aux, const Word& h_) { bytes = nullptr; A = aux, h = h_; counters(); stage = 0, ticket = -1, closed = all = 0; kk = left = ord = cnt = o = cur = kind = fam = low = high = rep = reps = pi = pn = f0 = 0; sp = pat = 0; farpart = down = false; } };
struct Lane;
#ifdef AUDIT
void audit_leaf(const Lane& l, const Cold& cd, u32 zones, bool lower, bool upper, bool trail); // audit.cpp: what this last walk covers
#endif
struct Lane {
    Blk* B; u32 *G, *g; u32 N; Last f; int mode, togo; bool zoned; u32 pid, wid; bool leaf, isfar; int q[4]; // q: extremes of the parent so far; zoned: the last walk has zones to watch
    // mode: 0 a last walk, 1 wants service, 2 finished, 3 the parent walks, 4 waits for tasks
    HD void init(Blk* blocks, u32* tags, u32 lanes, u32* g_) { B = blocks, G = tags, N = lanes, g = g_; mode = 1, togo = 0, pid = wid = 0; leaf = isfar = zoned = false; f.win = 0; }
    HD bool live(int stage) const { return mode == 0 || mode == 3 || (mode == 1 && (stage == 2 || stage == 4)); } // the window holds something that is still needed
    HD void park(int stage) { if (live(stage)) four_blocks(true, f.win, B, G, N, g, pid, who()); } // the window goes to the big memory and comes back
    HD void unpark(int stage) { if (live(stage)) four_blocks(false, f.win, B, G, N, g, pid, who()); if (mode == 4) mode = 1; }
    HD static bool highway(const Word& h, u64 a, u64 b) { const u32 i = h.hash[(a * h.key) >> 54]; return i < 104 && h.rot[2 * i] == a && h.rot[2 * i + 1] == b; } // is this one of the 104 rotations of the word?
    // ---- the window ----
    HD u32 who() const { return leaf ? wid : 0; } // 0: the parent itself walks
    HD static u32 cell(u32 p) { return ((p >> 15 & 126) | (p >> 5 & 1)) * LANE; }
    HD static u32 place(u32 x, u32 y) { return ((y & 63) << 1 | (x >> 5 & 1)) * LANE; }
    // two neighbouring blocks at once; the loads do not wait for each other
    HD static void save(u32 x, u32 y, bool up, Blk* B, u32* G, u32 N, u32* g, u32 pid, u32 who) { const u32 x1 = up ? x : x + 32, y1 = up ? y + 32 : y, s0 = place(x, y), s1 = place(x1, y1), own = who ? BLOCKS : 0; const size_t a0 = size_t(own + block(x, y)) * N, a1 = size_t(own + block(x1, y1)) * N; const u32 tag = who ? who : pid; G[a0] = tag, G[a1] = tag;
        { Blk k; UNROLL for (u32 r = 0; r < 32; r++) k.w[r] = QUICK[s0 + r * 2 * LANE]; B[a0] = k; } { Blk k; UNROLL for (u32 r = 0; r < 32; r++) k.w[r] = QUICK[s1 + r * 2 * LANE]; B[a1] = k; } }
    HD static void load(u32 x, u32 y, bool up, const Blk* B, const u32* G, u32 N, u32* g, u32 pid, u32 who) { const u32 x1 = up ? x : x + 32, y1 = up ? y + 32 : y, s0 = place(x, y), s1 = place(x1, y1), b0 = block(x, y), b1 = block(x1, y1); const size_t p0 = size_t(b0) * N, p1 = size_t(b1) * N, w0 = size_t(BLOCKS + b0) * N, w1 = size_t(BLOCKS + b1) * N;
        const u32 tw0 = G[w0], tw1 = G[w1], tp0 = G[p0], tp1 = G[p1]; const bool f0 = who && tw0 == who, f1 = who && tw1 == who; const u32 h0 = f0 || tp0 == pid ? ~0u : 0u, h1 = f1 || tp1 == pid ? ~0u : 0u; const Blk *const q0 = B + (f0 ? w0 : p0), *const q1 = B + (f1 ? w1 : p1); // without a tag the block is empty
#ifdef PLAINLOAD
        { const Blk k = *q0; UNROLL for (u32 r = 0; r < 32; r++) QUICK[s0 + r * 2 * LANE] = k.w[r] & h0; } const Blk k = *q1; UNROLL for (u32 r = 0; r < 32; r++) QUICK[s1 + r * 2 * LANE] = k.w[r] & h1; }
#else
        { const u32 a = q1->w[0], b = q1->w[8], c = q1->w[16], d = q1->w[24]; const Blk k = *q0; UNROLL for (u32 r = 0; r < 32; r++) QUICK[s0 + r * 2 * LANE] = k.w[r] & h0; QUICK[s1] = a & h1, QUICK[s1 + 16 * LANE] = b & h1, QUICK[s1 + 32 * LANE] = c & h1, QUICK[s1 + 48 * LANE] = d & h1; } // the first words of the four pieces of the second block bring it near while the first one is under way
        const Blk k = *q1; UNROLL for (u32 r = 1; r < 32; r++) if (r & 7) QUICK[s1 + r * 2 * LANE] = k.w[r] & h1; }
#endif
    HN static void four_blocks(bool out, u32 win, Blk* B, u32* G, u32 N, u32* g, u32 pid, u32 who) { const u32 x = win & 0xffff, y = win >> 16; for (u32 v = 0; v < 64; v += 32) if (out) save(x, y + v, false, B, G, N, g, pid, who); else load(x, y + v, false, B, G, N, g, pid, who); }
    HD static bool near_edge(u32 p, u32 win) { return ((p - win - 0x00080008u) | (win + 0x00370037u - p)) & 0x80008000u; }
    // one row of two blocks goes out and another one comes in at the same place of the window; at a corner this happens twice
    HN static u32 shift(u32 p, u32 win, Blk* B, u32* G, u32 N, u32* g, u32 pid, u32 who) { do { u32 wx = win & 0xffff, wy = win >> 16; const int x = int(p & 0xffff) - int(wx), y = int(p >> 16) - int(wy); const bool side = x < 8 || x >= 56, back = side ? x < 8 : y < 8; // side: along x
            const u32 ox = side && back ? wx + 32 : wx, oy = !side && back ? wy + 32 : wy, ix = side ? (back ? wx - 32 : wx + 64) : wx, iy = side ? wy : (back ? wy - 32 : wy + 64);
            save(ox, oy, side, B, G, N, g, pid, who); load(ix, iy, side, B, G, N, g, pid, who); if (side) wx = back ? wx - 32 : wx + 32; else wy = back ? wy - 32 : wy + 32; win = wy << 16 | wx; } while (near_edge(p, win)); return win; }
    // ---- 104 steps of the last walk or of the parent ----
    HD void walk(Cold& cd) {
        u32 p = f.p, win = f.win, w = 0, h0 = 0, h1 = 0, h2 = 0; int d = f.d, e = f.e; const u32 p0 = p; const int d0 = d; int c0, c1, c2, c3; { const int x = int(p & 0xffff), y = int(p >> 16); c0 = c1 = x + y, c2 = c3 = x - y; }
        for (int i = 0; i < 13; i++) {
            if (near_edge(p, win)) win = shift(p, win, B, G, N, g, pid, who());
            UNROLL for (int j = 0; j < 8; j++) { const u32 a = cell(p), v = QUICK[a], s = p & 31, c = v >> s & 1; QUICK[a] = v ^ (1u << s); w = w << 1 | c; const int r = c ? -e : e; e = c ? d : -d; d = r; p += u32(r); }
            if (i == 3) h0 = w; if (i == 7) h1 = w; if (i == 11) h2 = w;
            const int x = int(p & 0xffff), y = int(p >> 16), a = x + y, b = x - y; c0 = imin(c0, a), c1 = imax(c1, a), c2 = imin(c2, b), c3 = imax(c3, b); }
        c0 -= 2 * OFF, c1 -= 2 * OFF; f.p = p, f.win = win, f.d = d, f.e = e; const int x = int(p & 0xffff) - OFF, y = int(p >> 16) - OFF;
        if (mode == 3) { q[0] = imin(q[0], c0 - SL_), q[1] = imax(q[1], c1 + SL_), q[2] = imin(q[2], c2 - SL_), q[3] = imax(q[3], c3 + SL_); togo -= 104; if (togo < 104) mode = 1; return; }
        f.t += 104; const bool same = d0 == f.pd && h0 == f.w0 && h1 == f.w1 && h2 == f.w2 && w == f.w3 && d == d0; f.w0 = h0, f.w1 = h1, f.w2 = h2, f.w3 = w, f.pd = d0;
        if (same) f.run++; else { f.run = 0; UNROLL for (int i = 0; i < 4; i++) f.o[i] = f.x[i]; }
        const u32 go = p - p0; const bool up = go == 0x00020002u || go == 0xfffe0002u, dn = go == 0xfffdfffeu || go == 0x0001fffeu, pass = f.run >= 2 && (up || dn); const int ax = go == 0x00020002u || go == 0xfffdfffeu ? 0 : 1; // up: x grows, and so does the value along the way
        if (zoned) { if (f.t > 104) dirt(cd.z, pass ? ax : 2); cd.z.l[0] = c0, cd.z.l[1] = c1, cd.z.l[2] = c2, cd.z.l[3] = c3; } // the period before this one is a passage if it is equal to its two neighbours
        f.x[0] = imin(f.x[0], c0), f.x[1] = imax(f.x[1], c1), f.x[2] = imin(f.x[2], c2), f.x[3] = imax(f.x[3], c3);
        if (pass) { const int v = ax ? x - y : x + y; if (up ? v - BACK_ > imax(ax ? f.o[3] : f.o[1], ax ? q[3] - SL_ : q[1] - SL_) + SL_ : v + BACK_ < imin(ax ? f.o[2] : f.o[0], ax ? q[2] + SL_ : q[0] + SL_) - SL_) { f.state = 1, f.fin = ax | (up ? 2 : 0), mode = 1; if (zoned) dirt(cd.z, ax); return; } }
        if (f.t >= 2000000) f.state = 2, mode = 1; else if (imax(f.x[1], q[1]) - imin(f.x[0], q[0]) + imax(f.x[3], q[3]) - imin(f.x[2], q[2]) > 2 * WIDE) f.state = 3, mode = 1; } // the width in x and in y is at most half of the widths in a and b together
    // the values of the last period but one are touched, except along the axis of a passage
    HD static void dirt(Zones& f, int pass) { UNROLL for (int z = 0; z < 4; z++) { if (f.za[z] == pass || f.zh[z] < f.zl[z]) continue; const int a = (f.za[z] ? f.l[2] : f.l[0]) - SL_, b = (f.za[z] ? f.l[3] : f.l[1]) + SL_; if (b < f.zl[z] || a > f.zh[z]) continue;
        const int i0 = a <= f.zl[z] ? 0 : (a - f.zl[z]) / TILE, i1 = imin((imin(b, f.zh[z]) - f.zl[z]) / TILE, 31); if (i0 <= i1) f.zd[z] |= (2u << i1) - (1u << i0); } }
    HD static bool tile(const Zones& f, int z, int l, int r) { if (r - l < TILE - 1) return false; const int i0 = (l - f.zl[z] + TILE - 1) / TILE, i1 = imin((r - f.zl[z] + 1) / TILE - 1, 31); if (i1 < i0) return false; const u32 want = (2u << i1) - (1u << i0); return (f.zd[z] & want) != want; }
    // may the part of zone z below (above) the value v be made longer without any other change of the last walk?
    HD static bool below(const Last& f, const Zones& o, int z, int v) { const int ax = o.za[z]; return ((ax ? f.x[2] : f.x[0]) - SL_ >= o.zl[z] && f.fin != ax) || tile(o, z, o.zl[z], imin(o.zh[z], v - SWING_ - 1)); }
    HD static bool above(const Last& f, const Zones& o, int z, int v) { const int ax = o.za[z]; return ((ax ? f.x[3] : f.x[1]) + SL_ <= o.zh[z] && f.fin != (ax | 2)) || tile(o, z, imax(o.zl[z], v + SWING_ + 1), o.zh[z]); }
    HD static bool longer(const Last& f, const Zones& o, int z, int v) { if (v > o.zh[z]) return below(f, o, z, v); if (v < o.zl[z]) return above(f, o, z, v); const int mid = (o.zl[z] + o.zh[z]) >> 1; return (v < mid - 2 || below(f, o, z, v)) && (v > mid + 2 || above(f, o, z, v)); }
    // ---- what is done for the rest of the chain ----
    HD static bool done(const u32* A, int i) { return i < 8192 && (A[DONE + (i >> 5)] >> (i & 31) & 1); }
    HD static void set_done(Cold& cd, int i) { u32* const A = cd.A; if (i < 8192) A[DONE + (i >> 5)] |= 1u << (i & 31); else cd.left++; }
    HD static bool bit(const u32* A, int a, int i) { return A[SIDES + a + (i >> 5)] >> (i & 31) & 1; }
    HD static bool covered(const Cold& cd) { const u32* const A = cd.A; if (cd.fam >= MID || cd.low > 127 || cd.high > 127) return false; const u32 two = A[TWO + cd.fam]; return bit(A, 8 * cd.fam, cd.high) || bit(A, 8 * cd.fam + 4, cd.low) || (two && cd.low >= int(two >> 8) - 1 && cd.high >= int(two & 255)); }
    HD static void mark(const Cold& cd, bool lower, bool upper) { u32* const A = cd.A; if (cd.fam >= MID || cd.low > 127 || cd.high > 127) return; if (lower) A[SIDES + 8 * cd.fam + (cd.high >> 5)] |= 1u << (cd.high & 31); if (upper) A[SIDES + 8 * cd.fam + 4 + (cd.low >> 5)] |= 1u << (cd.low & 31); if (lower && upper && !A[TWO + cd.fam]) A[TWO + cd.fam] = u32(cd.low + 1) << 8 | u32(cd.high); }
    HD static bool family_closed(const u32* A, int i) { if (i >= MID) return false; const u32 two = A[TWO + i]; if (!two) return false; for (int j = 0; j < int(two >> 8) - 1; j++) if (!bit(A, 8 * i + 4, j)) return false; for (int j = 0; j < int(two & 255); j++) if (!bit(A, 8 * i, j)) return false; return true; }
    // ---- service ----
    HD void few(int n) { u32 p = f.p, win = f.win; int d = f.d, e = f.e; for (int i = 0; i < n; i++) { if (!(i & 7) && near_edge(p, win)) win = shift(p, win, B, G, N, g, pid, who()); touch(p); const u32 a = cell(p), v = QUICK[a], s = p & 31, c = v >> s & 1; QUICK[a] = v ^ (1u << s); const int r = c ? -e : e; e = c ? d : -d; d = r; p += u32(r); } f.p = p, f.win = win, f.d = d, f.e = e; }
    HD void touch(u32 p) { const int x = int(p & 0xffff) - OFF, y = int(p >> 16) - OFF, a = x + y, b = x - y; q[0] = imin(q[0], a), q[1] = imax(q[1], a), q[2] = imin(q[2], b), q[3] = imax(q[3], b); }
    HD static int dx(const Cold& cd) { return (cd.t.flags & 2 ? 2 : -2) * cd.kk; }
    HD static int dy(const Cold& cd) { return cd.t.z[0].ax ? -dx(cd) : dx(cd); }
    HD static u32 square(const Cold& cd, int i) { const bool far = cd.t.move >> i & 1; return u32(cd.t.y[i] + (far ? dy(cd) : 0) + OFF) << 16 | u32(cd.t.x[i] + (far ? dx(cd) : 0) + OFF); }
    HD void open_chain(Cold& cd) { cd.chains++; cd.kk = cd.t.top, cd.all = 0; u32* const A = cd.A; if (cd.t.flags & 1) { for (int i = 0; i < 256; i++) A[DONE + i] = 0; const int n = imin(cd.t.nf, MID); for (int i = 0; i < 8 * n; i++) A[SIDES + i] = 0; for (int i = 0; i < n; i++) A[TWO + i] = 0; } }
    HD void begin(Cold& cd) { const Task& t = cd.t; pid++; cd.parents++; leaf = false; for (int i = 0; i < t.k; i++) { const u32 p = square(cd, i), x = p & 0xffff, y = p >> 16, b = block(x, y); const size_t a = size_t(b) * N; if (G[a] != pid) { G[a] = pid; Blk k; UNROLL for (int r = 0; r < 32; r++) k.w[r] = 0; B[a] = k; } B[a].w[y & 31] |= 1u << (x & 31); }
        for (int i = 0; i < cd.h.nbg; i++) { const u32 p = cd.h.bg[i], x = p & 0xffff, y = p >> 16, b = block(x, y); const size_t a = size_t(b) * N; if (G[a] != pid) { G[a] = pid; Blk k; UNROLL for (int r = 0; r < 32; r++) k.w[r] = 0; B[a] = k; } B[a].w[y & 31] |= 1u << (x & 31); }
        f.p = u32(OFF) << 16 | u32(OFF), f.d = delta(0), f.e = delta(1); f.win = f.p - 0x00200020u; four_blocks(false, f.win, B, G, N, g, pid, 0); UNROLL for (int i = 0; i < 4; i++) q[i] = 0; for (int i = 0; i < t.k; i++) touch(square(cd, i)); for (int i = 0; i < cd.h.nbg; i++) touch(cd.h.bg[i]);
        const int v = 2 * dx(cd); cd.w0 = t.w0 + (t.move & 8 ? v : 0); for (int z = 0; z < t.nz; z++) { const int s = z && (t.move >> (4 + z) & 1) ? v : 0; cd.zlo[z] = t.z[z].lo + s, cd.zhi[z] = t.z[z].hi + s; } if (t.flags & 1) { if (t.flags & 2) cd.zlo[0] += v; else cd.zhi[0] += v; }
        cd.closed = 0, cd.left = cd.ord = cd.cnt = cd.rep = cd.reps = 0, cd.sp = t.from, togo = int(t.base) - 104 * cd.kk * t.n0, cd.farpart = false, cd.stage = 4; }
    // steps to the next near leaf; the kind of it: 0 outside of zone 0 or no chain, 1, 2: at its lower, upper end, 3: in the middle; -1: no more
    HD int advance(Cold& cd) { const u8* const bytes = cd.bytes; int kd = 0; for (;;) {
        if (cd.rep < cd.reps) { if (cd.pi < cd.pn) { togo += bytes[cd.pat + u32(cd.pi++)]; return 3; } togo += bytes[cd.pat + u32(cd.pn)]; cd.pi = 0; if (++cd.rep >= cd.reps) cd.sp = cd.pat + u32(cd.pn) + 1; continue; }
        if (cd.sp >= cd.t.mid) return -1; const int b = bytes[cd.sp++]; if (b == 255) { togo += 250; continue; } if (b == 254) { kd = 1; continue; } if (b == 253) { kd = 2; continue; } if (b == 250) { togo += bytes[cd.sp++]; continue; }
        if (b == 252) { cd.pn = bytes[cd.sp], cd.down = cd.pn & 128, cd.pn &= 127; cd.reps = int(bytes[cd.sp + 1]) - cd.kk, cd.f0 = bytes[cd.sp + 2], cd.pat = cd.sp + 3, cd.pi = 0, cd.rep = 0; if (cd.reps <= 0) cd.sp = cd.pat + u32(cd.pn) + 1; continue; }
        togo += b; return kd; } }
    HD void start(Cold& cd) { const Task& t = cd.t; if (near_edge(f.p, f.win)) f.win = shift(f.p, f.win, B, G, N, g, pid, 0); cd.pp = f.p, cd.pwin = f.win, cd.pd = f.d, cd.pe = f.e; four_blocks(true, f.win, B, G, N, g, pid, 0); touch(f.p); leaf = true; wid++; QUICK[cell(f.p)] |= 1u << (f.p & 31);
        f.run = 0, f.pd = 0, f.t = 0, f.state = 0, f.fin = 0; f.w0 = f.w1 = f.w2 = f.w3 = 0; const int x = int(f.p & 0xffff) - OFF, y = int(f.p >> 16) - OFF, a = x + y, b = x - y; f.x[0] = f.x[1] = a, f.x[2] = f.x[3] = b; UNROLL for (int i = 0; i < 4; i++) f.o[i] = f.x[i]; zoned = isfar || t.nz;
        if (zoned) { Zones& o = cd.z; UNROLL for (int z = 0; z < 3; z++) { if (z < t.nz) o.zl[z] = cd.zlo[z], o.zh[z] = cd.zhi[z]; else o.zl[z] = 1, o.zh[z] = 0; o.za[z] = t.z[z].ax, o.zd[z] = 0; } o.l[0] = o.l[1] = a, o.l[2] = o.l[3] = b, o.zd[3] = 0, o.za[3] = t.dir & 1; if (isfar) { const int v = (t.dir & 1) ? b : a; if (t.dir & 2) o.zl[3] = cd.w0 + 1, o.zh[3] = v - 1; else o.zl[3] = v + 1, o.zh[3] = cd.w0 - 1; } else o.zl[3] = 1, o.zh[3] = 0; } }
    template <class Say> HD void judge(Cold& cd, Say&& say) { cd.f = f; const Last& f = cd.f; const Zones& o = cd.z; const Word& h = cd.h; const Task& t = cd.t; const int kk = cd.kk, kind = cd.kind; cd.leaves++; cd.steps += f.t; if (f.t > cd.longest) cd.longest = f.t; if (isfar) cd.fars++, cd.farsteps += f.t; const int x = int(cd.pp & 0xffff) - OFF, y = int(cd.pp >> 16) - OFF; const bool chain = t.flags & 1, last = kk == 0; auto tell = [&](int why) { say(Report{u32(cd.ticket), int16_t(x), int16_t(y), int16_t(why), int16_t(kk | kind << 8)}); };
        int why = f.state == 1 ? 0 : f.state - 1; if (!why && !highway(h, u64(f.w0) << 32 | f.w1, u64(f.w2) << 8 | (f.w3 & 255))) why = 3; if (why) { tell(why); cd.left++; return; }
#ifdef AUDIT
        { u32 zs = 0; for (int z = chain ? 1 : 0; z < t.nz; z++) if (longer(f, o, z, t.z[z].ax ? x - y : x + y)) zs |= 1u << z; const int v = chain ? (t.z[0].ax ? x - y : x + y) : 0; const bool lo = chain && (kind == 3 || kind == 2 || v > o.zh[0]) && below(f, o, 0, v), up = chain && (kind == 3 || kind == 1 || v < o.zl[0]) && above(f, o, 0, v); const int w = (t.dir & 1) ? x - y : x + y; audit_leaf(*this, cd, zs, lo, up, isfar && (t.dir & 2 ? below(f, o, 3, w) : above(f, o, 3, w))); }
#endif
        const bool sample = (u32(cd.ticket) * 2654435761u ^ (cd.pp + u32(kk)) * 2246822519u) * 3266489917u < h.test; bool others = true; for (int z = chain ? 1 : 0; z < t.nz; z++) { const bool ok = longer(f, o, z, t.z[z].ax ? x - y : x + y); if (!ok) others = false, tell(4 + z); else if (sample) tell(z ? 20 + z : 25); }
        bool ok0 = true; if (chain) { const int v = t.z[0].ax ? x - y : x + y; const bool lo = kind == 3 || kind == 2 || v > o.zh[0], up = kind == 3 || kind == 1 || v < o.zl[0]; const bool yes_lo = lo && below(f, o, 0, v), yes_up = up && above(f, o, 0, v); if (sample) { if (yes_lo) tell(24); if (yes_up) tell(20); } if (kind == 3) { if (others) mark(cd, yes_lo, yes_up); return; } ok0 = (lo || up) && yes_lo == lo && yes_up == up; }
        if (isfar) { const int v = (t.dir & 1) ? x - y : x + y; if (t.dir & 2 ? below(f, o, 3, v) : above(f, o, 3, v)) { const u32 b = 1u << (cd.cur % FAMS); cd.closed |= b; if (sample) tell(23); if (!others || (last && !ok0)) say(Report{u32(cd.ticket), int16_t(cd.cur % FAMS), 0, 9, int16_t(kk)}); else if (chain && ok0) cd.all |= b, cd.A[CLOSE + cd.cur % FAMS] = u32(cd.cur); else if (chain && (cd.all & b)) cd.left++; return; } }
        if (chain) { if (ok0 && others) set_done(cd, cd.o); else { cd.left++; if (last && !ok0) tell(4); } } }
    // feed: get(ticket) gives the next task and its bytes or nothing, over(ticket) tells that it is finished
    template <class Feed, class Say> HD void service(Cold& cd, Feed&& feed, Say&& say) {
        if (cd.stage == 3) { judge(cd, say); leaf = false; f.p = cd.pp, f.win = cd.pwin, f.d = cd.pd, f.e = cd.pe; four_blocks(false, f.win, B, G, N, g, pid, 0); cd.stage = 1; }
        for (;;) {
            if (cd.stage == 0) { const Task* n = feed.get(cd.ticket, cd.bytes); if (!n) { mode = feed.last() ? 2 : 4; return; } if (n->k == 255) { feed.over(cd.ticket); cd.ticket = -1; continue; } cd.t = *n; open_chain(cd); begin(cd); }
            if (cd.stage == 1) { bool found = false; const bool chain = cd.t.flags & 1;
                while (!found) {
                    if (!cd.farpart) { cd.kind = advance(cd); if (cd.kind < 0) { cd.farpart = true; continue; } isfar = false; if (cd.kind == 3) { cd.fam = cd.f0 + cd.pi - 1; cd.low = cd.down ? cd.reps - 1 - cd.rep : cd.rep, cd.high = cd.reps - 1 - cd.low; if (covered(cd)) { cd.skipped++; continue; } } else { cd.o = cd.ord++; if (chain && done(cd.A, cd.o)) { cd.skipped++; continue; } } found = true; break; }
                    if (cd.closed == FULL) break; if (cd.cnt >= JCAP * FAMS) { const u32 open = FULL & ~cd.closed; say(Report{u32(cd.ticket), int16_t(open & 0x7fff), int16_t(open >> 15), 8, int16_t(cd.kk)}); break; }
                    togo += cd.bytes[cd.t.mid + (cd.cnt ? 1 + (cd.cnt - 1) % FAMS : 0)]; cd.cur = cd.cnt++; cd.o = cd.ord + cd.cur; const u32 b = 1u << (cd.cur % FAMS); if (cd.closed & b) continue; if (chain && (cd.all & b) && cd.cur >= int(cd.A[CLOSE + cd.cur % FAMS])) { cd.closed |= b; continue; } if (chain && done(cd.A, cd.o)) { cd.skipped++; continue; } cd.kind = 0, isfar = true, found = true; }
                if (!found) { bool fin = !chain || cd.kk == 0; if (!fin && !cd.left && cd.all == FULL) { fin = true; for (int i = 0; i < cd.t.nf && fin; i++) fin = family_closed(cd.A, i); } else if (fin && chain) for (int i = 0; i < cd.t.nf; i++) if (!family_closed(cd.A, i)) say(Report{u32(cd.ticket), int16_t(i), 0, 11, 0});
                    if (fin) { feed.over(cd.ticket); cd.ticket = -1; cd.stage = 0; continue; } cd.kk--; begin(cd); }
                else cd.stage = 2; }
            if (togo >= 104) { mode = 3; return; }
            few(togo); togo = 0;
            if (cd.stage == 4) { if (cd.t.k && f.p != square(cd, cd.t.k - 1)) { say(Report{u32(cd.ticket), 0, 0, 10, int16_t(cd.kk)}); feed.over(cd.ticket); cd.ticket = -1; cd.stage = 0; continue; } cd.stage = 1; continue; }
            if (isfar && cd.cur == 0) { const bool far = cd.t.move & 16; if (f.p != (u32(cd.t.fy + (far ? dy(cd) : 0) + OFF) << 16 | u32(cd.t.fx + (far ? dx(cd) : 0) + OFF))) say(Report{u32(cd.ticket), 1, 0, 10, int16_t(cd.kk)}); }
            if (q[1] - q[0] + q[3] - q[2] > 2 * (SIDE - 60)) { say(Report{u32(cd.ticket), 2, 0, 10, int16_t(cd.kk)}); feed.over(cd.ticket); cd.ticket = -1; cd.stage = 0; continue; }
            start(cd); cd.stage = 3, mode = 0; return; } }
};
// the table for highway(): a key without collisions
inline u64 make_hash(const u64* rot, u8* hash) { u64 key = 0x9e3779b97f4a7c15ull; for (;; key = key * 6364136223846793005ull + 1442695040888963407ull) { bool good = true; for (int i = 0; i < 1024; i++) hash[i] = 255; for (u32 r = 0; r < 104 && good; r++) { u8& e = hash[(rot[2 * r] * (key | 1)) >> 54]; good = e == 255; e = u8(r); } if (good) return key | 1; } }
}
