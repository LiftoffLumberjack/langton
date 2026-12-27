// starts.h: starts without any open gap. Does this start end on the highway? The lanes of lanes.h walk it from the first step on.
// Used by rest.cpp: the difficult cases consist mostly of such starts, one for every pair of lengths of two gaps.
// The claim of a lane is the exit rule of the README: three equal periods with the word of the highway, and the ant is more than 9 values further out than everything before, the squares of the start included.
#pragma once
#include "lanes.h"
namespace starts {
using namespace lanes;
struct Start { int16_t x[4], y[4]; };
struct Out { u64 steps, count, bad; u32 longest, pad; };
struct Walker : Lane {
    HD void put(const Start& s, int k) { pid++, wid++; leaf = false; isfar = zoned = false; togo = 0; UNROLL for (int i = 0; i < 4; i++) q[i] = 0;
        for (int i = 0; i < k; i++) { const u32 x = u32(s.x[i] + OFF), y = u32(s.y[i] + OFF), b = block(x, y); const size_t a = size_t(b) * N; if (G[a] != pid) { G[a] = pid; Blk z; UNROLL for (int r = 0; r < 32; r++) z.w[r] = 0; B[a] = z; } B[a].w[y & 31] |= 1u << (x & 31); touch(y << 16 | x); }
        f.p = u32(OFF) << 16 | u32(OFF), f.d = delta(0), f.e = delta(1); f.win = f.p - 0x00200020u; four_blocks(false, f.win, B, G, N, g, pid, 0); leaf = true; // from now on every block is written with the tag of the walk
        f.run = 0, f.pd = 0, f.t = 0, f.state = 0, f.fin = 0; f.w0 = f.w1 = f.w2 = f.w3 = 0; UNROLL for (int i = 0; i < 4; i++) f.x[i] = f.o[i] = 0; mode = 0; }
    HD bool good(const Word& h) const { return f.state == 1 && highway(h, u64(f.w0) << 32 | f.w1, u64(f.w2) << 8 | (f.w3 & 255)); } };
#ifdef __CUDACC__
struct Job { Blk* blocks; u32* tags; u32 lanes; const Start* s; u32 n; int k; const u64* rot; const u8* hash; u64 key; u32 *next, *nbad, *bad, *took; Out* out; };
__global__ void run(Job j) {
    const u32 lane = u32(blockIdx.x) * 32 + threadIdx.x; Walker l; l.init(j.blocks + lane, j.tags + lane, j.lanes, nullptr); Cold cd; cd.init(nullptr, {j.rot, j.hash, j.key, 0}); u32 me = ~0u, longest = 0; u64 steps = 0, count = 0, bad = 0;
    for (;;) { const u32 ask = __ballot_sync(~0u, l.mode == 1), busy = __ballot_sync(~0u, l.mode == 0); if (!ask && !busy) break;
        if (l.mode == 1 && (__popc(ask) >= 4 || !busy || __popc(ask) >= __popc(busy))) { if (me != ~0u) { j.took[me] = l.f.t, steps += l.f.t, count++; if (l.f.t > longest) longest = l.f.t; if (!l.good(cd.h)) { bad++; j.bad[atomicAdd(j.nbad, 1u)] = me; } } me = atomicAdd(j.next, 1u); if (me < j.n) l.put(j.s[me], j.k); else l.mode = 2; }
        for (int r = 0; r < 2; r++) if (l.mode == 0) l.walk(cd); }
    using ull = unsigned long long; atomicAdd((ull*)&j.out->steps, (ull)steps); atomicAdd((ull*)&j.out->count, (ull)count); atomicAdd((ull*)&j.out->bad, (ull)bad); atomicMax(&j.out->longest, longest); }
#endif
}
