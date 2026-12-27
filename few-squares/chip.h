// chip.h: the lanes of lanes.h on a graphics chip. Host threads fill slots with tasks; the chip works in slices of about a second, the lanes keep their state between two slices; finished slots come back with their reports.
#pragma once
#include <cuda_runtime.h>
#define OK(x) do { const cudaError_t e_ = (x); if (e_ != cudaSuccess) { std::printf("CUDA: %s in %s\n", cudaGetErrorString(e_), #x); std::fflush(stdout); std::_Exit(4); } } while (0)
#ifndef PACK
#define PACK 1
#endif
#ifndef CROWD
#define CROWD 4
#endif
#ifndef TWICE
#define TWICE 2
#endif
using lanes::u8; using lanes::u32; using lanes::u64;
constexpr u32 RING = 16384, CAP = 1u << 20;
struct Work { lanes::Lane* state; lanes::Cold* cold; lanes::Blk* blocks; u32 *tags, *aux; u32 lanes; const u64* rot; const u8* hash; u64 key; u32 test; const u32* bg; int nbg; const lanes::Task* const* task; const u8* const* bytes; unsigned long long* next; long long limit; bool last; int rounds; u32 *over, *done, *nrep; lanes::Report* rep; lanes::Sum* sum; };
struct ChipFeed { const Work& w;
    __device__ const lanes::Task* get(long long& ticket, const u8*& bytes) const { if (ticket < 0) ticket = (long long)atomicAdd(w.next, 1ull); if (ticket >= w.limit) return nullptr; const u32 q = u32(ticket / SLOT) % RING; bytes = w.bytes[q]; return w.task[q] + ticket % SLOT; }
    __device__ void over(long long ticket) const { const u32 i = u32(ticket % (RING * SLOT)); atomicOr(w.done + i / 32, 1u << (i % 32)); atomicAdd(w.over + i / SLOT, 1u); } // done: one bit for every task
    __device__ bool last() const { return w.last; } };
__global__ void prepare(Work w) { const size_t lane = size_t(blockIdx.x) * 32 * PACK + threadIdx.x; lanes::Lane l; 
#ifdef CONTIG
    l.init(w.blocks + lane * 2 * lanes::BLOCKS, w.tags + lane * 2 * lanes::BLOCKS, 1, nullptr);
#else
    l.init(w.blocks + lane, w.tags + lane, w.lanes, nullptr);
#endif
     w.state[lane] = l; lanes::Cold c; c.init(w.aux + lane * lanes::AUX, {w.rot, w.hash, w.key, w.test, w.bg, w.nbg}); w.cold[lane] = c; }
__global__ void slice(Work w) {
    const size_t lane = size_t(blockIdx.x) * 32 * PACK + threadIdx.x; lanes::Lane l = w.state[lane]; lanes::Cold cd = w.cold[lane]; l.unpark(cd.stage); const ChipFeed feed{w};
    auto say = [&](const lanes::Report& r) { const u32 i = atomicAdd(w.nrep, 1u); if (i < CAP) w.rep[i] = r; };
    for (int r = 0; r < w.rounds; r++) { const u32 ask = __ballot_sync(~0u, l.mode == 1), idle = __ballot_sync(~0u, l.mode == 2 || l.mode == 4); if (idle == ~0u) break; const int here = 32 - __popc(idle), n = __popc(ask);
        if (n >= CROWD || n == here) { if (l.mode == 1) l.service(cd, feed, say); }
        for (int k = 0; k < TWICE; k++) if (l.mode == 0 || l.mode == 3) l.walk(cd); }
    l.park(cd.stage); using ull = unsigned long long; lanes::Sum* s = w.sum; atomicAdd((ull*)&s->leaves, (ull)cd.leaves); atomicAdd((ull*)&s->steps, (ull)cd.steps); atomicAdd((ull*)&s->parents, (ull)cd.parents); atomicAdd((ull*)&s->far, (ull)cd.fars); atomicAdd((ull*)&s->farsteps, (ull)cd.farsteps); atomicAdd((ull*)&s->skipped, (ull)cd.skipped); atomicAdd((ull*)&s->chains, (ull)cd.chains); atomicMax(&s->longest, cd.longest);
    cd.counters(); w.state[lane] = l; w.cold[lane] = cd; }

struct Chip { Work w{}; size_t blocks = 0; std::mutex mu; std::condition_variable host, dev; std::deque<Slot*> free_, ready, back; int active = 0, out = 0; bool stop = false; std::thread th; std::map<Slot*, std::pair<lanes::Task*, u8*>> twin; double busy = 0, waited = 0; long slices = 0, starved = 0; } chip; // waited: how long host threads waited for an empty slot
template <class T> T* on_chip(size_t n, bool zero = true) { void* q; OK(cudaMalloc(&q, n * sizeof(T))); if (zero) OK(cudaMemset(q, 0, n * sizeof(T))); return (T*)q; }
void chip_loop() {
    Chip& c = chip; OK(cudaSetDevice(0)); Work& w = c.w; std::vector<Slot*> ring(RING); std::vector<const lanes::Task*> rt(RING); std::vector<const u8*> rb(RING); std::vector<u32> over(RING), base(RING); std::vector<lanes::Report> rep(CAP); long long first_ = 0, head = 0; w.rounds = 4000; const size_t lanes_ = c.blocks * 32 * PACK; double told = now(), mark_steps = 0, mark_busy = 0, tail = -1; bool over_early = false;
    for (;;) { bool fin; std::vector<Slot*> in; { std::unique_lock<std::mutex> l(c.mu); while (!c.ready.empty() && head + (long long)in.size() - first_ < RING) in.push_back(c.ready.front()), c.ready.pop_front(); fin = c.stop && c.ready.empty(); if (in.empty() && head == first_) { if (fin) break; c.dev.wait_for(l, std::chrono::milliseconds(20)); continue; } }
        for (Slot* s : in) { const u32 q = u32(head++ % RING); ring[q] = s; const auto t = c.twin[s]; OK(cudaMemcpyAsync(t.first, s->task, SLOT * sizeof(lanes::Task), cudaMemcpyHostToDevice)); OK(cudaMemcpyAsync(t.second, s->bytes, s->nb + 1, cudaMemcpyHostToDevice)); rt[q] = t.first, rb[q] = t.second; base[q] = over[q]; OK(cudaMemset(w.done + q * (SLOT / 32), 0, SLOT / 8)); }
        if (!in.empty()) { OK(cudaMemcpy((void*)w.task, rt.data(), RING * sizeof(void*), cudaMemcpyHostToDevice)); OK(cudaMemcpy((void*)w.bytes, rb.data(), RING * sizeof(void*), cudaMemcpyHostToDevice)); }
        w.limit = head * SLOT, w.last = fin; const u32 zero = 0; OK(cudaMemcpy(w.nrep, &zero, 4, cudaMemcpyHostToDevice)); const double t0 = now(); slice<<<int(c.blocks), 32 * PACK, lanes::WINDOW * 4 * 32 * PACK>>>(w); OK(cudaGetLastError()); OK(cudaDeviceSynchronize()); const double dt = now() - t0; c.busy += dt, c.slices++; if (dt < 0.5 && w.rounds < 200000) w.rounds = w.rounds * 3 / 2; else if (dt > 1.5) w.rounds = max(500, w.rounds * 2 / 3);
        unsigned long long nx; OK(cudaMemcpy(&nx, w.next, 8, cudaMemcpyDeviceToHost)); if ((long long)nx > w.limit && !fin) c.starved++;
        u32 n; OK(cudaMemcpy(&n, w.nrep, 4, cudaMemcpyDeviceToHost)); if (n > CAP) { std::printf("too many reports: %u\n", n); std::fflush(stdout); std::_Exit(5); } if (n) OK(cudaMemcpy(rep.data(), w.rep, n * sizeof(lanes::Report), cudaMemcpyDeviceToHost)); for (u32 i = 0; i < n; i++) ring[(rep[i].task / SLOT) % RING]->rep.push_back(rep[i]);
        OK(cudaMemcpy(over.data(), w.over, RING * 4, cudaMemcpyDeviceToHost)); std::vector<Slot*> done; for (long long q = first_; q < head; q++) { const u32 i = u32(q % RING); if (ring[i] && over[i] - base[i] == u32(SLOT)) done.push_back(ring[i]), ring[i] = nullptr; } while (first_ < head && !ring[size_t(first_ % RING)]) first_++;
        // when all tasks are given out and TAIL seconds have passed, a few lanes are busy with a few enormous parents: these go to the host
        static const int TAIL = env("TAIL", 45); if (fin && (long long)nx >= w.limit) { if (tail < 0) tail = c.busy; else if (c.busy - tail > TAIL && first_ < head) { std::vector<u32> bits(size_t(RING) * SLOT / 32); OK(cudaMemcpy(bits.data(), w.done, bits.size() * 4, cudaMemcpyDeviceToHost)); long left = 0;
            for (long long q = first_; q < head; q++) { const u32 i = u32(q % RING); Slot* s = ring[i]; if (!s) continue; auto open = [&](u32 j) { return !(bits[(i * SLOT + j) / 32] >> (j % 32) & 1); }; for (int j = 0; j < s->n; j++) if (open(u32(j))) s->left.push_back(j), left++; std::vector<lanes::Report> keep; for (auto& r : s->rep) if (!open(r.task % SLOT)) keep.push_back(r); s->rep.swap(keep); done.push_back(s), ring[i] = nullptr; }
            std::printf("# after %.0f s on the chip %ld tasks go back to the host\n", c.busy, left); std::fflush(stdout); first_ = head; over_early = true; } }
        if (!done.empty()) { std::lock_guard<std::mutex> l(c.mu); for (Slot* s : done) c.back.push_back(s); c.host.notify_all(); } if (over_early) break;
        static const int seconds = env("CHIPSEC", 0); if (seconds && c.busy > seconds) { lanes::Sum a; OK(cudaMemcpy(&a, w.sum, sizeof a, cudaMemcpyDeviceToHost)); std::printf("speed: %.0f s on the chip, %ld slices of %d rounds (%ld starved), %llu walks, %.5g steps, %.4g steps/s; since the last line %.4g steps/s; host threads waited %.0f s\n", c.busy, c.slices, w.rounds, c.starved, (unsigned long long)a.leaves, double(a.steps), double(a.steps) / c.busy, (double(a.steps) - mark_steps) / (c.busy - mark_busy), c.waited); std::fflush(stdout); std::_Exit(0); }
        static const int EACH = env("EACH", 60); if (now() - told > EACH) { told = now(); lanes::Sum s; OK(cudaMemcpy(&s, w.sum, sizeof s, cudaMemcpyDeviceToHost)); std::printf("# %.0f s on the chip in %ld slices (%ld starved): %llu tasks, %llu walks, %.4g steps, %.4g steps/s, now %.4g; slots out %lld; %u reports in this slice; host threads waited %.0f s\n", c.busy, c.slices, c.starved, (unsigned long long)s.chains, (unsigned long long)s.leaves, double(s.steps), double(s.steps) / c.busy, (double(s.steps) - mark_steps) / (c.busy - mark_busy), head - first_, n, c.waited); mark_steps = double(s.steps), mark_busy = c.busy; std::fflush(stdout); } }
    lanes::Sum s; OK(cudaMemcpy(&s, w.sum, sizeof s, cudaMemcpyDeviceToHost)); std::lock_guard<std::mutex> l(sum_mu); total = s; std::printf("chip: %zu lanes, %.1f s in %ld slices (%ld starved), %.4g steps/s\n", lanes_, c.busy, c.slices, c.starved, double(s.steps) / c.busy); }
void chip_start() {
    Chip& c = chip; Work& w = c.w; int sms; OK(cudaSetDevice(0)); OK(cudaDeviceGetAttribute(&sms, cudaDevAttrMultiProcessorCount, 0)); OK(cudaDeviceSetLimit(cudaLimitStackSize, 2048)); c.blocks = size_t(sms) * size_t(env("WARPS", 12) / PACK); const size_t n = c.blocks * 32 * PACK;
    w.state = on_chip<lanes::Lane>(n), w.cold = on_chip<lanes::Cold>(n), w.lanes = u32(n), w.blocks = on_chip<lanes::Blk>(n * 2 * lanes::BLOCKS, false), w.tags = on_chip<u32>(n * 2 * lanes::BLOCKS), w.aux = on_chip<u32>(n * lanes::AUX); u64* r = on_chip<u64>(208); OK(cudaMemcpy(r, &ROT[0][0], 208 * 8, cudaMemcpyHostToDevice)); w.rot = r; u8* h = on_chip<u8>(1024); OK(cudaMemcpy(h, HASH, 1024, cudaMemcpyHostToDevice)); w.hash = h; w.key = KEY, w.test = lane_test(); { const std::vector<u32> g = packed(); u32* z = on_chip<u32>(g.size() + 1); if (!g.empty()) OK(cudaMemcpy(z, g.data(), g.size() * 4, cudaMemcpyHostToDevice)); w.bg = z, w.nbg = int(g.size()); }
    w.task = on_chip<const lanes::Task*>(RING), w.bytes = on_chip<const u8*>(RING), w.next = on_chip<unsigned long long>(1), w.over = on_chip<u32>(RING), w.done = on_chip<u32>(size_t(RING) * SLOT / 32), w.nrep = on_chip<u32>(1), w.rep = on_chip<lanes::Report>(CAP), w.sum = on_chip<lanes::Sum>(1);
    OK(cudaFuncSetAttribute(slice, cudaFuncAttributeMaxDynamicSharedMemorySize, lanes::WINDOW * 4 * 32 * PACK)); prepare<<<int(c.blocks), 32 * PACK>>>(w); OK(cudaGetLastError()); OK(cudaDeviceSynchronize());
    const int slots = env("SLOTS", 1500); for (int i = 0; i < slots; i++) { Slot* s = new Slot; void* q; OK(cudaMallocHost(&q, SLOT * sizeof(lanes::Task))); s->task = (lanes::Task*)q; OK(cudaMallocHost(&q, BYTES)); s->bytes = (u8*)q; c.twin[s] = {on_chip<lanes::Task>(SLOT, false), on_chip<u8>(BYTES, false)}; c.free_.push_back(s); }
    c.active = env("THREADS", 1); c.th = std::thread(chip_loop); std::printf("chip: %d SMs, %zu blocks of %d warps, %zu bytes of state and %d squares of board for a lane, %d slots\n", sms, c.blocks, PACK, sizeof(lanes::Lane) + sizeof(lanes::Cold), lanes::SIDE * lanes::SIDE, slots); std::fflush(stdout); }
void chip_stop() { { std::lock_guard<std::mutex> l(chip.mu); chip.stop = true; } chip.dev.notify_all(); chip.th.join(); }
// an empty slot; if finished ones are waiting, their reports are answered first
bool help(std::unique_lock<std::mutex>& l) { Chip& c = chip; if (c.back.empty()) return false; Slot* s = c.back.front(); c.back.pop_front(); l.unlock(); answer(*s); s->clear(); l.lock(); c.out--; c.free_.push_back(s); c.host.notify_all(); return true; }
Slot* fresh(int) { Chip& c = chip; std::unique_lock<std::mutex> l(c.mu); for (;;) { if (help(l)) continue; if (!c.free_.empty()) { Slot* s = c.free_.front(); c.free_.pop_front(); s->clear(); return s; } const double t0 = now(); c.host.wait(l); c.waited += now() - t0; } }
void submit(int which) { Chip& c = chip; Slot* s = slots[which]; slots[which] = nullptr; if (!s) return; std::lock_guard<std::mutex> l(c.mu); if (!s->n) { c.free_.push_back(s); c.host.notify_all(); return; } for (int i = s->n; i < SLOT; i++) s->task[i].k = 255; c.ready.push_back(s); c.out++; c.dev.notify_one(); }
void drain() { Chip& c = chip; std::unique_lock<std::mutex> l(c.mu); if (--c.active == 0) { c.stop = true; c.dev.notify_all(); } for (;;) { if (help(l)) continue; if (c.active == 0 && c.out == 0) break; c.host.wait_for(l, std::chrono::milliseconds(100)); } c.host.notify_all(); }
