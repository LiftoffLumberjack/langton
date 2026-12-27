"""A version of cover.cpp that refuses its rules at random, but always in the same way for the same start:   python3 refuse.py [cover.cpp [cover_refuse.cpp]]

A third of the pairs of equal lines and half of the clean zones do not count for it, and a walk may take away up to five periods less. Such a program must announce more cases, but it may not lose a start.
Test it with   c++ -std=c++20 -O3 -pthread -w -DCOVER='"cover_refuse.cpp"' -o test complete.cpp && ./test leaves 3 60 1 1   (and ./test deep 4 60 1 2)"""
import sys

src, dst = (sys.argv[1:] + ["cover.cpp", "cover_refuse.cpp"][len(sys.argv) - 1:])[:2]
s = open(src).read()


def sub(old, new):
    global s
    assert s.count(old) == 1, (s.count(old), old[:80])
    s = s.replace(old, new)


HEAD = "int settle(Node n, Node& m, Sim& s, int more, int skip, std::vector<Node>* out, int stop) {\n"
sub(HEAD, """uint32_t dice(const Node& n, int i, int k) { uint32_t h = 2166136261u; auto put = [&](int v) { h = (h ^ uint32_t(v)) * 16777619u, h ^= h >> 13; }; for (int q = 0; q < n.l; q++) put(n.p[q].x), put(n.p[q].y); put(n.ng), put(i), put(k); return h * 2654435761u >> 8; }
""" + HEAD)
sub("auto pair = [&](int i, int k) { const int n1", "auto pair = [&](int i, int k) { if (leaf && dice(n, i, k) % 3 == 0) return -1; const int n1")
sub("clean(s, g, lo[i], hi[i]); if (!g.back && g.unit == 1 && hi[i] - lo[i] >= NEED) { cut[i] = (hi[i] - lo[i] - NEED) / 4,",
    "clean(s, g, lo[i], hi[i]); if (!(leaf && dice(n, i, -1) % 2) && !g.back && g.unit == 1 && hi[i] - lo[i] >= NEED) { cut[i] = (hi[i] - lo[i] - NEED) / 4; if (leaf) cut[i] = max(0, cut[i] - int(dice(n, i, -2) % 6));")
open(dst, "w").write(s)
