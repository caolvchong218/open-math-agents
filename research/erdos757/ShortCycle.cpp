// Computer-assisted short-cycle lemma for linear 3-uniform hypergraphs.
// C++20. This verifier works with two marked cycle vertices.
// No AP-specific exclusion is used beyond hereditary m <= n-2.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <utility>
#include <vector>

using Mask = std::uint32_t;
Mask bit(int i) { return Mask{1} << i; }
int size(Mask a) { return std::popcount(a); }

// Iterate over the indices of bits in a mask in increasing order.
struct Bits {
    Mask value;
    Bits begin() const { return *this; }
    Bits end() const { return {0}; }
    bool operator!=(Bits b) const { return value != b.value; }
    int operator*() const { return std::countr_zero(value); }
    void operator++() { value &= value - 1; }
};

long long nodes = 0, patches = 0, impossible = 0;
int maxEdges = 0;
Mask seed;

void check(std::vector<Mask> edges, int n) {
    int m = edges.size();
    ++nodes;
    maxEdges = std::max(maxEdges, m);
    if (n > 29 || m > 29) throw std::runtime_error("Mask limit");
    if (m > n - 2) { ++impossible; return; }

    Mask incident[30]{}, neighbors[30]{};
    Mask known = bit(n) - 1, closed = 0;
    for (int j = 0; j < m; ++j)
        for (int i : Bits{edges[j]}) {
            incident[i] |= bit(j);
            neighbors[i] |= edges[j];  // includes i itself
        }
    for (int i : Bits{known})
        if (size(incident[i]) == 3) closed |= bit(i);
    Mask open = known ^ closed;

    // Vertices at partial-graph distance <= 2 are guaranteed cubic.
    int distance[30]{};
    Mask near = seed;
    for (int t = 1; t <= 2; ++t) {
        Mask next = near;
        for (int i : Bits{near}) next |= neighbors[i];
        for (int i : Bits{next ^ near}) distance[i] = t;
        near = next;
    }

    Mask chosen = 0;
    int best = 100000;
    auto test = [&](Mask D) {
        Mask hit = 0;
        int loss = 0;
        for (int i : Bits{D}) {
            loss += size(hit & incident[i]);
            hit |= incident[i];
        }
        int g = 0, d = size(D);
        for (int i : Bits{closed & ~D})
            if (!(incident[i] & ~hit)) ++g;
        if (17*g - 8*d - 13*loss < 1) return;

        // The patch works unless a further edge meets two vertices of D.
        // The score only determines which valid candidate we try first.
        int score = 0;
        for (int i : Bits{D & open})
            for (int j : Bits{D & open & ~neighbors[i]})
                if (i < j) score += 1 + size(open & ~neighbors[i] & ~neighbors[j]);
        if (score < best) { best = score; chosen = D; }
    };
    auto search = [&](auto&& self, Mask D, Mask options, int slots) -> void {
        if (best == 0) return;
        test(D);
        if (slots)
            for (int i : Bits{options})
                self(self, D | bit(i), options & ~(bit(i+1)-1), slots-1);
    };
    search(search, 0, near, 6);

    std::vector<Mask> extra;
    if (chosen) {
        for (int i : Bits{chosen & open})
            for (int j : Bits{chosen & open & ~neighbors[i]})
                if (i < j)
                    for (int k : Bits{(open & ~neighbors[i] & ~neighbors[j]) | bit(n)})
                        extra.push_back(bit(i) | bit(j) | bit(k));
        if (extra.empty()) { ++patches; return; }
    } else {
        // Demand one more incident edge at an open, guaranteed cubic vertex.
        auto rank = [&](int i) { return std::pair(-size(incident[i]), distance[i]); };
        int x = -1;
        for (int i : Bits{open & near})
            if (x < 0 || rank(i) < rank(x)) x = i;
        if (x < 0) throw std::runtime_error("Unresolved branch");
        Mask old = open & ~neighbors[x];
        for (int i : Bits{old})
            for (int j : Bits{(old & ~neighbors[i]) | bit(n)})
                if (i < j) extra.push_back(bit(x) | bit(i) | bit(j));
        extra.push_back(bit(x) | bit(n) | bit(n+1));
    }
    std::sort(extra.begin(), extra.end());
    extra.erase(std::unique(extra.begin(), extra.end()), extra.end());
    for (Mask e : extra) {
        edges.push_back(e);
        check(edges, n + size(e & ~known));
        edges.pop_back();
    }
}

void run(std::vector<Mask> H, int n, Mask marked) {
    nodes = patches = impossible = maxEdges = 0;
    seed = marked;
    check(H, n);
    std::cout << nodes << " visits, " << patches << " patch leaves, "
              << impossible << " sparsity leaves, " << maxEdges << " max edges\n";
}
int main() {
    run({11,37,22}, 6, 3);         // triangle 013, 025, 124; mark 0,1
    run({19,38,76,137}, 8, 3);     // square 014, 125, 236, 307; mark 0,1
    run({19,38,76,137}, 8, 5);     // same square; mark 0,2
}
