// Exact All-Pairs Bitwise BFS & Simple Undirected Regular Graph Verifier (Pure CPU, 0% GPU!)
// Reads binary file: [int32 n, int32 delta, int32 D_target, int32 adj[n * delta]]
// Verifies:
//   1. All neighbor indices in [0, n-1], zero self-loops, zero duplicate neighbors per vertex
//   2. Exact undirected symmetry: v in adj[u] <=> u in adj[v]
//   3. Exact all-pairs shortest-path maximum (diameter) across ALL n * n pairs via 64-way bitwise BFS!

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <omp.h>
#include <vector>
#ifdef _MSC_VER
#include <intrin.h>
static inline long long popcnt64(uint64_t x) { return static_cast<long long>(__popcnt64(x)); }
#else
static inline long long popcnt64(uint64_t x) { return __builtin_popcountll(x); }
#endif

int main(int argc, char** argv) {
    if (argc < 2) {
        std::cerr << "Usage: bfs_verify <graph.bin> [threads]\n";
        return 1;
    }
    int n_threads = (argc >= 3) ? std::atoi(argv[2]) : 8;
    omp_set_num_threads(n_threads);

    auto t0 = std::chrono::steady_clock::now();
    std::ifstream ifs(argv[1], std::ios::binary);
    if (!ifs) {
        std::cerr << "Failed to open " << argv[1] << "\n";
        return 1;
    }
    int32_t n = 0, delta = 0, D_target = 0;
    ifs.read(reinterpret_cast<char*>(&n), 4);
    ifs.read(reinterpret_cast<char*>(&delta), 4);
    ifs.read(reinterpret_cast<char*>(&D_target), 4);

    std::vector<int32_t> adj(static_cast<size_t>(n) * delta);
    ifs.read(reinterpret_cast<char*>(adj.data()), static_cast<std::streamsize>(adj.size() * 4));
    if (!ifs) {
        std::cerr << "Truncated binary graph file\n";
        return 1;
    }

    // 1. Check bounds, looplessness, simplicity (sorted copy per vertex), and symmetry
    std::vector<int32_t> sorted_adj = adj;
    int bad_struct = 0;
    #pragma omp parallel for reduction(|:bad_struct) schedule(static)
    for (int u = 0; u < n; ++u) {
        int32_t* row = &sorted_adj[static_cast<size_t>(u) * delta];
        std::sort(row, row + delta);
        for (int k = 0; k < delta; ++k) {
            int32_t v = row[k];
            if (v < 0 || v >= n || v == u) bad_struct = 1;
            if (k > 0 && row[k] == row[k - 1]) bad_struct = 1;
        }
    }
    if (bad_struct) {
        std::cerr << "FAIL: self-loop, out-of-range, or parallel edge detected!\n";
        return 2;
    }

    int bad_sym = 0;
    #pragma omp parallel for reduction(|:bad_sym) schedule(static)
    for (int u = 0; u < n; ++u) {
        const int32_t* row = &sorted_adj[static_cast<size_t>(u) * delta];
        for (int k = 0; k < delta; ++k) {
            int32_t v = row[k];
            const int32_t* vrow = &sorted_adj[static_cast<size_t>(v) * delta];
            if (!std::binary_search(vrow, vrow + delta, u)) {
                bad_sym = 1;
            }
        }
    }
    if (bad_sym) {
        std::cerr << "FAIL: adjacency is not symmetric!\n";
        return 3;
    }

    // 2. Exact All-Pairs 64-Source Bitwise BFS across all n * n pairs
    int n_batches = (n + 63) / 64;
    std::vector<int> thr_max(n_threads + 4, 0);
    long long unreached_pairs = 0;

    #pragma omp parallel reduction(+:unreached_pairs)
    {
        int tid = omp_get_thread_num();
        int loc_max = 0;
        std::vector<uint64_t> vis(n, 0ULL);
        std::vector<uint64_t> cur(n, 0ULL);
        std::vector<uint64_t> nxt(n, 0ULL);

        #pragma omp for schedule(dynamic, 4)
        for (int b = 0; b < n_batches; ++b) {
            int s0 = b * 64;
            int cnt = std::min(64, n - s0);
            uint64_t full_mask = (cnt == 64) ? ~0ULL : ((1ULL << cnt) - 1ULL);

            std::fill(vis.begin(), vis.end(), 0ULL);
            std::fill(cur.begin(), cur.end(), 0ULL);
            for (int i = 0; i < cnt; ++i) {
                uint64_t bit = 1ULL << i;
                vis[s0 + i] = bit;
                cur[s0 + i] = bit;
            }

            int batch_max_d = 0;
            for (int d = 1; d <= D_target + 2; ++d) {
                std::fill(nxt.begin(), nxt.end(), 0ULL);
                uint64_t any_new = 0ULL;
                for (int u = 0; u < n; ++u) {
                    uint64_t cu = cur[u];
                    if (!cu) continue;
                    const int32_t* row = &adj[static_cast<size_t>(u) * delta];
                    for (int k = 0; k < delta; ++k) {
                        nxt[row[k]] |= cu;
                    }
                }
                for (int u = 0; u < n; ++u) {
                    uint64_t nw = nxt[u] & ~vis[u];
                    cur[u] = nw;
                    vis[u] |= nw;
                    any_new |= nw;
                }
                if (any_new) {
                    batch_max_d = d;
                } else {
                    break;
                }
            }
            if (batch_max_d > loc_max) loc_max = batch_max_d;

            for (int u = 0; u < n; ++u) {
                uint64_t missing = full_mask & ~vis[u];
                if (missing) {
                    unreached_pairs += popcnt64(missing);
                }
            }
        }
        if (tid >= 0 && tid < static_cast<int>(thr_max.size())) {
            thr_max[tid] = loc_max;
        }
    }
    int global_max_dist = *std::max_element(thr_max.begin(), thr_max.end());

    auto t1 = std::chrono::steady_clock::now();
    double sec = std::chrono::duration<double>(t1 - t0).count();
    long long total_pairs = static_cast<long long>(n) * static_cast<long long>(n);

    if (unreached_pairs > 0 || global_max_dist > D_target) {
        std::cerr << "FAIL: n=" << n << " delta=" << delta << " max_dist=" << global_max_dist
                  << " unreached=" << unreached_pairs << "\n";
        return 4;
    }

    std::cout << "PASS n=" << n << " delta=" << delta << " exact_diam=" << global_max_dist
              << " pairs=" << total_pairs << " time_sec=" << sec << "\n";
    return 0;
}
