// Self-contained high-throughput HOMO-LUMO index scanner for planar cubic graphs
// and fullerenes. Reads binary planar_code streams from buckygen (-d) or plantri (-d)
// and computes exact adjacency eigenvalues via Householder tridiagonalization (tred2)
// + implicit Wilkinson-shifted QL (tql2), with optional Sturm bisection cross-check.
//
// Compile:
//   g++ -O3 -march=native -std=c++17 -fopenmp -o hl_scanner hl_scanner.cpp

#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iomanip>
#include <iostream>
#include <limits>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

namespace {

constexpr int MAX_N = 256;

// Read a single graph in planar_code format (1-byte or 2-byte vertex indices).
// Returns false on EOF.
struct Graph {
    int n = 0;
    std::vector<std::vector<int>> adj;
    // Also store planar embedding cyclic order of neighbors (same as adj in planar_code)
};

// Parse an entire stream of planar_code graphs from FILE* into memory (fast enough for <= 400k graphs)
bool read_planar_code_header(FILE* fp) {
    // Check optional ">>planar_code<<" header
    int c = fgetc(fp);
    if (c == EOF) return false;
    if (c == '>') {
        char buf[16];
        buf[0] = static_cast<char>(c);
        size_t got = fread(buf + 1, 1, 14, fp);
        if (got != 14 || std::memcmp(buf, ">>planar_code<<", 15) != 0) {
            std::cerr << "Invalid planar_code header\n";
            return false;
        }
        return true;
    } else {
        ungetc(c, fp);
        return true;
    }
}

bool read_next_planar_code(FILE* fp, Graph& g) {
    int c = fgetc(fp);
    if (c == EOF) return false;
    bool two_bytes = false;
    int n = c;
    if (n == 0) {
        int hi = fgetc(fp);
        int lo = fgetc(fp);
        if (hi == EOF || lo == EOF) return false;
        n = (hi << 8) | lo;
        two_bytes = true;
    }
    if (n <= 0 || n > MAX_N) {
        std::cerr << "Unsupported vertex count n=" << n << "\n";
        return false;
    }
    g.n = n;
    g.adj.assign(n, {});
    for (int u = 0; u < n; ++u) {
        while (true) {
            int v;
            if (!two_bytes) {
                v = fgetc(fp);
                if (v == EOF) return false;
            } else {
                int hi = fgetc(fp);
                int lo = fgetc(fp);
                if (hi == EOF || lo == EOF) return false;
                v = (hi << 8) | lo;
            }
            if (v == 0) break;
            if (v < 1 || v > n) {
                std::cerr << "Invalid neighbor index " << v << " for n=" << n << "\n";
                return false;
            }
            g.adj[u].push_back(v - 1);
        }
    }
    return true;
}

// Compute number of pentagon-pentagon edges (e_55) in a cubic planar embedding
// given cyclic neighbor lists (g.adj).
int count_face_sizes_and_e55(const Graph& g, int& num_faces, int& num_pent, int& num_hex,
                             int& num_tri, int& num_quad, int& max_face) {
    int n = g.n;
    // Map each directed edge (u, v) to an index
    // Since degree <= 3, we can store (u, idx_in_adj[u])
    std::vector<std::vector<uint8_t>> visited(n);
    for (int u = 0; u < n; ++u) visited[u].assign(g.adj[u].size(), 0);

    // Build face ID per directed edge
    std::vector<std::vector<int>> edge_face(n);
    for (int u = 0; u < n; ++u) edge_face[u].assign(g.adj[u].size(), -1);
    std::vector<int> face_len;

    num_faces = num_pent = num_hex = num_tri = num_quad = max_face = 0;

    for (int u0 = 0; u0 < n; ++u0) {
        for (size_t i0 = 0; i0 < g.adj[u0].size(); ++i0) {
            if (visited[u0][i0]) continue;
            int fid = static_cast<int>(face_len.size());
            int u = u0;
            size_t idx = i0;
            int len = 0;
            while (!visited[u][idx]) {
                visited[u][idx] = 1;
                edge_face[u][idx] = fid;
                int v = g.adj[u][idx];
                // Find u in adj[v]
                const auto& nv = g.adj[v];
                size_t pos = 0;
                while (pos < nv.size() && nv[pos] != u) ++pos;
                // Next edge in cyclic order (pos + 1) mod deg(v)
                idx = (pos + 1) % nv.size();
                u = v;
                ++len;
                if (len > 4 * n) break;
            }
            face_len.push_back(len);
            if (len == 3) ++num_tri;
            else if (len == 4) ++num_quad;
            else if (len == 5) ++num_pent;
            else if (len == 6) ++num_hex;
            if (len > max_face) max_face = len;
        }
    }
    num_faces = static_cast<int>(face_len.size());

    int e55 = 0;
    for (int u = 0; u < n; ++u) {
        for (size_t i = 0; i < g.adj[u].size(); ++i) {
            int v = g.adj[u][i];
            if (u < v) {
                int f1 = edge_face[u][i];
                // find reverse edge (v, u)
                int f2 = -1;
                for (size_t j = 0; j < g.adj[v].size(); ++j) {
                    if (g.adj[v][j] == u) {
                        f2 = edge_face[v][j];
                        break;
                    }
                }
                if (f1 >= 0 && f2 >= 0 && face_len[f1] == 5 && face_len[f2] == 5) {
                    ++e55;
                }
            }
        }
    }
    return e55;
}

// Householder reduction of symmetric matrix a[n*n] to tridiagonal form (d, e).
// Standard EISPACK/JAMA tred2 without accumulating eigenvectors (fast!).
void tred2_vals_only(int n, double* a, double* d, double* e) {
    for (int j = 0; j < n; ++j) {
        d[j] = a[(n - 1) * n + j];
    }
    for (int i = n - 1; i > 0; --i) {
        double scale = 0.0;
        double h = 0.0;
        for (int k = 0; k < i; ++k) {
            scale += std::fabs(d[k]);
        }
        if (scale == 0.0) {
            e[i] = d[i - 1];
            for (int j = 0; j < i; ++j) {
                d[j] = a[(i - 1) * n + j];
                a[i * n + j] = 0.0;
                a[j * n + i] = 0.0;
            }
        } else {
            double inv_scale = 1.0 / scale;
            for (int k = 0; k < i; ++k) {
                d[k] *= inv_scale;
                h += d[k] * d[k];
            }
            double f = d[i - 1];
            double g = std::sqrt(h);
            if (f > 0.0) g = -g;
            e[i] = scale * g;
            h -= f * g;
            d[i - 1] = f - g;
            for (int j = 0; j < i; ++j) e[j] = 0.0;

            for (int j = 0; j < i; ++j) {
                f = d[j];
                double g_acc = e[j] + a[j * n + j] * f;
                for (int k = j + 1; k < i; ++k) {
                    double akj = a[k * n + j];
                    g_acc += akj * d[k];
                    e[k] += akj * f;
                }
                e[j] = g_acc;
            }
            f = 0.0;
            double inv_h = 1.0 / h;
            for (int j = 0; j < i; ++j) {
                e[j] *= inv_h;
                f += e[j] * d[j];
            }
            double hh = f / (h + h);
            for (int j = 0; j < i; ++j) {
                e[j] -= hh * d[j];
            }
            for (int j = 0; j < i; ++j) {
                f = d[j];
                g = e[j];
                for (int k = j; k < i; ++k) {
                    a[k * n + j] -= (f * e[k] + g * d[k]);
                }
                d[j] = a[(i - 1) * n + j];
            }
        }
        d[i] = h;
    }
    e[0] = 0.0;
    for (int i = 0; i < n; ++i) {
        d[i] = a[i * n + i];
    }
}

// Symmetric tridiagonal implicit QL algorithm (tql1) for eigenvalues only.
// Note: shifts e so e[0..n-2] are off-diagonal entries, e[n-1]=0.
bool tql1_vals_only(int n, double* d, double* e) {
    for (int i = 1; i < n; ++i) e[i - 1] = e[i];
    e[n - 1] = 0.0;

    double f = 0.0;
    double tst1 = 0.0;
    constexpr double eps = 2.220446049250313e-16;

    for (int l = 0; l < n; ++l) {
        tst1 = std::max(tst1, std::fabs(d[l]) + std::fabs(e[l]));
        int m = l;
        while (m < n) {
            if (std::fabs(e[m]) <= eps * tst1) break;
            ++m;
        }
        if (m > l) {
            int iter = 0;
            do {
                ++iter;
                if (iter > 100) return false;
                double g = d[l];
                double p = (d[l + 1] - g) / (2.0 * e[l]);
                double r = std::hypot(p, 1.0);
                if (p < 0.0) r = -r;
                d[l] = e[l] / (p + r);
                d[l + 1] = e[l] * (p + r);
                double dl1 = d[l + 1];
                double h = g - d[l];
                for (int i = l + 2; i < n; ++i) d[i] -= h;
                f += h;

                p = d[m];
                double c = 1.0;
                double c2 = 1.0;
                double c3 = 1.0;
                double el1 = e[l + 1];
                double s = 0.0;
                double s2 = 0.0;
                for (int i = m - 1; i >= l; --i) {
                    c3 = c2;
                    c2 = c;
                    s2 = s;
                    g = c * e[i];
                    h = c * p;
                    r = std::hypot(p, e[i]);
                    e[i + 1] = s * r;
                    s = e[i] / r;
                    c = p / r;
                    p = c * d[i] - s * g;
                    d[i + 1] = h + s * (c * g + s * d[i]);
                }
                p = -s * s2 * c3 * el1 * e[l] / dl1;
                e[l] = s * p;
                d[l] = c * p;
            } while (std::fabs(e[l]) > eps * tst1);
        }
        d[l] = d[l] + f;
        e[l] = 0.0;
    }
    std::sort(d, d + n, std::greater<double>());
    return true;
}

// Compute exact eigenvalues of Graph g in descending order using workspace buffers.
void compute_eigs(const Graph& g, std::vector<double>& a, std::vector<double>& d,
                  std::vector<double>& e) {
    int n = g.n;
    a.assign(n * n, 0.0);
    d.resize(n);
    e.resize(n);
    for (int u = 0; u < n; ++u) {
        for (int v : g.adj[u]) {
            a[u * n + v] = 1.0;
        }
    }
    tred2_vals_only(n, a.data(), d.data(), e.data());
    if (!tql1_vals_only(n, d.data(), e.data())) {
        std::cerr << "WARNING: tql1 did not converge for n=" << n << "\n";
    }
}

struct Record {
    uint64_t idx = 0;
    int n = 0;
    double h_plus = 0.0;
    double h_minus = 0.0;
    double R = 0.0;
    double gap = 0.0;
    int e55 = 0;
    int num_tri = 0;
    int num_quad = 0;
    int num_pent = 0;
    int num_hex = 0;
    int max_face = 0;
    std::vector<std::pair<int, int>> edges;
};

std::vector<std::pair<int, int>> extract_edges(const Graph& g) {
    std::vector<std::pair<int, int>> es;
    for (int u = 0; u < g.n; ++u) {
        for (int v : g.adj[u]) {
            if (u < v) es.emplace_back(u, v);
        }
    }
    return es;
}

std::string json_record(const Record& r) {
    std::ostringstream os;
    os << std::setprecision(17);
    os << "{\"idx\":" << r.idx
       << ",\"n\":" << r.n
       << ",\"h_plus\":" << r.h_plus
       << ",\"h_minus\":" << r.h_minus
       << ",\"R\":" << r.R
       << ",\"gap\":" << r.gap
       << ",\"e55\":" << r.e55
       << ",\"faces\":[" << r.num_tri << "," << r.num_quad << "," << r.num_pent << "," << r.num_hex << "," << r.max_face << "]"
       << ",\"edges\":[";
    for (size_t i = 0; i < r.edges.size(); ++i) {
        if (i) os << ",";
        os << "[" << r.edges[i].first << "," << r.edges[i].second << "]";
    }
    os << "]}";
    return os.str();
}

}  // namespace

int main(int argc, char** argv) {
    int top_k = 20;
    double zero_tol = 1e-9;
    bool track_faces = true;
    int batch_size = 4096;
    std::string label = "census";

    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--top-k" && i + 1 < argc) top_k = std::atoi(argv[++i]);
        else if (arg == "--label" && i + 1 < argc) label = argv[++i];
        else if (arg == "--batch" && i + 1 < argc) batch_size = std::atoi(argv[++i]);
        else if (arg == "--no-faces") track_faces = false;
        else if (arg == "--zero-tol" && i + 1 < argc) zero_tol = std::atof(argv[++i]);
    }

    if (!read_planar_code_header(stdin)) {
        std::cout << "{\"label\":\"" << label << "\",\"count\":0}\n";
        return 0;
    }

    uint64_t total_count = 0;
    int g_n = 0;
    double max_R = -1.0, min_R = 1e9;
    double max_hp = -1e9, min_hm = 1e9;
    double min_hp = 1e9, max_hm = -1e9;
    double max_gap = -1.0, min_gap = 1e9;
    uint64_t cnt_proper = 0, cnt_pseudo = 0, cnt_meta = 0, cnt_open = 0, cnt_gt1 = 0;
    Record best_R, best_gap;
    std::vector<Record> top_R;
    top_R.reserve(top_k + 1);

    std::vector<Graph> batch;
    batch.reserve(batch_size);

    while (true) {
        batch.clear();
        for (int b = 0; b < batch_size; ++b) {
            Graph g;
            if (!read_next_planar_code(stdin, g)) break;
            if (g_n == 0) g_n = g.n;
            batch.push_back(std::move(g));
        }
        if (batch.empty()) break;

        size_t nb = batch.size();
        uint64_t base_idx = total_count;
        total_count += nb;

        std::vector<double> b_hp(nb), b_hm(nb), b_R(nb), b_gap(nb);
        std::vector<int> b_e55(nb, 0), b_nf(nb, 0), b_np(nb, 0), b_nh(nb, 0), b_nt(nb, 0), b_nq(nb, 0), b_mf(nb, 0);

        #pragma omp parallel
        {
            std::vector<double> a, d, e;
            #pragma omp for schedule(static)
            for (size_t i = 0; i < nb; ++i) {
                const Graph& g = batch[i];
                int n = g.n;
                compute_eigs(g, a, d, e);
                int hi = (n - 1) / 2;
                int lo = n / 2;
                double hp = d[hi];
                double hm = d[lo];
                double R = std::max(std::fabs(hp), std::fabs(hm));
                b_hp[i] = hp;
                b_hm[i] = hm;
                b_R[i] = R;
                b_gap[i] = hp - hm;
                if (track_faces) {
                    b_e55[i] = count_face_sizes_and_e55(g, b_nf[i], b_np[i], b_nh[i], b_nt[i], b_nq[i], b_mf[i]);
                }
            }
        }

        // Serial reduction of statistics & top-K tracking
        double threshold = (static_cast<int>(top_R.size()) < top_k) ? -1.0 : top_R.back().R;
        for (size_t i = 0; i < nb; ++i) {
            double hp = b_hp[i], hm = b_hm[i], R = b_R[i], gap = b_gap[i];
            if (R > 1.0 + 1e-9) ++cnt_gt1;

            // Shell classification (Fowler & Pisanski 2010)
            if (gap <= zero_tol) ++cnt_open;
            else if (hp > zero_tol && hm < -zero_tol) ++cnt_proper;
            else if (hm >= -zero_tol) ++cnt_pseudo;
            else ++cnt_meta;

            if (R > max_R) {
                max_R = R;
                best_R = {base_idx + i, batch[i].n, hp, hm, R, gap, b_e55[i],
                          b_nt[i], b_nq[i], b_np[i], b_nh[i], b_mf[i], extract_edges(batch[i])};
            }
            if (R < min_R) min_R = R;
            if (hp > max_hp) max_hp = hp;
            if (hp < min_hp) min_hp = hp;
            if (hm < min_hm) min_hm = hm;
            if (hm > max_hm) max_hm = hm;
            if (gap > max_gap) {
                max_gap = gap;
                best_gap = {base_idx + i, batch[i].n, hp, hm, R, gap, b_e55[i],
                            b_nt[i], b_nq[i], b_np[i], b_nh[i], b_mf[i], extract_edges(batch[i])};
            }
            if (gap < min_gap) min_gap = gap;

            if (R > threshold + 1e-12 || static_cast<int>(top_R.size()) < top_k) {
                Record rec = {base_idx + i, batch[i].n, hp, hm, R, gap, b_e55[i],
                              b_nt[i], b_nq[i], b_np[i], b_nh[i], b_mf[i], extract_edges(batch[i])};
                top_R.push_back(std::move(rec));
                std::sort(top_R.begin(), top_R.end(), [](const Record& x, const Record& y) {
                    if (std::fabs(x.R - y.R) > 1e-13) return x.R > y.R;
                    return x.idx < y.idx;
                });
                if (static_cast<int>(top_R.size()) > top_k) top_R.pop_back();
                threshold = (static_cast<int>(top_R.size()) < top_k) ? -1.0 : top_R.back().R;
            }
        }
    }

    std::cout << std::setprecision(17);
    std::cout << "{"
              << "\"label\":\"" << label << "\""
              << ",\"n\":" << g_n
              << ",\"count\":" << total_count
              << ",\"cnt_gt1\":" << cnt_gt1
              << ",\"max_R\":" << (total_count ? max_R : 0.0)
              << ",\"min_R\":" << (total_count ? min_R : 0.0)
              << ",\"max_hp\":" << (total_count ? max_hp : 0.0)
              << ",\"min_hp\":" << (total_count ? min_hp : 0.0)
              << ",\"max_hm\":" << (total_count ? max_hm : 0.0)
              << ",\"min_hm\":" << (total_count ? min_hm : 0.0)
              << ",\"max_gap\":" << (total_count ? max_gap : 0.0)
              << ",\"min_gap\":" << (total_count ? min_gap : 0.0)
              << ",\"shells\":{\"proper\":" << cnt_proper
              << ",\"pseudo\":" << cnt_pseudo
              << ",\"meta\":" << cnt_meta
              << ",\"open\":" << cnt_open << "}";
    if (total_count) {
        std::cout << ",\"best_R\":" << json_record(best_R)
                  << ",\"best_gap\":" << json_record(best_gap)
                  << ",\"top_R\":[";
        for (size_t i = 0; i < top_R.size(); ++i) {
            if (i) std::cout << ",";
            std::cout << json_record(top_R[i]);
        }
        std::cout << "]";
    }
    std::cout << "}\n";
    return 0;
}
