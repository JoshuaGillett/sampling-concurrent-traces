// t1.cpp -- T1 (+ counter half of T4): empirical success frequency of the level-restart counter.
// usage: t1 list                      -> prints the instance list
//        t1 <instanceIdx> [capScale=1] [runsScaled=2000] [runsThm=200]
// Output lines (TSV) start with "T1".  STATISTICAL test; seeds: mt19937_64(seed = 1000003*idx + 7919*cfg + (eps==1/4 ? 500 : 0) + 12345).
#include "pipe.hpp"

struct Cfg { long beta; int gamma; long target; double cap; std::string label; };

int main(int argc, char** argv) {
  std::vector<NamedInst> insts = t1Instances();
  if (argc < 2 || std::string(argv[1]) == "list") {
    printf("idx\tname\tk\tI\twidth\tn\t|Q|\t|T|\tmaxLevelSize\tC(qF)\t|L(qF)|\ttreeNodes\tK(n)\n");
    for (size_t i = 0; i < insts.size(); i++) { const Inst& I = insts[i].I; Ground G; buildGround(I.A, I.M, G);
      size_t mls = 0; for (auto& l : I.M.byLevel) mls = std::max(mls, l.size());
      printf("%zu\t%s\t%d\t%s\t%d\t%d\t%d\t%zu\t%zu\t%ld\t%zu\t%zu\t%ld\n", i, insts[i].name.c_str(), I.A.k, indStr(I.A).c_str(), I.A.width(), I.M.n, I.M.nq, I.M.T.size(), mls, G.C[I.M.qF], G.L[I.M.qF].size(), G.nodes.size(), factorizationNumber(I.A, I.M.n)); }
    return 0;
  }
  int idx = atoi(argv[1]); double capScale = argc > 2 ? atof(argv[2]) : 1.0; long runsScaled = argc > 3 ? atol(argv[3]) : 2000, runsThm = argc > 4 ? atol(argv[4]) : 200;
  const Inst& I = insts[idx].I; const Aut& M = I.M; const Alpha& A = I.A;
  Ground G; buildGround(A, M, G); Oracle O(A, M);
  long K = factorizationNumber(A, M.n); const double delta = 0.1;
  long sumT = 0; for (int i = 1; i <= M.n; i++) for (auto& t : M.T) if (M.level[t.to] <= i) sumT++;   // Σ_i |T_{<=i}|
  int cfgNo = 0;
  for (int ei = 0; ei < 2; ei++) {
    double eps = ei == 0 ? 0.5 : 0.25; long bT = betaThm(eps, K, M.n); int gT = gammaThm(M.nq, delta);
    std::vector<Cfg> cfgs;
    auto add = [&](double c, int gamma, long target, double cap, const std::string& lab) { long b = std::max(1L, (long)std::ceil(bT * c - 1e-9));
      for (auto& x : cfgs) if (x.beta == b && x.gamma == gamma) return; cfgs.push_back({b, gamma, target, cap * capScale, lab}); };
    add(1.0, gT, runsThm, 40, "thm");
    add(1.0 / 16, gT, runsScaled, 15, "b/16,gT"); add(1.0 / 256, gT, runsScaled, 15, "b/256,gT");
    for (int e = 0; e <= 5; e++) add(1.0 / (1L << (2 * e)), 1, runsScaled, 15, "b/" + std::to_string(1L << (2 * e)) + ",g=1");
    for (int e = 2; e <= 5; e++) add(1.0 / (1L << (2 * e)), 3, runsScaled, 15, "b/" + std::to_string(1L << (2 * e)) + ",g=3");
    for (int e = 3; e <= 5; e++) add(1.0 / (1L << (2 * e)), 5, runsScaled, 15, "b/" + std::to_string(1L << (2 * e)) + ",g=5");
    for (auto& c : cfgs) {
      uint64_t seed = 1000003ULL * idx + 7919ULL * (cfgNo++) + (ei ? 500 : 0) + 12345; std::mt19937_64 rng(seed);
      long runs = 0, acc = 0, invalid = 0; double sumTests = 0, sumTestsAcc = 0, sumErr = 0, maxErr = 0; std::vector<long> failState(M.nq, 0);
      double t0 = nowSec();
      while (runs < c.target && (runs < 20 || nowSec() - t0 < c.cap)) {
        long tests = 0; std::vector<double> h = counter(O, c.beta, c.gamma, rng, &tests); runs++;
        if (!validD(M, h)) invalid++;
        bool ok = true; double me = 0;
        for (int q = 0; q < M.nq; q++) { double Cq = (double)G.C[q]; double e = std::fabs(h[q] / Cq - 1.0); me = std::max(me, e);
          if (!(h[q] >= (1 - eps) * Cq * (1 - 1e-12) && h[q] <= (1 + eps) * Cq * (1 + 1e-12))) { ok = false; failState[q]++; } }
        if (ok) { acc++; sumTestsAcc += tests; } sumTests += tests; sumErr += me; maxErr = std::max(maxErr, me);
      }
      double bound = (double)(c.beta * c.gamma) * sumT / (1 - eps);
      int wq = 0; for (int q = 0; q < M.nq; q++) if (failState[q] > failState[wq]) wq = q;
      printf("T1\t%d\t%s\t%d\t%s\t%d\t%d\t%zu\t%ld\t%d\t%ld\t%.2f\t%ld\t%d\t%s\t%ld\t%d\t%ld\t%ld\t%.5f\t%ld\t%.1f\t%.1f\t%.4f\t%.4f\t%.4f\t%.4f\t%d:%d:%ld:%ld\t%.1f\t%llu\n",
             idx, insts[idx].name.c_str(), A.k, indStr(A).c_str(), M.n, M.nq, M.T.size(), G.C[M.qF], A.width(), K, eps, bT, gT, c.label.c_str(), c.beta, c.gamma,
             runs, acc, (double)acc / runs, invalid, sumTests / runs, bound, sumTests / runs / bound, acc ? sumTestsAcc / acc / bound : 0.0, sumErr / runs, maxErr,
             wq, M.level[wq], G.C[wq], failState[wq], nowSec() - t0, (unsigned long long)seed);
      fflush(stdout);
    }
  }
  // sanity of the literal oracle against brute-force ground truth: the words that ever passed a child test into q
  // are pairwise inequivalent members of L(q), at most C(q) of them.
  bool sane = true; for (int q = 0; q < M.nq; q++) { std::set<Word> nf; for (auto& w : O.words[q]) { if (!G.L[q].count(w)) sane = false; if (!nf.insert(lexnf(A, w)).second) sane = false; } if ((long)nf.size() > G.C[q]) sane = false; }
  printf("T1SANE\t%d\t%s\tdistinctOracleQueries=%ld\trejected=%ld\n", idx, sane ? "OK" : "FAIL", O.distinct, O.rejected);
  return 0;
}
