// t4.cpp -- EXACT check of the level step of the level-restart counter (Theorem "counter"):
// for valid weights h that are eps-accurate below level i, with g(q) = max{h(q') : (q',s,q) in T} and
//   X(q) = #pairs (tau=(q',s,q), w in S(q')) that pass the child test and an independent coin of bias h(q')/g(q),
// the claims are   E[X(q)] = C(q)/g(q)   and   Var[X(q)] <= (1+eps) * K * n * (C(q)/g(q))^2 .
// The LITERAL algorithm of pipe.hpp (generate + levelCounts, brute-force membership oracle) is executed on
// EVERY coin sequence (EnumCoins, DFS by replay) with rational weights; every decision is on exact rationals.
// Weightings per instance: exact h = C (eps = 0) and two draws of C*[1/2,3/2] made monotone (eps = 1/2).
//
// usage: t4 <seed> <#instances> [maxTreeNodes=14] [maxExecutionsPerLevel=2000000]
#include "pipe.hpp"

int main(int argc, char** argv) {
  uint64_t seed = argc > 1 ? strtoull(argv[1], 0, 10) : 1; long want = argc > 2 ? atol(argv[2]) : 200;
  int capN = argc > 3 ? atoi(argv[3]) : 14; long long capEx = argc > 4 ? atoll(argv[4]) : 2000000;
  Rng rng(seed); double t0 = nowSec();
  long nInst = 0, nLevels = 0, nSkipped = 0, nStates = 0, failMass = 0, failMean = 0, failVar = 0, failAcc = 0, varPos = 0; long long totalEx = 0, maxEx = 0;
  Rat worst(0); std::string worstInfo; Rat worstVarMu2(0);
  std::map<int, long> byWidth, byNodes;
  static const int fams[] = {0, 1, 2, 5, 0, 2}; long it = 0;
  while (nInst < want) {
    Inst I; if (!genRandom(rng, I, fams[it++ % 6], 4, 3)) continue;
    Ground G; buildGround(I.A, I.M, G); int N = (int)G.nodes.size(); if (N < 3 || N > capN) continue;
    const Aut& M = I.M; long K = factorizationNumber(I.A, M.n); Oracle O(I.A, M);
    nInst++; byWidth[I.A.width()]++; byNodes[N]++;
    for (int wm = 0; wm < 3; wm++) {
      std::vector<Rat> h = makeWeights(rng, M, G, wm == 0 ? 0 : 1); Rat eps = wm == 0 ? Rat(0) : Rat(1, 2);
      bool acc = validWeights(M, h);   // hypothesis of the theorem: valid and eps-accurate
      for (int q = 0; q < M.nq; q++) { Rat c(G.C[q]); if (h[q] < (Rat(1) - eps) * c || h[q] > (Rat(1) + eps) * c) acc = false; }
      if (!acc) { failAcc++; continue; }
      for (int i = 1; i <= M.n; i++) {
        const std::vector<int>& lev = M.byLevel[i]; std::vector<Rat> g(M.nq);
        for (int q : lev) { Rat m(0); for (int ti : O.into[q]) m = rmax(m, h[M.T[ti].from]); g[q] = m; }
        std::vector<Rat> m1(lev.size()), m2(lev.size()); Rat mass(0); long long ex = 0; bool over = false;
        EnumCoins ec; std::vector<std::vector<int>> S(M.nq); std::vector<long> X;
        do { ec.begin(); long tests = 0;
          generate(O, h, i - 1, ec, S, tests); levelCounts(O, h, g, i, ec, S, X, tests);
          mass += ec.prob; for (size_t qi = 0; qi < lev.size(); qi++) { Rat x(X[qi]); m1[qi] += ec.prob * x; m2[qi] += ec.prob * x * x; }
          if (++ex > capEx) { over = true; break; }
        } while (ec.next());
        if (over) { nSkipped++; continue; }
        nLevels++; totalEx += ex; maxEx = std::max(maxEx, ex);
        if (mass != Rat(1)) { failMass++; printf("FAILURE mass != 1\n"); }
        for (size_t qi = 0; qi < lev.size(); qi++) { int q = lev[qi]; nStates++;
          Rat mu = Rat(G.C[q]) / g[q], var = m2[qi] - m1[qi] * m1[qi], bound = (Rat(1) + eps) * Rat(K) * Rat((long)M.n) * mu * mu;
          auto info = [&]() { std::string s = "  state q=" + std::to_string(q) + " level=" + std::to_string(i) + " C(q)=" + std::to_string(G.C[q]) + " g(q)=" + g[q].str() + " E[X]=" + m1[qi].str() + " E[X^2]=" + m2[qi].str() + " Var=" + var.str() + " K=" + std::to_string(K) + " n=" + std::to_string(M.n) + " eps=" + eps.str() + " bound=" + bound.str() + "\n  family=" + I.family + " weights=" + (wm == 0 ? "exact" : "perturbed[1/2,3/2]") + "\n  " + I.A.describe() + " width=" + std::to_string(I.A.width()) + "\n  " + M.describe() + "\n  C(q):";
            for (int p = 0; p < M.nq; p++) s += " " + std::to_string(p) + ":" + std::to_string(G.C[p]); s += "\n  h(q):"; for (int p = 0; p < M.nq; p++) s += " " + std::to_string(p) + ":" + h[p].str(); return s; };
          if (m1[qi] != mu) { failMean++; printf("VIOLATION mean: E[X] != C(q)/g(q)\n%s\n", info().c_str()); }
          if (var > bound) { failVar++; printf("VIOLATION variance\n%s\n", info().c_str()); }
          if (var.sgn() > 0) varPos++;
          Rat r = var / bound; if (r > worst) { worst = r; worstInfo = info(); }
          Rat r2 = var / (mu * mu); if (r2 > worstVarMu2) worstVarMu2 = r2;
        }
      }
    }
  }
  printf("T4 seed=%llu instances=%ld (tree nodes 3..%d) (instance,weights,level) cases=%ld skipped(over %lld executions)=%ld states checked=%ld (Var>0 in %ld) coin sequences enumerated=%lld (max %lld per case) time=%.1fs\n",
         (unsigned long long)seed, nInst, capN, nLevels, capEx, nSkipped, nStates, varPos, totalEx, maxEx, nowSec() - t0);
  printf("T4 widths:"); for (auto& kv : byWidth) printf(" w=%d:%ld", kv.first, kv.second); printf("  nodes:"); for (auto& kv : byNodes) printf(" %d:%ld", kv.first, kv.second); printf("\n");
  printf("T4 failures: weights not valid/accurate=%ld  mass=%ld  mean(E[X]=C/g)=%ld  variance bound=%ld\n", failAcc, failMass, failMean, failVar);
  printf("T4 worst Var/((1+eps) K n mu^2) = %s = %.6f ; worst Var/mu^2 = %s = %.6f\n%s\n", worst.str().c_str(), worst.dbl(), worstVarMu2.str().c_str(), worstVarMu2.dbl(), worstInfo.c_str());
  return 0;
}
