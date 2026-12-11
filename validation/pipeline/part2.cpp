// part2.cpp -- PART 2: exact check (GMP rationals; no floating point in any pass/fail decision) of
//   Claim U:  E[X^k] <= k! * sum_{j=1..k} (mu^j/j!) * C(k-1,j-1) * beta^(k-j)                      (k = 1..8)
//   Claim C:  E[X^k | tau retained] <= k! [s^k] exp(mu s/(1-s beta)) (1-s beta)^(-2)
//                                    =  k! * sum_{j=0..k} (mu^j/j!) * C(k+1,j+1) * beta^(k-j)       (k = 0..8)
//             ... <= (k+1)! (B*/2)^k ,   and   max_tau E[X | tau retained] = B*  exactly,
// with X = |S(q)|, mu = C(q)/h(q), m(a) = h(st a) D(a)/h(q), L_m = max_{x in N_q} sum_{y on path(x), y != root} (1-rho(y)) m(y),
// beta = L_m/2, B* = mu + L_m.
// The (conditional) law of X is computed by my own generating-polynomial DP on the canonical tree and
// cross-checked on tiny trees against enumeration of all coin outcomes.
//
// usage: part2 <seed> <timeLimitSec> [capNodes=80] [capBrute=12]
#include "common.hpp"
#include "gen.hpp"
#include <chrono>

static const int KM = 8;
struct Tr { long n = 0, viol = 0, eq = 0; double worst = -1, worstStrict = -1; std::string info; };
static std::map<std::string, Tr> TR;
static int gPrinted = 0;
template <class F> static void track(const std::string& key, bool ok, double ratio, F infoFn, bool eq = false) {
  Tr& t = TR[key]; t.n++; if (eq) t.eq++; else if (ok && ratio > t.worstStrict) t.worstStrict = ratio;
  if (!ok) { t.viol++; if (t.viol <= 2 && gPrinted < 60) { gPrinted++; printf("VIOLATION %s ratio=%.9f\n%s\n", key.c_str(), ratio, infoFn().c_str()); fflush(stdout); } }
  if (ratio > t.worst) { t.worst = ratio; t.info = infoFn(); }
}
static void count(const std::string& key, bool ok) { Tr& t = TR[key]; t.n++; if (!ok) t.viol++; }
static std::string descInst(const Inst& I, const Ground& G, const std::vector<Rat>& h, const std::string& wn) {
  std::string r = "  family=" + I.family + " weights=" + wn + "\n  " + I.A.describe() + " width=" + std::to_string(I.A.width()) + "\n  " + I.M.describe() + "\n  C(q):";
  for (int q = 0; q < I.M.nq; q++) r += " " + std::to_string(q) + ":" + std::to_string(G.C[q]);
  r += "\n  h(q):"; for (int q = 0; q < I.M.nq; q++) r += " " + std::to_string(q) + ":" + h[q].str();
  return r;
}
static long binom(int n, int k) { if (k < 0 || k > n) return 0; long r = 1; for (int i = 1; i <= k; i++) r = r * (n - k + i) / i; return r; }

// weights: 0 exact, 1 perturbed (grid 1/16), 2 perturbed (mixed denominators); extras: 3 wild [1/16,16], 4 random-monotone
static const char* WN[] = {"exact", "perturbed", "perturbed", "extra:wild[1/16,16]", "extra:random-monotone"};
static std::vector<Rat> weights(Rng& rng, const Aut& M, const Ground& G, int mode) {
  if (mode == 3) return makeWeights(rng, M, G, 2);
  if (mode == 4) return makeWeights(rng, M, G, 3);
  std::vector<Rat> h0(M.nq), h(M.nq);
  static const int dens[] = {2, 3, 4, 5, 6, 7, 8, 16, 32};
  for (int q = 0; q < M.nq; q++) { Rat c(G.C[q]);
    if (mode == 0) h0[q] = c;
    else if (mode == 1) h0[q] = c * Rat(8 + rng.range(0, 16), 16);
    else { int d = dens[rng.range(0, 8)]; int lo = (d + 1) / 2, hi = 3 * d / 2; h0[q] = c * Rat(rng.range(lo, hi), d); } }
  h0[M.qI] = Rat(1);
  for (int l = 0; l <= M.n; l++) for (int q : M.byLevel[l]) { Rat m = h0[q]; for (auto& t : M.T) if (t.to == q) m = rmax(m, h[t.from]); h[q] = m; }
  return h;
}

static long nPairsAll = 0, nPairsD = 0, nQW = 0;

static void analyse(const Inst& I, const Ground& G, const std::vector<Rat>& h, const std::string& wn) {
  const Aut& M = I.M; int N = (int)G.nodes.size();
  std::vector<Rat> rho(N, Rat(1)); for (int x = 1; x < N; x++) rho[x] = h[G.nodes[G.nodes[x].parent].q] / h[G.nodes[x].q];
  for (int q = 0; q < M.nq; q++) { if (M.level[q] == 0) continue;
    nQW++; nPairsAll += N;
    std::vector<long> D = computeD(G, q); long Cq = G.C[q]; Rat mu = Rat(Cq) / h[q];
    // L_m
    std::vector<Rat> loss(N); Rat Lm(0);
    for (int x = 1; x < N; x++) if (D[x] > 0) { loss[x] = loss[G.nodes[x].parent] + (Rat(1) - rho[x]) * h[G.nodes[x].q] * Rat(D[x]) / h[q]; if (G.nodes[x].q == q) Lm = rmax(Lm, loss[x]); }
    Rat beta = Lm / Rat(2), Bs = mu + Lm;
    // bounds
    std::vector<Rat> bU(KM + 1), bC(KM + 1), bSH(KM + 1), mup(KM + 1), bep(KM + 1);
    mup[0] = bep[0] = Rat(1); for (int k = 1; k <= KM; k++) { mup[k] = mup[k - 1] * mu; bep[k] = bep[k - 1] * beta; }
    for (int k = 0; k <= KM; k++) {
      Rat u(0), c(0);
      for (int j = 1; j <= k; j++) u += mup[j] / rfact(j) * Rat(binom(k - 1, j - 1)) * bep[k - j];
      for (int j = 0; j <= k; j++) c += mup[j] / rfact(j) * Rat(binom(k + 1, j + 1)) * bep[k - j];
      bU[k] = rfact(k) * u; bC[k] = rfact(k) * c; bSH[k] = rfact(k + 1) * rpow(Bs / Rat(2), k);
    }
    auto qinfo = [&]() { return "  q=" + std::to_string(q) + " level=" + std::to_string(M.level[q]) + " C(q)=" + std::to_string(Cq) + " mu=" + mu.str() + " L_m=" + Lm.str() + " beta=" + beta.str() + " B*=" + Bs.str() + "\n" + descInst(I, G, h, wn); };
    for (int k = 0; k <= KM; k++) { bool ok = bC[k] <= bSH[k]; track("C2.k=" + std::to_string(k) + "|" + wn, ok, (bC[k] / bSH[k]).dbl(), qinfo, bC[k] == bSH[k]); }
    // DP: Gp[a] = PGF of #(retained N_q-nodes in the subtree of a) given a retained
    std::vector<Poly> Gp(N), Sib(N), Up(N);
    for (int a = N - 1; a >= 0; a--) { if (D[a] == 0) continue;
      if (G.nodes[a].q == q) { Gp[a] = Poly{Rat(0), Rat(1)}; continue; }
      std::vector<int> kids; for (int c : G.nodes[a].children) if (D[c] > 0) kids.push_back(c);
      int m = (int)kids.size(); std::vector<Poly> th(m), pre(m + 1), suf(m + 1);
      for (int i = 0; i < m; i++) th[i] = thin(Gp[kids[i]], rho[kids[i]]);
      pre[0] = Poly{Rat(1)}; for (int i = 0; i < m; i++) pre[i + 1] = pmul(pre[i], th[i]);
      suf[m] = Poly{Rat(1)}; for (int i = m - 1; i >= 0; i--) suf[i] = pmul(th[i], suf[i + 1]);
      Gp[a] = pre[m];
      for (int i = 0; i < m; i++) Sib[kids[i]] = pmul(pre[i], suf[i + 1]);   // product over the siblings of kids[i]
    }
    // conditioning on tau retained = all edges on path(tau) open: P_tau = Gp[tau] * prod_{y on path(tau), y != root} Sib[y]
    Up[0] = Poly{Rat(1)};
    Rat maxE1(-1);
    for (int tau = 0; tau < N; tau++) { if (D[tau] == 0) continue;
      nPairsD++;
      if (tau > 0) Up[tau] = pmul(Up[G.nodes[tau].parent], Sib[tau]);
      Poly P = pmul(Up[tau], Gp[tau]);
      std::vector<Rat> mom(KM + 1);
      for (size_t m = 0; m < P.size(); m++) { if (P[m].isZero()) continue; Rat pw(1); for (int k = 0; k <= KM; k++) { mom[k] += P[m] * pw; pw *= Rat((long)m); } }
      auto info = [&]() { std::string s = "  tau=(" + show(G.nodes[tau].t) + ", state " + std::to_string(G.nodes[tau].q) + ") moments:"; for (int k = 0; k <= KM; k++) s += " " + mom[k].str(); return s + "\n" + qinfo(); };
      { // self-check: mass 1 and E[X|tau] = sum_{x in N_q} h(st(x ^ tau))/h(q)
        std::vector<char> onPath(N, 0); for (int a = tau; a >= 0; a = G.nodes[a].parent) onPath[a] = 1;
        Rat m1; for (int x : G.nodesOfState[q]) { int a = x; while (!onPath[a]) a = G.nodes[a].parent; m1 += h[G.nodes[a].q] / h[q]; }
        bool ok = mom[0] == Rat(1) && mom[1] == m1; count("selfcheck DP (mass 1, first conditional moment formula)", ok); if (!ok) printf("DP SELF-CHECK FAILED\n%s\n", info().c_str()); }
      if (tau == 0) for (int k = 1; k <= KM; k++) { bool ok = mom[k] <= bU[k]; track("U.k=" + std::to_string(k) + "|" + wn, ok, (mom[k] / bU[k]).dbl(), info, mom[k] == bU[k]); }
      for (int k = 0; k <= KM; k++) { bool ok = mom[k] <= bC[k]; track("C1.k=" + std::to_string(k) + "|" + wn, ok, (mom[k] / bC[k]).dbl(), info, mom[k] == bC[k]); }
      maxE1 = rmax(maxE1, mom[1]);
    }
    { bool ok = maxE1 == Bs; track("Bstar: max_tau E[X|tau] == B*|" + wn, ok, (maxE1 / Bs).dbl(), qinfo, ok); }
  }
}

// brute force over all coin outcomes: conditional law of |S(q)| given tau retained, versus the DP of analyse() (recomputed here)
static void brute(const Inst& I, const Ground& G, const std::vector<Rat>& h) {
  const Aut& M = I.M; int N = (int)G.nodes.size();
  std::vector<Rat> rho(N, Rat(1)); for (int x = 1; x < N; x++) rho[x] = h[G.nodes[G.nodes[x].parent].q] / h[G.nodes[x].q];
  // acc[tau][q][m]
  std::vector<std::vector<std::vector<Rat>>> acc(N, std::vector<std::vector<Rat>>(M.nq)); std::vector<Rat> prOpen(N);
  for (int t = 0; t < N; t++) for (int q = 0; q < M.nq; q++) acc[t][q].assign(G.C[q] + 1, Rat(0));
  std::vector<int> open(N), cnt(M.nq);
  for (unsigned long mask = 0; mask < (1ul << (N - 1)); mask++) {
    Rat pr(1); bool zero = false;
    for (int x = 1; x < N; x++) { bool c = mask >> (x - 1) & 1; Rat f = c ? rho[x] : Rat(1) - rho[x]; if (f.isZero()) { zero = true; break; } pr *= f; }
    if (zero) continue;
    open[0] = 1; std::fill(cnt.begin(), cnt.end(), 0); cnt[M.qI] = 1;
    for (int x = 1; x < N; x++) { open[x] = open[G.nodes[x].parent] && (mask >> (x - 1) & 1); if (open[x]) cnt[G.nodes[x].q]++; }
    for (int t = 0; t < N; t++) if (open[t]) { prOpen[t] += pr; for (int q = 0; q < M.nq; q++) acc[t][q][cnt[q]] += pr; }
  }
  bool ok = true;
  for (int q = 0; q < M.nq; q++) { if (M.level[q] == 0) continue;
    std::vector<long> D = computeD(G, q);
    std::vector<Poly> Gp(N), Sib(N), Up(N);
    for (int a = N - 1; a >= 0; a--) { if (D[a] == 0) continue;
      if (G.nodes[a].q == q) { Gp[a] = Poly{Rat(0), Rat(1)}; continue; }
      std::vector<int> kids; for (int c : G.nodes[a].children) if (D[c] > 0) kids.push_back(c);
      int m = (int)kids.size(); std::vector<Poly> th(m), pre(m + 1), suf(m + 1);
      for (int i = 0; i < m; i++) th[i] = thin(Gp[kids[i]], rho[kids[i]]);
      pre[0] = Poly{Rat(1)}; for (int i = 0; i < m; i++) pre[i + 1] = pmul(pre[i], th[i]);
      suf[m] = Poly{Rat(1)}; for (int i = m - 1; i >= 0; i--) suf[i] = pmul(th[i], suf[i + 1]);
      Gp[a] = pre[m]; for (int i = 0; i < m; i++) Sib[kids[i]] = pmul(pre[i], suf[i + 1]); }
    Up[0] = Poly{Rat(1)};
    for (int tau = 0; tau < N; tau++) { if (D[tau] == 0) continue;
      if (tau > 0) Up[tau] = pmul(Up[G.nodes[tau].parent], Sib[tau]);
      Poly P = pmul(Up[tau], Gp[tau]);
      for (long m = 0; m <= G.C[q]; m++) { Rat dp = m < (long)P.size() ? P[m] : Rat(0); if (dp * prOpen[tau] != acc[tau][q][m]) ok = false; } }
    // tau with D(tau,q) = 0: same conditional law as the deepest ancestor with D > 0
    for (int tau = 0; tau < N; tau++) { if (D[tau] > 0) continue; int a = tau; while (D[a] == 0) a = G.nodes[a].parent;
      for (long m = 0; m <= G.C[q]; m++) if (acc[tau][q][m] * prOpen[a] != acc[a][q][m] * prOpen[tau]) ok = false; }
  }
  for (int t = 0; t < N; t++) if (prOpen[t] != Rat(1) / h[G.nodes[t].q]) ok = false;
  count("BRUTE: DP conditional laws == enumeration of all coin outcomes (incl. reduction for D(tau,q)=0, Pr[x in R]=1/h)", ok);
  if (!ok) printf("BRUTE MISMATCH\n%s\n", descInst(I, G, h, "?").c_str());
}

int main(int argc, char** argv) {
  uint64_t seed = argc > 1 ? strtoull(argv[1], 0, 10) : 1; double limit = argc > 2 ? atof(argv[2]) : 60;
  int capN = argc > 3 ? atoi(argv[3]) : 80, capBrute = argc > 4 ? atoi(argv[4]) : 12;
  Rng rng(seed * 7919 + 17); auto t0 = std::chrono::steady_clock::now();
  auto elapsed = [&]() { return std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count(); };
  long nInst = 0, nW = 0, nBrute = 0; std::map<std::string, long> fam;
  auto process = [&](Inst& I) {
    Ground G; buildGround(I.A, I.M, G); int N = (int)G.nodes.size(); if (N > capN || N < 2) return;
    nInst++; fam[I.family]++;
    static const int modes[] = {0, 1, 1, 2, 2, 2, 3, 4};
    for (int mi = 0; mi < 8; mi++) { std::vector<Rat> h = weights(rng, I.M, G, modes[mi]);
      if (!validWeights(I.M, h)) { printf("INTERNAL: invalid weights\n"); continue; }
      analyse(I, G, h, WN[modes[mi]]); nW++;
      if (N <= capBrute && (mi == 0 || mi == 1 || mi == 3 || mi == 6)) { brute(I, G, h); nBrute++; } }
  };
  if (seed == 1) {   // structured families (deterministic list) only in the seed-1 run
    for (int k = 2; k <= 3; k++) for (unsigned m = 0; m < (1u << (k * (k - 1) / 2)); m++) for (int n = 1; n <= (k == 2 ? 6 : 4); n++) {
      Inst I; genAllWords(Alpha::fromMask(k, m), n, I, nullptr, "all-words(one state/level)"); process(I);
      Inst J; genAllWords(Alpha::fromMask(k, m), n, J, &rng, "all-words(one state/level)"); process(J); }
    for (unsigned m = 0; m < 64; m++) for (int n = 1; n <= 3; n++) { Inst I; genAllWords(Alpha::fromMask(4, m), n, I, (m & 1) ? &rng : nullptr, "all-words(one state/level)"); process(I); }
    for (int n = 1; n <= 4; n++) { Inst I; genAllWords(lbAlpha(2), n, I, nullptr, "binary-product w=2"); process(I); }
    for (int n = 1; n <= 3; n++) { Inst I; genAllWords(lbAlpha(3), n, I, nullptr, "binary-product w=3"); process(I); }
    printf("structured done at %.1fs: instances=%ld\n", elapsed(), nInst); fflush(stdout);
  }
  static const int fams[] = {0, 0, 0, 1, 1, 2, 2, 5}; long it = 0;
  while (elapsed() < limit) { Inst I; if (!genRandom(rng, I, fams[it++ % 8])) continue; process(I); }
  printf("SEED %llu: instances=%ld (2..%d nodes), (instance,weights)=%ld, (q,weights) cases=%ld, (tau,q,weights) with D>0=%ld, all (tau,q,weights)=%ld, brute cross-checks=%ld, time=%.1fs\n",
         (unsigned long long)seed, nInst, capN, nW, nQW, nPairsD, nPairsAll, nBrute, elapsed());
  printf("RUN\t%ld\t%ld\t%ld\t%ld\t%ld\t%ld\n", nInst, nW, nQW, nPairsD, nPairsAll, nBrute);
  for (auto& kv : fam) printf("FAM\t%s\t%ld\n", kv.first.c_str(), kv.second);
  // columns: key, #cases, #violations, max ratio, #cases with exact equality, max ratio among the strict (non-equality) cases
  for (auto& kv : TR) printf("STAT\t%s\t%ld\t%ld\t%.12f\t%ld\t%.12f\n", kv.first.c_str(), kv.second.n, kv.second.viol, kv.second.worst, kv.second.eq, kv.second.worstStrict);
  printf("\n==== worst cases ====\n");
  for (auto& kv : TR) if (kv.second.worst >= 0 && (kv.first.find("k=2|") != std::string::npos || kv.first.find("k=8|") != std::string::npos || kv.second.viol > 0)) printf("WORST %s : ratio=%.12f\n%s\n\n", kv.first.c_str(), kv.second.worst, kv.second.info.c_str());
  return 0;
}
