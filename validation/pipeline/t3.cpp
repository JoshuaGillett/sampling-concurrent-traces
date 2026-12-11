// t3.cpp -- T3 (+ sampler half of T4): end to end  counter(eps=1/2) -> weights -> sampler.
// usage: t3 list | t3 <instanceIdx> [targetSuccesses=200000] [timeCapPerCapSec=240] [dpBudget=6e10] [samplerSeedOffset=0]
// STATISTICAL test (sample sizes are printed).  The per-trace predictions (1-a_t)/(M h(qF)) for tiny caps
// are computed by a truncated bivariate generating-polynomial DP on the canonical tree in double precision
// (exact up to rounding ~1e-12; the comparison with samples is statistical anyway).
// Seeds: counter mt19937_64(424242 + 1000*idx); sampler mt19937_64(99991*idx + 31*M + 5 + 1000003*samplerSeedOffset).
#include "pipe.hpp"

// ---- truncated bivariate polynomials: y marks child tests, z marks |S(qF)|; indices saturate at YC / ZC
static int YC, ZC;
struct P2 { int ny = 1, nz = 1; std::vector<double> c{1.0}; };
static P2 mono(int dy, int dz) { P2 r; r.ny = std::min(dy, YC) + 1; r.nz = std::min(dz, ZC) + 1; r.c.assign((size_t)r.ny * r.nz, 0.0); r.c.back() = 1.0; return r; }
static P2 mul(const P2& a, const P2& b) {
  P2 r; r.ny = std::min(a.ny + b.ny - 1, YC + 1); r.nz = std::min(a.nz + b.nz - 1, ZC + 1); r.c.assign((size_t)r.ny * r.nz, 0.0);
  for (int ya = 0; ya < a.ny; ya++) for (int za = 0; za < a.nz; za++) { double v = a.c[(size_t)ya * a.nz + za]; if (v == 0) continue;
    for (int yb = 0; yb < b.ny; yb++) { int y = std::min(ya + yb, YC); const double* bp = &b.c[(size_t)yb * b.nz]; double* rp = &r.c[(size_t)y * r.nz];
      for (int zb = 0; zb < b.nz; zb++) { double w = bp[zb]; if (w == 0) continue; rp[std::min(za + zb, ZC)] += v * w; } } }
  return r;
}
static P2 thin2(const P2& g, double rho) { P2 r = g; for (auto& x : r.c) x *= rho; r.c[0] += 1 - rho; return r; }
// a_t = Pr[abort | t in S(qF)] for every terminal trace t (index = position in G.nodesOfState[qF]); false if too expensive
static bool abortProbs(const Ground& G, const Aut& M, const std::vector<double>& h, long Mcap, std::vector<double>& a, double budget = 6e10) {
  int N = (int)G.nodes.size(), qF = M.qF; YC = (int)(M.T.size() * Mcap) + 1; ZC = (int)Mcap + 1;
  std::vector<int> outdeg(M.nq, 0); for (auto& t : M.T) outdeg[t.from]++;
  int internal = 0; for (int x = 0; x < N; x++) if (!G.nodes[x].children.empty()) internal++;
  double est = 0.25 * 3.0 * internal * std::pow((double)(YC + 1) * (ZC + 1), 2); if (est > budget) return false;
  std::vector<long> D = computeD(G, qF);
  std::vector<P2> Gp(N), Sib(N), Up(N);
  auto rho = [&](int x) { return h[G.nodes[G.nodes[x].parent].q] / h[G.nodes[x].q]; };
  for (int x = N - 1; x >= 0; x--) {
    const std::vector<int>& kids = G.nodes[x].children; int m = (int)kids.size();
    P2 own = mono(outdeg[G.nodes[x].q], G.nodes[x].q == qF ? 1 : 0);
    if (m == 0) { Gp[x] = own; continue; }
    std::vector<P2> th(m), pre(m + 1), suf(m + 1);
    for (int i = 0; i < m; i++) { th[i] = thin2(Gp[kids[i]], rho(kids[i])); Gp[kids[i]] = P2(); }
    for (int i = 0; i < m; i++) pre[i + 1] = mul(pre[i], th[i]);
    for (int i = m - 1; i >= 0; i--) suf[i] = mul(th[i], suf[i + 1]);
    Gp[x] = mul(own, pre[m]);
    for (int i = 0; i < m; i++) if (D[kids[i]] > 0) Sib[kids[i]] = mul(own, mul(pre[i], suf[i + 1]));   // own factor of the parent included
  }
  a.assign(G.nodesOfState[qF].size(), 0.0); std::map<int, int> pos; for (size_t i = 0; i < G.nodesOfState[qF].size(); i++) pos[G.nodesOfState[qF][i]] = (int)i;
  for (int x = 1; x < N; x++) { if (D[x] == 0) continue;
    Up[x] = mul(Up[G.nodes[x].parent], Sib[x]); Sib[x] = P2();
    if (G.nodes[x].q == qF) { P2 P = mul(Up[x], mono(0, 1)); double ok = 0;
      for (int y = 0; y < P.ny; y++) for (int z = 0; z < P.nz; z++) if (y < YC && z < ZC) ok += P.c[(size_t)y * P.nz + z];
      a[pos[x]] = 1.0 - ok; Up[x] = P2(); } }
  return true;
}
static double chi2p(double chi2, double df) {   // Wilson-Hilferty approximation of the upper tail
  if (df <= 0) return 1; double z = (std::cbrt(chi2 / df) - (1 - 2.0 / (9 * df))) / std::sqrt(2.0 / (9 * df)); return 0.5 * std::erfc(z / std::sqrt(2.0));
}

int main(int argc, char** argv) {
  std::vector<NamedInst> insts = t3Instances();
  if (argc < 2 || std::string(argv[1]) == "list") {
    printf("idx\tname\tk\tI\twidth\tn\t|Q|\t|T|\tC(qF)\t|L(qF)|\ttreeNodes\tK(n)\n");
    for (size_t i = 0; i < insts.size(); i++) { const Inst& I = insts[i].I; Ground G; buildGround(I.A, I.M, G);
      printf("%zu\t%s\t%d\t%s\t%d\t%d\t%d\t%zu\t%ld\t%zu\t%zu\t%ld\n", i, insts[i].name.c_str(), I.A.k, indStr(I.A).c_str(), I.A.width(), I.M.n, I.M.nq, I.M.T.size(), G.C[I.M.qF], G.L[I.M.qF].size(), G.nodes.size(), factorizationNumber(I.A, I.M.n)); }
    return 0;
  }
  int idx = atoi(argv[1]); long target = argc > 2 ? atol(argv[2]) : 200000; double tcap = argc > 3 ? atof(argv[3]) : 240; double dpBudget = argc > 4 ? atof(argv[4]) : 6e10; uint64_t seedOff = argc > 5 ? strtoull(argv[5], 0, 10) : 0;
  const Inst& I = insts[idx].I; const Aut& M = I.M; const Alpha& A = I.A; int qF = M.qF;
  Ground G; buildGround(A, M, G); Oracle O(A, M); long C = G.C[qF];
  long K = factorizationNumber(A, M.n); const double eps = 0.5, delta = 0.1;
  long bT = betaThm(eps, K, M.n); int gT = gammaThm(M.nq, delta);
  std::mt19937_64 crng(424242ULL + 1000ULL * idx); long ctests = 0;
  std::vector<double> h = counter(O, bT, gT, crng, &ctests);
  bool acc = true; double maxErr = 0; for (int q = 0; q < M.nq; q++) { double e = std::fabs(h[q] / G.C[q] - 1); maxErr = std::max(maxErr, e); if (e > eps) acc = false; }
  long sumT = 0; for (int i = 1; i <= M.n; i++) for (auto& t : M.T) if (M.level[t.to] <= i) sumT++;
  double hF = h[qF]; double Bbar = 2 + 3.0 * K * std::min((double)M.n, std::log(hF)); long Mthm = (long)std::ceil(2 * Bbar * std::log(16 / delta));
  double expTests = 0; for (auto& t : M.T) expTests += (double)G.C[t.from] / h[t.from];   // exact E[#child tests] of an uncapped attempt
  printf("T3H\t%d\t%s\tn=%d\t|Q|=%d\t|T|=%zu\tK=%ld\tC(qF)=%ld\th(qF)=%.4f\tvalid=%d\teps-accurate=%d\tmaxRelErr=%.4f\tbeta=%ld\tgamma=%d\tcounterTests=%ld\tcounterBound=%.0f\tratio=%.4f\tBbar=%.2f\tMthm=%ld\n",
         idx, insts[idx].name.c_str(), M.n, M.nq, M.T.size(), K, C, hF, (int)validD(M, h), (int)acc, maxErr, bT, gT, ctests, (double)bT * gT * sumT / (1 - eps), ctests / ((double)bT * gT * sumT / (1 - eps)), Bbar, Mthm);
  fflush(stdout);
  std::map<int, int> pos; for (size_t i = 0; i < G.nodesOfState[qF].size(); i++) pos[G.nodesOfState[qF][i]] = (int)i;
  std::vector<long> caps{Mthm, 1, 2, 4, 8};
  std::vector<std::vector<int>> S(M.nq);
  for (long Mc : caps) {
    std::mt19937_64 rng(99991ULL * idx + 31ULL * Mc + 5 + 1000003ULL * seedOff); AttemptStats st; long r = (long)std::ceil(2 * Mc * std::log(2 / delta));
    std::vector<long> cnt; long calls = 0, bot = 0; double t0 = nowSec();
    while (st.success < target && ((calls & 1023) || nowSec() - t0 < tcap)) { calls++; int x = sample(O, h, Mc, r, rng, S, st); if (x < 0) { bot++; continue; } if ((int)cnt.size() <= x) cnt.resize(x + 1, 0); cnt[x]++; }
    // map output words to terminal traces (ground truth); sanity: outputs are words of L(qF), distinct ids are distinct traces
    std::vector<long> obs(C, 0); bool sane = true; std::vector<char> used(C, 0);
    for (size_t x = 0; x < cnt.size(); x++) if (cnt[x] > 0) { const Word& w = O.words[qF][x]; if (!G.L[qF].count(w)) { sane = false; continue; }
      int p = pos[G.nodeOf[qF].at(lexnf(A, w))]; if (used[p]) sane = false; used[p] = 1; obs[p] += cnt[x]; }
    double N = (double)st.success, tv = 0, chi = 0; long seen = 0;
    for (long t = 0; t < C; t++) { tv += std::fabs(obs[t] / N - 1.0 / C); double e = N / C; chi += (obs[t] - e) * (obs[t] - e) / e; if (obs[t] > 0) seen++; }
    tv /= 2; double pUni = chi2p(chi, (double)C - 1);
    double emp = N / (double)st.attempts, pred0 = (double)C / ((double)Mc * hF);
    // prediction with a_t
    std::vector<double> a; bool have = (Mc <= 8) && abortProbs(G, M, h, Mc, a, dpBudget);
    double predS = pred0, tvPred = 0, chiPred = -1, pPred = -1, amax = 0, amean = 0, zS = 0;
    if (have) { predS = 0; for (long t = 0; t < C; t++) { predS += (1 - a[t]) / (Mc * hF); amax = std::max(amax, a[t]); amean += a[t] / C; }
      chiPred = 0; int dfp = -1; for (long t = 0; t < C; t++) { double ct = (1 - a[t]) / (Mc * hF) / predS; tvPred += std::fabs(ct - 1.0 / C) / 2; double e = N * ct; if (e > 0) { chiPred += (obs[t] - e) * (obs[t] - e) / e; dfp++; } else if (obs[t] > 0) chiPred = 1e300; }
      pPred = chi2p(chiPred, dfp); }
    zS = (emp - predS) / std::sqrt(predS * (1 - predS) / (double)st.attempts);
    printf("T3\t%d\t%s\t%ld\t%ld\t%s\t%ld\t%.0f\t%ld\t%ld\t%.6f\t%.6f\t%.2f\t%ld\t%.4g\t%.6g\t%.6g\t%.4f\t%.3f\t%s\t%.4f\t%.4f\t%.6f\t%.2f\t%.4g\t%.6f\t%.3f\t%.3f\t%.3f\t%ld\t%ld\t%ld\t%s\t%.1f\n",
           idx, insts[idx].name.c_str(), C, Mc, Mc == Mthm ? "thm" : "tiny", (long)N, (double)st.attempts, st.aborts, seen,
           tv, std::sqrt((C - 1) / (2 * 3.14159265358979323846 * N)), chi, C - 1, pUni,
           emp, predS, emp / predS, zS, have ? "exact-a_t" : "a=0",
           amean, amax, tvPred, chiPred, pPred,
           (double)st.aborts / (double)st.attempts, (double)st.tests / (double)st.attempts, expTests, (double)M.T.size() / (1 - eps),
           calls, bot, r, sane ? "OK" : "FAIL", nowSec() - t0);
    fflush(stdout);
  }
  return 0;
}
