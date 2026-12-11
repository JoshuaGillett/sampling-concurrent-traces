// main_check.cpp -- F2, F3 (+ algorithmic child test), S1, A1, A2, SH, A3 on random and
// structured instances, by exact computation (GMP rationals).
//
// usage: main_check <seed> <timeLimitSec> [capDP=80] [capA3=45] [capBrute=13] [familyFilter=-1] [kmax=4] [nmax=6]
// Output: human-readable log of violations + machine-readable "STAT" lines (merged by merge_stats.pl).
#include "common.hpp"
#include "gen.hpp"
#include <chrono>
#include <tuple>


// ------------------------------------------------------------------ trackers
struct Tracker { long n = 0, viol = 0, undec = 0; double worst = -1; std::string info; };
static std::map<std::string, Tracker> TR;
static int gPrinted = 0;
template <class F> static void track(const std::string& key, bool ok, double ratio, F infoFn, bool undecided = false) {
  Tracker& t = TR[key]; t.n++;
  if (undecided) t.undec++;
  if (!ok && !undecided) { t.viol++; if (t.viol <= 3 && gPrinted < 400) { gPrinted++; printf("VIOLATION %s ratio=%.6f\n%s\n", key.c_str(), ratio, infoFn().c_str()); fflush(stdout); } }
  if (ratio > t.worst) { t.worst = ratio; t.info = infoFn(); }
}
static void count(const std::string& key, bool ok) { Tracker& t = TR[key]; t.n++; if (!ok) t.viol++; }

static std::string descWeights(const Aut& M, const Ground& G, const std::vector<Rat>& h) {
  std::string r = "  C(q):"; for (int q = 0; q < M.nq; q++) r += " " + std::to_string(q) + ":" + std::to_string(G.C[q]);
  r += "\n  h(q):"; for (int q = 0; q < M.nq; q++) r += " " + std::to_string(q) + ":" + h[q].str();
  return r;
}
static std::string descInst(const Inst& I, const Ground& G, const std::vector<Rat>& h, const std::string& wname) {
  return "  family=" + I.family + " weights=" + wname + "\n  " + I.A.describe() + " ω=" + std::to_string(I.A.width()) + "\n  " + I.M.describe() + "\n" + descWeights(I.M, G, h);
}

// ------------------------------------------------------------------ K tables (factorization numbers) per alphabet
struct KTab { std::vector<std::vector<long>> K; };   // K[len][j]
static std::map<std::pair<int, unsigned>, KTab> KCACHE;
static unsigned maskOf(const Alpha& A) { unsigned m = 0; int bit = 0; for (int a = 0; a < A.k; a++) for (int b = a + 1; b < A.k; b++, bit++) if (A.ind[a][b]) m |= 1u << bit; return m; }
static const KTab& ktab(const Alpha& A, int maxLen) {
  auto key = std::make_pair(A.k * 100 + maxLen, maskOf(A));
  auto it = KCACHE.find(key); if (it != KCACHE.end()) return it->second;
  KTab T; T.K.assign(maxLen + 1, std::vector<long>(maxLen + 1, 0));
  // enumerate ALL words (not relying on the normal-form DFS), take prefix counts of each
  for (int len = 0; len <= maxLen; len++) { long total = 1; for (int i = 0; i < len; i++) total *= A.k;
    for (long code = 0; code < total; code++) { Word w(len, 0); long c = code; for (int i = 0; i < len; i++) { w[i] = (char)(c % A.k); c /= A.k; }
      if (lexnf(A, w) != w) continue;
      std::vector<long> pc = prefixCounts(A, w); for (int j = 0; j <= len; j++) T.K[len][j] = std::max(T.K[len][j], pc[j]); } }
  return KCACHE[key] = T;
}

// ------------------------------------------------------------------ structural checks: F2, F3, child test, S1
static void structural(const Inst& I, const Ground& G) {
  const Aut& M = I.M; const Alpha& A = I.A;
  std::vector<Rat> hC(M.nq); for (int q = 0; q < M.nq; q++) hC[q] = Rat(G.C[q]);
  auto info = [&]() { return descInst(I, G, hC, "n/a"); };
  // F3 (flags set while building literally from the definition)
  { Tracker& t = TR["F3.parent-well-defined(one class), tree, can(x) in t∩L(q)"]; t.n += G.f3_checks; if (!G.f3_ok) { t.viol++; printf("VIOLATION F3: %s\n%s\n", G.f3_msg.c_str(), info().c_str()); } }
  // F2
  for (auto& t : M.T) { bool ok = G.C[t.from] <= G.C[t.to]; track("F2.C(q')<=C(q)", ok, (double)G.C[t.from] / (double)G.C[t.to], info); }
  // child test: for node x'=(t',q') and τ=(q',s,q): alg = "no τ''≺τ into q has w''∈L(q'') with w''s'' ~ can(x')s"
  for (size_t xi = 0; xi < G.nodes.size(); xi++) { const Node& x = G.nodes[xi];
    for (size_t ti = 0; ti < M.T.size(); ti++) { const Trans& tr = M.T[ti]; if (tr.from != x.q) continue;
      Word cand = lexnf(A, x.can + (char)tr.s);
      bool earlier = false;
      for (size_t tj = 0; tj < ti && !earlier; tj++) if (M.T[tj].to == tr.to && G.transImg[tj].count(cand)) earlier = true;
      bool alg = !earlier;
      // truth from the tree built from the definition
      auto it = G.nodeOf[tr.to].find(cand); bool truth = false;
      if (it == G.nodeOf[tr.to].end()) { count("F3.child-test agrees with definition", false); printf("VIOLATION childtest: candidate not a node\n%s\n", info().c_str()); continue; }
      const Node& y = G.nodes[it->second]; truth = (y.ctrans == (int)ti);
      bool ok = (alg == truth) && (!truth || y.parent == (int)xi);
      count("F3.child-test agrees with definition", ok);
      if (!ok) { printf("VIOLATION childtest node=(%s,%d) trans#%zu\n%s\n", show(x.t).c_str(), x.q, ti, info().c_str()); }
    } }
  // S1
  const KTab& KT = ktab(A, M.n);
  for (int q = 0; q < M.nq; q++) {
    int l = M.level[q]; std::vector<long> D = computeD(G, q);
    std::vector<long> Kq(l + 1, 0), Sq(l + 1, 0);
    for (int x : G.nodesOfState[q]) { std::vector<long> pc = prefixCounts(A, G.nodes[x].t); for (int j = 0; j <= l; j++) { Kq[j] = std::max(Kq[j], pc[j]); Sq[j] += pc[j]; } }
    for (size_t a = 0; a < G.nodes.size(); a++) if (D[a] > 0) { int j = G.nodes[a].depth; long lhs = G.C[G.nodes[a].q] * D[a];
      auto inf = [&]() { return "  node a=(" + show(G.nodes[a].t) + "," + std::to_string(G.nodes[a].q) + ") q=" + std::to_string(q) + " D=" + std::to_string(D[a]) + " C(st a)=" + std::to_string(G.C[G.nodes[a].q]) + " C(q)=" + std::to_string(G.C[q]) + " Kfull=" + std::to_string(KT.K[l][j]) + " Kq=" + std::to_string(Kq[j]) + "\n" + info(); };
      track("S1.full  C(st a)D(a,q) <= K_{j,l}(all traces) C(q)", lhs <= KT.K[l][j] * G.C[q], (double)lhs / (double)(KT.K[l][j] * G.C[q]), inf);
      track("S1.q     C(st a)D(a,q) <= max_{t in T(q)} #pref_j(t) C(q)", lhs <= Kq[j] * G.C[q], (double)lhs / (double)(Kq[j] * G.C[q]), inf);
      track("S1.sum   C(st a)D(a,q) <= sum_{t in T(q)} #pref_j(t)", lhs <= Sq[j], (double)lhs / (double)Sq[j], inf);
    }
  }
}

// ------------------------------------------------------------------ quantities for a target state q
struct QInfo { std::vector<long> D; std::vector<Rat> rho; Rat mu, Lambda, L, B; };
static void qinfo(const Ground& G, const std::vector<Rat>& h, int q, QInfo& Z) {
  size_t N = G.nodes.size(); Z.D = computeD(G, q); Z.rho.assign(N, Rat(1));
  for (size_t x = 1; x < N; x++) Z.rho[x] = h[G.nodes[G.nodes[x].parent].q] / h[G.nodes[x].q];
  Z.mu = Rat(G.C[q]) / h[q];
  Z.Lambda = Rat(1);
  for (size_t a = 0; a < N; a++) Z.Lambda = rmax(Z.Lambda, h[G.nodes[a].q] * Rat(Z.D[a]) / h[q]);
  std::vector<Rat> loss(N); Z.L = Rat(0);
  for (size_t x = 1; x < N; x++) { loss[x] = loss[G.nodes[x].parent]; if (Z.D[x] > 0) loss[x] += Rat(1) - Z.rho[x]; Z.L = rmax(Z.L, loss[x]); }
  Z.B = Z.mu + Z.Lambda * Z.L;
}
// conditional PGFs of |S(q)| given tau in R, for all tau with D(tau,q)>0 (others: empty poly)
static std::vector<Poly> condPolys(const Ground& G, int q, const QInfo& Z) {
  size_t N = G.nodes.size(); std::vector<Poly> Gp(N), U(N), P(N);
  for (int x = (int)N - 1; x >= 0; x--) { if (Z.D[x] == 0) continue;
    if (G.nodes[x].q == q) { Gp[x] = Poly{Rat(0), Rat(1)}; continue; }
    Poly p{Rat(1)}; for (int c : G.nodes[x].children) if (Z.D[c] > 0) p = pmul(p, thin(Gp[c], Z.rho[c])); Gp[x] = p; }
  U[0] = Poly{Rat(1)};
  for (size_t x = 0; x < N; x++) { if (Z.D[x] == 0 || G.nodes[x].q == q) continue;
    std::vector<int> kids; for (int c : G.nodes[x].children) if (Z.D[c] > 0) kids.push_back(c);
    int m = (int)kids.size(); std::vector<Poly> th(m), suf(m + 1); for (int i = 0; i < m; i++) th[i] = thin(Gp[kids[i]], Z.rho[kids[i]]);
    suf[m] = Poly{Rat(1)}; for (int i = m - 1; i >= 0; i--) suf[i] = pmul(th[i], suf[i + 1]);
    Poly pre = U[x]; for (int i = 0; i < m; i++) { U[kids[i]] = pmul(pre, suf[i + 1]); pre = pmul(pre, th[i]); } }
  for (size_t x = 0; x < N; x++) if (Z.D[x] > 0) P[x] = pmul(U[x], Gp[x]);
  return P;
}
// conditional PGFs of |R| given tau in R, all tau
static std::vector<Poly> condTotPolys(const Ground& G, const std::vector<Rat>& rho) {
  size_t N = G.nodes.size(); std::vector<Poly> Tp(N), U(N), P(N); Poly z{Rat(0), Rat(1)};
  for (int x = (int)N - 1; x >= 0; x--) { Poly p = z; for (int c : G.nodes[x].children) p = pmul(p, thin(Tp[c], rho[c])); Tp[x] = p; }
  U[0] = Poly{Rat(1)};
  for (size_t x = 0; x < N; x++) {
    const std::vector<int>& kids = G.nodes[x].children; int m = (int)kids.size();
    std::vector<Poly> th(m), suf(m + 1); for (int i = 0; i < m; i++) th[i] = thin(Tp[kids[i]], rho[kids[i]]);
    suf[m] = Poly{Rat(1)}; for (int i = m - 1; i >= 0; i--) suf[i] = pmul(th[i], suf[i + 1]);
    Poly pre = pmul(U[x], z); for (int i = 0; i < m; i++) { U[kids[i]] = pmul(pre, suf[i + 1]); pre = pmul(pre, th[i]); } }
  for (size_t x = 0; x < N; x++) P[x] = pmul(U[x], Tp[x]);
  return P;
}
static Rat polySum(const Poly& p) { Rat s; for (auto& c : p) s += c; return s; }

// ------------------------------------------------------------------ A1, A2, SH, A3 for one weighting
#ifndef KMAX_DEF
#define KMAX_DEF 6      // highest moment order checked; compile with -DKMAX_DEF=12 for the high-moment run
#endif
static const int KMAX = KMAX_DEF;
static void analyse(const Inst& I, const Ground& G, const std::vector<Rat>& h, int wmode, bool doA3) {
  const Aut& M = I.M; size_t N = G.nodes.size(); std::string wn = WNAME[wmode];
  Rat Bmax(0); std::vector<Rat> rhoAll;
  for (int q = 0; q < M.nq; q++) {
    QInfo Z; qinfo(G, h, q, Z); Bmax = rmax(Bmax, Z.B); if (q == 0) rhoAll = Z.rho;
    int l = M.level[q];
    // sanity of LOG remarks: L <= level(q)
    count("L<=level(q)", Z.L <= Rat(l));
    { const KTab& KT = ktab(I.A, M.n); long K = 1; for (int j = 0; j <= l; j++) K = std::max(K, KT.K[l][j]);
      auto infL = [&]() { return "  q=" + std::to_string(q) + " Lambda=" + Z.Lambda.str() + " K=" + std::to_string(K) + "\n" + descInst(I, G, h, wn); };
      if (wmode == 0) track("S1.cor0  Lambda <= K (exact weights)", Z.Lambda <= Rat(K), (Z.Lambda / Rat(K)).dbl(), infL);
      if (wmode == 1 || wmode == 7) {   // eps = 1/2
        count("PRE.mono  max-over-ancestors of (1±1/2)-accurate values stays in [C/2, 3C/2]", h[q] >= Rat(G.C[q], 2) && h[q] <= Rat(3 * G.C[q], 2));
        track("S1.cor   Lambda <= K(1+eps)/(1-eps) = 3K (eps=1/2)", Z.Lambda <= Rat(3 * K), (Z.Lambda / Rat(3 * K)).dbl(), infL); } }
    { // L <= ln(max_q h): exp(L) <= hmax, rigorous
      Rat hmax(1); for (int p = 0; p < M.nq; p++) hmax = rmax(hmax, h[p]);
      if (Z.L.isZero()) count("L<=ln(max h)", true);
      else { int c = cmp_p_exp_le(Rat(1), Z.L, hmax); Tracker& t = TR["L<=ln(max h)"]; t.n++; if (c < 0) t.viol++; if (c == 0) t.undec++; } }
    std::vector<Poly> P = condPolys(G, q, Z);
    // precompute exp enclosures for the tail
    long Cq = G.C[q];
    std::vector<Rat> expHi(Cq + 1), expLo(Cq + 1), exp2Hi(Cq + 1), exp2Lo(Cq + 1); std::vector<char> have(Cq + 1, 0), have2(Cq + 1, 0);
    Rat scale; mpz_set_ui(mpq_numref(scale.v), 1); mpz_mul_2exp(mpq_denref(scale.v), mpq_denref(scale.v), EXP_P); mpq_canonicalize(scale.v);
    auto getExp = [&](long m) { if (!have[m]) { ExpEncl e; exp_enclosure(Rat(m) / (Rat(2) * Z.B), e); mpq_set_z(expHi[m].v, e.hi); mpq_set_z(expLo[m].v, e.lo); expHi[m] *= scale; expLo[m] *= scale; have[m] = 1; } };
    auto getExp2 = [&](long m) { if (!have2[m]) { ExpEncl e; exp_enclosure(Rat(m) / Z.B - Rat(1), e); mpq_set_z(exp2Hi[m].v, e.hi); mpq_set_z(exp2Lo[m].v, e.lo); exp2Hi[m] *= scale; exp2Lo[m] *= scale; have2[m] = 1; } };
    std::vector<Rat> kfB(KMAX + 1), shB(KMAX + 1), unc(KMAX + 1);
    for (int k = 0; k <= KMAX; k++) { kfB[k] = rfact(k) * rpow(Z.B, k); shB[k] = rfact(k + 1) * rpow(Z.B / Rat(2), k); unc[k] = Rat(1); for (int i = 0; i < k; i++) unc[k] *= (Z.mu + Rat(i) * Z.B); }
    for (size_t tau = 0; tau < N; tau++) { if (Z.D[tau] == 0) continue;
      const Poly& p = P[tau];
      auto info = [&]() { return "  tau=(" + show(G.nodes[tau].t) + ",state " + std::to_string(G.nodes[tau].q) + ") q=" + std::to_string(q) + " level(q)=" + std::to_string(l) + " mu=" + Z.mu.str() + " Lambda=" + Z.Lambda.str() + " L=" + Z.L.str() + " B=" + Z.B.str() + " C(q)=" + std::to_string(Cq) + "\n" + descInst(I, G, h, wn); };
      // DP self-checks: total mass 1; first moment equals sum_x h(st(x^tau))/h(q)
      { bool ok = polySum(p) == Rat(1);
        std::vector<char> onPath(N, 0); for (int a = (int)tau; a >= 0; a = G.nodes[a].parent) onPath[a] = 1;
        Rat m1; for (int x : G.nodesOfState[q]) { int a = x; while (!onPath[a]) a = G.nodes[a].parent; m1 += h[G.nodes[a].q] / h[q]; }
        Rat e1; for (size_t m = 1; m < p.size(); m++) e1 += Rat((long)m) * p[m];
        ok = ok && (e1 == m1);
        count("DP self-check (mass=1, E[X|tau] = sum_x h(st(x^tau))/h(q))", ok);
        if (!ok) printf("DP SELF-CHECK FAILED\n%s\n", info().c_str()); }
      // moments
      std::vector<Rat> mom(KMAX + 1);
      for (size_t m = 0; m < p.size(); m++) { if (p[m].isZero()) continue; Rat pw(1); for (int k = 0; k <= KMAX; k++) { mom[k] += p[m] * pw; pw *= Rat((long)m); } }
      for (int k = 1; k <= KMAX; k++) {
        std::string ks = std::to_string(k);
        double r = (mom[k] / kfB[k]).dbl(); bool ok = mom[k] <= kfB[k];
        auto inf2 = [&]() { return "  k=" + ks + " E[X^k|tau]=" + mom[k].str() + "\n" + info(); };
        track("A1.k=" + ks + "  E[X^k|tau]/(k! B^k)", ok, r, inf2);
        track("A1[" + wn + "].k=" + ks, ok, r, inf2);
        double r2 = (mom[k] / shB[k]).dbl(); bool ok2 = mom[k] <= shB[k];
        track("SH.k=" + ks + "  E[X^k|tau]/((k+1)! (B/2)^k)", ok2, r2, inf2);
        track("SH[" + wn + "].k=" + ks, ok2, r2, inf2);
        track("SH[fam=" + I.family + "].k=" + ks, ok2, r2, inf2);
        if (tau == 0) { double r3 = (mom[k] / unc[k]).dbl(); bool ok3 = mom[k] <= unc[k];
          track("A1u.k=" + ks + "  E[X^k]/prod_{i<k}(mu+iB)", ok3, r3, inf2); }
      }
      // tail
      Rat tail(0);
      for (long m = (long)p.size() - 1; m >= 1; m--) { tail += p[m]; if (tail.isZero()) continue;
        getExp(m);
        bool pass = tail * expHi[m] <= Rat(2), fail = tail * expLo[m] > Rat(2);
        double r = (tail * expHi[m] / Rat(2)).dbl();
        auto inf2 = [&]() { return "  M=" + std::to_string(m) + " Pr[X>=M|tau]=" + tail.str() + "\n" + info(); };
        track("A2.tail  Pr[X>=M|tau]/(2exp(-M/2B))", !fail, r, inf2, !pass && !fail);
        if (Rat(m) >= Z.B) { getExp2(m); Rat c = Rat(m) / Z.B;
          bool pass2 = tail * exp2Hi[m] <= c, fail2 = tail * exp2Lo[m] > c; double r2 = (tail * exp2Hi[m] / c).dbl();
          track("A2.tail2 Pr[X>=M|tau]/(e(M/B)exp(-M/B)), M>=B", !fail2, r2, inf2, !pass2 && !fail2); }
      }
    }
  }
  // A3: total work, conditional on every tau
  if (doA3) {
    std::vector<Poly> PT = condTotPolys(G, rhoAll);
    std::vector<Rat> eHi(N + 1), eLo(N + 1);
    Rat scale; mpz_set_ui(mpq_numref(scale.v), 1); mpz_mul_2exp(mpq_denref(scale.v), mpq_denref(scale.v), EXP_P); mpq_canonicalize(scale.v);
    for (size_t m = 1; m <= N; m++) { ExpEncl e; exp_enclosure(Rat((long)m) / (Rat(2) * Rat(M.nq) * Bmax), e); mpq_set_z(eHi[m].v, e.hi); mpq_set_z(eLo[m].v, e.lo); eHi[m] *= scale; eLo[m] *= scale; }
    for (size_t tau = 0; tau < N; tau++) { const Poly& p = PT[tau];
      count("DP self-check total (mass=1)", polySum(p) == Rat(1));
      Rat tail(0);
      for (long m = (long)p.size() - 1; m >= 1; m--) { tail += p[m]; if (tail.isZero()) continue;
        bool pass = tail * eHi[m] <= Rat(2), fail = tail * eLo[m] > Rat(2); double r = (tail * eHi[m] / Rat(2)).dbl();
        auto inf2 = [&]() { return "  total>=m, m=" + std::to_string(m) + " |Q|=" + std::to_string(M.nq) + " Bmax=" + Bmax.str() + " Pr=" + tail.str() + " tau=(" + show(G.nodes[tau].t) + "," + std::to_string(G.nodes[tau].q) + ")\n" + descInst(I, G, h, wn); };
        track("A3  Pr[sum_q|S(q)| >= m |tau]/(2exp(-m/(2|Q|Bmax)))", !fail, r, inf2, !pass && !fail);
        track(std::string("A3[") + wn + "]", !fail, r, inf2, !pass && !fail);
      }
    }
  }
}

// ------------------------------------------------------------------ brute force over ALL coin outcomes (tiny instances): validates the DP
static void bruteCross(const Inst& I, const Ground& G, const std::vector<Rat>& h) {
  const Aut& M = I.M; int N = (int)G.nodes.size(); int nc = N - 1;
  std::vector<QInfo> Z(M.nq); std::vector<std::vector<Poly>> P(M.nq);
  for (int q = 0; q < M.nq; q++) { qinfo(G, h, q, Z[q]); P[q] = condPolys(G, q, Z[q]); }
  std::vector<Poly> PT = condTotPolys(G, Z[0].rho);
  // accumulators: acc[tau][q][m], accT[tau][m], prOpen[tau]
  std::vector<std::vector<std::vector<Rat>>> acc(N, std::vector<std::vector<Rat>>(M.nq));
  for (int t = 0; t < N; t++) for (int q = 0; q < M.nq; q++) acc[t][q].assign(G.C[q] + 1, Rat(0));
  std::vector<std::vector<Rat>> accT(N, std::vector<Rat>(N + 1)); std::vector<Rat> prOpen(N);
  const std::vector<Rat>& rho = Z[0].rho;
  std::vector<int> open(N), cntq(M.nq);
  for (unsigned long mask = 0; mask < (1ul << nc); mask++) {
    Rat pr(1); bool zero = false;
    for (int x = 1; x < N; x++) { bool c = mask >> (x - 1) & 1; Rat f = c ? rho[x] : Rat(1) - rho[x]; if (f.isZero()) { zero = true; break; } pr *= f; }
    if (zero) continue;
    open[0] = 1; std::fill(cntq.begin(), cntq.end(), 0); cntq[M.qI] = 1; int tot = 1;
    for (int x = 1; x < N; x++) { open[x] = open[G.nodes[x].parent] && (mask >> (x - 1) & 1); if (open[x]) { cntq[G.nodes[x].q]++; tot++; } }
    for (int t = 0; t < N; t++) if (open[t]) { prOpen[t] += pr; accT[t][tot] += pr; for (int q = 0; q < M.nq; q++) acc[t][q][cntq[q]] += pr; }
  }
  bool ok = true;
  for (int t = 0; t < N; t++) {
    if (prOpen[t] != Rat(1) / h[G.nodes[t].q]) ok = false;     // F4: Pr[x in R] = 1/h(st x)
    for (int m = 0; m <= N; m++) { Rat dp = (m < (int)PT[t].size()) ? PT[t][m] : Rat(0); if (dp * prOpen[t] != accT[t][m]) ok = false; }
    for (int q = 0; q < M.nq; q++) { int a = t; while (Z[q].D[a] == 0) a = G.nodes[a].parent;   // deepest ancestor-or-self with D>0
      for (long m = 0; m <= G.C[q]; m++) { Rat dp = (m < (long)P[q][a].size()) ? P[q][a][m] : Rat(0); if (dp * prOpen[t] != acc[t][q][m]) ok = false; } }
  }
  count("BRUTE: DP conditional laws of |S(q)| and |R| == enumeration of all coin outcomes; Pr[x in R]=1/h", ok);
  if (!ok) printf("BRUTE MISMATCH\n%s\n", descInst(I, G, h, "?").c_str());
}

int main(int argc, char** argv) {
  uint64_t seed = argc > 1 ? strtoull(argv[1], 0, 10) : 1; double limit = argc > 2 ? atof(argv[2]) : 60;
  int capDP = argc > 3 ? atoi(argv[3]) : 80, capA3 = argc > 4 ? atoi(argv[4]) : 45, capBrute = argc > 5 ? atoi(argv[5]) : 13, famFilter = argc > 6 ? atoi(argv[6]) : -1;
  int kmaxArg = argc > 7 ? atoi(argv[7]) : 4, nmaxArg = argc > 8 ? atoi(argv[8]) : 6;   // alphabet size / length caps for the random families
  Rng rng(seed); auto t0 = std::chrono::steady_clock::now();
  auto elapsed = [&]() { return std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count(); };
  long nInst = 0, nDP = 0, nA3 = 0, nBrute = 0, nWeightings = 0; std::map<std::string, long> famCount, famDP;
  long maxNodes = 0;
  auto process = [&](Inst& I) {
    Ground G; buildGround(I.A, I.M, G); nInst++; famCount[I.family]++; maxNodes = std::max(maxNodes, (long)G.nodes.size());
    structural(I, G);
    int N = (int)G.nodes.size();
    if (N > capDP) return;
    nDP++; famDP[I.family]++;
    static const int modes[] = {0, 1, 1, 7, 2, 3, 3, 5, 6, 4};
    for (int mi = 0; mi < 10; mi++) { int mode = modes[mi];
      if (mode == 4 && !rng.coin(1, 4)) continue;
      std::vector<Rat> h = makeWeights(rng, I.M, G, mode);
      if (!validWeights(I.M, h)) { printf("INTERNAL: invalid weights generated\n"); continue; }
      bool a3 = N <= capA3; analyse(I, G, h, mode, a3); nWeightings++; if (a3) nA3++;
      if (N <= capBrute && N >= 2 && (mi == 0 || mi == 1 || mi == 4 || mi == 5)) { bruteCross(I, G, h); nBrute++; }
    }
  };
  // ---- structured families first (deterministic list)
  if (famFilter == -1 || famFilter == 100) {
    for (int k = 2; k <= 3; k++) for (unsigned m = 0; m < (1u << (k * (k - 1) / 2)); m++) for (int n = 1; n <= (k == 2 ? 6 : 4); n++) {
      Inst I; genAllWords(Alpha::fromMask(k, m), n, I, nullptr, "all-words(one state/level)"); process(I);
      Inst J; genAllWords(Alpha::fromMask(k, m), n, J, &rng, "all-words(one state/level)"); process(J); }
    for (unsigned m = 0; m < 64; m++) for (int n = 1; n <= 3; n++) { Inst I; genAllWords(Alpha::fromMask(4, m), n, I, (m & 1) ? &rng : nullptr, "all-words(one state/level)"); process(I); }
    for (int n = 1; n <= 7; n++) { Inst I; genAllWords(lbAlpha(1), n, I, nullptr, "LB-family ω=1"); process(I); }
    for (int n = 1; n <= 4; n++) { Inst I; genAllWords(lbAlpha(2), n, I, nullptr, "LB-family ω=2"); process(I); }
    for (int n = 1; n <= 3; n++) { Inst I; genAllWords(lbAlpha(3), n, I, nullptr, "LB-family ω=3"); process(I); }
    printf("structured families done at %.1fs: instances=%ld DP=%ld\n", elapsed(), nInst, nDP); fflush(stdout);
  }
  // ---- random families until the time limit
  static const int fams[] = {0, 0, 0, 1, 1, 2, 2, 5};
  long it = 0;
  while (elapsed() < limit && famFilter != 100) {
    int fam = famFilter >= 0 ? famFilter : fams[it % 8]; it++;
    Inst I; if (!genRandom(rng, I, fam, nmaxArg, kmaxArg)) continue;
    process(I);
  }
  printf("\nSEED %llu: instances=%ld (max nodes %ld), with DP (nodes<=%d)=%ld, weightings analysed=%ld, of which A3 (nodes<=%d)=%ld, brute-force coin enumerations (nodes<=%d)=%ld, time=%.1fs\n",
         (unsigned long long)seed, nInst, maxNodes, capDP, nDP, nWeightings, capA3, nA3, capBrute, nBrute, elapsed());
  for (auto& kv : famCount) printf("FAM\t%s\t%ld\t%ld\n", kv.first.c_str(), kv.second, famDP[kv.first]);
  printf("RUN\t%ld\t%ld\t%ld\t%ld\t%ld\n", nInst, nDP, nWeightings, nA3, nBrute);
  for (auto& kv : TR) { printf("STAT\t%s\t%ld\t%ld\t%ld\t%.9f\n", kv.first.c_str(), kv.second.n, kv.second.viol, kv.second.undec, kv.second.worst); }
  printf("\n==== worst cases (per check) ====\n");
  for (auto& kv : TR) if (kv.second.worst >= 0 && !(kv.first.size() > 2 && kv.first[2] == '[')) printf("WORST %s : ratio=%.9f\n%s\n\n", kv.first.c_str(), kv.second.worst, kv.second.info.c_str());
  return 0;
}
