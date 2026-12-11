// lb.cpp -- LB (tightness family): alphabet = ω disjoint dependent pairs {a_g,b_g}, letters of
// different pairs independent; automaton = all words of length n, one state per level;
// transitions ordered by group index then letter; exact weights h = C.
//
// Part A (literal, small n): build the canonical tree from the definition and verify
//   (A1) the canonical parent deletes the last letter of the lowest-index non-empty component,
//   (A2) C(q_m) = 2^m binom(m+ω-1, ω-1),  D(a,q_F) = 2^(n-m) binom(n-m+g-1, g-1)  (g = lowest non-empty index, root: g=ω),
//   (A3) E[|S(q_F)| | τ∈R] (computed from the tree as sum_x h(st(x^τ))/h(q_F), for EVERY terminal τ using only
//        last-group letters) equals the closed form, and Λ, L from the definitions equal their closed forms,
//   (A4) conditional moments 1..6 from the exact PGF (tree DP) equal the multi-type series recursion.
// Part B (closed forms, large n): tables of E, the claimed lower bound binom(n+2ω-1,2ω-1)/(2 binom(n+ω-1,ω-1)),
//   the upper bound B = μ+ΛL, and the moment ratios for A1 and SH.
#include "common.hpp"
#include "gen.hpp"

static Rat binom(long n, long k) { if (k < 0 || k > n) return Rat(0); Rat r(1); for (long i = 1; i <= k; i++) { r *= Rat(n - k + i); r = r / Rat(i); } return r; }
static Rat pow2(long e) { Rat r; mpz_set_ui(mpq_numref(r.v), 1); mpz_mul_2exp(mpq_numref(r.v), mpq_numref(r.v), e); return r; }

struct Closed { Rat E, E2, lbClaim, Lambda, L, B; };
static Closed closedForm(int w, long n) {
  Closed c;
  auto h = [&](long m) { return pow2(m) * binom(m + w - 1, w - 1); };
  auto D = [&](long m) { return m > n ? Rat(0) : pow2(n - m) * binom(n - m + w - 1, w - 1); };
  Rat hn = h(n);
  for (long m = 0; m <= n; m++) c.E += (D(m) - D(m + 1)) * h(m) / hn;
  // independent derivation: count terminals x by (m = |lcp(u_ω, v)|, j = |u_ω|)
  for (long m = 0; m <= n; m++) for (long j = m; j <= n; j++) {
    if (m == n && j != n) continue;
    Rat ways = (j == m) ? Rat(1) : pow2(j - m - 1);                     // continuation of u_ω after the common prefix (must deviate if longer)
    if (m == n) ways = Rat(1);
    Rat others = (w == 1) ? Rat(j == n ? 1 : 0) : pow2(n - j) * binom(n - j + w - 2, w - 2);   // the other ω-1 components
    c.E2 += ways * others * h(m) / hn; }
  c.lbClaim = binom(n + 2 * w - 1, 2 * w - 1) / (Rat(2) * binom(n + w - 1, w - 1));
  c.Lambda = Rat(1);
  for (long m = 0; m <= n; m++) c.Lambda = rmax(c.Lambda, binom(m + w - 1, w - 1) * binom(n - m + w - 1, w - 1) / binom(n + w - 1, w - 1));
  for (long m = 1; m <= n; m++) c.L += Rat(1) - Rat(m, 2 * (m + w - 1));
  c.B = Rat(1) + c.Lambda * c.L;
  return c;
}
// truncated power series in θ (coefficients up to θ^KS): moment generating functions
static const int KS = 6;
typedef std::vector<Rat> Ser;
static Ser smul(const Ser& a, const Ser& b) { Ser r(KS + 1); for (int i = 0; i <= KS; i++) for (int j = 0; i + j <= KS; j++) r[i + j] += a[i] * b[j]; return r; }
static Ser sthin(const Ser& a, const Rat& rho) { Ser r(KS + 1); for (int i = 0; i <= KS; i++) r[i] = a[i] * rho; r[0] += Rat(1) - rho; return r; }
// conditional raw moments 1..6 of |S(q_F)| given the last-group spine, LB family (multi-type recursion on node types g)
static std::vector<Rat> lbMoments(int w, long n) {
  Ser ex(KS + 1); for (int j = 0; j <= KS; j++) ex[j] = Rat(1) / rfact(j);
  std::vector<Ser> F(w + 1, ex);            // F[g] at level m (start m = n)
  Ser spine = ex;                            // contribution of τ itself
  for (long m = n - 1; m >= 0; m--) {
    Rat rho = Rat(m + 1, 2 * (m + w));       // ρ at level m+1
    std::vector<Ser> T(w + 1); for (int g = 1; g <= w; g++) T[g] = sthin(F[g], rho);
    // spine node at depth m (type ω, or the root which behaves as type ω): off-spine children = 1 of type ω, 2 of each type g<ω
    spine = smul(spine, T[w]); for (int g = 1; g < w; g++) { spine = smul(spine, T[g]); spine = smul(spine, T[g]); }
    std::vector<Ser> G(w + 1); Ser acc(KS + 1); acc[0] = Rat(1);
    for (int g = 1; g <= w; g++) { acc = smul(acc, T[g]); acc = smul(acc, T[g]); G[g] = acc; }   // type g: 2 children of each type g'<=g
    F = G;
  }
  std::vector<Rat> mom(KS + 1); for (int j = 0; j <= KS; j++) mom[j] = spine[j] * rfact(j);
  return mom;
}
// k-ary tree (all letters dependent, all words, exact weights): conditional moments given a terminal spine
static std::vector<Rat> karyMoments(int k, long n) {
  Ser ex(KS + 1); for (int j = 0; j <= KS; j++) ex[j] = Rat(1) / rfact(j);
  Ser F = ex, spine = ex; Rat rho(1, k);
  for (long m = n - 1; m >= 0; m--) { Ser T = sthin(F, rho); for (int i = 0; i < k - 1; i++) spine = smul(spine, T); Ser G = T; for (int i = 1; i < k; i++) G = smul(G, T); F = G; }
  std::vector<Rat> mom(KS + 1); for (int j = 0; j <= KS; j++) mom[j] = spine[j] * rfact(j);
  return mom;
}

// ---- pieces of the tree DP (same as main_check.cpp) for part A4
static std::vector<Rat> dpMomentsLiteral(const Ground& G, const std::vector<Rat>& h, int q, int tau) {
  size_t N = G.nodes.size(); std::vector<long> D = computeD(G, q); std::vector<Poly> Gp(N);
  std::vector<char> onPath(N, 0); for (int a = tau; a >= 0; a = G.nodes[a].parent) onPath[a] = 1;
  auto rho = [&](int x) { return h[G.nodes[G.nodes[x].parent].q] / h[G.nodes[x].q]; };
  // conditional PGF: spine edges are open with probability 1
  for (int x = (int)N - 1; x >= 0; x--) { if (D[x] == 0) continue;
    if (G.nodes[x].q == q) { Gp[x] = Poly{Rat(0), Rat(1)}; continue; }
    Poly p{Rat(1)}; for (int c : G.nodes[x].children) if (D[c] > 0) p = pmul(p, onPath[c] ? Gp[c] : thin(Gp[c], rho(c))); Gp[x] = p; }
  std::vector<Rat> mom(KS + 1);
  for (size_t m = 0; m < Gp[0].size(); m++) { Rat pw(1); for (int k = 0; k <= KS; k++) { mom[k] += Gp[0][m] * pw; pw *= Rat((long)m); } }
  return mom;
}

int main() {
  printf("# lb output\n\n## Part A: literal verification on small n\n");
  printf("| ω | n | nodes | parent rule | C,D formulas | #τ (last-group terminals) | E[X|τ] same for all τ and = closed form | Λ,L = closed forms | moments 1..6 (PGF DP) = series recursion |\n|---|---|---|---|---|---|---|---|---|\n");
  bool allOK = true;
  for (int w = 1; w <= 3; w++) { int nmax = w == 1 ? 10 : (w == 2 ? 7 : 6);
    for (int n = 1; n <= nmax; n++) {
      Inst I; genAllWords(lbAlpha(w), n, I, nullptr, "LB"); Ground G; buildGround(I.A, I.M, G);
      const Aut& M = I.M; size_t N = G.nodes.size();
      // (A1) parent rule
      bool parentOK = G.f3_ok, formOK = true;
      auto lowest = [&](const Word& t) { int g = 99; for (char c : t) g = std::min(g, c / 2); return g; };   // 0-based group index; 99 if empty
      for (size_t x = 1; x < N; x++) { const Node& nd = G.nodes[x]; int g = lowest(nd.t);
        int pos = -1; for (int i = (int)nd.t.size() - 1; i >= 0; i--) if (nd.t[i] / 2 == g) { pos = i; break; }
        Word pt = nd.t; char s = pt[pos]; pt.erase(pt.begin() + pos);
        if (lexnf(I.A, pt) != G.nodes[nd.parent].t || M.T[nd.ctrans].s != s) parentOK = false; }
      // (A2) formulas
      std::vector<long> D = computeD(G, M.qF);
      for (int q = 0; q < M.nq; q++) { int m = M.level[q]; if (Rat(G.C[q]) != pow2(m) * binom(m + w - 1, w - 1)) formOK = false; }
      for (size_t x = 0; x < N; x++) { const Node& nd = G.nodes[x]; int g = x == 0 ? w : lowest(nd.t) + 1; int m = nd.depth;
        if (Rat(D[x]) != pow2(n - m) * binom(n - m + g - 1, g - 1)) formOK = false; }
      // (A3) E for every last-group terminal, Λ, L
      std::vector<Rat> h(M.nq); for (int q = 0; q < M.nq; q++) h[q] = Rat(G.C[q]);
      Closed c = closedForm(w, n); bool eOK = (c.E == c.E2) && (c.E >= c.lbClaim); long ntau = 0;
      int firstTau = -1;
      for (int x : G.nodesOfState[M.qF]) { bool last = true; for (char ch : G.nodes[x].t) if (ch / 2 != w - 1) last = false; if (!last) continue;
        ntau++; if (firstTau < 0) firstTau = x;
        std::vector<char> onPath(N, 0); for (int a = x; a >= 0; a = G.nodes[a].parent) onPath[a] = 1;
        Rat e; for (int y : G.nodesOfState[M.qF]) { int a = y; while (!onPath[a]) a = G.nodes[a].parent; e += h[G.nodes[a].q] / h[M.qF]; }
        if (e != c.E) eOK = false; }
      // Λ and L literally from the definitions
      Rat Lam(1), Lmax(0); { std::vector<Rat> loss(N);
        for (size_t a = 0; a < N; a++) Lam = rmax(Lam, h[G.nodes[a].q] * Rat(D[a]) / h[M.qF]);
        for (size_t x = 1; x < N; x++) { loss[x] = loss[G.nodes[x].parent]; if (D[x] > 0) loss[x] += Rat(1) - h[G.nodes[G.nodes[x].parent].q] / h[G.nodes[x].q]; Lmax = rmax(Lmax, loss[x]); } }
      bool llOK = (Lam == c.Lambda) && (Lmax == c.L);
      // (A4) moments by PGF DP on the literal tree vs series recursion (only moderate sizes)
      std::string momS = "skipped (size)";
      if (G.C[M.qF] <= 200) { std::vector<Rat> a = dpMomentsLiteral(G, h, M.qF, firstTau), b = lbMoments(w, n); bool ok = true; for (int k = 0; k <= KS; k++) if (a[k] != b[k]) ok = false; momS = ok ? "OK" : "**MISMATCH**"; if (!ok) allOK = false; }
      if (!(parentOK && formOK && eOK && llOK)) allOK = false;
      printf("| %d | %d | %zu | %s | %s | %ld | %s | %s | %s |\n", w, n, N, parentOK ? "OK" : "**FAIL**", formOK ? "OK" : "**FAIL**", ntau, eOK ? "OK" : "**FAIL**", llOK ? "OK" : "**FAIL**", momS.c_str());
      fflush(stdout);
    } }
  // k-ary series recursion vs literal DP (ω=1 width, k letters all dependent)
  for (int k = 2; k <= 4; k++) for (int n = 1; n <= (k == 2 ? 7 : (k == 3 ? 4 : 3)); n++) {
    Alpha A; A.k = k; Inst I; genAllWords(A, n, I, nullptr, "kary"); Ground G; buildGround(I.A, I.M, G);
    std::vector<Rat> h(I.M.nq); for (int q = 0; q < I.M.nq; q++) h[q] = Rat(G.C[q]);
    std::vector<Rat> a = dpMomentsLiteral(G, h, I.M.qF, G.nodesOfState[I.M.qF][0]), b = karyMoments(k, n); bool ok = true; for (int j = 0; j <= KS; j++) if (a[j] != b[j]) ok = false;
    if (!ok) { allOK = false; printf("k-ary series MISMATCH k=%d n=%d\n", k, n); } }
  printf("\nk-ary tree series recursion vs literal PGF DP (k=2 n<=7, k=3 n<=4, k=4 n<=3): %s\n", allOK ? "all OK" : "see mismatches");
  printf("\nPart A overall: %s\n", allOK ? "ALL CHECKS PASSED" : "**SOME CHECK FAILED**");

  // ---------------- Part B
  printf("\n## Part B: exact values from the closed forms (verified in Part A); decimals are for display only\n");
  printf("E = E[|S(q_F)| | τ∈R]; LBclaim = binom(n+2ω-1,2ω-1)/(2 binom(n+ω-1,ω-1)); B = μ+ΛL (μ=1). All comparisons done on exact rationals.\n");
  static const long ns[] = {1, 2, 3, 4, 5, 6, 8, 10, 12, 16, 20, 32, 50, 64, 100, 128, 200, 256, 400};
  long viol = 0;
  for (int w = 1; w <= 3; w++) {
    printf("\n### ω=%d\n| n | E (exact) | E | LBclaim | E/LBclaim | Λ | L | B | E/B | E>=LBclaim | E<=B |\n|---|---|---|---|---|---|---|---|---|---|---|\n", w);
    for (long n : ns) { Closed c = closedForm(w, n); bool lo = c.E >= c.lbClaim, hi = c.E <= c.B, same = c.E == c.E2; if (!lo || !hi || !same) viol++;
      std::string es = c.E.str(); if (es.size() > 40) es = es.substr(0, 18) + "…(" + std::to_string(es.size()) + " chars)";
      printf("| %ld | %s | %.6f | %.6f | %.6f | %.4f | %.4f | %.4f | %.6f | %s | %s |\n", n, es.c_str(), c.E.dbl(), c.lbClaim.dbl(), (c.E / c.lbClaim).dbl(), c.Lambda.dbl(), c.L.dbl(), c.B.dbl(), (c.E / c.B).dbl(), lo ? "yes" : "**NO**", hi ? "yes" : "**NO**"); fflush(stdout); }
  }
  // exhaustive range for the LB inequality
  { long cnt = 0, bad = 0; for (int w = 1; w <= 6; w++) for (long n = 0; n <= 150; n++) { Closed c = closedForm(w, n); cnt++; if (!(c.E >= c.lbClaim) || !(c.E <= c.B) || c.E != c.E2) bad++; }
    printf("\nClosed-form check LBclaim <= E <= B and two derivations of E agree, all ω in 1..6, n in 0..150: %ld cases, %ld violations (closed forms literally verified only for ω<=3, small n)\n", cnt, bad); viol += bad; }
  // moment ratios
  printf("\n## Moment ratios on the LB family (exact; series recursion verified against the literal PGF DP in Part A)\n");
  printf("A1_k = E[X^k|τ]/(k! B^k), SH_k = E[X^k|τ]/((k+1)! (B/2)^k)\n");
  static const long ns2[] = {1, 2, 4, 8, 16, 32, 64, 128, 256};
  long shViol = 0, a1Viol = 0;
  for (int w = 1; w <= 3; w++) {
    printf("\n### LB ω=%d\n| n | A1_1 | A1_2 | A1_3 | A1_6 | SH_2 | SH_3 | SH_4 | SH_6 |\n|---|---|---|---|---|---|---|---|---|\n", w);
    for (long n : ns2) { if (w == 3 && n > 128) continue; Closed c = closedForm(w, n); std::vector<Rat> m = lbMoments(w, n);
      if (m[1] != c.E) { printf("!! series first moment != closed form\n"); viol++; }
      double a[7], s[7]; for (int k = 1; k <= 6; k++) { Rat A = rfact(k) * rpow(c.B, k), S = rfact(k + 1) * rpow(c.B / Rat(2), k); a[k] = (m[k] / A).dbl(); s[k] = (m[k] / S).dbl(); if (m[k] > A) a1Viol++; if (m[k] > S) shViol++; }
      printf("| %ld | %.6f | %.6f | %.6f | %.6f | %.6f | %.6f | %.6f | %.6f |\n", n, a[1], a[2], a[3], a[6], s[2], s[3], s[4], s[6]); fflush(stdout); }
  }
  for (int k = 2; k <= 4; k++) {
    printf("\n### k-ary tree (alphabet of %d pairwise dependent letters, all words, exact weights; B = 1 + n(1-1/k))\n| n | A1_1 | A1_2 | A1_3 | A1_6 | SH_2 | SH_3 | SH_4 | SH_6 |\n|---|---|---|---|---|---|---|---|---|\n", k);
    static const long ns3[] = {1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 4096};
    for (long n : ns3) { std::vector<Rat> m = karyMoments(k, n); Rat B = Rat(1) + Rat(n) * (Rat(1) - Rat(1, k));
      double a[7], s[7]; for (int j = 1; j <= 6; j++) { Rat A = rfact(j) * rpow(B, j), S = rfact(j + 1) * rpow(B / Rat(2), j); a[j] = (m[j] / A).dbl(); s[j] = (m[j] / S).dbl(); if (m[j] > A) a1Viol++; if (m[j] > S) shViol++; }
      printf("| %ld | %.6f | %.6f | %.6f | %.6f | %.6f | %.6f | %.6f | %.6f |\n", n, a[1], a[2], a[3], a[6], s[2], s[3], s[4], s[6]); fflush(stdout); }
  }
  printf("\nA1 violations in these tables: %ld; SH violations in these tables: %ld; other violations: %ld\n", a1Viol, shViol, viol);
  return 0;
}
