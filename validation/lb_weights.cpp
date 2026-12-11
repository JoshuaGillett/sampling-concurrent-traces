// lb_weights.cpp -- attack on A1 / SH at LARGER n with width ω >= 2 and INACCURATE weights.
//
// Family: the LB instances (ω disjoint dependent pairs, all words of length n, one state per level,
// transitions ordered by group then letter) with an ARBITRARY valid weight sequence
// 1 = h_0 <= h_1 <= ... <= h_n (one state per level, so h depends on the level only).
// Node type = lowest non-empty component index g; a type-g node has 2 children of each type g' <= g
// (verified against the literal canonical tree in lb.cpp Part A).  μ, Λ, L, B and the conditional
// moments given the last-group spine are exact (multi-type series recursion); the whole computation
// is cross-checked here against the literal tree (definition-based Λ, L and PGF tree DP) for small n.
// Search: random weight families + exact hill-climbing to maximise SH_k or A1_k.
//
// usage: lb_weights <seed> <timeLimitSec> <ω> [nMax=30] [climbSteps=80]
#include "common.hpp"
#include "gen.hpp"
#include <chrono>
static const int KS = 6;
typedef std::vector<Rat> Ser;
static Ser smul(const Ser& a, const Ser& b) { Ser r(KS + 1); for (int i = 0; i <= KS; i++) if (!a[i].isZero()) for (int j = 0; i + j <= KS; j++) r[i + j] += a[i] * b[j]; return r; }
static Ser sthin(const Ser& a, const Rat& rho) { Ser r(KS + 1); for (int i = 0; i <= KS; i++) r[i] = a[i] * rho; r[0] += Rat(1) - rho; return r; }
static Rat binom(long n, long k) { if (k < 0 || k > n) return Rat(0); Rat r(1); for (long i = 1; i <= k; i++) { r *= Rat(n - k + i); r = r / Rat(i); } return r; }
static Rat pow2(long e) { Rat r; mpz_set_ui(mpq_numref(r.v), 1); mpz_mul_2exp(mpq_numref(r.v), mpq_numref(r.v), e); return r; }
struct Eval { Rat mu, Lam, L, B; std::vector<Rat> mom; };
static void lbEval(int w, long n, const std::vector<Rat>& h, Eval& E) {
  Ser ex(KS + 1); for (int j = 0; j <= KS; j++) ex[j] = Rat(1) / rfact(j);
  std::vector<Ser> F(w + 1, ex); Ser spine = ex;
  for (long m = n - 1; m >= 0; m--) { Rat rho = h[m] / h[m + 1];
    std::vector<Ser> T(w + 1); for (int g = 1; g <= w; g++) T[g] = sthin(F[g], rho);
    spine = smul(spine, T[w]); for (int g = 1; g < w; g++) { spine = smul(spine, T[g]); spine = smul(spine, T[g]); }
    std::vector<Ser> G(w + 1); Ser acc(KS + 1); acc[0] = Rat(1);
    for (int g = 1; g <= w; g++) { acc = smul(acc, T[g]); acc = smul(acc, T[g]); G[g] = acc; } F = G; }
  E.mom.assign(KS + 1, Rat(0)); for (int j = 0; j <= KS; j++) E.mom[j] = spine[j] * rfact(j);
  E.mu = pow2(n) * binom(n + w - 1, w - 1) / h[n]; E.Lam = Rat(1); E.L = Rat(0);
  for (long m = 0; m <= n; m++) for (int g = 1; g <= w; g++) { if (m == 0 && g < w) continue;   // the root has all descendants (acts as g = ω)
    E.Lam = rmax(E.Lam, h[m] * pow2(n - m) * binom(n - m + g - 1, g - 1) / h[n]); }
  for (long m = 1; m <= n; m++) E.L += Rat(1) - h[m - 1] / h[m];
  E.B = E.mu + E.Lam * E.L;
}
static bool literal(int w, int n, const std::vector<Rat>& hl, const Eval& E) {
  Inst I; genAllWords(lbAlpha(w), n, I, nullptr, "LB"); Ground G; buildGround(I.A, I.M, G); const Aut& M = I.M; size_t N = G.nodes.size(); int q = M.qF;
  std::vector<Rat> h(M.nq); for (int s = 0; s < M.nq; s++) h[s] = hl[M.level[s]];
  std::vector<long> D = computeD(G, q); auto rho = [&](int x) { return h[G.nodes[G.nodes[x].parent].q] / h[G.nodes[x].q]; };
  Rat Lam(1), L(0); std::vector<Rat> loss(N);
  for (size_t a = 0; a < N; a++) Lam = rmax(Lam, h[G.nodes[a].q] * Rat(D[a]) / h[q]);
  for (size_t x = 1; x < N; x++) { loss[x] = loss[G.nodes[x].parent]; if (D[x] > 0) loss[x] += Rat(1) - rho((int)x); L = rmax(L, loss[x]); }
  if (Lam != E.Lam || L != E.L || Rat(G.C[q]) / h[q] != E.mu) return false;
  int tau = -1; for (int x : G.nodesOfState[q]) { bool last = true; for (char ch : G.nodes[x].t) if (ch / 2 != w - 1) last = false; if (last) { tau = x; break; } }
  std::vector<char> onPath(N, 0); for (int a = tau; a >= 0; a = G.nodes[a].parent) onPath[a] = 1;
  std::vector<Poly> Gp(N);
  for (int x = (int)N - 1; x >= 0; x--) { if (D[x] == 0) continue; if (G.nodes[x].q == q) { Gp[x] = Poly{Rat(0), Rat(1)}; continue; }
    Poly p{Rat(1)}; for (int c : G.nodes[x].children) if (D[c] > 0) p = pmul(p, onPath[c] ? Gp[c] : thin(Gp[c], rho(c))); Gp[x] = p; }
  for (int k = 0; k <= KS; k++) { Rat m; for (size_t j = 0; j < Gp[0].size(); j++) { Rat pw(1); for (int t = 0; t < k; t++) pw *= Rat((long)j); m += Gp[0][j] * pw; } if (m != E.mom[k]) return false; }
  return true;
}
int main(int argc, char** argv) {
  uint64_t seed = argc > 1 ? strtoull(argv[1], 0, 10) : 1; double limit = argc > 2 ? atof(argv[2]) : 60; int w = argc > 3 ? atoi(argv[3]) : 2, nMax = argc > 4 ? atoi(argv[4]) : 30, climb = argc > 5 ? atoi(argv[5]) : 80;
  Rng rng(seed); auto t0 = std::chrono::steady_clock::now(); auto elapsed = [&]() { return std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count(); };
  long evals = 0, starts = 0, lit = 0, litFail = 0, shViol[KS + 1] = {}, a1Viol[KS + 1] = {}; Rat bestSH[KS + 1], bestA1[KS + 1]; std::string infoSH[KS + 1], infoA1[KS + 1];
  int litMaxN = w == 1 ? 6 : (w == 2 ? 4 : 3);
  auto desc = [&](long n, const std::vector<Rat>& h, const Eval& E) { std::string r = "  ω=" + std::to_string(w) + " n=" + std::to_string(n) + " h(level)=["; for (long m = 0; m <= n; m++) { if (m) r += ", "; r += h[m].str(); }
    r += "]\n  mu=" + E.mu.str() + " Lambda=" + E.Lam.str() + " L=" + E.L.str() + " B=" + E.B.str() + "\n  moments:"; for (int k = 1; k <= KS; k++) r += " m" + std::to_string(k) + "=" + E.mom[k].str(); return r; };
  auto score = [&](long n, const std::vector<Rat>& h, Eval& E, int objK, bool objSH) -> Rat {
    lbEval(w, n, h, E); evals++; Rat obj;
    for (int k = 1; k <= KS; k++) { Rat sh = E.mom[k] / (rfact(k + 1) * rpow(E.B / Rat(2), k)), a1 = E.mom[k] / (rfact(k) * rpow(E.B, k));
      if (sh > Rat(1)) { shViol[k]++; if (shViol[k] <= 2) printf("SH VIOLATION k=%d ratio=%.9f\n%s\n", k, sh.dbl(), desc(n, h, E).c_str()); }
      if (a1 > Rat(1)) { a1Viol[k]++; if (a1Viol[k] <= 2) printf("A1 VIOLATION k=%d ratio=%.9f\n%s\n", k, a1.dbl(), desc(n, h, E).c_str()); }
      if (sh > bestSH[k]) { bestSH[k] = sh; infoSH[k] = desc(n, h, E); } if (a1 > bestA1[k]) { bestA1[k] = a1; infoA1[k] = desc(n, h, E); }
      if (k == objK) obj = objSH ? sh : a1; }
    return obj; };
  static const int fnum[] = {1, 1, 2, 3, 7, 8, 4, 3, 2, 4}, fden[] = {4, 2, 3, 4, 8, 7, 3, 2, 1, 1};
  while (elapsed() < limit) {
    long n = rng.coin(1, 4) ? rng.range(1, litMaxN) : rng.range(1, nMax); starts++;
    std::vector<Rat> h0(n + 1), h(n + 1); int mode = rng.range(0, 4);
    for (long m = 0; m <= n; m++) { Rat c = pow2(m) * binom(m + w - 1, w - 1);
      switch (mode) { case 0: h0[m] = c; break; case 1: h0[m] = c * Rat(8 + rng.range(0, 16), 16); break; case 2: { int e = rng.range(-3, 3); h0[m] = c * (e >= 0 ? Rat(1L << e) : Rat(1, 1L << (-e))); break; }
        case 3: h0[m] = Rat(1); break; case 4: h0[m] = c * Rat(rng.range(1, 8), 8); break; } }
    auto closure = [&](const std::vector<Rat>& a) { std::vector<Rat> r = a; r[0] = Rat(1); for (long m = 1; m <= n; m++) r[m] = rmax(r[m], r[m - 1]); return r; };
    h = closure(h0); int objK = rng.range(1, 6); bool objSH = rng.coin(1, 2); if (objSH && objK == 1) objK = 2;
    Eval E; Rat cur = score(n, h, E, objK, objSH);
    for (int step = 0; step < climb && elapsed() < limit; step++) { std::vector<Rat> h1 = h0; long m = rng.range(1, (int)n); int mv = rng.range(0, 10);
      if (mv < 10) h1[m] = h[m] * Rat(fnum[mv], fden[mv]); else h1[m] = Rat(1);
      std::vector<Rat> hc = closure(h1); Eval E1; Rat nw = score(n, hc, E1, objK, objSH); if (nw >= cur) { cur = nw; h0 = h1; h = hc; E = E1; } }
    if (n <= litMaxN && lit < 400) { lit++; Eval E2; lbEval(w, n, h, E2); if (!literal(w, (int)n, h, E2)) { litFail++; printf("LITERAL CROSS-CHECK FAILED\n%s\n", desc(n, h, E2).c_str()); } }
  }
  printf("SEED %llu ω=%d nMax=%d: starts=%ld evaluations=%ld literal cross-checks (n<=%d)=%ld failures=%ld time=%.1fs\n", (unsigned long long)seed, w, nMax, starts, evals, litMaxN, lit, litFail, elapsed());
  for (int k = 1; k <= KS; k++) printf("LBW\t%d\t%d\t%.9f\t%ld\t%.9f\t%ld\n", w, k, bestSH[k].dbl(), shViol[k], bestA1[k].dbl(), a1Viol[k]);
  printf("\nBEST SH_2 = %.9f at:\n%s\n\nBEST A1_2 = %.9f at:\n%s\n\nBEST A1_1 = %.9f at:\n%s\n", bestSH[2].dbl(), infoSH[2].c_str(), bestA1[2].dbl(), infoA1[2].c_str(), bestA1[1].dbl(), infoA1[1].c_str());
  return 0;
}
