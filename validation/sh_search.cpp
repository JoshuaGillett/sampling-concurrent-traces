// sh_search.cpp -- targeted attack on SH (and A1) at LARGER n than the brute-force range.
//
// Family: alphabet of k pairwise DEPENDENT letters (I = ∅, ω = 1), DETERMINISTIC layered automaton
// (≤ 4 states per level, n up to nMax).  Then traces = words, every word reaches one state, and the
// canonical tree is the run tree (unfolding) whatever ≺ is; node type = state.  All quantities
// (D, μ, Λ, L, B and the conditional moments given a spine) are computed EXACTLY by a state-level
// recursion on truncated moment generating series.  The recursion is cross-checked against the
// literal tree (built from the definition, PGF tree DP) on the small instances.
// Search: random structures x weight families, then exact hill-climbing on the weights to maximise
// SH_k = E[X^k|τ]/((k+1)!(B/2)^k).
//
// usage: sh_search <seed> <timeLimitSec> [nMax=24] [climbSteps=60]
#include "common.hpp"
#include "gen.hpp"
#include <array>
#include <chrono>

static const int KS = 6;
typedef std::vector<Rat> Ser;
static Ser smul(const Ser& a, const Ser& b) { Ser r(KS + 1); for (int i = 0; i <= KS; i++) if (!a[i].isZero()) for (int j = 0; i + j <= KS; j++) r[i + j] += a[i] * b[j]; return r; }
static Ser sthin(const Ser& a, const Rat& rho) { Ser r(KS + 1); for (int i = 0; i <= KS; i++) r[i] = a[i] * rho; r[0] += Rat(1) - rho; return r; }
static Ser sexp() { Ser ex(KS + 1); for (int j = 0; j <= KS; j++) ex[j] = Rat(1) / rfact(j); return ex; }
static Ser sone() { Ser o(KS + 1); o[0] = Rat(1); return o; }

struct DA { int n, k; std::vector<int> cnt; std::vector<std::vector<std::array<int, 4>>> d; std::vector<std::vector<char>> alive; };
static bool genDA(Rng& rng, DA& A, int nMax) {
  A.k = rng.range(2, 4); A.n = rng.range(2, nMax); int smax = rng.range(1, 4); int dens = rng.range(2, 8);
  A.cnt.assign(A.n + 1, 1); for (int l = 1; l < A.n; l++) A.cnt[l] = rng.range(1, smax);
  A.d.assign(A.n, {});
  for (int l = 0; l < A.n; l++) { A.d[l].assign(A.cnt[l], {-1, -1, -1, -1});
    for (int i = 0; i < A.cnt[l]; i++) for (int s = 0; s < A.k; s++) if (rng.coin(dens, 8)) A.d[l][i][s] = rng.range(0, A.cnt[l + 1] - 1);
    for (int j = 0; j < A.cnt[l + 1]; j++) { int i = rng.range(0, A.cnt[l] - 1), s = rng.range(0, A.k - 1); bool has = false; for (auto& row : A.d[l]) for (int v : row) if (v == j) has = true; if (!has) A.d[l][i][s] = j; } }
  std::vector<std::vector<char>> fw(A.n + 1), bw(A.n + 1);
  for (int l = 0; l <= A.n; l++) { fw[l].assign(A.cnt[l], 0); bw[l].assign(A.cnt[l], 0); }
  fw[0][0] = 1; for (int l = 0; l < A.n; l++) for (int i = 0; i < A.cnt[l]; i++) if (fw[l][i]) for (int s = 0; s < A.k; s++) if (A.d[l][i][s] >= 0) fw[l + 1][A.d[l][i][s]] = 1;
  bw[A.n][0] = 1; for (int l = A.n - 1; l >= 0; l--) for (int i = 0; i < A.cnt[l]; i++) for (int s = 0; s < A.k; s++) if (A.d[l][i][s] >= 0 && bw[l + 1][A.d[l][i][s]]) bw[l][i] = 1;
  A.alive.assign(A.n + 1, {}); for (int l = 0; l <= A.n; l++) { A.alive[l].assign(A.cnt[l], 0); for (int i = 0; i < A.cnt[l]; i++) A.alive[l][i] = fw[l][i] && bw[l][i]; }
  if (!A.alive[A.n][0] || !A.alive[0][0]) return false;
  for (int l = 0; l < A.n; l++) for (int i = 0; i < A.cnt[l]; i++) for (int s = 0; s < A.k; s++) { int j = A.d[l][i][s]; if (j >= 0 && (!A.alive[l][i] || !A.alive[l + 1][j])) A.d[l][i][s] = -1; }
  return true;
}
typedef std::vector<std::vector<Rat>> W2;
static W2 countC(const DA& A) { W2 C(A.n + 1); for (int l = 0; l <= A.n; l++) C[l].assign(A.cnt[l], Rat(0)); C[0][0] = Rat(1);
  for (int l = 0; l < A.n; l++) for (int i = 0; i < A.cnt[l]; i++) for (int s = 0; s < A.k; s++) if (A.d[l][i][s] >= 0) C[l + 1][A.d[l][i][s]] += C[l][i]; return C; }
static W2 closure(const DA& A, const W2& h0) { W2 h = h0; h[0][0] = Rat(1);
  for (int l = 0; l < A.n; l++) for (int i = 0; i < A.cnt[l]; i++) if (A.alive[l][i]) for (int s = 0; s < A.k; s++) { int j = A.d[l][i][s]; if (j >= 0) h[l + 1][j] = rmax(h[l + 1][j], h[l][i]); }
  // (levels are processed in increasing order, so h[l][i] is final when used)
  return h; }
struct Spine { std::vector<int> st, let; };   // st[m] state index at level m (m=0..ell), let[m] letter used from level m (m<ell)
struct Eval { Rat mu, Lam, L, B; std::vector<Rat> mom, umom; };
static bool evaluate(const DA& A, const W2& h, int ell, int qi, const Spine& sp, Eval& E) {
  W2 P(ell + 1); for (int l = 0; l <= ell; l++) P[l].assign(A.cnt[l], Rat(0)); P[ell][qi] = Rat(1);
  for (int l = ell - 1; l >= 0; l--) for (int i = 0; i < A.cnt[l]; i++) for (int s = 0; s < A.k; s++) if (A.d[l][i][s] >= 0) P[l][i] += P[l + 1][A.d[l][i][s]];
  std::vector<std::vector<Ser>> F(ell + 1); for (int l = 0; l <= ell; l++) F[l].assign(A.cnt[l], sone()); F[ell][qi] = sexp();
  for (int l = ell - 1; l >= 0; l--) for (int i = 0; i < A.cnt[l]; i++) if (!P[l][i].isZero()) { Ser f = sone();
    for (int s = 0; s < A.k; s++) { int j = A.d[l][i][s]; if (j >= 0 && !P[l + 1][j].isZero()) f = smul(f, sthin(F[l + 1][j], h[l][i] / h[l + 1][j])); } F[l][i] = f; }
  Ser ser = sexp();
  for (int m = ell - 1; m >= 0; m--) { int i = sp.st[m];
    for (int s = 0; s < A.k; s++) { if (s == sp.let[m]) continue; int j = A.d[m][i][s]; if (j >= 0 && !P[m + 1][j].isZero()) ser = smul(ser, sthin(F[m + 1][j], h[m][i] / h[m + 1][j])); } }
  const Rat& hq = h[ell][qi];
  E.mu = P[0][0] / hq; E.Lam = Rat(1);
  W2 loss(ell + 1); std::vector<std::vector<char>> has(ell + 1);
  for (int l = 0; l <= ell; l++) { loss[l].assign(A.cnt[l], Rat(0)); has[l].assign(A.cnt[l], 0); } has[0][0] = 1;
  for (int l = 0; l <= ell; l++) for (int i = 0; i < A.cnt[l]; i++) if (!P[l][i].isZero()) { E.Lam = rmax(E.Lam, h[l][i] * P[l][i] / hq);
    if (l < ell && has[l][i]) for (int s = 0; s < A.k; s++) { int j = A.d[l][i][s]; if (j >= 0 && !P[l + 1][j].isZero()) { Rat v = loss[l][i] + Rat(1) - h[l][i] / h[l + 1][j]; if (!has[l + 1][j] || v > loss[l + 1][j]) loss[l + 1][j] = v; has[l + 1][j] = 1; } } }
  E.L = loss[ell][qi]; E.B = E.mu + E.Lam * E.L;
  E.mom.assign(KS + 1, Rat(0)); E.umom.assign(KS + 1, Rat(0));
  for (int j = 0; j <= KS; j++) { E.mom[j] = ser[j] * rfact(j); E.umom[j] = F[0][0][j] * rfact(j); }
  return true;
}
static bool randomSpine(Rng& rng, const DA& A, int ell, int qi, Spine& sp) {
  // backward reachability to (ell, qi)
  std::vector<std::vector<char>> ok(ell + 1); for (int l = 0; l <= ell; l++) ok[l].assign(A.cnt[l], 0); ok[ell][qi] = 1;
  for (int l = ell - 1; l >= 0; l--) for (int i = 0; i < A.cnt[l]; i++) for (int s = 0; s < A.k; s++) if (A.d[l][i][s] >= 0 && ok[l + 1][A.d[l][i][s]]) ok[l][i] = 1;
  if (!ok[0][0]) return false;
  sp.st.assign(ell + 1, 0); sp.let.assign(ell, 0); int cur = 0;
  for (int m = 0; m < ell; m++) { std::vector<int> opts; for (int s = 0; s < A.k; s++) if (A.d[m][cur][s] >= 0 && ok[m + 1][A.d[m][cur][s]]) opts.push_back(s);
    int s = opts[rng.range(0, (int)opts.size() - 1)]; sp.st[m] = cur; sp.let[m] = s; cur = A.d[m][cur][s]; }
  sp.st[ell] = cur; return true;
}
// ---- literal cross-check on small instances
static bool literalCheck(const DA& A, const W2& h, int ell, int qi, const Spine& sp, const Eval& E) {
  Inst I; I.A.k = A.k; Aut& M = I.M; M.n = A.n; M.byLevel.assign(A.n + 1, {}); std::vector<std::vector<int>> id(A.n + 1);
  for (int l = 0; l <= A.n; l++) { id[l].assign(A.cnt[l], -1); for (int i = 0; i < A.cnt[l]; i++) if (A.alive[l][i]) { id[l][i] = M.nq++; M.level.push_back(l); M.byLevel[l].push_back(id[l][i]); } }
  for (int l = 0; l < A.n; l++) for (int i = 0; i < A.cnt[l]; i++) for (int s = 0; s < A.k; s++) if (A.d[l][i][s] >= 0) M.T.push_back({id[l][i], s, id[l + 1][A.d[l][i][s]]});
  M.qI = id[0][0]; M.qF = id[A.n][0];
  Ground G; buildGround(I.A, M, G); if (!G.f3_ok) return false; size_t N = G.nodes.size();
  std::vector<Rat> hh(M.nq); for (int l = 0; l <= A.n; l++) for (int i = 0; i < A.cnt[l]; i++) if (id[l][i] >= 0) hh[id[l][i]] = h[l][i];
  int q = id[ell][qi]; Word w; for (int m = 0; m < ell; m++) w.push_back((char)sp.let[m]);
  auto it = G.nodeOf[q].find(w); if (it == G.nodeOf[q].end()) return false; int tau = it->second;
  std::vector<long> D = computeD(G, q);
  Rat Lam(1), L(0); std::vector<Rat> loss(N); auto rho = [&](int x) { return hh[G.nodes[G.nodes[x].parent].q] / hh[G.nodes[x].q]; };
  for (size_t a = 0; a < N; a++) Lam = rmax(Lam, hh[G.nodes[a].q] * Rat(D[a]) / hh[q]);
  for (size_t x = 1; x < N; x++) { loss[x] = loss[G.nodes[x].parent]; if (D[x] > 0) loss[x] += Rat(1) - rho((int)x); L = rmax(L, loss[x]); }
  Rat mu = Rat(G.C[q]) / hh[q];
  if (Lam != E.Lam || L != E.L || mu != E.mu) return false;
  std::vector<char> onPath(N, 0); for (int a = tau; a >= 0; a = G.nodes[a].parent) onPath[a] = 1;
  for (int pass = 0; pass < 2; pass++) {   // pass 0: conditional on the spine; pass 1: unconditional
    std::vector<Poly> Gp(N);
    for (int x = (int)N - 1; x >= 0; x--) { if (D[x] == 0) continue; if (G.nodes[x].q == q) { Gp[x] = Poly{Rat(0), Rat(1)}; continue; }
      Poly p{Rat(1)}; for (int c : G.nodes[x].children) if (D[c] > 0) p = pmul(p, (pass == 0 && onPath[c]) ? Gp[c] : thin(Gp[c], rho(c))); Gp[x] = p; }
    for (int k = 0; k <= KS; k++) { Rat m; for (size_t j = 0; j < Gp[0].size(); j++) { Rat pw(1); for (int t = 0; t < k; t++) pw *= Rat((long)j); m += Gp[0][j] * pw; }
      if (m != (pass == 0 ? E.mom[k] : E.umom[k])) return false; } }
  return true;
}
static std::string describe(const DA& A, const W2& h, int ell, int qi, const Spine& sp, const Eval& E) {
  std::string r = "  k=" + std::to_string(A.k) + " (all letters pairwise dependent), n=" + std::to_string(A.n) + ", target q=(level " + std::to_string(ell) + ", idx " + std::to_string(qi) + ")\n  transitions (level: state -letter-> state):";
  for (int l = 0; l < A.n; l++) { r += "\n   L" + std::to_string(l) + ":"; for (int i = 0; i < A.cnt[l]; i++) for (int s = 0; s < A.k; s++) if (A.d[l][i][s] >= 0) r += " " + std::to_string(i) + "-" + (char)('a' + s) + "->" + std::to_string(A.d[l][i][s]); }
  r += "\n  h:"; for (int l = 0; l <= A.n; l++) { r += " L" + std::to_string(l) + "["; for (int i = 0; i < A.cnt[l]; i++) { if (i) r += ","; r += A.alive[l][i] ? h[l][i].str() : "-"; } r += "]"; }
  r += "\n  spine word: "; for (int m = 0; m < ell; m++) r += (char)('a' + sp.let[m]);
  r += "\n  mu=" + E.mu.str() + " Lambda=" + E.Lam.str() + " L=" + E.L.str() + " B=" + E.B.str() + "\n  moments:"; for (int k = 1; k <= KS; k++) r += " m" + std::to_string(k) + "=" + E.mom[k].str();
  return r;
}

int main(int argc, char** argv) {
  uint64_t seed = argc > 1 ? strtoull(argv[1], 0, 10) : 1; double limit = argc > 2 ? atof(argv[2]) : 60; int nMax = argc > 3 ? atoi(argv[3]) : 24, climb = argc > 4 ? atoi(argv[4]) : 60;
  Rng rng(seed); auto t0 = std::chrono::steady_clock::now();
  auto elapsed = [&]() { return std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count(); };
  long evals = 0, structures = 0, litChecks = 0, litFails = 0, shViol[KS + 1] = {}, a1Viol[KS + 1] = {}, a1uViol[KS + 1] = {};
  Rat bestSH[KS + 1], bestA1[KS + 1], bestA1u[KS + 1]; std::string infoSH[KS + 1], infoA1[KS + 1]; int bestN[KS + 1] = {};
  int printed = 0;
  auto score = [&](const DA& A, const W2& h, int ell, int qi, const Spine& sp, Eval& E, Rat& obj, int objK) {
    evaluate(A, h, ell, qi, sp, E); evals++;
    for (int k = 1; k <= KS; k++) {
      Rat sh = E.mom[k] / (rfact(k + 1) * rpow(E.B / Rat(2), k)), a1 = E.mom[k] / (rfact(k) * rpow(E.B, k));
      Rat un(1); for (int i = 0; i < k; i++) un *= (E.mu + Rat(i) * E.B); Rat a1u = E.umom[k] / un;
      if (sh > Rat(1)) { shViol[k]++; if (printed++ < 10) { printf("SH VIOLATION k=%d ratio=%.9f\n%s\n", k, sh.dbl(), describe(A, h, ell, qi, sp, E).c_str()); fflush(stdout); } }
      if (a1 > Rat(1)) { a1Viol[k]++; if (printed++ < 10) { printf("A1 VIOLATION k=%d ratio=%.9f\n%s\n", k, a1.dbl(), describe(A, h, ell, qi, sp, E).c_str()); fflush(stdout); } }
      if (a1u > Rat(1)) { a1uViol[k]++; if (printed++ < 10) { printf("A1u VIOLATION k=%d ratio=%.9f\n%s\n", k, a1u.dbl(), describe(A, h, ell, qi, sp, E).c_str()); fflush(stdout); } }
      if (sh > bestSH[k]) { bestSH[k] = sh; bestN[k] = A.n; if (k >= 2) infoSH[k] = describe(A, h, ell, qi, sp, E); }
      if (a1 > bestA1[k]) { bestA1[k] = a1; if (k >= 2) infoA1[k] = describe(A, h, ell, qi, sp, E); }
      if (a1u > bestA1u[k]) bestA1u[k] = a1u;
      if (k == objK) obj = sh;
    }
  };
  static const int fnum[] = {1, 1, 2, 3, 7, 8, 4, 3, 2, 4}, fden[] = {4, 2, 3, 4, 8, 7, 3, 2, 1, 1};
  while (elapsed() < limit) {
    DA A; if (!genDA(rng, A, nMax)) continue; structures++;
    W2 C = countC(A);
    int wmode = rng.range(0, 5); W2 h0 = C;
    for (int l = 1; l <= A.n; l++) for (int i = 0; i < A.cnt[l]; i++) { if (!A.alive[l][i]) { h0[l][i] = Rat(1); continue; }
      switch (wmode) { case 0: break; case 1: h0[l][i] = C[l][i] * Rat(8 + rng.range(0, 16), 16); break;
        case 2: { int e = rng.range(-3, 3); h0[l][i] = C[l][i] * (e >= 0 ? Rat(1L << e) : Rat(1, 1L << (-e))); break; }
        case 3: h0[l][i] = Rat(1); break;                                  // closure => all ones unless mutated
        case 4: h0[l][i] = Rat(1L << rng.range(0, 3)); break;              // random small, closure makes it monotone
        case 5: h0[l][i] = C[l][i] * Rat(rng.range(1, 8), 8); break; } }
    W2 h = closure(A, h0);
    // target: usually the final state, sometimes another alive state
    int ell = A.n, qi = 0; if (rng.coin(1, 4)) { ell = rng.range(1, A.n); std::vector<int> al; for (int i = 0; i < A.cnt[ell]; i++) if (A.alive[ell][i]) al.push_back(i); qi = al[rng.range(0, (int)al.size() - 1)]; }
    Spine sp; if (!randomSpine(rng, A, ell, qi, sp)) continue;
    int objK = rng.range(2, 6); if (rng.coin(1, 2)) objK = 2;
    Eval E; Rat cur; score(A, h, ell, qi, sp, E, cur, objK);
    if (C[A.n][0] <= Rat(60) && litChecks < 3000) { litChecks++; if (!literalCheck(A, h, ell, qi, sp, E)) { litFails++; printf("LITERAL CROSS-CHECK FAILED\n%s\n", describe(A, h, ell, qi, sp, E).c_str()); } }
    for (int step = 0; step < climb && elapsed() < limit; step++) {
      W2 h1 = h0; int tries = 0, l, i; do { l = rng.range(1, A.n); i = rng.range(0, A.cnt[l] - 1); } while (!A.alive[l][i] && ++tries < 50);
      int mv = rng.range(0, 11);
      if (mv < 10) h1[l][i] = h[l][i] * Rat(fnum[mv], fden[mv]);
      else if (mv == 10) h1[l][i] = Rat(1);                // closure makes rho = 1 into this state (from its max predecessor)
      else h1[l][i] = h[ell][qi];
      W2 hc = closure(A, h1);
      Spine sp1 = sp; if (rng.coin(1, 6)) randomSpine(rng, A, ell, qi, sp1);
      Eval E1; Rat nw; score(A, hc, ell, qi, sp1, E1, nw, objK);
      if (nw >= cur) { cur = nw; h0 = h1; h = hc; sp = sp1; E = E1; }
    }
    if (C[A.n][0] <= Rat(60) && litChecks < 3000) { litChecks++; Eval E2; Rat tmp; evaluate(A, h, ell, qi, sp, E2); if (!literalCheck(A, h, ell, qi, sp, E2)) { litFails++; printf("LITERAL CROSS-CHECK FAILED (after climb)\n%s\n", describe(A, h, ell, qi, sp, E2).c_str()); } }
  }
  printf("SEED %llu nMax=%d: structures=%ld evaluations=%ld literal cross-checks=%ld (failures %ld) time=%.1fs\n", (unsigned long long)seed, nMax, structures, evals, litChecks, litFails, elapsed());
  for (int k = 1; k <= KS; k++) printf("SHS\t%d\t%.9f\t%ld\t%.9f\t%ld\t%.9f\t%ld\t%d\n", k, bestSH[k].dbl(), shViol[k], bestA1[k].dbl(), a1Viol[k], bestA1u[k].dbl(), a1uViol[k], bestN[k]);
  for (int k = 2; k <= KS; k += 2) printf("\nBEST SH_%d = %.9f at:\n%s\n", k, bestSH[k].dbl(), infoSH[k].c_str());
  printf("\nBEST A1_2 = %.9f at:\n%s\n", bestA1[2].dbl(), infoA1[2].c_str());
  return 0;
}
