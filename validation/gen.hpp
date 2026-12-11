// gen.hpp -- instance generators and weight generators shared by main_check.cpp and sampler.cpp
#pragma once
#include "common.hpp"
#include <tuple>
struct Inst { Alpha A; Aut M; std::string family; };

// ------------------------------------------------------------------ instance generators
static void shuffleT(Rng& rng, std::vector<RawAut::RT>& v) { for (int i = (int)v.size() - 1; i > 0; i--) std::swap(v[i], v[rng.range(0, i)]); }
static unsigned randMask(Rng& rng, int k) {
  int np = k * (k - 1) / 2; unsigned full = (1u << np) - 1; int r = rng.range(0, 9);
  if (r == 0) return 0; if (r == 1) return full; return (unsigned)(rng.next() >> 20) & full;
}
static bool genRandom(Rng& rng, Inst& I, int fam, int nmax = 6, int kmax = 4) {
  int k = rng.range(2, kmax); I.A = Alpha::fromMask(k, randMask(rng, k));
  int n = rng.range(1, nmax), smax = rng.range(1, 4);
  RawAut R; R.cnt.push_back(1); for (int l = 1; l < n; l++) R.cnt.push_back(rng.range(1, smax)); R.cnt.push_back(1); R.finalIdx = 0;
  if (fam == 1) { for (int l = 1; l < n; l++) R.cnt[l] = rng.range(2, 4); }
  int dn, dd = 8;
  if (fam == 1) dn = rng.range(5, 8); else dn = rng.range(1, 6);
  std::set<std::tuple<int, int, int, int>> seen;
  auto add = [&](int l, int i, int s, int j) { if (seen.insert({l, i, s, j}).second) R.tr.push_back({l, i, s, j}); };
  if (fam == 2) {   // deterministic
    I.family = "deterministic";
    for (int l = 0; l < n; l++) {
      std::vector<std::vector<int>> tgt(R.cnt[l], std::vector<int>(k, -1));
      for (int i = 0; i < R.cnt[l]; i++) for (int s = 0; s < k; s++) if (rng.coin(dn + 1, dd)) { tgt[i][s] = rng.range(0, R.cnt[l + 1] - 1); }
      for (int j = 0; j < R.cnt[l + 1]; j++) { bool has = false; for (auto& row : tgt) for (int v : row) if (v == j) has = true;
        if (!has) { for (int tries = 0; tries < 20; tries++) { int i = rng.range(0, R.cnt[l] - 1), s = rng.range(0, k - 1); if (tgt[i][s] < 0) { tgt[i][s] = j; break; } } } }
      for (int i = 0; i < R.cnt[l]; i++) for (int s = 0; s < k; s++) if (tgt[i][s] >= 0) add(l, i, s, tgt[i][s]);
    }
  } else if (fam == 5) {   // one fixed letter per level, dense transitions: one word, very many runs; plus a few extra letters
    I.family = "few-letters-per-level/many-runs";
    for (int l = 1; l < n; l++) R.cnt[l] = rng.range(2, 4);
    for (int l = 0; l < n; l++) { int s0 = rng.range(0, k - 1); int extra = rng.coin(1, 2) ? rng.range(0, k - 1) : s0;
      for (int i = 0; i < R.cnt[l]; i++) for (int j = 0; j < R.cnt[l + 1]; j++) { if (rng.coin(7, 8)) add(l, i, s0, j); if (extra != s0 && rng.coin(1, 2)) add(l, i, extra, j); }
      for (int j = 0; j < R.cnt[l + 1]; j++) add(l, rng.range(0, R.cnt[l] - 1), s0, j); }
  } else {
    I.family = fam == 1 ? "heavy-overlap" : "random";
    for (int l = 0; l < n; l++) {
      for (int j = 0; j < R.cnt[l + 1]; j++) add(l, rng.range(0, R.cnt[l] - 1), rng.range(0, k - 1), j);
      for (int i = 0; i < R.cnt[l]; i++) for (int s = 0; s < k; s++) for (int j = 0; j < R.cnt[l + 1]; j++) if (rng.coin(dn, dd)) add(l, i, s, j);
    }
  }
  if (rng.coin(7, 8)) shuffleT(rng, R.tr);
  return buildAut(R, I.M);
}
// all words of length n, one state per level; order = natural (letter order) or shuffled
static void genAllWords(const Alpha& A, int n, Inst& I, Rng* rng, const std::string& name) {
  I.A = A; RawAut R; R.cnt.assign(n + 1, 1);
  for (int l = 0; l < n; l++) for (int s = 0; s < A.k; s++) R.tr.push_back({l, 0, s, 0});
  if (rng) shuffleT(*rng, R.tr);
  buildAut(R, I.M); I.family = name;
}
static Alpha lbAlpha(int w) { Alpha A; A.k = 2 * w; for (int a = 0; a < 2 * w; a++) for (int b = a + 1; b < 2 * w; b++) if (a / 2 != b / 2) A.setInd(a, b); return A; }

// ------------------------------------------------------------------ weights
static const char* WNAME[] = {"exact", "perturbed[1/2,3/2]", "wild[1/16,16]", "random-monotone", "all-ones", "under[1/8,1]", "over[1,8]", "perturbed-fine"};
static std::vector<Rat> makeWeights(Rng& rng, const Aut& M, const Ground& G, int mode) {
  std::vector<Rat> h0(M.nq), h(M.nq);
  for (int q = 0; q < M.nq; q++) {
    Rat c(G.C[q]);
    switch (mode) {
      case 0: h0[q] = c; break;
      case 1: h0[q] = c * Rat(8 + rng.range(0, 16), 16); break;                // [1/2,3/2]
      case 7: h0[q] = c * Rat(500 + rng.range(0, 1000), 1000); break;          // [1/2,3/2], fine grid
      case 2: { int e = rng.range(-4, 4); Rat f = e >= 0 ? Rat(1L << e) : Rat(1, 1L << (-e)); h0[q] = c * f * Rat(8 + rng.range(0, 8), 8); break; }
      case 3: h0[q] = Rat(0); break;                                           // filled below
      case 4: h0[q] = Rat(1); break;
      case 5: h0[q] = c * Rat(rng.range(1, 8), 8); break;
      case 6: h0[q] = c * Rat(rng.range(8, 64), 8); break;
    }
  }
  h0[M.qI] = Rat(1);
  for (int l = 0; l <= M.n; l++) for (int q : M.byLevel[l]) {
    Rat m = h0[q];
    for (auto& t : M.T) if (t.to == q) m = rmax(m, h[t.from]);
    if (mode == 3 && l > 0) { static const int mult[] = {0, 0, 0, 1, 1, 2, 4, 8, 24}; int r = rng.range(0, 8); m = m + m * Rat(mult[r], 2); }
    h[q] = m;
  }
  return h;
}
static bool validWeights(const Aut& M, const std::vector<Rat>& h) {
  if (h[M.qI] != Rat(1)) return false;
  for (auto& t : M.T) if (h[t.from] > h[t.to] || h[t.from].sgn() <= 0) return false;
  return true;
}

