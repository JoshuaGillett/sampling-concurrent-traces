// common.hpp -- shared exact-arithmetic core for the validation programs.
// Everything that decides pass/fail uses GMP integers/rationals (no floating point).
#pragma once
#include <gmp.h>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <set>
#include <string>
#include <vector>
#include <functional>

// ---------------------------------------------------------------- rationals
struct Rat {
  mpq_t v;
  Rat() { mpq_init(v); }
  Rat(long n) { mpq_init(v); mpq_set_si(v, n, 1); }
  Rat(long n, long d) { mpq_init(v); mpq_set_si(v, n, (unsigned long)d); mpq_canonicalize(v); }
  Rat(const Rat& o) { mpq_init(v); mpq_set(v, o.v); }
  Rat(Rat&& o) noexcept { mpq_init(v); mpq_swap(v, o.v); }
  Rat& operator=(const Rat& o) { if (this != &o) mpq_set(v, o.v); return *this; }
  Rat& operator=(Rat&& o) noexcept { mpq_swap(v, o.v); return *this; }
  ~Rat() { mpq_clear(v); }
  Rat operator+(const Rat& o) const { Rat r; mpq_add(r.v, v, o.v); return r; }
  Rat operator-(const Rat& o) const { Rat r; mpq_sub(r.v, v, o.v); return r; }
  Rat operator*(const Rat& o) const { Rat r; mpq_mul(r.v, v, o.v); return r; }
  Rat operator/(const Rat& o) const { assert(mpq_sgn(o.v) != 0); Rat r; mpq_div(r.v, v, o.v); return r; }
  Rat& operator+=(const Rat& o) { mpq_add(v, v, o.v); return *this; }
  Rat& operator-=(const Rat& o) { mpq_sub(v, v, o.v); return *this; }
  Rat& operator*=(const Rat& o) { mpq_mul(v, v, o.v); return *this; }
  bool operator<(const Rat& o) const { return mpq_cmp(v, o.v) < 0; }
  bool operator<=(const Rat& o) const { return mpq_cmp(v, o.v) <= 0; }
  bool operator>(const Rat& o) const { return mpq_cmp(v, o.v) > 0; }
  bool operator>=(const Rat& o) const { return mpq_cmp(v, o.v) >= 0; }
  bool operator==(const Rat& o) const { return mpq_equal(v, o.v) != 0; }
  bool operator!=(const Rat& o) const { return mpq_equal(v, o.v) == 0; }
  int sgn() const { return mpq_sgn(v); }
  bool isZero() const { return mpq_sgn(v) == 0; }
  double dbl() const { return mpq_get_d(v); }   // for DISPLAY only
  std::string str() const { char* s = mpq_get_str(nullptr, 10, v); std::string r(s); free(s); return r; }
};
static inline Rat rmax(const Rat& a, const Rat& b) { return a < b ? b : a; }
static inline Rat rpow(const Rat& a, int k) { Rat r(1); for (int i = 0; i < k; i++) r *= a; return r; }
static inline Rat rfact(int k) { Rat r(1); for (int i = 2; i <= k; i++) r *= Rat(i); return r; }

// Rigorous enclosure of exp(x) for rational x >= 0:  lo/2^P <= exp(x) <= hi/2^P.
// Method: x = y*2^s with y <= 1/2; Taylor series of exp(y) in fixed point with directed
// rounding (lower: truncated partial sum with floors; upper: ceilings + rigorous remainder
// 2*y^(N+1)/(N+1)! valid for y<=1/2), then s squarings with directed rounding.
static const int EXP_P = 192;
struct ExpEncl { mpz_t lo, hi; ExpEncl() { mpz_init(lo); mpz_init(hi); } ~ExpEncl() { mpz_clear(lo); mpz_clear(hi); }
  ExpEncl(const ExpEncl&) = delete; };
static inline void exp_enclosure(const Rat& x, ExpEncl& e) {
  assert(x.sgn() >= 0);
  if (x.sgn() == 0) { mpz_set_ui(e.lo, 1); mpz_mul_2exp(e.lo, e.lo, EXP_P); mpz_set(e.hi, e.lo); return; }   // exp(0)=1 exactly
  // choose s with x/2^s <= 1/2
  int s = 0; { Rat y = x; Rat half(1, 2); while (y > half) { y = y / Rat(2); s++; } }
  mpz_t num, den, Xlo, Xhi, tlo, thi, slo, shi, one;
  mpz_inits(num, den, Xlo, Xhi, tlo, thi, slo, shi, one, NULL);
  mpz_set(num, mpq_numref(x.v)); mpz_set(den, mpq_denref(x.v));
  mpz_mul_2exp(num, num, EXP_P);          // x * 2^P
  mpz_mul_2exp(den, den, s);              // / 2^s
  mpz_fdiv_q(Xlo, num, den); mpz_cdiv_q(Xhi, num, den);
  mpz_set_ui(one, 1); mpz_mul_2exp(one, one, EXP_P);
  mpz_set(tlo, one); mpz_set(thi, one); mpz_set(slo, one); mpz_set(shi, one);
  const int N = 40;   // remainder 2*y^41/41! < 2^-200 for y<=1/2
  for (int i = 1; i <= N + 1; i++) {
    mpz_mul(tlo, tlo, Xlo); mpz_fdiv_q_2exp(tlo, tlo, EXP_P); mpz_fdiv_q_ui(tlo, tlo, i);
    mpz_mul(thi, thi, Xhi); mpz_cdiv_q_2exp(thi, thi, EXP_P); mpz_cdiv_q_ui(thi, thi, i);
    if (i <= N) { mpz_add(slo, slo, tlo); mpz_add(shi, shi, thi); }
    else { mpz_addmul_ui(shi, thi, 2); mpz_add_ui(shi, shi, 1); }   // remainder bound
  }
  for (int i = 0; i < s; i++) {
    mpz_mul(slo, slo, slo); mpz_fdiv_q_2exp(slo, slo, EXP_P);
    mpz_mul(shi, shi, shi); mpz_cdiv_q_2exp(shi, shi, EXP_P);
  }
  mpz_set(e.lo, slo); mpz_set(e.hi, shi);
  mpz_clears(num, den, Xlo, Xhi, tlo, thi, slo, shi, one, NULL);
}
// Decide  p * exp(x) <= c   rigorously.  returns +1 = certainly true, -1 = certainly false, 0 = undecided.
// Also returns (via ratio_ub) a rational UPPER bound on p*exp(x)/c.
static inline int cmp_p_exp_le(const Rat& p, const Rat& x, const Rat& c, Rat* ratio_ub = nullptr) {
  ExpEncl e; exp_enclosure(x, e);
  Rat hi, lo; mpq_set_z(hi.v, e.hi); mpq_set_z(lo.v, e.lo);
  Rat scale; mpz_set_ui(mpq_numref(scale.v), 1); mpz_mul_2exp(mpq_denref(scale.v), mpq_denref(scale.v), EXP_P); mpq_canonicalize(scale.v);
  hi *= scale; lo *= scale;
  if (ratio_ub) *ratio_ub = p * hi / c;
  if (p * hi <= c) return 1;
  if (p * lo > c) return -1;
  return 0;
}

// ---------------------------------------------------------------- RNG (deterministic, portable)
struct Rng {
  uint64_t s;
  explicit Rng(uint64_t seed) : s(seed * 0x9E3779B97F4A7C15ULL + 0x1234567ULL) { next(); next(); }
  uint64_t next() { s ^= s << 13; s ^= s >> 7; s ^= s << 17; return s * 0x2545F4914F6CDD1DULL; }
  int range(int lo, int hi) { return lo + (int)((next() >> 11) % (uint64_t)(hi - lo + 1)); } // inclusive
  bool coin(int num, int den) { return range(0, den - 1) < num; }
};

// ---------------------------------------------------------------- concurrent alphabet / traces
typedef std::string Word;   // letters are chars with values 0..k-1
struct Alpha {
  int k = 0;
  bool ind[8][8] = {};
  void setInd(int a, int b) { ind[a][b] = ind[b][a] = true; }
  // graph number m: bit index enumerates pairs (a<b) in lexicographic order
  static Alpha fromMask(int k, unsigned m) {
    Alpha A; A.k = k; int bit = 0;
    for (int a = 0; a < k; a++) for (int b = a + 1; b < k; b++, bit++) if (m >> bit & 1) A.setInd(a, b);
    return A;
  }
  int width() const {   // max clique of the independence graph (>=1)
    int best = 1;
    for (unsigned S = 1; S < (1u << k); S++) {
      bool ok = true;
      for (int a = 0; a < k && ok; a++) if (S >> a & 1) for (int b = a + 1; b < k; b++) if ((S >> b & 1) && !ind[a][b]) { ok = false; break; }
      if (ok) best = std::max(best, __builtin_popcount(S));
    }
    return best;
  }
  std::string describe() const {
    std::string r = "k=" + std::to_string(k) + " I={";
    bool first = true;
    for (int a = 0; a < k; a++) for (int b = a + 1; b < k; b++) if (ind[a][b]) {
      if (!first) r += ","; first = false; r += (char)('a' + a); r += (char)('a' + b); }
    return r + "}";
  }
};
static inline std::string show(const Word& w) { std::string r; for (char c : w) r += (char)('a' + c); if (r.empty()) r = "λ"; return r; }

// Lexicographic normal form: the lexicographically least word of the class.
// Greedy: repeatedly remove the least letter a that has an occurrence all of whose
// predecessors (in the remaining word) are independent of a.
static inline Word lexnf(const Alpha& A, const Word& w) {
  Word rem = w, out; out.reserve(w.size());
  while (!rem.empty()) {
    int bestPos = -1, bestLet = 99;
    // blocked[a] = some letter dependent on a (or a itself) has been seen
    bool seenDep[8] = {};
    for (size_t i = 0; i < rem.size(); i++) {
      int a = rem[i];
      if (!seenDep[a] && a < bestLet) { bestLet = a; bestPos = (int)i; }
      for (int b = 0; b < A.k; b++) if (!A.ind[a][b]) seenDep[b] = true;   // includes b==a
    }
    out.push_back((char)bestLet); rem.erase(rem.begin() + bestPos);
  }
  return out;
}
// Independent ground truth: full class by BFS over adjacent independent swaps.
static inline std::set<Word> bfsClass(const Alpha& A, const Word& w) {
  std::set<Word> seen{w}; std::vector<Word> st{w};
  while (!st.empty()) {
    Word u = st.back(); st.pop_back();
    for (size_t i = 0; i + 1 < u.size(); i++) if (A.ind[(int)u[i]][(int)u[i + 1]]) {
      Word v = u; std::swap(v[i], v[i + 1]);
      if (seen.insert(v).second) st.push_back(v);
    }
  }
  return seen;
}
// number of prefixes (order ideals) of each size of the trace [w]; cnt[j], j=0..n
static inline std::vector<long> prefixCounts(const Alpha& A, const Word& w) {
  int n = (int)w.size();
  std::vector<uint32_t> ideals{0};
  for (int i = 0; i < n; i++) {
    uint32_t pred = 0;
    for (int j = 0; j < i; j++) if (!A.ind[(int)w[j]][(int)w[i]]) pred |= 1u << j;
    size_t m = ideals.size();
    for (size_t x = 0; x < m; x++) if ((ideals[x] & pred) == pred) ideals.push_back(ideals[x] | (1u << i));
  }
  std::vector<long> cnt(n + 1, 0);
  for (uint32_t I : ideals) cnt[__builtin_popcount(I)]++;
  return cnt;
}

// ---------------------------------------------------------------- layered automaton
struct Trans { int from, s, to; };
struct Aut {
  int n = 0;                       // number of levels is n+1 (0..n)
  int nq = 0;
  std::vector<int> level;          // level of each state
  std::vector<std::vector<int>> byLevel;
  std::vector<Trans> T;            // index = rank in the total order ≺
  int qI = 0, qF = 0;
  std::string describe() const {
    std::string r = "n=" + std::to_string(n) + " |Q|=" + std::to_string(nq) + " qI=" + std::to_string(qI) + " qF=" + std::to_string(qF) + "\n  levels:";
    for (int l = 0; l <= n; l++) { r += " L" + std::to_string(l) + "={"; for (size_t i = 0; i < byLevel[l].size(); i++) { if (i) r += ","; r += std::to_string(byLevel[l][i]); } r += "}"; }
    r += "\n  transitions in ≺-order:";
    for (auto& t : T) { r += " (" + std::to_string(t.from) + "," + (char)('a' + t.s) + "," + std::to_string(t.to) + ")"; }
    return r;
  }
};
// Build from a raw description; trims states that cannot reach the final state; renumbers.
// rawLevels[l] = number of states at level l; raw transitions between (l,i)->(l+1,j).
struct RawAut { std::vector<int> cnt; struct RT { int l, i, s, j; }; std::vector<RT> tr; int finalIdx = 0; };
static inline bool buildAut(const RawAut& R, Aut& A) {
  int n = (int)R.cnt.size() - 1;
  std::vector<std::vector<int>> id(n + 1);
  // reachable from initial
  std::vector<std::vector<char>> fw(n + 1), bw(n + 1);
  for (int l = 0; l <= n; l++) { fw[l].assign(R.cnt[l], 0); bw[l].assign(R.cnt[l], 0); }
  fw[0][0] = 1;
  for (int l = 0; l < n; l++) for (auto& t : R.tr) if (t.l == l && fw[l][t.i]) fw[l + 1][t.j] = 1;
  bw[n][R.finalIdx] = 1;
  for (int l = n - 1; l >= 0; l--) for (auto& t : R.tr) if (t.l == l && bw[l + 1][t.j]) bw[l][t.i] = 1;
  if (!(fw[n][R.finalIdx] && bw[0][0])) return false;
  A = Aut(); A.n = n; A.byLevel.assign(n + 1, {});
  for (int l = 0; l <= n; l++) { id[l].assign(R.cnt[l], -1);
    for (int i = 0; i < R.cnt[l]; i++) if (fw[l][i] && bw[l][i]) { id[l][i] = A.nq++; A.level.push_back(l); A.byLevel[l].push_back(id[l][i]); } }
  std::set<std::tuple<int, int, int>> seen;
  for (auto& t : R.tr) { int a = id[t.l][t.i], b = id[t.l + 1][t.j]; if (a < 0 || b < 0) continue;
    if (seen.insert({a, t.s, b}).second) A.T.push_back({a, t.s, b}); }
  A.qI = id[0][0]; A.qF = id[n][R.finalIdx];
  return true;
}

// ---------------------------------------------------------------- brute-force ground truth + canonical tree
struct Node {
  Word t;            // lex normal form of the trace
  int q;             // state
  int parent = -1;   // node id
  int ctrans = -1;   // canonical transition (index into T)
  int depth = 0;
  Word can;          // canonical word
  std::vector<int> children;
};
struct Ground {
  const Alpha* A; const Aut* M;
  std::vector<std::set<Word>> L;                 // L(q): words
  std::vector<std::map<Word, int>> nodeOf;       // per state: trace nf -> node id
  std::vector<long> C;                           // C(q)
  std::vector<Node> nodes;                       // node 0 = root
  std::vector<std::vector<int>> nodesOfState;    // N_q
  std::vector<std::set<Word>> transImg;          // per transition: { nf(w s) : w in L(from) }
  bool f3_ok = true; std::string f3_msg;
  long f3_checks = 0;
};
// Build everything literally from the definitions.
static inline void buildGround(const Alpha& A, const Aut& M, Ground& G) {
  G.A = &A; G.M = &M;
  G.L.assign(M.nq, {}); G.nodeOf.assign(M.nq, {}); G.C.assign(M.nq, 0); G.nodesOfState.assign(M.nq, {});
  G.transImg.assign(M.T.size(), {}); G.nodes.clear();
  G.L[M.qI].insert(Word());
  for (int l = 1; l <= M.n; l++) for (auto& t : M.T) if (M.level[t.to] == l) for (auto& w : G.L[t.from]) G.L[t.to].insert(w + (char)t.s);
  // root
  { Node r; r.t = Word(); r.q = M.qI; G.nodes.push_back(r); G.nodeOf[M.qI][Word()] = 0; G.nodesOfState[M.qI].push_back(0); G.C[M.qI] = 1; }
  for (int l = 1; l <= M.n; l++) for (int q : M.byLevel[l]) {
    // for each trace t of q: scan transitions into q in ≺-order; W = {w in L(q') : w s in t}
    std::map<Word, int> traces;   // all traces of q (nf)
    for (auto& w : G.L[q]) traces[lexnf(A, w)] = -1;
    // per transition: map t -> set of nf(w) for w in W
    std::map<Word, std::pair<int, std::set<Word>>> best;   // t -> (first transition idx, set of parent classes)
    for (size_t ti = 0; ti < M.T.size(); ti++) { auto& tr = M.T[ti]; if (tr.to != q) continue;
      for (auto& w : G.L[tr.from]) {
        Word t = lexnf(A, w + (char)tr.s);
        G.transImg[ti].insert(t);
        auto it = best.find(t);
        if (it == best.end()) best[t] = {(int)ti, {lexnf(A, w)}};
        else if (it->second.first == (int)ti) it->second.second.insert(lexnf(A, w));
      } }
    for (auto& kv : traces) {
      const Word& t = kv.first;
      auto it = best.find(t);
      G.f3_checks++;
      if (it == best.end()) { G.f3_ok = false; G.f3_msg = "no canonical transition for trace " + show(t) + " at state " + std::to_string(q); continue; }
      if (it->second.second.size() != 1) { G.f3_ok = false; G.f3_msg = "W meets several classes for trace " + show(t) + " at state " + std::to_string(q); }
      int ti = it->second.first; const Word& tp = *it->second.second.begin();
      auto pit = G.nodeOf[M.T[ti].from].find(tp);
      if (pit == G.nodeOf[M.T[ti].from].end()) { G.f3_ok = false; G.f3_msg = "parent class not a node"; continue; }
      Node x; x.t = t; x.q = q; x.parent = pit->second; x.ctrans = ti; x.depth = l;
      x.can = G.nodes[x.parent].can + (char)M.T[ti].s;
      // can(x) must be a word of L(q) lying in t
      if (lexnf(A, x.can) != t || !G.L[q].count(x.can)) { G.f3_ok = false; G.f3_msg = "can(x) not in t ∩ L(q)"; }
      // t' . s = t
      if (lexnf(A, tp + (char)M.T[ti].s) != t) { G.f3_ok = false; G.f3_msg = "t'.s != t"; }
      int id = (int)G.nodes.size(); G.nodes.push_back(x); G.nodes[x.parent].children.push_back(id);
      G.nodeOf[q][t] = id; G.nodesOfState[q].push_back(id);
    }
    G.C[q] = (long)traces.size();
  }
}
// D(a,q) for all nodes a, for a fixed q: number of nodes of N_q in the subtree of a.
static inline std::vector<long> computeD(const Ground& G, int q) {
  std::vector<long> D(G.nodes.size(), 0);
  for (int x : G.nodesOfState[q]) D[x] = 1;
  for (int i = (int)G.nodes.size() - 1; i >= 1; i--) D[G.nodes[i].parent] += D[i];   // children have larger ids (level order)
  return D;
}

// ---------------------------------------------------------------- polynomials over Rat
typedef std::vector<Rat> Poly;
static inline Poly pmul(const Poly& a, const Poly& b) {
  if (a.empty() || b.empty()) return {};
  Poly r(a.size() + b.size() - 1);
  for (size_t i = 0; i < a.size(); i++) if (!a[i].isZero()) for (size_t j = 0; j < b.size(); j++) if (!b[j].isZero()) { Rat t = a[i] * b[j]; r[i + j] += t; }
  while (r.size() > 1 && r.back().isZero()) r.pop_back();
  return r;
}
// 1 - rho + rho * g
static inline Poly thin(const Poly& g, const Rat& rho) {
  Poly r(g.size());
  for (size_t i = 0; i < g.size(); i++) r[i] = g[i] * rho;
  r[0] += Rat(1) - rho;
  return r;
}
