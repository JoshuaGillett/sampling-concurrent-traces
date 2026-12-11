// pipe.hpp -- the pipeline implemented LITERALLY (not through the canonical-tree model):
//   (1a) brute-force membership oracle, (1b) GENERATE, (1c) level-restart counter, (1d) sampler.
// The only use of the tree model (Ground, from common.hpp) is for GROUND TRUTH and PREDICTIONS.
#pragma once
#include "common.hpp"
#include "gen.hpp"
#include <chrono>
#include <cmath>
#include <random>
#include <unordered_map>

static inline double nowSec() { using namespace std::chrono; return duration<double>(steady_clock::now().time_since_epoch()).count(); }

// ------------------------------------------------------------------ (1a) membership oracle
// child(ti, w): the "child test" for transition tau = T[ti] = (q',s,q) and a word w in S(q'):
// passes iff NO transition tau'' = (q'',s'',q) earlier than tau in the order has a word
// w'' in L(q'') with w''s'' ~ ws.  Brute force: the class of ws is enumerated by BFS over adjacent
// independent swaps (no normal form), and "u in L(q'')" is decided by simulating the NFA on u.
// Results are memoised per (transition, word); words are interned per state so that GENERATE can
// run on integer ids.  Every call of child() counts as one child test in the callers' counters.
struct Oracle {
  const Alpha& A; const Aut& M;
  std::vector<std::vector<int>> into, out;          // transition indices into / out of q, in ≺-order
  std::vector<std::vector<Word>> words;             // words[q][id]: interned words that passed a child test into q
  std::vector<std::unordered_map<std::string, int>> wid;
  std::vector<std::vector<int>> memo;               // memo[ti][id in words[from]]: -2 unknown, -1 fails, >=0 id of ws in words[to]
  long distinct = 0, rejected = 0;                  // distinct brute-force queries / of which rejected
  Oracle(const Alpha& A_, const Aut& M_) : A(A_), M(M_) {
    into.assign(M.nq, {}); out.assign(M.nq, {});
    for (size_t ti = 0; ti < M.T.size(); ti++) { into[M.T[ti].to].push_back((int)ti); out[M.T[ti].from].push_back((int)ti); }
    words.assign(M.nq, {}); wid.assign(M.nq, {}); memo.assign(M.T.size(), {});
    words[M.qI].push_back(Word()); wid[M.qI][Word()] = 0;
  }
  bool accepts(int q, const Word& u) const {       // u in L(q) ?  (NFA simulation from q_I)
    if ((int)u.size() != M.level[q]) return false;
    std::vector<char> cur(M.nq, 0), nxt(M.nq, 0); cur[M.qI] = 1;
    for (char c : u) { std::fill(nxt.begin(), nxt.end(), 0); bool any = false;
      for (auto& t : M.T) if (cur[t.from] && t.s == c) { nxt[t.to] = 1; any = true; }
      if (!any) return false; cur.swap(nxt); }
    return cur[q] != 0;
  }
  // mem: does ws reach q through a transition earlier than T[ti], up to trace equivalence?
  bool mem(int ti, const Word& ws) const {
    int q = M.T[ti].to; if (into[q].empty() || into[q][0] >= ti) return false;
    std::set<Word> cls = bfsClass(A, ws);
    for (const Word& v : cls) { Word u = v.substr(0, v.size() - 1);
      for (int tj : into[q]) { if (tj >= ti) break; if (M.T[tj].s == v.back() && accepts(M.T[tj].from, u)) return true; } }
    return false;
  }
  int child(int ti, int w) {
    std::vector<int>& m = memo[ti]; const Trans& tr = M.T[ti];
    if ((int)m.size() <= w) m.resize(words[tr.from].size(), -2);
    if (m[w] != -2) return m[w];
    distinct++;
    Word ws = words[tr.from][w] + (char)tr.s;
    if (mem(ti, ws)) { rejected++; return m[w] = -1; }
    auto it = wid[tr.to].find(ws); int id;
    if (it == wid[tr.to].end()) { id = (int)words[tr.to].size(); words[tr.to].push_back(ws); wid[tr.to][ws] = id; } else id = it->second;
    return m[w] = id;
  }
};

// ------------------------------------------------------------------ coin sources
struct RngCoins {      // statistical runs: double weights, mt19937_64
  std::mt19937_64& g;
  bool flip(double num, double den) { if (num >= den) return true; return (double)(g() >> 11) * (1.0 / 9007199254740992.0) * den < num; }
};
struct EnumCoins {     // exact runs: Rat weights, exhaustive enumeration of all coin sequences (DFS by replay)
  std::vector<char> choice; size_t pos = 0; Rat prob{1};
  void begin() { pos = 0; prob = Rat(1); }
  bool flip(const Rat& num, const Rat& den) {
    if (num >= den) return true;
    bool c; if (pos < choice.size()) c = choice[pos] != 0; else { choice.push_back(1); c = true; }
    pos++; Rat p = num / den; prob *= c ? p : Rat(1) - p; return c;
  }
  bool next() { while (!choice.empty() && choice.back() == 0) choice.pop_back(); if (choice.empty()) return false; choice.back() = 0; return true; }
};

// ------------------------------------------------------------------ (1b) GENERATE(h, upTo)
// S(q_I) = {λ}; for each level i <= upTo and q in level i: for each transition (q',s,q) in ≺-order and each
// w in S(q'): if the child test passes, keep ws with probability h(q')/h(q).
// tests is incremented once per child test.  If testCap >= 0 and one more test than testCap would be
// needed, returns false (abort).
template <class W, class Coins>
static bool generate(Oracle& O, const std::vector<W>& h, int upTo, Coins& coins, std::vector<std::vector<int>>& S, long& tests, long testCap = -1) {
  const Aut& M = O.M;
  for (auto& v : S) v.clear();
  S[M.qI].push_back(0);
  for (int l = 1; l <= upTo; l++) for (int q : M.byLevel[l]) for (int ti : O.into[q]) {
    int from = M.T[ti].from;
    for (int w : S[from]) {
      if (testCap >= 0 && tests >= testCap) return false;
      tests++;
      int c = O.child(ti, w); if (c < 0) continue;
      if (coins.flip(h[from], h[q])) S[q].push_back(c);
    }
  }
  return true;
}
// X(q) for the states q of level lvl, given the sets S of one run of GENERATE(h, lvl-1):
// number of pairs (tau=(q',s,q), w in S(q')) that pass the child test AND an independent coin of bias h(q')/g(q).
template <class W, class Coins>
static void levelCounts(Oracle& O, const std::vector<W>& h, const std::vector<W>& g, int lvl, Coins& coins, const std::vector<std::vector<int>>& S, std::vector<long>& X, long& tests) {
  const Aut& M = O.M; const std::vector<int>& lev = M.byLevel[lvl]; X.assign(lev.size(), 0);
  for (size_t qi = 0; qi < lev.size(); qi++) { int q = lev[qi];
    for (int ti : O.into[q]) { int from = M.T[ti].from;
      for (int w : S[from]) { tests++; if (O.child(ti, w) >= 0 && coins.flip(h[from], g[q])) X[qi]++; } } }
}

// ------------------------------------------------------------------ (1c) level-restart counter
// "a median" of gamma batch means: the lower median (element (gamma-1)/2 of the sorted means).
static std::vector<double> counter(Oracle& O, long beta, int gamma, std::mt19937_64& rng, long* testsOut = nullptr) {
  const Aut& M = O.M; std::vector<double> h(M.nq, 0.0), g(M.nq, 0.0); h[M.qI] = 1.0;
  RngCoins coins{rng}; std::vector<std::vector<int>> S(M.nq); long tests = 0; long alpha = beta * gamma; std::vector<long> X;
  for (int i = 1; i <= M.n; i++) {
    const std::vector<int>& lev = M.byLevel[i];
    for (int q : lev) { double m = 0; for (int ti : O.into[q]) m = std::max(m, h[M.T[ti].from]); g[q] = m; }
    std::vector<std::vector<long>> bs(lev.size(), std::vector<long>(gamma, 0));
    for (long r = 0; r < alpha; r++) {
      generate(O, h, i - 1, coins, S, tests);
      levelCounts(O, h, g, i, coins, S, X, tests);
      long b = r / beta; for (size_t qi = 0; qi < lev.size(); qi++) bs[qi][b] += X[qi];
    }
    for (size_t qi = 0; qi < lev.size(); qi++) { int q = lev[qi];
      std::vector<double> means(gamma); for (int b = 0; b < gamma; b++) means[b] = (double)bs[qi][b] / (double)beta;
      std::sort(means.begin(), means.end()); double m = means[(gamma - 1) / 2];
      double Nhat = g[q] * m; h[q] = std::max(g[q], Nhat); }
  }
  if (testsOut) *testsOut = tests;
  return h;
}
static bool validD(const Aut& M, const std::vector<double>& h) {
  if (h[M.qI] != 1.0) return false;
  for (auto& t : M.T) if (!(h[t.from] > 0) || !(h[t.from] <= h[t.to])) return false;
  return true;
}
static long betaThm(double eps, long K, int n) { return (long)std::ceil(8.0 * (1 + eps) * (double)K * n / (eps * eps) - 1e-9); }
static int gammaThm(int nq, double delta) { return (int)std::ceil(2.0 * std::log(nq / delta) / std::log(16.0 / 7.0) - 1e-9); }

// ------------------------------------------------------------------ (1d) sampler
struct AttemptStats { long attempts = 0, aborts = 0; long long tests = 0; long success = 0; };   // tests is 64-bit: long is 32-bit on Windows and overflowed in t3
// one ATTEMPT: returns id (in O.words[qF]) of the output word or -1 for ⊥
static int attempt(Oracle& O, const std::vector<double>& h, long Mcap, std::mt19937_64& rng, std::vector<std::vector<int>>& S, AttemptStats& st) {
  const Aut& M = O.M; RngCoins coins{rng}; long tests = 0; st.attempts++;
  bool ok = generate(O, h, M.n, coins, S, tests, (long)M.T.size() * Mcap);
  st.tests += tests;
  if (!ok || (long)S[M.qF].size() > Mcap) { st.aborts++; return -1; }
  uint64_t i = (uint64_t)(((unsigned __int128)rng() * (unsigned __int128)Mcap) >> 64);   // uniform in {0..Mcap-1}
  if (i < S[M.qF].size()) { st.success++; return S[M.qF][i]; }
  return -1;
}
static int sample(Oracle& O, const std::vector<double>& h, long Mcap, long r, std::mt19937_64& rng, std::vector<std::vector<int>>& S, AttemptStats& st) {
  for (long a = 0; a < r; a++) { int x = attempt(O, h, Mcap, rng, S, st); if (x >= 0) return x; }
  return -1;
}

// ------------------------------------------------------------------ exact factorization number K(n) of (Σ, I)
// max over all traces t of length <= n and all j of #{prefixes of t of size j}; brute force over all words.
static long factorizationNumber(const Alpha& A, int n) {
  long best = 1;
  for (int len = 0; len <= n; len++) { long total = 1; for (int i = 0; i < len; i++) total *= A.k;
    for (long code = 0; code < total; code++) { Word w(len, 0); long c = code; for (int i = 0; i < len; i++) { w[i] = (char)(c % A.k); c /= A.k; }
      if (lexnf(A, w) != w) continue;
      std::vector<long> pc = prefixCounts(A, w); for (long v : pc) best = std::max(best, v); } }
  return best;
}

// ------------------------------------------------------------------ fixed instance lists
struct NamedInst { Inst I; std::string name; };
static void addAllWords(std::vector<NamedInst>& v, const Alpha& A, int n, Rng* rng, const std::string& name) {
  NamedInst x; genAllWords(A, n, x.I, rng, name); x.name = name + " n=" + std::to_string(n) + (rng ? " (order shuffled)" : ""); v.push_back(x);
}
static std::vector<NamedInst> t1Instances() {
  std::vector<NamedInst> v; Rng rs(777);
  addAllWords(v, lbAlpha(1), 5, nullptr, "binprod w=1 (1 state/level)");
  addAllWords(v, lbAlpha(1), 7, &rs, "binprod w=1 (1 state/level)");
  addAllWords(v, lbAlpha(2), 3, nullptr, "binprod w=2 (1 state/level)");
  addAllWords(v, lbAlpha(2), 4, &rs, "binprod w=2 (1 state/level)");
  addAllWords(v, lbAlpha(2), 5, nullptr, "binprod w=2 (1 state/level)");
  addAllWords(v, lbAlpha(2), 6, &rs, "binprod w=2 (1 state/level)");
  addAllWords(v, lbAlpha(3), 4, nullptr, "binprod w=3 (1 state/level; 6 letters)");
  addAllWords(v, Alpha::fromMask(2, 1), 6, nullptr, "allwords k=2 complete-I");
  addAllWords(v, Alpha::fromMask(2, 1), 7, &rs, "allwords k=2 complete-I");
  addAllWords(v, Alpha::fromMask(3, 0), 4, nullptr, "allwords k=3 empty-I");
  addAllWords(v, Alpha::fromMask(3, 7), 5, nullptr, "allwords k=3 complete-I");
  addAllWords(v, Alpha::fromMask(3, 7), 7, &rs, "allwords k=3 complete-I");
  addAllWords(v, Alpha::fromMask(3, 1), 5, &rs, "allwords k=3 I={ab}");
  addAllWords(v, Alpha::fromMask(3, 3), 5, nullptr, "allwords k=3 I={ab,ac}");
  addAllWords(v, Alpha::fromMask(4, 63), 5, &rs, "allwords k=4 complete-I");
  addAllWords(v, Alpha::fromMask(4, 41), 4, nullptr, "allwords k=4 I={ab,bc,cd}");
  Rng rng(20261208); static const int fams[] = {0, 1, 2, 5, 1, 0, 5, 1}; int it = 0, got = 0;
  while (got < 20) { NamedInst x; int f = fams[it++ % 8]; if (!genRandom(rng, x.I, f, 7, 4)) continue; if (x.I.M.n < 3) continue;
    Ground G; buildGround(x.I.A, x.I.M, G); if (G.C[x.I.M.qF] < 3 || G.nodes.size() > 3000) continue;
    x.name = "random#" + std::to_string(got) + " [" + x.I.family + "]"; v.push_back(x); got++; }
  return v;
}
static std::vector<NamedInst> t3Instances() {
  std::vector<NamedInst> v; Rng rs(778);
  addAllWords(v, lbAlpha(2), 4, nullptr, "binprod w=2 (1 state/level)");        // C = 80
  addAllWords(v, lbAlpha(2), 5, &rs, "binprod w=2 (1 state/level)");            // C = 192
  addAllWords(v, lbAlpha(1), 6, nullptr, "binprod w=1 (1 state/level)");        // C = 64
  addAllWords(v, Alpha::fromMask(3, 7), 7, &rs, "allwords k=3 complete-I");     // C = 36
  addAllWords(v, Alpha::fromMask(4, 63), 6, nullptr, "allwords k=4 complete-I"); // C = 84
  addAllWords(v, Alpha::fromMask(3, 1), 4, &rs, "allwords k=3 I={ab}");
  addAllWords(v, Alpha::fromMask(4, 41), 3, nullptr, "allwords k=4 I={ab,bc,cd}");
  Rng rng(20261209); static const int fams[] = {1, 5, 0, 1, 2, 5, 1, 0}; int it = 0, got = 0;
  while (got < 9) { NamedInst x; int f = fams[it++ % 8]; if (!genRandom(rng, x.I, f, 7, 4)) continue; if (x.I.M.n < 3) continue;
    Ground G; buildGround(x.I.A, x.I.M, G); long c = G.C[x.I.M.qF]; if (c < 5 || c > 200 || G.nodes.size() > 1500) continue;
    x.name = "random#" + std::to_string(got) + " [" + x.I.family + "]"; v.push_back(x); got++; }
  return v;
}
static std::string indStr(const Alpha& A) { std::string d = A.describe(); return d.substr(d.find("I=")); }
