// s2_factor.cpp -- F1 (cancellation), normal-form cross-checks, and S2a/S2b/S2c
// (exact factorization numbers) by exhaustive enumeration.  All decisions in integers.
//
// usage: s2_factor [maxLen4=10] [maxLenChain=8]
#include "common.hpp"
#include <tuple>
typedef unsigned __int128 u128;
static u128 ipow(u128 b, int e) { u128 r = 1; for (int i = 0; i < e; i++) { r *= b; } return r; }

// ---------- part 0: normal form vs BFS closure; prefixCounts vs brute force
static void crossCheckNF(int k, int maxLen, long& words, long& classes, long& fails, long& pcChecks, long& pcFails) {
  for (unsigned m = 0; m < (1u << (k * (k - 1) / 2)); m++) {
    Alpha A = Alpha::fromMask(k, m);
    for (int len = 0; len <= maxLen; len++) {
      std::set<Word> seen;
      long total = 1; for (int i = 0; i < len; i++) total *= k;
      for (long code = 0; code < total; code++) {
        Word w(len, 0); long c = code; for (int i = 0; i < len; i++) { w[i] = (char)(c % k); c /= k; }
        words++;
        if (seen.count(w)) continue;
        std::set<Word> cls = bfsClass(A, w); classes++;
        const Word& mn = *cls.begin();
        for (auto& v : cls) { seen.insert(v); if (lexnf(A, v) != mn) fails++; }
        // prefix counts by brute force: distinct classes of length-j prefixes of class members
        if (len <= 7) {
          std::vector<std::set<Word>> pref(len + 1);
          for (auto& v : cls) for (int j = 0; j <= len; j++) pref[j].insert(lexnf(A, v.substr(0, j)));
          std::vector<long> pc = prefixCounts(A, mn);
          pcChecks++;
          for (int j = 0; j <= len; j++) if ((long)pref[j].size() != pc[j]) { pcFails++; break; }
          // also: number of pairs (t1,t2) with t1 t2 = t, |t1| = j, counted directly as pairs
          std::vector<std::set<std::pair<Word, Word>>> pairs(len + 1);
          for (auto& v : cls) for (int j = 0; j <= len; j++) pairs[j].insert({lexnf(A, v.substr(0, j)), lexnf(A, v.substr(j))});
          for (int j = 0; j <= len; j++) if ((long)pairs[j].size() != pc[j]) { pcFails++; break; }
        }
      }
    }
  }
}

// ---------- part 1: F1 cancellation, exhaustive
static void checkF1(int k, int maxLen, long& pairsChecked, long& fails) {
  for (unsigned m = 0; m < (1u << (k * (k - 1) / 2)); m++) {
    Alpha A = Alpha::fromMask(k, m);
    for (int len = 0; len <= maxLen; len++) {
      long total = 1; for (int i = 0; i < len; i++) total *= k;
      // right: (s, nf(u s)) -> nf(u) must be a function; left: (s, nf(s u)) -> nf(u)
      std::vector<std::map<Word, Word>> R(k), Lm(k);
      for (long code = 0; code < total; code++) {
        Word u(len, 0); long c = code; for (int i = 0; i < len; i++) { u[i] = (char)(c % k); c /= k; }
        Word nu = lexnf(A, u);
        for (int s = 0; s < k; s++) {
          Word a = lexnf(A, u + (char)s), b = lexnf(A, Word(1, (char)s) + u);
          auto ia = R[s].find(a); if (ia == R[s].end()) R[s][a] = nu; else if (ia->second != nu) fails++;
          auto ib = Lm[s].find(b); if (ib == Lm[s].end()) Lm[s][b] = nu; else if (ib->second != nu) fails++;
          pairsChecked += 2;
        }
      }
    }
  }
}

// ---------- part 2: factorization numbers
struct Stats {
  int k, w; std::string name;
  std::vector<std::vector<long>> K;     // K[n][j] = max over traces of length n of #prefixes of size j
  std::vector<long> ntraces;
  long s2b_fail = 0, s2c_fail = 0, s2c2_fail = 0, chain_fail = 0, widthform_fail = 0, tracewidth_gt = 0;
  long chain_checked = 0;
  Word s2b_witness; int s2b_wn = -1;
  std::vector<Word> argmax; std::vector<long> best;   // witness trace for max_j K[n][j]
};
static Alpha gA; static int gMaxLen, gChainLen; static Stats* gS; static int gW;
// min chain partition of the trace poset of w (positions; i<j comparable iff connected by dependence chain)
static int chainPartition(const Alpha& A, const Word& w, std::vector<int>& sizes) {
  int n = (int)w.size(); bool lt[16][16] = {};
  for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) if (!A.ind[(int)w[i]][(int)w[j]]) lt[i][j] = true;
  for (int m = 0; m < n; m++) for (int i = 0; i < n; i++) if (lt[i][m]) for (int j = 0; j < n; j++) if (lt[m][j]) lt[i][j] = true;
  int matchR[16], matchL[16]; for (int i = 0; i < n; i++) matchR[i] = matchL[i] = -1;
  std::function<bool(int, std::vector<char>&)> aug = [&](int u, std::vector<char>& vis) -> bool {
    for (int v = 0; v < n; v++) if (lt[u][v] && !vis[v]) { vis[v] = 1; if (matchR[v] < 0 || aug(matchR[v], vis)) { matchR[v] = u; matchL[u] = v; return true; } }
    return false; };
  int msize = 0; for (int u = 0; u < n; u++) { std::vector<char> vis(n, 0); if (aug(u, vis)) msize++; }
  sizes.clear();
  for (int i = 0; i < n; i++) if (matchR[i] < 0) { int len = 0, c = i; while (c >= 0) { len++; c = matchL[c]; } sizes.push_back(len); }
  std::sort(sizes.rbegin(), sizes.rend());
  return n - msize;   // = width (Dilworth)
}
static void dfs(Word& w, std::vector<uint32_t>& ideals, int cnt[]) {
  int n = (int)w.size(); Stats& S = *gS;
  // counts by size
  long byS[20] = {}; for (uint32_t I : ideals) byS[__builtin_popcount(I)]++;
  long total = (long)ideals.size(); long mx = 0;
  for (int j = 0; j <= n; j++) { if (byS[j] > S.K[n][j]) S.K[n][j] = byS[j]; if (byS[j] > mx) mx = byS[j]; }
  S.ntraces[n]++;
  if (mx > S.best[n]) { S.best[n] = mx; S.argmax[n] = w; }
  // S2c: total number of prefixes <= prod (count_a + 1) <= (n/k+1)^k
  u128 prod = 1; for (int a = 0; a < gA.k; a++) prod *= (u128)(cnt[a] + 1);
  if ((u128)total > prod) S.s2c_fail++;
  if (prod * ipow(gA.k, gA.k) > ipow(n + gA.k, gA.k)) S.s2c2_fail++;
  // S2b: mx <= (n/ω+1)^(ω-1)   <=>  mx * ω^(ω-1) <= (n+ω)^(ω-1)
  if ((u128)mx * ipow(gW, gW - 1) > ipow(n + gW, gW - 1)) { S.s2b_fail++; if (S.s2b_wn < 0) { S.s2b_wn = n; S.s2b_witness = w; } }
  if (n <= gChainLen) {
    std::vector<int> sz; int tw = chainPartition(gA, w, sz); S.chain_checked++;
    if (tw > gW) S.tracewidth_gt++;
    if (n > 0) {
      // (a) width form with the trace's own width tw:  mx <= (n/tw+1)^(tw-1)
      if ((u128)mx * ipow(tw, tw - 1) > ipow(n + tw, tw - 1)) S.widthform_fail++;
      // (b) chain-cover form: for each j, #prefixes of size j <= #{0<=c_i<=n_i, sum c_i=j} <= prod_{i>=2}(n_i+1)
      std::vector<long> comp(n + 1, 0); comp[0] = 1;
      for (int ni : sz) { std::vector<long> nc(n + 1, 0); for (int j = 0; j <= n; j++) if (comp[j]) for (int c = 0; c <= ni && j + c <= n; c++) nc[j + c] += comp[j]; comp = nc; }
      long pr = 1; for (size_t i = 1; i < sz.size(); i++) pr *= (sz[i] + 1);
      for (int j = 0; j <= n; j++) if (byS[j] > comp[j] || comp[j] > pr) { S.chain_fail++; break; }
      // (c) prod_{i>=2}(n_i+1) <= (n/tw+1)^(tw-1)
      if ((u128)pr * ipow(tw, tw - 1) > ipow(n + tw, tw - 1)) S.chain_fail++;
    }
  }
  if (n == gMaxLen) return;
  for (int s = 0; s < gA.k; s++) {
    // w.s stays in lex normal form iff scanning back from the end, no letter > s is met before the first letter dependent on s
    bool ok = true; uint32_t pred = 0;
    for (int i = n - 1; i >= 0; i--) { if (!gA.ind[(int)w[i]][s]) break; if (w[i] > s) { ok = false; break; } }
    if (!ok) continue;
    for (int i = 0; i < n; i++) if (!gA.ind[(int)w[i]][s]) pred |= 1u << i;
    size_t m = ideals.size();
    for (size_t x = 0; x < m; x++) if ((ideals[x] & pred) == pred) ideals.push_back(ideals[x] | (1u << n));
    w.push_back((char)s); cnt[s]++;
    dfs(w, ideals, cnt);
    w.pop_back(); cnt[s]--; ideals.resize(m);
  }
}
static Stats runGraph(const Alpha& A, int maxLen, int chainLen, const std::string& name) {
  Stats S; S.k = A.k; S.w = A.width(); S.name = name;
  S.K.assign(maxLen + 1, std::vector<long>(maxLen + 1, 0)); S.ntraces.assign(maxLen + 1, 0); S.argmax.assign(maxLen + 1, Word()); S.best.assign(maxLen + 1, 0);
  gA = A; gMaxLen = maxLen; gChainLen = chainLen; gS = &S; gW = S.w;
  Word w; std::vector<uint32_t> ideals{0}; int cnt[8] = {};
  dfs(w, ideals, cnt);
  return S;
}
static long rowMax(const std::vector<long>& v) { long m = 0; for (long x : v) m = std::max(m, x); return m; }
static std::string u128s(u128 x) { if (x == 0) return "0"; std::string r; while (x) { r += (char)('0' + (int)(x % 10)); x /= 10; } std::reverse(r.begin(), r.end()); return r; }

int main(int argc, char** argv) {
  int maxLen4 = argc > 1 ? atoi(argv[1]) : 10, chainLen = argc > 2 ? atoi(argv[2]) : 8;
  printf("# s2_factor output\n\n");
  // ---- part 0
  { long words = 0, classes = 0, fails = 0, pc = 0, pcf = 0;
    crossCheckNF(2, 9, words, classes, fails, pc, pcf); crossCheckNF(3, 7, words, classes, fails, pc, pcf); crossCheckNF(4, 6, words, classes, fails, pc, pcf);
    printf("## NF cross-check (lexnf vs BFS closure under adjacent independent swaps)\n");
    printf("exhaustive: all graphs; k=2 len<=9, k=3 len<=7, k=4 len<=6. words=%ld classes=%ld mismatches=%ld\n", words, classes, fails);
    printf("prefixCounts (ideal enumeration) vs brute-force (distinct prefix classes AND distinct (t1,t2) pairs over the BFS class): checks=%ld mismatches=%ld\n\n", pc, pcf); }
  // ---- part 1
  { long pairs = 0, fails = 0; checkF1(2, 12, pairs, fails); checkF1(3, 9, pairs, fails); checkF1(4, 7, pairs, fails);
    printf("## F1 cancellation (exhaustive: all graphs; k=2 |u|<=12, k=3 |u|<=9, k=4 |u|<=7; both sides)\n");
    printf("(u,s) instances=%ld  violations=%ld\n\n", pairs, fails); }
  // ---- part 2
  struct Agg { std::vector<long> K; std::vector<std::string> wit; long graphs = 0; };
  std::map<int, Agg> byW;   // ω -> per n max
  long tot_s2b = 0, tot_s2c = 0, tot_s2c2 = 0, tot_chain = 0, tot_wf = 0, tot_tw = 0, tot_traces = 0, tot_chain_checked = 0;
  std::vector<Stats> all; long enumChecks = 0, enumFails = 0;
  auto absorb = [&](const Stats& S, int maxLen) {
    Agg& a = byW[S.w]; if ((int)a.K.size() < maxLen + 1) { a.K.resize(maxLen + 1, 0); a.wit.resize(maxLen + 1); }
    a.graphs++;
    for (int n = 0; n <= maxLen; n++) { long m = rowMax(S.K[n]); if (m > a.K[n]) { a.K[n] = m; a.wit[n] = S.name + " t=" + show(S.argmax[n]); } tot_traces += S.ntraces[n]; }
    tot_s2b += S.s2b_fail; tot_s2c += S.s2c_fail; tot_s2c2 += S.s2c2_fail; tot_chain += S.chain_fail; tot_wf += S.widthform_fail; tot_tw += S.tracewidth_gt; tot_chain_checked += S.chain_checked;
    if (S.s2b_fail) printf("!! S2b VIOLATION graph %s n=%d trace %s\n", S.name.c_str(), S.s2b_wn, show(S.s2b_witness).c_str());
  };
  printf("## Factorization numbers, exhaustive over ALL labelled independence graphs on k<=4 letters\n");
  for (int k = 1; k <= 4; k++) {
    int ml = k <= 2 ? 16 : (k == 3 ? 12 : maxLen4);
    for (unsigned m = 0; m < (1u << (k * (k - 1) / 2)); m++) {
      Alpha A = Alpha::fromMask(k, m);
      Stats S = runGraph(A, ml, std::min(ml, chainLen), A.describe());
      absorb(S, ml);
      { int lim = k <= 2 ? 12 : (k == 3 ? 8 : 6);   // DFS-over-normal-forms enumerator vs distinct lexnf of ALL words
        for (int len = 0; len <= lim; len++) { std::set<Word> nfs; long total = 1; for (int i = 0; i < len; i++) total *= k;
          for (long code = 0; code < total; code++) { Word w(len, 0); long c = code; for (int i = 0; i < len; i++) { w[i] = (char)(c % k); c /= k; } nfs.insert(lexnf(A, w)); }
          enumChecks++; if ((long)nfs.size() != S.ntraces[len]) enumFails++; } }
    }
    printf("k=%d: all %d graphs, all traces of length <= %d done\n", k, 1 << (k * (k - 1) / 2), ml); fflush(stdout);
  }
  // ---- selected graphs on 5 and 6 letters
  printf("\n## Selected graphs on 5-6 letters\n");
  struct Sel { std::string name; Alpha A; int ml; };
  std::vector<Sel> sels;
  auto mk = [&](std::string name, int k, std::vector<std::pair<int, int>> e, int ml) { Alpha A; A.k = k; for (auto& p : e) A.setInd(p.first, p.second); sels.push_back({name + " [" + A.describe() + "]", A, ml}); };
  { std::vector<std::pair<int, int>> e; for (int a = 0; a < 5; a++) for (int b = a + 1; b < 5; b++) e.push_back({a, b}); mk("K5 (commutative, ω=5)", 5, e, 14); }
  { std::vector<std::pair<int, int>> e; for (int a = 0; a < 6; a++) for (int b = a + 1; b < 6; b++) e.push_back({a, b}); mk("K6 (commutative, ω=6)", 6, e, 14); }
  { std::vector<std::pair<int, int>> e; for (int a = 0; a < 6; a++) for (int b = a + 1; b < 6; b++) if (a / 2 != b / 2) e.push_back({a, b}); mk("K_{2,2,2} (LB family ω=3)", 6, e, 9); }
  mk("C5 (ω=2)", 5, {{0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 0}}, 9);
  mk("P5 (ω=2)", 5, {{0, 1}, {1, 2}, {2, 3}, {3, 4}}, 9);
  mk("K_{2,3} (ω=2)", 5, {{0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4}}, 9);
  { std::vector<std::pair<int, int>> e; for (int a = 0; a < 5; a++) for (int b = a + 1; b < 5; b++) if (!(a / 2 == b / 2 && a < 4)) e.push_back({a, b}); mk("K_{2,2,1} (ω=3)", 5, e, 9); }
  { std::vector<std::pair<int, int>> e; for (int a = 0; a < 5; a++) for (int b = a + 1; b < 5; b++) if (!(a == 0 && b == 1)) e.push_back({a, b}); mk("K5 minus edge (ω=4)", 5, e, 10); }
  mk("3 disjoint edges (ω=2)", 6, {{0, 1}, {2, 3}, {4, 5}}, 8);
  mk("C6 (ω=2)", 6, {{0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 5}, {5, 0}}, 8);
  mk("K_{3,3} (ω=2)", 6, {{0, 3}, {0, 4}, {0, 5}, {1, 3}, {1, 4}, {1, 5}, {2, 3}, {2, 4}, {2, 5}}, 8);
  mk("triangle+triangle (ω=3)", 6, {{0, 1}, {1, 2}, {0, 2}, {3, 4}, {4, 5}, {3, 5}}, 8);
  { std::vector<std::pair<int, int>> e; for (int a = 0; a < 6; a++) for (int b = a + 1; b < 6; b++) if (!(a / 3 == b / 3)) e.push_back({a, b}); mk("K_{3,3}-complement-style: K_{3,3} = two dependent triples (ω=2)", 6, e, 8); }
  { std::vector<std::pair<int, int>> e; for (int a = 0; a < 6; a++) for (int b = a + 1; b < 6; b++) if (!(a < 2 && b < 2)) e.push_back({a, b}); mk("K6 minus edge (ω=5)", 6, e, 10); }
  { Rng rng(2024); for (int r = 0; r < 6; r++) { int k = 5 + (r & 1); std::vector<std::pair<int, int>> e; for (int a = 0; a < k; a++) for (int b = a + 1; b < k; b++) if (rng.coin(1, 2)) e.push_back({a, b}); mk("random#" + std::to_string(r), k, e, k == 5 ? 9 : 8); } }
  for (auto& s : sels) {
    Stats S = runGraph(s.A, s.ml, std::min(s.ml, chainLen), s.name);
    absorb(S, s.ml);
    printf("- %s, ω=%d, lengths<=%d: K(n) =", s.name.c_str(), S.w, s.ml);
    for (int n = 0; n <= s.ml; n++) printf(" %ld", rowMax(S.K[n]));
    printf("  | S2b viol=%ld S2c viol=%ld chain viol=%ld\n", S.s2b_fail, S.s2c_fail + S.s2c2_fail, S.chain_fail + S.widthform_fail); fflush(stdout);
  }
  printf("\nDFS trace enumerator vs distinct-lexnf count over ALL words (k<=2 len<=12, k=3 len<=8, k=4 len<=6): checks=%ld mismatches=%ld\n", enumChecks, enumFails);
  printf("\n## Totals\ntraces examined=%ld\nS2b violations=%ld\nS2c violations (#prefixes > prod(#_a+1))=%ld\nS2c second inequality violations=%ld\n", tot_traces, tot_s2b, tot_s2c, tot_s2c2);
  printf("chain-cover checks=%ld: chain-form violations=%ld, trace-width-form violations=%ld, traces with poset width > ω=%ld\n", tot_chain_checked, tot_chain, tot_wf, tot_tw);
  // ---- tables per ω
  printf("\n## Exact K_n := max over the graphs above with clique number ω, traces t with |t| = n, and j, of #{(t1,t2): |t1|=j, t1 t2=t}\n");
  printf("(S2b bound shown as exact rational (n+ω)^(ω-1)/ω^(ω-1); ratio = K / bound.  S2a uses K(n)=max over lengths<=n; K_n is nondecreasing here so it equals K_n.)\n\n");
  long s2a_fail_n1 = 0;
  for (auto& kv : byW) {
    int w = kv.first; Agg& a = kv.second;
    printf("### ω=%d (%ld graphs)\n| n | exact K_n | S2b (n/ω+1)^(ω-1) | K/S2b | S2a ω·n^ω | K/S2a | witness |\n|---|---|---|---|---|---|---|\n", w, a.graphs);
    long run = 0;
    for (int n = 0; n < (int)a.K.size(); n++) {
      run = std::max(run, a.K[n]);
      u128 num = ipow(n + w, w - 1), den = ipow(w, w - 1), s2a = (u128)w * ipow(n, w);
      double b = (double)num / (double)den;
      bool s2b_ok = (u128)run * den <= num, s2a_ok = (u128)run <= s2a;
      if (!s2a_ok && n >= 1) s2a_fail_n1++;
      printf("| %d | %ld | %s/%s = %.4f | %.4f%s | %s | %s%s | %s |\n", n, run, u128s(num).c_str(), u128s(den).c_str(), b, (double)run / b, s2b_ok ? "" : " **VIOLATED**",
             u128s(s2a).c_str(), n == 0 ? "n/a (bound is 0)" : (std::to_string((double)run / (double)s2a)).c_str(), s2a_ok ? "" : (n == 0 ? " (S2a false at n=0)" : " **VIOLATED**"), a.wit[n].c_str());
    }
    printf("\n");
  }
  printf("S2a violations for n>=1: %ld\n", s2a_fail_n1);
  return 0;
}
