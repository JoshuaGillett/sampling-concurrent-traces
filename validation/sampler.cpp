// sampler.cpp -- F4 + SM + TV: the generation ALGORITHM (implemented literally, with a
// brute-force membership oracle that does not use the canonical tree or the normal form)
// versus the percolation MODEL on the canonical tree (built from the definition).
// Tiny instances; the whole execution tree of the algorithm and all coin outcomes of the
// model are enumerated with exact rational probabilities.
//
// usage: sampler <seed> <timeLimitSec> [capNodes=15]
#include "common.hpp"
#include "gen.hpp"
#include <chrono>

static std::map<std::string, std::pair<long, long>> CNT;   // name -> (checks, failures)
static void chk(const std::string& k, bool ok) { auto& p = CNT[k]; p.first++; if (!ok) p.second++; }
static int gPrinted = 0;
static long gRunsWithReject = 0, gRejectedCandidates = 0, gMemQueries = 0;   // runs in which the membership oracle rejected >=1 candidate

struct AlgLeaf { Rat prob; std::vector<std::vector<Word>> S; };

struct Algo {
  const Alpha& A; const Aut& M; const std::vector<Rat>& h;
  std::vector<std::set<Word>> L;              // L(q) computed here by path enumeration (independent of Ground)
  std::vector<int> order;                      // transitions: by level of target, then target id, then ≺
  std::map<std::pair<int, Word>, bool> memo;   // canonical test results
  std::vector<AlgLeaf> leaves;
  long memQueries = 0, rejects = 0;
  Algo(const Alpha& A_, const Aut& M_, const std::vector<Rat>& h_) : A(A_), M(M_), h(h_) {
    L.assign(M.nq, {});
    // path enumeration by DFS from qI
    std::function<void(int, Word&)> dfs = [&](int q, Word& w) { L[q].insert(w); for (auto& t : M.T) if (t.from == q) { w.push_back((char)t.s); dfs(t.to, w); w.pop_back(); } };
    Word w; dfs(M.qI, w);
    for (int l = 1; l <= M.n; l++) for (int q : M.byLevel[l]) for (size_t ti = 0; ti < M.T.size(); ti++) if (M.T[ti].to == q) order.push_back((int)ti);
  }
  // membership oracle of [dCMM] Alg. 7: is some word equivalent to c accepted at q using only transitions into q that precede ti in ≺ ?
  // brute force: BFS closure of c under adjacent independent swaps, then look for a member u.s'' with u in L(q''), (q'',s'',q) ≺ T[ti].
  bool canonical(int ti, const Word& c) {
    auto key = std::make_pair(ti, c); auto it = memo.find(key); if (it != memo.end()) return it->second;
    memQueries++;
    std::set<Word> cls = bfsClass(A, c); bool earlier = false; int q = M.T[ti].to;
    for (int tj = 0; tj < ti && !earlier; tj++) if (M.T[tj].to == q) {
      for (auto& v : cls) if (v.back() == (char)M.T[tj].s && L[M.T[tj].from].count(v.substr(0, v.size() - 1))) { earlier = true; break; } }
    if (earlier) rejects++;
    return memo[key] = !earlier;
  }
  void run() { std::vector<std::vector<Word>> S(M.nq); S[M.qI].push_back(Word()); rec(0, 0, Rat(1), S); }
  void rec(size_t oi, size_t wi, const Rat& prob, std::vector<std::vector<Word>>& S) {
    while (oi < order.size()) {
      const Trans& tr = M.T[order[oi]];
      if (wi >= S[tr.from].size()) { oi++; wi = 0; continue; }
      Word c = S[tr.from][wi] + (char)tr.s;
      if (!canonical(order[oi], c)) { wi++; continue; }
      Rat rho = h[tr.from] / h[tr.to];
      // keep with probability rho
      S[tr.to].push_back(c); rec(oi, wi + 1, prob * rho, S); S[tr.to].pop_back();
      if (rho != Rat(1)) rec(oi, wi + 1, prob * (Rat(1) - rho), S);
      return;
    }
    leaves.push_back({prob, S});
  }
};

static void runInstance(const Inst& I, const Ground& G, const std::vector<Rat>& h, const std::string& wname, long& nCombos) {
  const Aut& M = I.M; const Alpha& A = I.A; int N = (int)G.nodes.size(); int qF = M.qF; long CF = G.C[qF];
  auto fail = [&](const std::string& what) { if (gPrinted++ < 20) { printf("FAILURE %s\n  family=%s weights=%s\n  %s\n  %s\n  h:", what.c_str(), I.family.c_str(), wname.c_str(), A.describe().c_str(), M.describe().c_str()); for (int q = 0; q < M.nq; q++) printf(" %d:%s", q, h[q].str().c_str()); printf("\n"); fflush(stdout); } };
  // ---------------- MODEL: all coin outcomes on the canonical tree
  std::vector<Rat> rho(N, Rat(1)); for (int x = 1; x < N; x++) rho[x] = h[G.nodes[G.nodes[x].parent].q] / h[G.nodes[x].q];
  std::map<std::vector<char>, Rat> modelLaw;           // open set -> probability
  std::vector<int> open(N);
  for (unsigned long mask = 0; mask < (1ul << (N - 1)); mask++) {
    Rat pr(1); bool zero = false;
    for (int x = 1; x < N; x++) { bool c = mask >> (x - 1) & 1; Rat f = c ? rho[x] : Rat(1) - rho[x]; if (f.isZero()) { zero = true; break; } pr *= f; }
    if (zero) continue;
    std::vector<char> R(N, 0); R[0] = 1; for (int x = 1; x < N; x++) R[x] = R[G.nodes[x].parent] && (mask >> (x - 1) & 1);
    modelLaw[R] += pr;
  }
  // ---------------- ALGORITHM: full execution tree
  Algo alg(A, M, h); alg.run();
  gMemQueries += alg.memQueries; gRejectedCandidates += alg.rejects; if (alg.rejects > 0) gRunsWithReject++;
  // L computed by path enumeration agrees with Ground's
  { bool ok = true; for (int q = 0; q < M.nq; q++) if (alg.L[q] != G.L[q]) ok = false; chk("L(q) by path enumeration == L(q) by level recursion", ok); }
  std::map<std::vector<char>, Rat> algLaw; bool structOK = true; Rat totalProb(0);
  for (auto& lf : alg.leaves) {
    std::vector<char> R(N, 0);
    for (int q = 0; q < M.nq; q++) for (auto& w : lf.S[q]) {
      auto it = G.nodeOf[q].find(lexnf(A, w));
      if (it == G.nodeOf[q].end()) { structOK = false; continue; }
      if (R[it->second]) structOK = false;                  // two words of the same trace in S(q)
      if (G.nodes[it->second].can != w) structOK = false;   // stored word must be the canonical word
      R[it->second] = 1;
    }
    if (algLaw.count(R)) structOK = false;                  // distinct leaves must give distinct outcomes
    algLaw[R] += lf.prob; totalProb += lf.prob;
  }
  chk("ALG: sampled words are canonical words, no trace sampled twice, leaves distinct, total prob = 1", structOK && totalProb == Rat(1));
  if (!(structOK && totalProb == Rat(1))) fail("algorithm structure");
  // F4: the algorithm's law of the whole family (S(q))_q equals the percolation law
  { bool ok = algLaw.size() == modelLaw.size(); if (ok) for (auto& kv : algLaw) { auto it = modelLaw.find(kv.first); if (it == modelLaw.end() || it->second != kv.second) { ok = false; break; } }
    chk("F4: law of (S(q))_q under the ALGORITHM == independent edge percolation on the canonical tree", ok); if (!ok) fail("F4 law mismatch"); }
  // F4: Pr[x in R] = 1/h(st x), from the algorithm
  { bool ok = true; std::vector<Rat> pr(N); for (auto& kv : algLaw) for (int x = 0; x < N; x++) if (kv.first[x]) pr[x] += kv.second;
    for (int x = 0; x < N; x++) if (pr[x] != Rat(1) / h[G.nodes[x].q]) ok = false;
    chk("F4: Pr_alg[x in S(st x)] = 1/h(st x) for every node", ok); if (!ok) fail("F4 marginal"); }
  // ---------------- SM: one sampling attempt, all (M, W)
  // algorithm side: joint mass by (trace t, |S(qF)|, total)
  const std::vector<int>& NF = G.nodesOfState[qF];
  std::vector<std::vector<std::vector<Rat>>> algM(CF, std::vector<std::vector<Rat>>(CF + 1, std::vector<Rat>(N + 1))), modM = algM;
  auto fill = [&](std::map<std::vector<char>, Rat>& law, std::vector<std::vector<std::vector<Rat>>>& dst) {
    for (auto& kv : law) { int sz = 0, tot = 0; for (int x = 0; x < N; x++) if (kv.first[x]) { tot++; if (G.nodes[x].q == qF) sz++; }
      for (long i = 0; i < CF; i++) if (kv.first[NF[i]]) dst[i][sz][tot] += kv.second; } };
  fill(algLaw, algM); fill(modelLaw, modM);
  Rat hF = h[qF];
  for (long Mv = 1; Mv <= CF + 1; Mv++) for (int W = 1; W <= N + 1; W++) {
    nCombos++;
    std::vector<Rat> out(CF), at(CF); Rat succ(0), eta(0);
    for (long i = 0; i < CF; i++) {
      // ALGORITHM: Pr[output = t] = sum over non-aborting executions containing t of prob * (|S|/M) * (1/|S|)
      Rat o(0), keepModel(0);
      for (long sz = 1; sz <= std::min(Mv, CF); sz++) for (int tot = 1; tot <= std::min(W, N); tot++) {
        if (!algM[i][sz][tot].isZero()) o += algM[i][sz][tot] * Rat(sz, Mv) * Rat(1, sz);
        keepModel += modM[i][sz][tot]; }
      // MODEL: a_t = Pr[abort | t in S(qF)]
      Rat prOpen(0); for (long sz = 0; sz <= CF; sz++) for (int tot = 0; tot <= N; tot++) prOpen += modM[i][sz][tot];
      at[i] = Rat(1) - keepModel / prOpen; out[i] = o; succ += o; eta = rmax(eta, at[i]);
      bool ok = (o == (Rat(1) - at[i]) / (Rat(Mv) * hF));
      chk("SM: Pr[output=t] == (1-a_t)/(M h(qF))  (all t, all M in 1..C+1, all W in 1..N+1)", ok);
      if (!ok) fail("SM formula M=" + std::to_string(Mv) + " W=" + std::to_string(W));
      if (Mv >= CF && W >= N) { bool u = (o == Rat(1) / (Rat(Mv) * hF)) && at[i].isZero(); chk("SM: no truncation (M>=C(qF), W>=#nodes) => Pr[output=t] = 1/(M h(qF)) for every t (exactly uniform)", u); if (!u) fail("uniformity"); }
    }
    // TV: conditional law within eta of uniform; success probability >= (1-eta) mu/M
    Rat mu = Rat(CF) / hF;
    chk("TV: success prob >= (1-eta) mu(qF)/M", succ >= (Rat(1) - eta) * mu / Rat(Mv));
    if (!succ.isZero()) { Rat tv(0); for (long i = 0; i < CF; i++) { Rat d = out[i] / succ - Rat(1, CF); tv += d.sgn() < 0 ? Rat(0) - d : d; } tv = tv / Rat(2);
      bool ok = tv <= eta; chk("TV: TV(conditional output law, uniform) <= eta = max_t a_t", ok); if (!ok) fail("TV bound"); }
    else chk("TV: (success prob = 0, eta must be 1)", eta == Rat(1));
  }
}

int main(int argc, char** argv) {
  uint64_t seed = argc > 1 ? strtoull(argv[1], 0, 10) : 1; double limit = argc > 2 ? atof(argv[2]) : 60; int cap = argc > 3 ? atoi(argv[3]) : 15;
  Rng rng(seed); auto t0 = std::chrono::steady_clock::now();
  auto elapsed = [&]() { return std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count(); };
  long nInst = 0, nRuns = 0, nCombos = 0, maxLeaves = 0; std::map<std::string, long> fam; std::map<int, long> byN, byW, byCF;
  auto process = [&](Inst& I) {
    Ground G; buildGround(I.A, I.M, G); int N = (int)G.nodes.size();
    if (N > cap || N < 2) return;
    nInst++; fam[I.family]++; byN[N]++; byW[I.A.width()]++; byCF[(int)std::min(G.C[I.M.qF], 9L)]++;
    static const int modes[] = {0, 1, 2, 3, 5, 6};
    for (int mode : modes) { std::vector<Rat> h = makeWeights(rng, I.M, G, mode); if (!validWeights(I.M, h)) { printf("INTERNAL invalid weights\n"); continue; }
      runInstance(I, G, h, WNAME[mode], nCombos); nRuns++; }
  };
  // structured tiny instances
  for (int k = 2; k <= 3; k++) for (unsigned m = 0; m < (1u << (k * (k - 1) / 2)); m++) for (int n = 1; n <= 3; n++) { Inst I; genAllWords(Alpha::fromMask(k, m), n, I, nullptr, "all-words"); process(I); Inst J; genAllWords(Alpha::fromMask(k, m), n, J, &rng, "all-words"); process(J); }
  for (unsigned m = 0; m < 64; m++) { Inst I; genAllWords(Alpha::fromMask(4, m), 2, I, &rng, "all-words"); process(I); }
  { Inst I; genAllWords(lbAlpha(2), 2, I, nullptr, "LB ω=2"); process(I); }
  static const int fams[] = {0, 0, 1, 1, 2, 5};
  long it = 0;
  while (elapsed() < limit) { Inst I; int f = fams[it++ % 6]; if (!genRandom(rng, I, f, 5, 4)) continue; process(I); }
  printf("SEED %llu: instances=%ld (nodes 2..%d), (instance,weights) runs=%ld, (run,M,W) combinations=%ld, time=%.1fs\n", (unsigned long long)seed, nInst, cap, nRuns, nCombos, elapsed());
  for (auto& kv : fam) printf("FAM\t%s\t%ld\n", kv.first.c_str(), kv.second);
  printf("NODES"); for (auto& kv : byN) printf("\t%d:%ld", kv.first, kv.second); printf("\nWIDTH"); for (auto& kv : byW) printf("\t%d:%ld", kv.first, kv.second); printf("\n");
  printf("CFINAL (histogram of C(qF), 9 = 9 or more)"); for (auto& kv : byCF) printf("\t%d:%ld", kv.first, kv.second); printf("\n");
  printf("ORACLE\tdistinct membership queries=%ld\trejected (non-canonical) candidates=%ld\truns with >=1 rejection=%ld\n", gMemQueries, gRejectedCandidates, gRunsWithReject);
  for (auto& kv : CNT) printf("CHK\t%s\t%ld\t%ld\n", kv.first.c_str(), kv.second.first, kv.second.second);
  return 0;
}
