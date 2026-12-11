# validation/ — RESULTS (Part A: exact rational arithmetic)

Written 2026-12-08 from the outputs on disk (`out_*.txt`, `runs/*.txt`, `merged_*.txt`); the
programs are described in [`README.md`](README.md). Nothing here is a proof. The statistical
tests of the literal pipeline are in [`pipeline/RESULTS.md`](pipeline/RESULTS.md).

**Bottom line.** No counterexample to any claim was found. Every pass/fail decision below was
made by the programs in exact integer/rational arithmetic (rigorous enclosures for `exp`);
0 violations, 0 undecided comparisons, 0 failed self-checks in all recorded runs. The only
"false" statement met is the known edge case S2a at n = 0 (§2).

## 0. What was done in this write-up session (and what was not)

* Read every output file and, where a column was ambiguous, the program that printed it.
* Re-merged all raw runs with `merge_stats.pl`: the tables of `merged_main_all.txt` (32 files)
  and `merged_sampler.txt` (6 files) are reproduced **byte-identically** from `runs/`.
* Scanned all of `runs/*.txt` and `out_*.txt` for `VIOLATION | FAILURE | MISMATCH | FAILED |
  INTERNAL`: **no such line exists**.
* Re-ran the three deterministic exact programs (`pre_check`, `lb`, `s2_factor 10 8`, about
  1 minute in total): outputs are **byte-identical** to `out_pre.txt`, `out_lb.txt`, `out_s2.txt`.
* Created `merged_sh.txt` and `merged_lbw.txt` (step 7 of `run_all.sh`, which had not been run:
  the two files were missing; they are plain `grep`s of `runs/sh_*.txt`, `runs/lbw_*.txt`).
* **Not re-run**: the time-limited randomized jobs (`main_check`, `sampler`, `sh_search`,
  `lb_weights`; about 35 min on 16 cores). Their numbers below are taken from the recorded outputs.

Provenance caveats:

* The randomized jobs stop on wall-clock, so the *number* of instances per seed is
  machine-dependent; the instance sequence per seed is deterministic.
* Two batches of `main_check` runs are **not in `run_all.sh`** and their command lines were not
  recorded; the parameters below are inferred from their output headers:
  `runs/main_k12_*` (binary `main_check_k12.exe`, moments up to k = 12, seeds 3000 (structured) and
  301–306, 200 s each, DP cap 70 nodes, A3 and brute force off) and `runs/main_k6_*` (seeds 401–406,
  200 s each, DP cap 70, A3 cap 35, brute cap 13, alphabets of up to 6 letters, n ≤ 5).
* Per the README, batch 1 (`main_structured`, `main_rand_*`, `main_large_*`, `sampler_1*`) predates
  the `PRE.mono` / `S1.cor` checks and the oracle-rejection counters, so those counts come from the
  later batches only.
* `out_main_test.txt`, `out_sampler_test.txt`, `out_sh_test.txt`, `out_s2_quick.txt` are short smoke
  runs (seed 7, 30 s; seed 1, 25 s; seed 1, 20 s; k = 4 only to length 8). They show no violation
  and are **not** included in the totals. `main_check2.exe`, `sampler2.exe` are stale binaries.

## 1. Verdicts per claim

"Worst ratio" is (left side)/(right side) of the inequality, maximised over all tests; 1.000 means
the bound is attained with equality somewhere. Sizes: the randomized instances have alphabets of
2–4 letters (2–6 in the `k6` batch), all independence relations, length n ≤ 6 (structured families:
n ≤ 7), ≤ 4 states per level, widths ω = 1..4; canonical trees with ≤ 80 / 130 / 220 nodes get the
moment DP, ≤ 35–45 nodes the total-work DP, ≤ 13 nodes the brute-force coin enumeration. Each
instance is analysed under ~10 weightings (exact; C·[1/2,3/2] ×2; fine grid; wild C·2^[−4,4]·[1,2];
random monotone ×2; under C·[1/8,1]; over C·[1,8]; all ones).

| ID | What was checked | Mode | # tests / range | Verdict | Worst ratio (tightness) |
|---|---|---|---|---|---|
| NF (infrastructure) | lexicographic normal form = minimum of the BFS class; prefix counts = brute force; DFS trace enumerator = #distinct normal forms | exhaustive, all independence graphs; k=2 len ≤ 9, k=3 len ≤ 7, k=4 len ≤ 6 | 377,790 words / 131,359 classes; 130,572 prefix-count checks; 559 enumerator checks | PASS (0 mismatches) | n/a |
| F1 | us ~ vs ⟹ u ~ v and su ~ sv ⟹ u ~ v | exhaustive, all graphs; k=2 \|u\| ≤ 12, k=3 \|u\| ≤ 9, k=4 \|u\| ≤ 7 | 12,667,320 (u,s) tests | PASS | n/a |
| F2 | C(q′) ≤ C(q) for every transition | random + structured | 2,600,943 transitions in 114,354 instances | PASS | 1.000 (equality occurs) |
| F3 | canonical parent meets exactly one class; tree; can(x) ∈ t ∩ L(q); **algorithmic child test = definition** | random + structured, from the definition | 16,121,438 nodes; 39,324,365 child tests | PASS | n/a |
| F4 | law of the whole family (S(q))_q under the literal algorithm = independent edge percolation on the canonical tree; Pr[x ∈ R] = 1/h(st x); stored words = canonical words | exhaustive enumeration of the execution tree per instance (tiny random instances) | 190,710 (instance, weights) runs on 31,785 instances with 2–18 tree nodes, ω = 1..4 (9,184 / 17,179 / 4,443 / 979) | PASS | exact identity |
|  | independent cross-check: DP conditional laws of \|S(q)\| and \|R\| = enumeration of all coin outcomes | brute force, ≤ 13 nodes | 187,284 enumerations | PASS | exact identity |
| A1 (conditional) | E[X^k \| τ∈R] ≤ k!·B^k, every pair (τ, q), exact moments | random + structured | 34,760,762 (τ,q,weights) for each k = 1..6; 2,706,393 for each k = 7..12 | PASS | k=1: 1.000 (equality, E[X\|τ]=B); k=2: 0.6708; see §6. At larger n: 0.7414 (n=47), 0.7498 (n=4096); limit 3/4 = (k+1)/2^k |
| A1 (unconditional) | E[X^k] ≤ ∏_{i<k}(μ+iB) | random + structured | 4,900,744 (q,weights) for k ≤ 6; 395,925 for k = 7..12 | PASS | k=1: 1.000; k=2: 0.9980 (and 1.000000000 after rounding in `sh_search`, never > 1); k=3: 0.594 |
| A2 | Pr[X ≥ M \| τ] ≤ 2e^{−M/(2B)} for every integer M | random + structured, rigorous exp | 288,885,659 (τ,q,M) | PASS, 0 undecided | 0.8244 = e^{1/2}/2 (trivial instance X ≡ 1, B = 1, M = 1) |
|  | Pr[X ≥ M \| τ] ≤ e(M/B)e^{−M/B} for M ≥ B | same | 210,944,489 | PASS, 0 undecided | **1.000 exactly** (equality at M = B = 1, X ≡ 1) |
| A3 | Pr[Σ_q\|S(q)\| ≥ \|Q\|·M \| τ] ≤ 2e^{−M/(2B_max)}, exact law of \|R\| given τ | random + structured, trees ≤ 35–45 nodes | 161,191,823 (τ,m,weights) on 665,235 (instance, weights) | PASS, 0 undecided | 0.8244 (trivial instance) |
| S1 | C(st a)·D(a,q) ≤ K_{j,ℓ}·C(q) (all traces); also with max over t ∈ 𝒯(q), and the sum form | random + structured | 31,979,988 (a,q) pairs, each form | PASS | 1.000 (equality) |
|  | corollary Λ ≤ 3K for (1±1/2)-accurate weights; Λ ≤ K for exact weights | batches 2, k12, k6 | 466,602; 155,534 | PASS | 1.000 (Λ = 3K attained with K = 1, §2) |
| S2a | #factorizations ≤ ω·n^ω | exhaustive: every labelled independence graph on ≤ 4 letters, lengths ≤ 16/16/12/10 (k = 1/2/3/4), plus 20 graphs on 5–6 letters (lengths ≤ 8..14) | 22,814,581 traces, every j | PASS for n ≥ 1; **false at n = 0** (bound 0, K = 1) | 1.000 at (ω,n) = (1,1); ≤ 0.5 otherwise, decaying like 1/(ω^ω n) (§3) |
| S2b | #factorizations ≤ (n/ω+1)^{ω−1} | same | same; plus 5,060,720 traces (length ≤ 8) for the chain-cover form with a minimum chain partition, and the form with the trace's own poset width | PASS (0 violations; no trace with poset width > ω) | 1.000 for ω = 1 (all n) and ω = 2 (even n); for n ≥ 1 the ratio ranges over [0.3951, 1.000] (§3) |
| S2c | #prefixes ≤ ∏_a(#_a(t)+1) ≤ (n/\|Σ\|+1)^{\|Σ\|} | same | 22,814,581 traces, both inequalities | PASS | not recorded by the program |
| LB | parent rule, closed forms for C, D, E[\|S(q_F)\| \| τ], Λ, L on the literal tree; then LBclaim ≤ E ≤ B from the closed forms | literal: ω=1 n ≤ 10, ω=2 n ≤ 7, ω=3 n ≤ 6 (23 instances, up to 2,815 nodes). Closed forms: all ω ≤ 6, n ≤ 150, and n ≤ 400 for ω ≤ 3 | 906 closed-form cases | PASS | In the printed tables (ω ≤ 3, 1 ≤ n ≤ 400): E/LBclaim between 1.0025 (ω=1, n=400) and 1.8333 (ω=3, n=1), decreasing to 1 as n grows. E/B = 1 for ω = 1; → 0.666 (ω=2), 0.530 (ω=3) (§4) |
| SM | Pr[output = t] = (1−a_t)/(M·h(q_F)) for all terminals t, all M ∈ 1..C(q_F)+1, all work caps W ∈ 1..#nodes+1 | exhaustive enumeration, literal algorithm with brute-force membership oracle | 22,743,108 (t,M,W) tests; 5,611,662 (run,M,W) combinations | PASS | exact identity |
|  | no truncation ⟹ output exactly uniform, for any valid weights | same | 1,923,096 | PASS | exact identity |
| TV | TV(output \| success, uniform) ≤ η = max_t a_t; success prob ≥ (1−η)μ(q_F)/M | same | 3,700,653 and 5,611,662 (1,911,009 combinations have success probability 0) | PASS | not recorded |
| PRE | Pr[Bin(ξ,p) ≥ ξ/2] ≤ (4p(1−p))^{ξ/2} | exact, ξ ≤ 80, p = i/200 < 1/2 | 7,920 (ξ,p) pairs | PASS | 0.5551 (ratio of squares, at ξ=2, p=99/200) |
|  | strict majority accurate ⟹ median accurate | brute force, ξ ≤ 9 | 3,949 patterns | PASS | n/a |
|  | max over ancestors of (1±1/2)-accurate values stays in [C/2, 3C/2] | batches 2, k12, k6 | 466,602 | PASS | n/a |
| "L ≤ level(q)", "L ≤ ln max h" | remarks after the definition of B | random + structured, rigorous exp | 4,900,744 each | PASS, 0 undecided | n/a |
| SH | E[X^k \| τ∈R] ≤ (k+1)!·(B/2)^k (first a conjecture; now Theorem "sharp bounds" with B* ≤ B) | random + structured; targeted hill-climbing at n ≤ 60 | 34,760,762 per k ≤ 6 + 2,706,393 per k = 7..12; 2,981,793 + 688,801 targeted evaluations | **no counterexample** | k=1: 1.000 (equality); k=2: 0.8945 (tiny), 0.9886 (n=47), 0.99976 (n=4096); see §5 |
| CNT | counter of [dCMM] | — | — | **not run** (cited claim; no implementation of their counter here) | — |
| E2E, CX | end-to-end guarantee, complexity | — | — | **not run** in `validation/`; statistical tests of the level-restart counter and the sampler are in `pipeline/RESULTS.md` | — |

Self-checks of the checker itself (all passed): PGF mass 1 and E[X\|τ] = Σ_x h(st(x∧τ))/h(q) by an
independent formula (34,760,762); total-work PGF mass (8,050,065); state-level recursions vs the
literal tree in `sh_search` (14,104 cross-checks) and `lb_weights` (1,671); `L(q)` by path
enumeration vs level recursion (190,710). In the second sampler batch the brute-force oracle
answered 590,154 distinct membership queries and rejected 138,258 non-canonical candidates
(28,218 of 88,338 runs had at least one rejection), so the child test was exercised non-trivially.

## 2. Counterexamples and anomalies

**Counterexamples: none.**

Anomalies and boundary cases, in full:

1. **S2a is false at n = 0.** For every ω the bound ω·n^ω is 0 at n = 0 while the empty trace has
   one factorization (K = 1). The program prints "(S2a false at n=0)" in each table; for n ≥ 1
   there are 0 violations. This edge case was flagged before the runs ("check n=0, ω=1 edge cases");
   the bound is stated for ℓ ≥ 1. At (ω, n) = (1, 1) the bound holds with equality (1 ≤ 1).
2. **Second tail bound holds with equality.** Worst case of A2.tail2, verbatim:
   ```
   M=1 Pr[X>=M|tau]=1
   tau=(λ,state 0) q=0 level(q)=0 mu=1 Lambda=1 L=0 B=1 C(q)=1
   family=all-words(one state/level) weights=exact
   k=2 I={} ω=1   n=1 |Q|=2 qI=0 qF=1   transitions: (0,a,1) (0,b,1)   C(q): 0:1 1:2   h(q): 0:1 1:2
   ```
   Here X ≡ 1 and M = B = 1, so e·(M/B)·e^{−M/B} = 1 = Pr. Equality, not a violation. The same
   instance gives the worst case 0.8244 = e^{1/2}/2 of the first tail bound and of A3.
3. **Equality cases of the other bounds** (expected, listed for completeness): A1 and SH at k = 1
   (E[X\|τ] = B for the worst τ whenever Λ·L is attained along one path); the unconditional bound at
   k = 1; F2; all three forms of S1; S2b for ω = 1 and for ω = 2 with n even.
   S1 corollary, verbatim worst case (Λ = 3K exactly):
   ```
   q=4 Lambda=3 K=1   family=deterministic weights=perturbed[1/2,3/2]   k=2 I={} ω=1
   n=5 |Q|=7 qI=0 qF=6   levels: L0={0} L1={1} L2={2,3} L3={4} L4={5} L5={6}
   transitions in ≺-order: (0,b,1) (2,a,4) (5,b,6) (4,a,5) (5,a,6) (0,a,1) (3,b,4) (3,a,4) (4,b,5) (1,b,2) (1,a,3)
   C(q): 0:1 1:2 2:2 3:2 4:6 5:12 6:24
   h(q): 0:1 1:3 2:3 3:3 4:3 5:57/4 6:21
   ```
4. **Unconditional second moment is nearly tight.** Worst case 0.998031 in `main_check`:
   ```
   k=2 E[X^k]=1/507   q=6 level(q)=3 mu=1/507 Lambda=1 L=506/507 B=1 C(q)=1
   family=few-letters-per-level/many-runs weights=random-monotone   k=3 I={} ω=1
   n=4 |Q|=8 qI=0 qF=7   levels: L0={0} L1={1,2} L2={3,4} L3={5,6} L4={7}
   transitions in ≺-order: (1,c,4) (3,c,6) (2,c,3) (4,c,5) (0,a,1) (4,c,6) (5,c,7) (0,a,2) (3,c,5) (6,c,7)
   C(q): all 1    h(q): 0:1 1:13 2:1 3:1 4:39 5:117/2 6:507 7:507
   ```
   (X is Bernoulli(1/507); E[X²] = μ against μ(μ+B) = μ(1+μ).) In `sh_search` the best ratio prints
   as 1.000000000 in five of seven seeds with 0 violations: the comparison is exact, so the ratio is
   ≤ 1 and within 5·10⁻¹⁰ of 1. My reading (not verified on the instance, which the program does
   not print): this is the regime μ → 0, where the bound μ(μ+B) is asymptotically attained.
5. **The moment bounds are far from tight on the tiny random instances but tight in the limit.**
   The random instances have n ≤ 6, where SH_2 ≤ 0.8945; the ratio approaches 1 only as n grows
   (complete k-ary trees, exact weights; §5). So the tiny-instance search alone would understate how
   sharp SH is, and it cannot distinguish the constant (k+1)! from a slightly smaller one.
6. **Coverage is thin where it is expensive.** Width ω = 4 appears in 979 of the 31,785 sampler
   instances and in 2 graphs of the S2 tables (K4 and K5-minus-an-edge); `main_check` does not
   record a width histogram, so its share of ω ≥ 3 instances is unknown. ω = 5, 6 occur only in S2
   (2 and 1 graphs), in the 6-letter `k6` batch, and in the LB closed forms (not literally verified
   beyond ω = 3). Larger n (up to 60) is covered only for
   ω = 1 deterministic automata and for the LB family with ω ≤ 3.
7. **S2 tables are maxima over the graphs examined**, not over all graphs with that clique number:
   for ω = 4, 5, 6 the commutative alphabet K_ω (and K_{ω+1} minus an edge) only; for ω = 3 the rows
   n = 11, 12 come from the triangle alone (4-letter graphs stop at n = 10).

## 3. Tightness of the factorization-number bounds (exact)

K_n = max over the examined graphs with clique number ω, traces of length ≤ n and all j of the
number of factorizations t = t₁·t₂ with |t₁| = j. Bounds: S2b = (n/ω+1)^{ω−1} (shown as an exact
fraction), S2a = ω·n^ω. Source: `out_s2.txt` (reproduced byte-identically in this session).

Summary of K/S2b for n ≥ 1:

| ω | graphs examined | n range | min K/S2b | max K/S2b |
|---|---|---|---|---|
| 1 | 4 | 1..16 | 1.0000 (all n) | 1.0000 (all n) |
| 2 | 56 | 1..16 | 0.6667 (n=1) | 1.0000 (every even n) |
| 3 | 30 | 1..12 | 0.5625 (n=1) | 0.7778 (n=6) |
| 4 | 2 | 1..10 | 0.5120 (n=1) | 0.7500 (n=4) |
| 5 | 2 | 1..14 | 0.4578 (n=3) | 0.6296 (n=10) |
| 6 | 1 | 1..14 | 0.3951 (n=3) | 0.6250 (n=6) |

Overall for n ≥ 1: **minimum 0.3951** (ω=6, n=3: K = 3 against 59049/7776), **maximum 1.0000**.
So S2b is within a factor 2.6 of the truth in every case examined, and exact for ω ≤ 2 (even n).
S2a is loose by the factor shown in the last column (down to 5·10⁻⁶ at ω=6, n=14). At n = 0 all
bounds S2b equal K = 1.


**ω=1 (4 graphs)**

| n | exact K_n | S2b = (n/ω+1)^(ω−1) | K/S2b | S2a = ω·n^ω | K/S2a | witness trace |
|---|---|---|---|---|---|---|
| 0 | 1 | 1/1 = 1.0000 | 1.0000 | 0 | n/a (bound is 0) (S2a false at n=0) | λ |
| 1 | 1 | 1/1 = 1.0000 | 1.0000 | 1 | 1.000000 | a |
| 2 | 1 | 1/1 = 1.0000 | 1.0000 | 2 | 0.500000 | aa |
| 3 | 1 | 1/1 = 1.0000 | 1.0000 | 3 | 0.333333 | aaa |
| 4 | 1 | 1/1 = 1.0000 | 1.0000 | 4 | 0.250000 | aaaa |
| 5 | 1 | 1/1 = 1.0000 | 1.0000 | 5 | 0.200000 | aaaaa |
| 6 | 1 | 1/1 = 1.0000 | 1.0000 | 6 | 0.166667 | aaaaaa |
| 7 | 1 | 1/1 = 1.0000 | 1.0000 | 7 | 0.142857 | aaaaaaa |
| 8 | 1 | 1/1 = 1.0000 | 1.0000 | 8 | 0.125000 | aaaaaaaa |
| 9 | 1 | 1/1 = 1.0000 | 1.0000 | 9 | 0.111111 | aaaaaaaaa |
| 10 | 1 | 1/1 = 1.0000 | 1.0000 | 10 | 0.100000 | aaaaaaaaaa |
| 11 | 1 | 1/1 = 1.0000 | 1.0000 | 11 | 0.090909 | aaaaaaaaaaa |
| 12 | 1 | 1/1 = 1.0000 | 1.0000 | 12 | 0.083333 | aaaaaaaaaaaa |
| 13 | 1 | 1/1 = 1.0000 | 1.0000 | 13 | 0.076923 | aaaaaaaaaaaaa |
| 14 | 1 | 1/1 = 1.0000 | 1.0000 | 14 | 0.071429 | aaaaaaaaaaaaaa |
| 15 | 1 | 1/1 = 1.0000 | 1.0000 | 15 | 0.066667 | aaaaaaaaaaaaaaa |
| 16 | 1 | 1/1 = 1.0000 | 1.0000 | 16 | 0.062500 | aaaaaaaaaaaaaaaa |

**ω=2 (56 graphs)**

| n | exact K_n | S2b = (n/ω+1)^(ω−1) | K/S2b | S2a = ω·n^ω | K/S2a | witness trace |
|---|---|---|---|---|---|---|
| 0 | 1 | 2/2 = 1.0000 | 1.0000 | 0 | n/a (bound is 0) (S2a false at n=0) | λ |
| 1 | 1 | 3/2 = 1.5000 | 0.6667 | 2 | 0.500000 | a |
| 2 | 2 | 4/2 = 2.0000 | 1.0000 | 8 | 0.250000 | ab |
| 3 | 2 | 5/2 = 2.5000 | 0.8000 | 18 | 0.111111 | aab |
| 4 | 3 | 6/2 = 3.0000 | 1.0000 | 32 | 0.093750 | aabb |
| 5 | 3 | 7/2 = 3.5000 | 0.8571 | 50 | 0.060000 | aaabb |
| 6 | 4 | 8/2 = 4.0000 | 1.0000 | 72 | 0.055556 | aaabbb |
| 7 | 4 | 9/2 = 4.5000 | 0.8889 | 98 | 0.040816 | aaaabbb |
| 8 | 5 | 10/2 = 5.0000 | 1.0000 | 128 | 0.039062 | aaaabbbb |
| 9 | 5 | 11/2 = 5.5000 | 0.9091 | 162 | 0.030864 | aaaaabbbb |
| 10 | 6 | 12/2 = 6.0000 | 1.0000 | 200 | 0.030000 | aaaaabbbbb |
| 11 | 6 | 13/2 = 6.5000 | 0.9231 | 242 | 0.024793 | aaaaaabbbbb |
| 12 | 7 | 14/2 = 7.0000 | 1.0000 | 288 | 0.024306 | aaaaaabbbbbb |
| 13 | 7 | 15/2 = 7.5000 | 0.9333 | 338 | 0.020710 | aaaaaaabbbbbb |
| 14 | 8 | 16/2 = 8.0000 | 1.0000 | 392 | 0.020408 | aaaaaaabbbbbbb |
| 15 | 8 | 17/2 = 8.5000 | 0.9412 | 450 | 0.017778 | aaaaaaaabbbbbbb |
| 16 | 9 | 18/2 = 9.0000 | 1.0000 | 512 | 0.017578 | aaaaaaaabbbbbbbb |

**ω=3 (30 graphs)**

| n | exact K_n | S2b = (n/ω+1)^(ω−1) | K/S2b | S2a = ω·n^ω | K/S2a | witness trace |
|---|---|---|---|---|---|---|
| 0 | 1 | 9/9 = 1.0000 | 1.0000 | 0 | n/a (bound is 0) (S2a false at n=0) | λ |
| 1 | 1 | 16/9 = 1.7778 | 0.5625 | 3 | 0.333333 | a |
| 2 | 2 | 25/9 = 2.7778 | 0.7200 | 24 | 0.083333 | ab |
| 3 | 3 | 36/9 = 4.0000 | 0.7500 | 81 | 0.037037 | abc |
| 4 | 4 | 49/9 = 5.4444 | 0.7347 | 192 | 0.020833 | aabc |
| 5 | 5 | 64/9 = 7.1111 | 0.7031 | 375 | 0.013333 | aabbc |
| 6 | 7 | 81/9 = 9.0000 | 0.7778 | 648 | 0.010802 | aabbcc |
| 7 | 8 | 100/9 = 11.1111 | 0.7200 | 1029 | 0.007775 | aaabbcc |
| 8 | 10 | 121/9 = 13.4444 | 0.7438 | 1536 | 0.006510 | aaabbbcc |
| 9 | 12 | 144/9 = 16.0000 | 0.7500 | 2187 | 0.005487 | aaabbbccc |
| 10 | 14 | 169/9 = 18.7778 | 0.7456 | 3000 | 0.004667 | aaaabbbccc |
| 11 | 16 | 196/9 = 21.7778 | 0.7347 | 3993 | 0.004007 | aaaabbbbccc |
| 12 | 19 | 225/9 = 25.0000 | 0.7600 | 5184 | 0.003665 | aaaabbbbcccc |

**ω=4 (2 graphs)**

| n | exact K_n | S2b = (n/ω+1)^(ω−1) | K/S2b | S2a = ω·n^ω | K/S2a | witness trace |
|---|---|---|---|---|---|---|
| 0 | 1 | 64/64 = 1.0000 | 1.0000 | 0 | n/a (bound is 0) (S2a false at n=0) | λ |
| 1 | 1 | 125/64 = 1.9531 | 0.5120 | 4 | 0.250000 | a |
| 2 | 2 | 216/64 = 3.3750 | 0.5926 | 64 | 0.031250 | ab |
| 3 | 3 | 343/64 = 5.3594 | 0.5598 | 324 | 0.009259 | abc |
| 4 | 6 | 512/64 = 8.0000 | 0.7500 | 1024 | 0.005859 | abcd |
| 5 | 7 | 729/64 = 11.3906 | 0.6145 | 2500 | 0.002800 | aabcd |
| 6 | 10 | 1000/64 = 15.6250 | 0.6400 | 5184 | 0.001929 | aabbcd |
| 7 | 13 | 1331/64 = 20.7969 | 0.6251 | 9604 | 0.001354 | aabbccd |
| 8 | 19 | 1728/64 = 27.0000 | 0.7037 | 16384 | 0.001160 | aabbccdd |
| 9 | 22 | 2197/64 = 34.3281 | 0.6409 | 26244 | 0.000838 | aaabbccdd |
| 10 | 28 | 2744/64 = 42.8750 | 0.6531 | 40000 | 0.000700 | aaabbbccdd |

**ω=5 (2 graphs)**

| n | exact K_n | S2b = (n/ω+1)^(ω−1) | K/S2b | S2a = ω·n^ω | K/S2a | witness trace |
|---|---|---|---|---|---|---|
| 0 | 1 | 625/625 = 1.0000 | 1.0000 | 0 | n/a (bound is 0) (S2a false at n=0) | λ |
| 1 | 1 | 1296/625 = 2.0736 | 0.4823 | 5 | 0.200000 | a |
| 2 | 2 | 2401/625 = 3.8416 | 0.5206 | 160 | 0.012500 | ab |
| 3 | 3 | 4096/625 = 6.5536 | 0.4578 | 1215 | 0.002469 | abc |
| 4 | 6 | 6561/625 = 10.4976 | 0.5716 | 5120 | 0.001172 | abcd |
| 5 | 10 | 10000/625 = 16.0000 | 0.6250 | 15625 | 0.000640 | abcde |
| 6 | 14 | 14641/625 = 23.4256 | 0.5976 | 38880 | 0.000360 | aabcde |
| 7 | 18 | 20736/625 = 33.1776 | 0.5425 | 84035 | 0.000214 | aabbcde |
| 8 | 26 | 28561/625 = 45.6976 | 0.5690 | 163840 | 0.000159 | aabbccde |
| 9 | 35 | 38416/625 = 61.4656 | 0.5694 | 295245 | 0.000119 | aabbccdde |
| 10 | 51 | 50625/625 = 81.0000 | 0.6296 | 500000 | 0.000102 | aabbccddee |
| 11 | 61 | 65536/625 = 104.8576 | 0.5817 | 805255 | 0.000076 | aaabbccddee |
| 12 | 78 | 83521/625 = 133.6336 | 0.5837 | 1244160 | 0.000063 | aaabbbccddee |
| 13 | 96 | 104976/625 = 167.9616 | 0.5716 | 1856465 | 0.000052 | aaabbbcccddee |
| 14 | 124 | 130321/625 = 208.5136 | 0.5947 | 2689120 | 0.000046 | aaabbbcccdddee |

**ω=6 (1 graphs)**

| n | exact K_n | S2b = (n/ω+1)^(ω−1) | K/S2b | S2a = ω·n^ω | K/S2a | witness trace |
|---|---|---|---|---|---|---|
| 0 | 1 | 7776/7776 = 1.0000 | 1.0000 | 0 | n/a (bound is 0) (S2a false at n=0) | λ |
| 1 | 1 | 16807/7776 = 2.1614 | 0.4627 | 6 | 0.166667 | a |
| 2 | 2 | 32768/7776 = 4.2140 | 0.4746 | 384 | 0.005208 | ab |
| 3 | 3 | 59049/7776 = 7.5938 | 0.3951 | 4374 | 0.000686 | abc |
| 4 | 6 | 100000/7776 = 12.8601 | 0.4666 | 24576 | 0.000244 | abcd |
| 5 | 10 | 161051/7776 = 20.7113 | 0.4828 | 93750 | 0.000107 | abcde |
| 6 | 20 | 248832/7776 = 32.0000 | 0.6250 | 279936 | 0.000071 | abcdef |
| 7 | 25 | 371293/7776 = 47.7486 | 0.5236 | 705894 | 0.000035 | aabcdef |
| 8 | 36 | 537824/7776 = 69.1646 | 0.5205 | 1572864 | 0.000023 | aabbcdef |
| 9 | 48 | 759375/7776 = 97.6562 | 0.4915 | 3188646 | 0.000015 | aabbccdef |
| 10 | 70 | 1048576/7776 = 134.8477 | 0.5191 | 6000000 | 0.000012 | aabbccddef |
| 11 | 96 | 1419857/7776 = 182.5948 | 0.5258 | 10629366 | 0.000009 | aabbccddeef |
| 12 | 141 | 1889568/7776 = 243.0000 | 0.5802 | 17915904 | 0.000008 | aabbccddeeff |
| 13 | 171 | 2476099/7776 = 318.4284 | 0.5370 | 28960854 | 0.000006 | aaabbccddeeff |
| 14 | 220 | 3200000/7776 = 411.5226 | 0.5346 | 45177216 | 0.000005 | aaabbbccddeeff |

Selected graphs on 5–6 letters (exact K per length n = 0, 1, 2, …; S2b, S2c, chain-cover
violations all 0):

| graph | ω | K for n = 0, 1, 2, … |
|---|---|---|
| K5 (commutative) | 5 | 1 1 2 3 6 10 14 18 26 35 51 61 78 96 124 |
| K6 (commutative) | 6 | 1 1 2 3 6 10 20 25 36 48 70 96 141 171 220 |
| K6 minus an edge | 5 | 1 1 2 3 6 10 14 18 26 35 51 |
| K5 minus an edge | 4 | 1 1 2 3 6 7 10 13 19 22 28 |
| K_{2,2,2} (LB family ω=3), K_{2,2,1}, triangle+triangle, random#0,1,3,5 | 3 | 1 1 2 3 4 5 7 8 10 (12) |
| C5, P5, K_{2,3}, C6, K_{3,3} (×2), 3 disjoint edges, random#2,4 | 2 | 1 1 2 2 3 3 4 4 5 (5) |

## 4. Tightness family LB (exact)

Instance: alphabet {a_g, b_g : g ≤ ω}, letters independent iff different index, one state per
level, all transitions, exact weights h = C; τ a terminal using only letters of the last group.
E = E[|S(q_F)| | τ ∈ R]; LBclaim = C(n+2ω−1, 2ω−1) / (2·C(n+ω−1, ω−1)); B = μ + Λ·L with μ = 1.
All comparisons on exact rationals; decimals are display only. Source: `out_lb.txt`
(reproduced byte-identically in this session).

Literal verification (tree built from the definition): parent rule, formulas for C and D, E equal
for all last-group terminals and equal to the closed form, Λ and L equal to their closed forms —
all OK for ω=1, n = 1..10; ω=2, n = 1..7; ω=3, n = 1..6. Moments 1..6 by the PGF DP equal the series
recursion for ω=1 n ≤ 7, ω=2 n ≤ 5, ω=3 n ≤ 3 (larger sizes skipped by the program for size).
Closed forms only: LBclaim ≤ E ≤ B for all ω ≤ 6, n ≤ 150: 906 cases, 0 violations.

### ω=1
| n | E (exact) | E | LBclaim | E/LBclaim | Λ | L | B | E/B | E>=LBclaim | E<=B |
|---|---|---|---|---|---|---|---|---|---|---|
| 1 | 3/2 | 1.500000 | 1.000000 | 1.500000 | 1.0000 | 0.5000 | 1.5000 | 1.000000 | yes | yes |
| 2 | 2 | 2.000000 | 1.500000 | 1.333333 | 1.0000 | 1.0000 | 2.0000 | 1.000000 | yes | yes |
| 3 | 5/2 | 2.500000 | 2.000000 | 1.250000 | 1.0000 | 1.5000 | 2.5000 | 1.000000 | yes | yes |
| 4 | 3 | 3.000000 | 2.500000 | 1.200000 | 1.0000 | 2.0000 | 3.0000 | 1.000000 | yes | yes |
| 5 | 7/2 | 3.500000 | 3.000000 | 1.166667 | 1.0000 | 2.5000 | 3.5000 | 1.000000 | yes | yes |
| 6 | 4 | 4.000000 | 3.500000 | 1.142857 | 1.0000 | 3.0000 | 4.0000 | 1.000000 | yes | yes |
| 8 | 5 | 5.000000 | 4.500000 | 1.111111 | 1.0000 | 4.0000 | 5.0000 | 1.000000 | yes | yes |
| 10 | 6 | 6.000000 | 5.500000 | 1.090909 | 1.0000 | 5.0000 | 6.0000 | 1.000000 | yes | yes |
| 12 | 7 | 7.000000 | 6.500000 | 1.076923 | 1.0000 | 6.0000 | 7.0000 | 1.000000 | yes | yes |
| 16 | 9 | 9.000000 | 8.500000 | 1.058824 | 1.0000 | 8.0000 | 9.0000 | 1.000000 | yes | yes |
| 20 | 11 | 11.000000 | 10.500000 | 1.047619 | 1.0000 | 10.0000 | 11.0000 | 1.000000 | yes | yes |
| 32 | 17 | 17.000000 | 16.500000 | 1.030303 | 1.0000 | 16.0000 | 17.0000 | 1.000000 | yes | yes |
| 50 | 26 | 26.000000 | 25.500000 | 1.019608 | 1.0000 | 25.0000 | 26.0000 | 1.000000 | yes | yes |
| 64 | 33 | 33.000000 | 32.500000 | 1.015385 | 1.0000 | 32.0000 | 33.0000 | 1.000000 | yes | yes |
| 100 | 51 | 51.000000 | 50.500000 | 1.009901 | 1.0000 | 50.0000 | 51.0000 | 1.000000 | yes | yes |
| 128 | 65 | 65.000000 | 64.500000 | 1.007752 | 1.0000 | 64.0000 | 65.0000 | 1.000000 | yes | yes |
| 200 | 101 | 101.000000 | 100.500000 | 1.004975 | 1.0000 | 100.0000 | 101.0000 | 1.000000 | yes | yes |
| 256 | 129 | 129.000000 | 128.500000 | 1.003891 | 1.0000 | 128.0000 | 129.0000 | 1.000000 | yes | yes |
| 400 | 201 | 201.000000 | 200.500000 | 1.002494 | 1.0000 | 200.0000 | 201.0000 | 1.000000 | yes | yes |

### ω=2
| n | E (exact) | E | LBclaim | E/LBclaim | Λ | L | B | E/B | E>=LBclaim | E<=B |
|---|---|---|---|---|---|---|---|---|---|---|
| 1 | 7/4 | 1.750000 | 1.000000 | 1.750000 | 1.0000 | 0.7500 | 1.7500 | 1.000000 | yes | yes |
| 2 | 8/3 | 2.666667 | 1.666667 | 1.600000 | 1.3333 | 1.4167 | 2.8889 | 0.923077 | yes | yes |
| 3 | 15/4 | 3.750000 | 2.500000 | 1.500000 | 1.5000 | 2.0417 | 4.0625 | 0.923077 | yes | yes |
| 4 | 5 | 5.000000 | 3.500000 | 1.428571 | 1.8000 | 2.6417 | 5.7550 | 0.868810 | yes | yes |
| 5 | 77/12 | 6.416667 | 4.666667 | 1.375000 | 2.0000 | 3.2250 | 7.4500 | 0.861298 | yes | yes |
| 6 | 8 | 8.000000 | 6.000000 | 1.333333 | 2.2857 | 3.7964 | 9.6776 | 0.826655 | yes | yes |
| 8 | 35/3 | 11.666667 | 9.166667 | 1.272727 | 2.7778 | 4.9145 | 14.6513 | 0.796286 | yes | yes |
| 10 | 16 | 16.000000 | 13.000000 | 1.230769 | 3.2727 | 6.0099 | 20.6689 | 0.774110 | yes | yes |
| 12 | 21 | 21.000000 | 17.500000 | 1.200000 | 3.7692 | 7.0901 | 27.7241 | 0.757464 | yes | yes |
| 16 | 33 | 33.000000 | 28.500000 | 1.157895 | 4.7647 | 9.2198 | 44.9295 | 0.734484 | yes | yes |
| 20 | 143/3 | 47.666667 | 42.166667 | 1.130435 | 5.7619 | 11.3227 | 66.2402 | 0.719603 | yes | yes |
| 32 | 323/3 | 107.666667 | 99.166667 | 1.085714 | 8.7576 | 17.5444 | 154.6464 | 0.696212 | yes | yes |
| 50 | 728/3 | 242.666667 | 229.666667 | 1.056604 | 13.2549 | 26.7594 | 355.6933 | 0.682236 | yes | yes |
| 64 | 385 | 385.000000 | 368.500000 | 1.044776 | 16.7538 | 33.8796 | 568.6142 | 0.677085 | yes | yes |
| 100 | 901 | 901.000000 | 875.500000 | 1.029126 | 25.7525 | 52.0986 | 1342.6689 | 0.671052 | yes | yes |
| 128 | 4355/3 | 1451.666667 | 1419.166667 | 1.022901 | 32.7519 | 66.2204 | 2169.8481 | 0.669018 | yes | yes |
| 200 | 10403/3 | 3467.666667 | 3417.166667 | 1.014778 | 50.7512 | 102.4415 | 5200.0337 | 0.666855 | yes | yes |
| 256 | 5633 | 5633.000000 | 5568.500000 | 1.011583 | 64.7510 | 130.5641 | 8455.1536 | 0.666221 | yes | yes |
| 400 | 13601 | 13601.000000 | 13500.500000 | 1.007444 | 100.7506 | 202.7862 | 20431.8373 | 0.665677 | yes | yes |

### ω=3
| n | E (exact) | E | LBclaim | E/LBclaim | Λ | L | B | E/B | E>=LBclaim | E<=B |
|---|---|---|---|---|---|---|---|---|---|---|
| 1 | 11/6 | 1.833333 | 1.000000 | 1.833333 | 1.0000 | 0.8333 | 1.8333 | 1.000000 | yes | yes |
| 2 | 3 | 3.000000 | 1.750000 | 1.714286 | 1.5000 | 1.5833 | 3.3750 | 0.888889 | yes | yes |
| 3 | 91/20 | 4.550000 | 2.800000 | 1.625000 | 1.8000 | 2.2833 | 5.1100 | 0.890411 | yes | yes |
| 4 | 98/15 | 6.533333 | 4.200000 | 1.555556 | 2.4000 | 2.9500 | 8.0800 | 0.808581 | yes | yes |
| 5 | 9 | 9.000000 | 6.000000 | 1.500000 | 2.8571 | 3.5929 | 11.2653 | 0.798913 | yes | yes |
| 6 | 12 | 12.000000 | 8.250000 | 1.454545 | 3.5714 | 4.2179 | 16.0638 | 0.747022 | yes | yes |
| 8 | 99/5 | 19.800000 | 14.300000 | 1.384615 | 5.0000 | 5.4290 | 28.1448 | 0.703504 | yes | yes |
| 10 | 91/3 | 30.333333 | 22.750000 | 1.333333 | 6.6818 | 6.6032 | 45.1215 | 0.672260 | yes | yes |
| 12 | 44 | 44.000000 | 34.000000 | 1.294118 | 8.6154 | 7.7516 | 67.7827 | 0.649133 | yes | yes |
| 16 | 247/3 | 82.333333 | 66.500000 | 1.238095 | 13.2353 | 9.9951 | 133.2882 | 0.617709 | yes | yes |
| 20 | 138 | 138.000000 | 115.000000 | 1.200000 | 18.8571 | 12.1908 | 230.8839 | 0.597703 | yes | yes |
| 32 | 441 | 441.000000 | 388.500000 | 1.135135 | 41.7273 | 18.6182 | 777.8871 | 0.566920 | yes | yes |
| 50 | 1431 | 1431.000000 | 1311.750000 | 1.090909 | 92.9118 | 28.0380 | 2606.0641 | 0.549104 | yes | yes |
| 64 | 42143/15 | 2809.533333 | 2619.700000 | 1.072464 | 146.7231 | 35.2744 | 5176.5725 | 0.542740 | yes | yes |
| 100 | 29458/3 | 9819.333333 | 9373.000000 | 1.047619 | 341.3465 | 53.7071 | 18333.7265 | 0.535589 | yes | yes |
| 128 | 99429/5 | 19885.800000 | 19165.300000 | 1.037594 | 548.7209 | 67.9486 | 37285.8142 | 0.533334 | yes | yes |
| 200 | 72471 | 72471.000000 | 70745.500000 | 1.024390 | 1306.9701 | 104.3880 | 136432.9432 | 0.531184 | yes | yes |
| 256 | 447811/3 | 149270.333333 | 146464.500000 | 1.019157 | 2120.7198 | 132.6321 | 281276.5519 | 0.530689 | yes | yes |
| 400 | 1668823/3 | 556274.333333 | 549490.500000 | 1.012346 | 5113.2195 | 205.0749 | 1048594.0240 | 0.530495 | yes | yes |

Reading: E/LBclaim decreases to 1 (the claimed lower bound is asymptotically exact, including its
constant: E ≈ n²/12 for ω = 2 and ≈ n³/120 for ω = 3). E/B equals 1 for ω = 1 (B is attained) and
tends to about 2/3 (ω = 2) and 0.53 (ω = 3): B is tight up to a constant depending on ω only.

## 5. Outcome of the SH search

Conjecture tested: E[X^k | τ ∈ R] ≤ (k+1)!·(B/2)^k with B = μ + Λ·L.
**No counterexample was found** in any run; the ratio SH_k = E[X^k|τ]/((k+1)!(B/2)^k) never
exceeded 1 in an exact comparison.

(a) Tiny instances, every (τ, q) and ~10 weightings (`main_check`; all batches): 34,760,762 tests
per k ≤ 6, worst SH_2 = 0.894455 (instance in §6). By weighting, the worst case is always with
**exact weights**: SH_2 = 0.8945 (exact), 0.8657 (perturbed [1/2,3/2]), 0.8642 (random monotone),
0.8590 (under), 0.8491 (fine grid), 0.8397 (wild), 0.8257 (over), 0.6667 (all ones). By family:
deterministic 0.8945, all-words 0.8871, random 0.8859, LB ω=1 0.8854, heavy-overlap 0.8642,
few-letters/many-runs 0.8426, LB ω=3 0.8240, LB ω=2 0.8147.

(b) Targeted search at larger n (`sh_search`: deterministic automata over pairwise dependent
letters, ω = 1, ≤ 4 states per level; random weights then exact hill-climbing on weights and spine
to maximise SH_k). 28,736 structures, 2,981,793 exact evaluations, 14,104 literal cross-checks
(0 failures). Best ratios per seed (0 violations of SH, A1, unconditional A1 in every row):

| seed | nMax | best SH_2 | SH_3 | SH_4 | SH_5 | SH_6 | best A1_2 | n at best |
|---|---|---|---|---|---|---|---|---|
| 21 | 8 | 0.942177 | 0.859755 | 0.767288 | 0.673084 | 0.582166 | 0.706633 | 8 |
| 25 | 12 | 0.959167 | 0.900052 | 0.831970 | 0.760223 | 0.688175 | 0.719375 | 12 |
| 22 | 16 | 0.968442 | 0.922375 | 0.868575 | 0.810861 | 0.751685 | 0.726331 | 16 |
| 26 | 20 | 0.973036 | 0.933516 | 0.887046 | 0.836761 | 0.784679 | 0.729777 | 19 |
| 23 | 30 | 0.982420 | 0.956443 | 0.925476 | 0.891379 | 0.855342 | 0.736815 | 30 |
| 27 | 40 | 0.984395 | 0.961297 | 0.933684 | 0.903169 | 0.870784 | 0.738297 | 34 |
| 24 | 60 | 0.988569 | 0.971588 | 0.951166 | 0.928427 | 0.904081 | 0.741427 | 47 |

In every seed the maximiser found is the **complete 4-ary tree with exact weights** h = 4^level
(μ = 1, Λ = 1, L = 3n/4, B = 1 + 3n/4); e.g. seed 24: n = 47, B = 145/4, m₁ = 145/4, m₂ = 31177/16.
Hill-climbing on the weights did not beat exact weights.

(c) LB family with arbitrary valid level weights (`lb_weights`; 6,822 starts, 688,801 exact
evaluations, 1,671 literal cross-checks, 0 failures):

| ω | nMax | best SH_2 | SH_3 | SH_4 | SH_5 | SH_6 | best A1_2 | where |
|---|---|---|---|---|---|---|---|---|
| 1 | 60 | 0.983786 | 0.959773 | 0.931082 | 0.899406 | 0.865829 | 0.737839 | n = 59, h = 2^level (exact weights) |
| 2 | 40 | 0.870430 | 0.699674 | 0.533341 | 0.391314 | 0.278872 | 0.652822 | n = 8, h = [1,6,6,32,32,192,192,192,6144] |
| 2 | 14 | 0.866051 | 0.691280 | 0.522608 | 0.380206 | 0.268892 | 0.649538 | n = 8, h = [1,1,1,32,32,192,192,192,6144] |
| 3 | 30 | 0.850767 | 0.656534 | 0.472824 | 0.323056 | 0.212382 | 0.638075 | n = 3, h = [1,9/2,18,108] |
| 3 | 12 | 0.858760 | 0.673243 | 0.494762 | 0.346095 | 0.232686 | 0.644070 | n = 5, h = [1,4,12,12,12,960] |

(d) Exact tables on complete k-ary trees with exact weights (`lb.cpp`, series recursion verified
against the literal DP for small n). SH_k increases to 1 and A1_k to (k+1)/2^k:

| tree | n | A1_2 | A1_3 | A1_6 | SH_2 | SH_3 | SH_4 | SH_6 |
|---|---|---|---|---|---|---|---|---|
| binary | 16 | 0.709877 | 0.434842 | 0.066332 | 0.946502 | 0.869684 | 0.782828 | 0.606460 |
| binary | 256 | 0.747101 | 0.495176 | 0.105740 | 0.996134 | 0.990353 | 0.983324 | 0.966764 |
| binary | 4096 | 0.749817 | 0.499695 | 0.109143 | 0.999756 | 0.999390 | 0.998943 | 0.997879 |
| ternary | 4096 | 0.749878 | 0.499797 | 0.109220 | 0.999837 | 0.999593 | 0.999295 | 0.998585 |
| 4-ary | 4096 | 0.749898 | 0.499831 | 0.109246 | 0.999864 | 0.999661 | 0.999413 | 0.998821 |

Conclusions supported by the data: (i) SH holds in everything tested; (ii) it cannot be improved
in the constant: SH_k → 1 on complete trees for each fixed k (ratio 0.99976–0.99986 at n = 4096 for
k = 2), consistent with Proposition "binary tree"; (iii) the worst cases have ω = 1 and exact
weights — for the LB family with ω = 2, 3 the ratios stay below 0.87 and decrease with n
(SH_2 → 0.384 for ω = 2, → 0.234 for ω = 3 with exact weights, table in `out_lb.txt`), because
there B = μ + Λ·L overestimates the largest conditional mean; the sharper constant B* of the
theorem is checked in `pipeline/RESULTS.md` (Part 2).

## 6. Moment bounds on the tiny instances, per k

`main_check`, all batches (worst ratio over all tests; 0 violations everywhere). The rows k = 7..12
come from the smaller `k12` batch only (2,706,393 conditional and 395,925 unconditional tests), so
they are not comparable with the rows k ≤ 6.

| k | A1: E[X^k\|τ]/(k!B^k) | unconditional: E[X^k]/∏(μ+iB) | SH: E[X^k\|τ]/((k+1)!(B/2)^k) |
|---|---|---|---|
| 1 | 1.000000 | 1.000000 | 1.000000 |
| 2 | 0.670841 | 0.998031 | 0.894455 |
| 3 | 0.375556 | 0.593957 | 0.751113 |
| 4 | 0.188364 | 0.293371 | 0.602765 |
| 5 | 0.087481 | 0.130279 | 0.466567 |
| 6 | 0.038320 | 0.052859 | 0.350351 |
| 7 | 0.014072 | 0.019120 | 0.225149 |
| 8 | 0.005453 | 0.007389 | 0.155095 |
| 9 | 0.002036 | 0.002743 | 0.104232 |
| 10 | 0.000736 | 0.000990 | 0.068473 |
| 11 | 0.000258 | 0.000348 | 0.044040 |
| 12 | 0.000088 | 0.000119 | 0.027769 |

Worst instance for A1 and SH at k = 2..6 (verbatim, from `runs/main_large_102.txt`):

```
k=2 E[X^k|tau]=2839/144
tau=(aabb,state 4) q=4 level(q)=4 mu=1 Lambda=1 L=17/6 B=23/6 C(q)=144
family=deterministic weights=exact
k=4 I={} ω=1
n=4 |Q|=5 qI=0 qF=4
levels: L0={0} L1={1} L2={2} L3={3} L4={4}
transitions in ≺-order: (0,d,1) (1,c,2) (0,b,1) (2,b,3) (2,c,3) (0,a,1) (3,b,4) (3,d,4) (1,b,2) (1,d,2) (0,c,1) (3,c,4) (1,a,2) (2,d,3)
C(q): 0:1 1:4 2:16 3:48 4:144
h(q): 0:1 1:4 2:16 3:48 4:144
```

Instance counts of `main_check` (all 32 runs): 114,354 instances, 90,521 with the moment DP,
837,244 (instance, weights) pairs analysed, 665,235 of them with the total-work DP, 187,284
brute-force coin enumerations. By family: random 42,686; heavy-overlap 28,442; deterministic
28,138; few-letters-per-level/many-runs 14,206; all-words 840; LB family ω = 1/2/3: 21/12/9.

## 7. Not run

* **CNT** (the counter of [dCMM]): cited, not implemented, not tested.
* **E2E, CX**: no exact check; see `pipeline/RESULTS.md` for statistical tests.
* **S2c tightness ratio**: the program counts violations only.
* **PRE** as a probabilistic statement about a real counter: only its two deterministic
  ingredients and the binomial inequality were checked.
* Literal verification of the **LB** closed forms for ω ≥ 4, and of anything at ω ≥ 5 other than
  the factorization numbers.
* The randomized jobs were not re-run in this session (recorded outputs used).
