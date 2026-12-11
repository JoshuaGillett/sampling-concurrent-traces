# validation/ — adversarial exact validation of the project's claims

Everything here tries to **break** the claims of the project by exact computation on
small instances (and, for a few claims, on structured families at larger sizes). The claims are
listed with their IDs in [`RESULTS.md`](RESULTS.md) §1, with the results. Nothing here is a proof.

## Exactness policy

* All pass/fail decisions use GMP integers/rationals (`mpz`/`mpq`, wrapped in `common.hpp`).
  Floating point appears **only** to print ratios for humans.
* `exp` comparisons (claims A2, A3, `L ≤ ln max h`) use a rigorous rational enclosure
  (`exp_enclosure` in `common.hpp`): `x = y·2^s` with `y ≤ 1/2`; Taylor series of `exp(y)` in
  192-bit fixed point with directed rounding (lower bound = truncated partial sum with floors;
  upper bound = ceilings + the remainder bound `2·y^41/41!`, valid for `y ≤ 1/2`), followed by
  `s` squarings with directed rounding; `exp(0)=1` is special-cased so equalities are decided.
  A test is counted *passed* only if `p·exp_hi ≤ c`, *violated* only if `p·exp_lo > c`, otherwise
  *undecided* (the count of undecided tests is reported; it is 0 in all runs).
* Random instances come from a self-contained xorshift generator (`Rng` in `common.hpp`), so a
  seed determines the instance sequence on any machine. Jobs stop on a wall-clock limit, so the
  *number* of instances per seed depends on the machine.

## Objects (implemented literally from the definitions)

`common.hpp`:

* `lexnf` — lexicographic normal form of a trace (greedy "least minimal letter"), the trace
  identity used everywhere. Cross-checked exhaustively against the BFS closure under adjacent
  independent swaps (`bfsClass`) in `s2_factor.cpp`.
* `buildGround` — brute-force ground truth for an automaton: `L(q)` by enumeration, `𝒯(q)`,
  `C(q)`, and the canonical tree built **from the definition**: for every trace `t ∈ 𝒯(q)` scan the
  transitions into `q` in ≺-order, take the first `(q',s,q)` for which
  `W = {w ∈ L(q') : w·s ∈ t}` is non-empty, record the set of classes met by `W` (F3 says it has
  size 1), the parent `(t',q')`, the canonical word `can(x) = can(par x)·s`.
* `prefixCounts` — number of factorizations `t = t₁·t₂` with `|t₁| = j` (order ideals of the
  dependence poset), cross-checked against brute force over the BFS class.
* `Poly`/`thin` — polynomials over ℚ for probability generating functions.

`gen.hpp` — instance generators (random layered automata, heavy-overlap, deterministic,
"few letters per level / many runs", all-words, LB family) and weight generators
(exact; `C·[1/2,3/2]` on two grids; wild `C·2^[-4,4]·[1,2]`; random monotone unrelated to `C` with
long `ρ = 1` stretches; all ones; under-estimates `C·[1/8,1]`; over-estimates `C·[1,8]`). Every
non-exact family is made valid by "max over predecessors" and `h(q_I)=1`.

## Programs

| program | claims | what it does |
|---|---|---|
| `s2_factor.cpp` | NF, F1, S2a, S2b, S2c | Exhaustive. (0) `lexnf` vs BFS closure, `prefixCounts` vs brute force, DFS trace enumerator vs "distinct normal forms of all words". (1) Cancellation `us~vs ⇒ u~v` and `su~sv ⇒ u~v` for all words up to a length, all graphs. (2) For **every** labelled independence graph on ≤ 4 letters and every trace up to length 16/16/12/10 (k = 1/2/3/4) plus 20 selected graphs on 5–6 letters: exact `#{(t₁,t₂): |t₁|=j}` for every `j`; checks S2b, S2c (both inequalities), and — up to length 8 — the chain-cover form of S2b with a minimum chain partition (Dilworth via bipartite matching) and the form with the trace's own poset width. Prints the exact maxima per (ω, n). |
| `main_check.cpp` | F2, F3, S1, A1, A2, SH, A3 (+ PRE.mono, S1 corollary, `L` remarks) | For each instance: canonical tree from the definition; F3 flags; the **algorithmic child test** ("no earlier transition into q accepts a word equivalent to `can(x')·s`") against the definition; F2; S1 in three strengths. For each of ~10 weightings and **every** pair (τ, q): the exact conditional law of `|S(q)|` given `τ ∈ R` by the tree DP on PGFs; exact moments k = 1..6 vs `k!·B^k` (A1), vs `(k+1)!(B/2)^k` (SH), unconditional vs `∏(μ+iB)`; exact tails for every integer M vs both A2 bounds (rigorous `exp`). `B = μ + Λ·L` with the **smallest** valid Λ and L computed from their definitions. A3: exact law of `Σ_q|S(q)| = |R|` given τ (a second PGF DP) for every τ, on instances with ≤ 40–45 nodes. Self-checks: PGF mass 1; `E[X|τ] = Σ_x h(st(x∧τ))/h(q)` by an independent formula; and for instances with ≤ 13 nodes a **brute-force enumeration of all coin outcomes** compared with the DP for every (τ, q) including τ with `D(τ,q)=0` or deeper than q. |
| `sampler.cpp` | F4, SM, TV | Tiny instances (≤ 13–18 nodes). The generation **algorithm** is implemented literally (level order, transitions in ≺-order, words of `S(q')` in insertion order, membership oracle by brute force over the BFS class of `w·s` and the sets `L(q'')` — it uses neither the canonical tree nor the normal form), and its whole execution tree is enumerated with exact probabilities. The **model** (independent coins on the definition-built canonical tree) is enumerated over all coin outcomes. Checks: the laws of the whole family `(S(q))_q` coincide; `Pr[x ∈ R] = 1/h`; stored words are exactly the canonical words; for **all** `M ∈ 1..C(q_F)+1`, `W ∈ 1..#nodes+1` and all terminals `t`: `Pr[output=t] = (1−a_t)/(M·h(q_F))`; exact uniformity when nothing is truncated; the TV statement. |
| `lb.cpp` | LB (+ A1/SH tables) | Part A: literal verification on small n (ω=1: n≤10, ω=2: n≤7, ω=3: n≤6) of the parent rule, the closed forms for `C`, `D`, `E[|S(q_F)| | τ]`, Λ, L, and of the multi-type moment recursion against the literal PGF DP. Part B: exact tables up to n = 400 (and all ω ≤ 6, n ≤ 150 for the inequality `LBclaim ≤ E ≤ B`), moment-ratio tables for the LB family and for k-ary trees up to n = 4096. |
| `sh_search.cpp` | SH, A1 at larger n | Deterministic automata over pairwise dependent letters (ω = 1), n up to 60, ≤ 4 states per level; exact state-level recursion (cross-checked against the literal tree on the small instances, including Λ and L from the definitions); random weights + exact hill-climbing on the weights and the spine to maximise `SH_k`. Also tracks A1 and the unconditional bound. |
| `lb_weights.cpp` | SH, A1 at larger n, ω = 1,2,3 | LB family with arbitrary valid level weights, n up to 60/40/30; exact recursion (cross-checked against the literal tree for small n); random weights + hill-climbing on `SH_k` or `A1_k`. |
| `pre_check.cpp` | PRE (numerical part) | `Pr[Bin(ξ,p) ≥ ξ/2]² ≤ (4p(1−p))^ξ` exactly for ξ ≤ 80, p = i/200; "strict majority accurate ⇒ median accurate" by brute force for ξ ≤ 9. |
| `merge_stats.pl` | — | merges the `STAT`/`CHK` lines of several runs into the tables used in RESULTS.md. |

## How to run

```bash
cd validation
./build.sh          # g++ -O2 -std=c++17 ... -lgmp   (GMP headers/libs ship with Strawberry Perl's gcc)
./run_all.sh        # everything, ~35 min on 16 cores; outputs: out_*.txt, runs/*.txt, merged_*.txt
```

Individual programs:

```bash
./s2_factor.exe [maxLen for k=4 = 10] [max length for chain-cover checks = 8]
./main_check.exe <seed> <seconds> [capDP=80] [capA3=45] [capBrute=13] [family]
        # family: -1 structured+random, -2 random only, 100 structured only, 0/1/2/5 one random family
        # capDP / capA3 / capBrute: max #tree nodes for the moment DP / the total-work DP / coin enumeration
./sampler.exe <seed> <seconds> [max #tree nodes = 15]
./lb.exe
./sh_search.exe <seed> <seconds> [nMax=24] [climbSteps=60]
./lb_weights.exe <seed> <seconds> <ω> [nMax=30] [climbSteps=80]
./pre_check.exe
perl merge_stats.pl [--worst] runs/main_*.txt
```

Output conventions: any line starting with `VIOLATION`, `FAILURE`, `BRUTE MISMATCH`,
`DP SELF-CHECK FAILED`, `LITERAL CROSS-CHECK FAILED` or `INTERNAL` is a problem (there are none
in the recorded runs). `STAT <check> <#tests> <violations> <undecided> <worst ratio>` lines are
the per-check summaries; `WORST …` blocks give the instance attaining the worst ratio in full.

## Files

* `out_s2.txt`, `out_lb.txt`, `out_pre.txt` — full outputs of the deterministic programs.
* `runs/` — raw outputs of every randomized run. `merged_*.txt` — merged tables and worst cases.
* Provenance note: the first batch (`runs/main_structured.txt`, `main_rand_*`, `main_large_*`,
  `sampler_1*`) was produced before two things were added to the sources: the `PRE.mono` /
  `S1.cor` checks in `main_check.cpp` and the oracle-rejection counters in `sampler.cpp`.
  Nothing else changed (the generators were moved verbatim into `gen.hpp`); the second batch
  (`runs/main2_*`, `runs/sampler2_*`) was produced with the final sources.
