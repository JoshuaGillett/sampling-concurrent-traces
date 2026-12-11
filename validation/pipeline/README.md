# validation/pipeline/ — the algorithms of the project, run literally

Results: [`RESULTS.md`](RESULTS.md). Part A (exact checks of the claims on the canonical-tree
model) is one directory up.

## What is here

| file | what | exact or statistical |
|---|---|---|
| `pipe.hpp` | brute-force membership oracle (BFS over adjacent independent swaps + NFA simulation; no normal form, no canonical tree), `generate` (GENERATE), `levelCounts` + `counter` (level-restart counter, Algorithm 3), `attempt` / `sample` (Algorithm 2 with repetition), exact factorization number, the fixed instance lists | — |
| `common.hpp`, `gen.hpp` | copies of the Part A headers (GMP rationals, ground truth, instance and weight generators) | — |
| `t1.cpp` | **T1**: frequency with which the counter is (1±ε)-accurate at every state, at the theorem's (β, γ) and below | statistical; ≤ 1000 runs per instance at theorem parameters, ≤ 4000 otherwise |
| `part2.cpp` | **Part 2**: Claim U, Claim C (sharp moment bounds with B*), C ≤ (k+1)!(B*/2)^k, max_τ E[X\|τ] = B*; k ≤ 8 | **exact** (rationals; DP cross-checked by enumeration of all coin outcomes) |
| `t3.cpp` | **T3**: counter (ε = 1/2) → weights → sampler; uniformity, success probability, queries per attempt; tiny caps M = 1, 2, 4, 8 against the predicted law ∝ 1 − a_t | statistical; 200,000 accepted samples per (instance, cap); predictions for tiny caps by a double-precision DP |
| `t4.cpp` | **T4**: level step of the counter, E[X(q)] = C(q)/g(q) and Var X(q) ≤ (1+ε)Kn(C(q)/g(q))² | **exact** (literal algorithm on every coin sequence, rationals) |
| `out/` | raw outputs; `out/t1_summary.tsv` = all T1 rows with a header; `out/t3_<idx>.tsv` = main T3 run, `out/t3rep{1,2,3}_<idx>.tsv` = replications with other sampler seeds; `out/t3_run1_overflow/` = first T3 run, kept for the record (its queries/attempt column overflowed a 32-bit counter) |

## Build

Windows 11, Git-Bash, g++ from Strawberry Perl (ships GMP). No Python or Node needed.

```bash
export PATH="/c/Strawberry/c/bin:$PATH"      # compiler and GMP runtime DLLs
cd validation/pipeline
F="-O2 -std=c++17 -Wall -Wno-unused-variable -Wno-misleading-indentation -Wno-unused-function"
for p in t1 part2 t3 t4; do g++ $F $p.cpp -o $p.exe -lgmp; done
```

Note: `long` is 32 bits with this toolchain. Counters that can exceed 2·10⁹ must be `long long`
(one such counter in `pipe.hpp` was fixed on 2026-12-08).

## Rerun

```bash
mkdir -p out

# T1 (statistical; about 12 min with 36 processes, judging by the timestamps of the recorded outputs). Arguments: idx capScale runsScaled runsThm.
# The recorded outputs are consistent with capScale=2.5, 4000, 1000 (the command was not recorded).
./t1.exe list                                   # the 36 instances
for i in $(seq 0 35); do ./t1.exe $i 2.5 4000 1000 > out/t1_$i.tsv 2> out/t1_$i.err & done; wait

# Part 2 (exact; 330 s per seed)
for s in 1 2 3; do ./part2.exe $s 330 > out/part2_seed$s.txt & done; wait

# T3 (statistical; about 70 s with 16 processes).
# Arguments: idx targetSuccesses timeCapPerCapSec dpBudget [samplerSeedOffset]
./t3.exe list                                   # the 16 instances
for i in $(seq 0 15); do ./t3.exe $i 200000 60 3e10   > out/t3_$i.tsv     2> out/t3_$i.err & done; wait
for o in 1 2 3; do for i in $(seq 0 15); do ./t3.exe $i 200000 60 3e10 $o > out/t3rep${o}_$i.tsv & done; wait; done

# T4 (exact; about 90 s per seed). Arguments: seed #instances maxTreeNodes maxCoinSequencesPerCase
for s in 1 2 3 4; do ./t4.exe $s 20000 20 2000000 > out/t4_seed$s.txt & done; wait
```

## Seeds and determinism

* **T1**: `mt19937_64(1000003·idx + 7919·cfg + (ε = 1/4 ? 500 : 0) + 12345)`, `cfg` = running index
  of the parameter setting; the seed is the last column of each row. Random instances from the
  project's xorshift `Rng(20261208)`; shuffled transition orders from `Rng(777)`.
  Rows are time-capped (40 s·capScale at theorem parameters, 15 s·capScale otherwise, at least 20
  runs), so the *number* of runs in a capped row depends on the machine.
* **Part 2**: `Rng(seed·7919 + 17)`; wall-clock limited, so the number of instances depends on the
  machine. Structured families only with seed 1.
* **T3**: counter `mt19937_64(424242 + 1000·idx)`; sampler
  `mt19937_64(99991·idx + 31·M + 5 + 1000003·samplerSeedOffset)`. Instances from `Rng(20261209)` and
  `Rng(778)`. A row stops at the target number of accepted samples or at the time cap (checked every
  1024 sample calls), so capped rows depend on the machine; uncapped rows are reproducible.
* **T4**: `Rng(seed)`; fully deterministic (no time limit).

## Output formats

* `T1` rows (tab-separated; see the header of `out/t1_summary.tsv`): instance, ε, theorem β and γ,
  setting label, β, γ, runs, accurate runs, frequency, invalid-weight runs, mean child tests, the
  bound α·Σ_i|T_{≤i}|/(1−ε), ratios, mean and max of the largest relative error, the state failing
  most often (`q:level:C(q):failures`), seconds, seed. `T1SANE` = oracle sanity line.
* `part2`: `STAT <check>|<weights> <#cases> <violations> <max ratio> <#equalities> <max ratio below 1>`;
  any line starting with `VIOLATION`, `DP SELF-CHECK FAILED`, `BRUTE MISMATCH`, `INTERNAL` is a problem.
* `T3H` = the counter run (key=value fields). `T3` rows, in order: idx, name, C, M, thm/tiny,
  accepted samples N, attempts, aborts, distinct traces seen, TV to uniform, noise scale
  √((C−1)/(2πN)), χ² vs uniform, df, p, success/attempt observed, predicted, ratio, z,
  `exact-a_t`/`a=0`, mean a_t, max a_t, TV of the predicted law to uniform, χ² vs predicted law, p,
  aborts/attempt, child tests/attempt, exact mean of child tests, |T|/(1−ε), sample calls, calls
  returning ⊥, r, output sanity, seconds.
* `T4`: summary lines; any line starting with `VIOLATION` or `FAILURE` is a problem.

## Which checks are exact

Exact (no floating point in any pass/fail decision): **Part 2**, **T4**.
Statistical (double-precision weights and coins; sample sizes in `RESULTS.md`): **T1**, **T3**.
