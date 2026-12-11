# validation/pipeline/ — RESULTS (Part B: the algorithms run literally)

Written 2026-12-08. The pipeline of the project (membership oracle → GENERATE → level-restart
counter → sampler) is implemented literally in `pipe.hpp`; the canonical-tree model is used only
for ground truth and predictions. How to build and rerun: [`README.md`](README.md). Nothing here
is a proof.

| Test | Claim tested | Kind | Outcome |
|---|---|---|---|
| T1 | Theorem "counter": Count(ε, β, γ) is ε-accurate at all states w.p. ≥ 1−δ; weights always valid | **statistical** (4,285,807 counter runs) | 65,240 / 65,240 runs accurate at the theorem's parameters; 0 invalid weights anywhere |
| Part 2 | Theorem "sharp bounds" with B*: Claim U, Claim C, C ≤ (k+1)!(B*/2)^k, max_τ E[X\|τ] = B* | **exact** (rationals) | 0 violations in 5,896,120 (τ,q,weights) cases, k ≤ 8 |
| T3 | Lemma "one attempt", Theorem "bias and success probability", end-to-end uniformity | **statistical** (4 runs: 11.2 M accepted samples at the theorem's cap, 51.2 M at tiny caps) | consistent with uniform at the theorem's cap (pooled χ² 3640.9 on 3580 df); tiny caps biased exactly as predicted |
| T4 | level step of the counter: E[X(q)] = C(q)/g(q), Var X(q) ≤ (1+ε)Kn(C(q)/g(q))² | **exact** (all coin sequences, rationals) | 0 violations in 849,870 (state, weights) cases |

**No failed check and no counterexample.** Two defects of the test programs themselves were found
and fixed (§0); neither affects a recorded result.

## 0. What was done in this session

* **T1, Part 2**: the outputs `out/t1_*.tsv`, `out/part2_seed*.txt` existed and are complete (all 36
  T1 files end with their `T1SANE` line; all 3 Part 2 files have their summary). They were
  summarised, **not re-run**. `out/t1_summary.tsv` is the concatenation with a header row.
* **T3**: `t3.cpp` had never been compiled. It did not compile (`M_PI` undeclared under
  `-std=c++17`); fixed by a literal constant. Added two optional arguments (DP budget, sampler seed
  offset). The first run exposed an **overflow in a statistics counter**: `AttemptStats::tests` was
  a `long`, which is 32 bits on this Windows toolchain, and wrapped after ~2·10⁹ child tests, so the
  printed "queries/attempt" was wrong (even negative) in 8 of the 16 theorem-cap rows. The sampler's
  behaviour does not depend on that counter. Fixed (`long long` in `pipe.hpp`) and re-run; the
  overflowed outputs are kept in `out/t3_run1_overflow/`. No other 32-bit counter in the pipeline
  comes near 2³¹ (largest: 2.06·10⁸ attempts).
* **T3 outputs**: `out/t3_<idx>.tsv` = main run; `out/t3rep{1,2,3}_<idx>.tsv` = three replications with
  sampler seed offsets 1, 2, 3 (§3.4). The tables of §3.1–3.3 are from the main run.
* **T4**: new program `t4.cpp` (about 70 lines, uses the existing `EnumCoins`, `generate`, `levelCounts`);
  outputs `out/t4_seed{1..4}.txt`.

## 1. T1 — accuracy of the level-restart counter (statistical)

Setup (from `t1.cpp`): δ = 0.1, so the guarantee is frequency ≥ 0.9. For each instance and
ε ∈ {1/2, 1/4}: β_thm = ⌈8(1+ε)Kn/ε²⌉ with K the exact factorization number of the alphabet at
length n (brute force), γ_thm = ⌈2 ln(|Q|/δ)/ln(16/7)⌉; then under-parameterised settings
β_thm/4^e with γ ∈ {1, 3, 5, γ_thm}. A run is *accurate* if h(q) ∈ (1±ε)·C(q) for **every** state.
The counter runs in double precision with `mt19937_64` and the lower median. Run counts per row
(read off the outputs; the command line was not recorded, it is consistent with
`t1 <idx> 2.5 4000 1000`): up to 1000 at theorem parameters, up to 4000 otherwise, fewer where the
time cap struck (minimum 113).

36 instances: 16 structured ("binprod" = LB family with ω = 1, 2, 3; all words over 2–4 letters with
several independence relations) and 20 random (deterministic, heavy-overlap, few-letters/many-runs,
random); n = 3..7, |Q| = 4..21, |T| = 8..98, C(q_F) = 3..987, ω = 1..4, K = 1..8.

### 1.1 At the theorem's parameters

**All 65,240 runs (72 rows = 36 instances × 2 values of ε) were accurate at every state:
empirical frequency 1.000 in every row, against the guaranteed 0.9.** With 0 failures in n runs
the one-sided 95% lower confidence bound on the success probability is 0.05^{1/n}: 0.997 for
n = 1000 and 0.974 for the smallest row (n = 113). The largest relative error of any state in any
of these runs was 0.140 (ε = 1/2) and 0.081 (ε = 1/4), so the theorem's β is conservative by a
wide margin on these instances. Mean number of child tests divided by the theorem's bound
α·Σ_i|T_{≤i}|/(1−ε): 0.499–0.502 for ε = 1/2 and 0.749–0.751 for ε = 1/4, i.e. the mean is
α·Σ_i|T_{≤i}| to three digits (the factor 1/(1−ε) of the bound is slack when the weights are in
fact nearly exact).

| idx | instance | ω | n | |Q| | |T| | C(q_F) | K | ε=1/2: β, γ | runs | accurate | max rel. err | queries/bound | ε=1/4: β, γ | runs | accurate | max rel. err | queries/bound |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 0 | binprod w=1 (1 state/level) n=5 | 1 | 5 | 6 | 10 | 32 | 1 | 240, 10 | 1000 | 1000 | 0.1229 | 0.5015 | 800, 10 | 1000 | 1000 | 0.0624 | 0.7513 |
| 1 | binprod w=1 (1 state/level) n=7 (order shuffled) | 1 | 7 | 8 | 14 | 128 | 1 | 336, 11 | 1000 | 1000 | 0.1197 | 0.5002 | 1120, 11 | 1000 | 1000 | 0.0706 | 0.7502 |
| 2 | binprod w=2 (1 state/level) n=3 | 2 | 3 | 4 | 12 | 32 | 2 | 288, 9 | 1000 | 1000 | 0.1131 | 0.5001 | 960, 9 | 1000 | 1000 | 0.0618 | 0.7501 |
| 3 | binprod w=2 (1 state/level) n=4 (order shuffled) | 2 | 4 | 5 | 16 | 80 | 3 | 576, 10 | 1000 | 1000 | 0.0854 | 0.5009 | 1920, 10 | 1000 | 1000 | 0.0497 | 0.7508 |
| 4 | binprod w=2 (1 state/level) n=5 | 2 | 5 | 6 | 20 | 192 | 3 | 720, 10 | 1000 | 1000 | 0.0888 | 0.5012 | 2400, 10 | 1000 | 1000 | 0.0619 | 0.7508 |
| 5 | binprod w=2 (1 state/level) n=6 (order shuffled) | 2 | 6 | 7 | 24 | 448 | 4 | 1152, 11 | 1000 | 1000 | 0.0686 | 0.5002 | 3840, 11 | 1000 | 1000 | 0.0422 | 0.7501 |
| 6 | binprod w=3 (1 state/level; 6 letters) n=4 | 3 | 4 | 5 | 24 | 240 | 4 | 768, 10 | 1000 | 1000 | 0.0903 | 0.5008 | 2560, 10 | 1000 | 1000 | 0.0605 | 0.7506 |
| 7 | allwords k=2 complete-I n=6 | 2 | 6 | 7 | 12 | 7 | 4 | 1152, 11 | 1000 | 1000 | 0.0507 | 0.5000 | 3840, 11 | 1000 | 1000 | 0.0299 | 0.7500 |
| 8 | allwords k=2 complete-I n=7 (order shuffled) | 2 | 7 | 8 | 14 | 8 | 4 | 1344, 11 | 1000 | 1000 | 0.0547 | 0.5000 | 4480, 11 | 1000 | 1000 | 0.0315 | 0.7499 |
| 9 | allwords k=3 empty-I n=4 | 1 | 4 | 5 | 12 | 81 | 1 | 192, 10 | 1000 | 1000 | 0.1399 | 0.5016 | 640, 10 | 1000 | 1000 | 0.0750 | 0.7509 |
| 10 | allwords k=3 complete-I n=5 | 3 | 5 | 6 | 15 | 21 | 5 | 1200, 10 | 1000 | 1000 | 0.0765 | 0.5008 | 4000, 10 | 1000 | 1000 | 0.0396 | 0.7506 |
| 11 | allwords k=3 complete-I n=7 (order shuffled) | 3 | 7 | 8 | 21 | 36 | 8 | 2688, 11 | 1000 | 1000 | 0.0438 | 0.5001 | 8960, 11 | 787 | 787 | 0.0243 | 0.7500 |
| 12 | allwords k=3 I={ab} n=5 (order shuffled) | 2 | 5 | 6 | 15 | 144 | 3 | 720, 10 | 1000 | 1000 | 0.0855 | 0.5010 | 2400, 10 | 1000 | 1000 | 0.0495 | 0.7509 |
| 13 | allwords k=3 I={ab,ac} n=5 | 2 | 5 | 6 | 15 | 63 | 3 | 720, 10 | 1000 | 1000 | 0.0902 | 0.5012 | 2400, 10 | 1000 | 1000 | 0.0493 | 0.7509 |
| 14 | allwords k=4 complete-I n=5 (order shuffled) | 4 | 5 | 6 | 20 | 56 | 7 | 1680, 10 | 1000 | 1000 | 0.0574 | 0.5007 | 5600, 10 | 1000 | 1000 | 0.0312 | 0.7506 |
| 15 | allwords k=4 I={ab,bc,cd} n=4 | 2 | 4 | 5 | 16 | 121 | 3 | 576, 10 | 1000 | 1000 | 0.0873 | 0.5008 | 1920, 10 | 1000 | 1000 | 0.0409 | 0.7506 |
| 16 | random#0 [deterministic] | 1 | 7 | 13 | 18 | 14 | 1 | 336, 12 | 1000 | 1000 | 0.0595 | 0.4993 | 1120, 12 | 1000 | 1000 | 0.0332 | 0.7494 |
| 17 | random#1 [heavy-overlap] | 2 | 7 | 16 | 80 | 987 | 4 | 1344, 13 | 511 | 511 | 0.0456 | 0.5000 | 4480, 13 | 296 | 296 | 0.0208 | 0.7500 |
| 18 | random#2 [random] | 1 | 4 | 5 | 8 | 16 | 1 | 192, 10 | 1000 | 1000 | 0.1069 | 0.5010 | 640, 10 | 1000 | 1000 | 0.0807 | 0.7510 |
| 19 | random#3 [heavy-overlap] | 1 | 4 | 13 | 96 | 81 | 1 | 192, 12 | 1000 | 1000 | 0.1040 | 0.5009 | 640, 12 | 1000 | 1000 | 0.0545 | 0.7508 |
| 20 | random#4 [random] | 2 | 7 | 10 | 13 | 3 | 4 | 1344, 12 | 1000 | 1000 | 0.0297 | 0.4997 | 4480, 12 | 1000 | 1000 | 0.0134 | 0.7498 |
| 21 | random#5 [heavy-overlap] | 2 | 7 | 16 | 89 | 255 | 4 | 1344, 13 | 471 | 471 | 0.0578 | 0.5001 | 4480, 13 | 248 | 248 | 0.0296 | 0.7500 |
| 22 | random#6 [deterministic] | 3 | 3 | 5 | 8 | 7 | 3 | 432, 10 | 1000 | 1000 | 0.0526 | 0.4996 | 1440, 10 | 1000 | 1000 | 0.0307 | 0.7498 |
| 23 | random#7 [heavy-overlap] | 3 | 3 | 10 | 68 | 10 | 3 | 432, 12 | 1000 | 1000 | 0.0643 | 0.5001 | 1440, 12 | 1000 | 1000 | 0.0280 | 0.7501 |
| 24 | random#8 [random] | 2 | 3 | 4 | 9 | 16 | 2 | 288, 9 | 1000 | 1000 | 0.0972 | 0.4999 | 960, 9 | 1000 | 1000 | 0.0551 | 0.7501 |
| 25 | random#9 [few-letters-per-level/many-runs] | 1 | 7 | 20 | 52 | 4 | 1 | 336, 13 | 1000 | 1000 | 0.0613 | 0.4994 | 1120, 13 | 1000 | 1000 | 0.0412 | 0.7496 |
| 26 | random#10 [few-letters-per-level/many-runs] | 2 | 6 | 21 | 76 | 8 | 4 | 1152, 13 | 799 | 799 | 0.0333 | 0.4996 | 3840, 13 | 419 | 419 | 0.0217 | 0.7496 |
| 27 | random#11 [heavy-overlap] | 2 | 7 | 17 | 66 | 8 | 4 | 1344, 13 | 956 | 956 | 0.0426 | 0.5000 | 4480, 13 | 397 | 397 | 0.0222 | 0.7500 |
| 28 | random#12 [heavy-overlap] | 2 | 5 | 15 | 98 | 63 | 3 | 720, 13 | 1000 | 1000 | 0.0586 | 0.5000 | 2400, 13 | 529 | 529 | 0.0322 | 0.7501 |
| 29 | random#13 [few-letters-per-level/many-runs] | 2 | 7 | 21 | 63 | 4 | 4 | 1344, 13 | 1000 | 1000 | 0.0268 | 0.4995 | 4480, 13 | 564 | 564 | 0.0174 | 0.7496 |
| 30 | random#14 [heavy-overlap] | 2 | 3 | 9 | 61 | 48 | 2 | 288, 11 | 1000 | 1000 | 0.0648 | 0.5000 | 960, 11 | 1000 | 1000 | 0.0509 | 0.7501 |
| 31 | random#15 [heavy-overlap] | 1 | 6 | 15 | 77 | 729 | 1 | 288, 13 | 1000 | 1000 | 0.1263 | 0.5002 | 960, 13 | 948 | 948 | 0.0530 | 0.7501 |
| 32 | random#16 [deterministic] | 1 | 7 | 11 | 20 | 128 | 1 | 336, 12 | 1000 | 1000 | 0.1007 | 0.5005 | 1120, 12 | 1000 | 1000 | 0.0577 | 0.7503 |
| 33 | random#17 [few-letters-per-level/many-runs] | 2 | 5 | 12 | 29 | 4 | 3 | 720, 12 | 1000 | 1000 | 0.0422 | 0.4996 | 2400, 12 | 1000 | 1000 | 0.0209 | 0.7497 |
| 34 | random#18 [heavy-overlap] | 3 | 7 | 16 | 89 | 812 | 8 | 2688, 13 | 202 | 202 | 0.0316 | 0.5000 | 8960, 13 | 113 | 113 | 0.0173 | 0.7501 |
| 35 | random#19 [random] | 1 | 5 | 9 | 23 | 96 | 1 | 240, 11 | 1000 | 1000 | 0.1067 | 0.4999 | 800, 11 | 1000 | 1000 | 0.0649 | 0.7499 |

### 1.2 Invalid weights

**None: 0 of 4,285,807 counter runs** (all settings) returned weights violating h(q_I) = 1 or
0 < h(q′) ≤ h(q) on a transition. (Validity is deterministic by construction.)

### 1.3 Below the theorem's requirement (β < β_thm or γ < γ_thm)

1,065 of the 1,137 rows are below the requirement; the theorem says nothing about them. Pooled over
the 36 instances (4000 runs per instance and setting unless time-capped):

| setting | ε = 1/2: pooled freq. | min over instances | # instances < 0.9 | ε = 1/4: pooled freq. | min over instances | # instances < 0.9 |
|---|---|---|---|---|---|---|
| β_thm, γ_thm (theorem) | 1.00000 | 1.00000 | 0 | 1.00000 | 1.00000 | 0 |
| β_thm, γ = 1 | 1.00000 | 1.00000 | 0 | 0.99999 | 0.99975 | 0 |
| β_thm/4, γ = 1 | 0.99835 | 0.98625 | 0 | 0.99610 | 0.96350 | 0 |
| β_thm/16, γ_thm | 0.99985 | 0.99700 | 0 | 0.99959 | 0.99350 | 0 |
| β_thm/16, γ = 3 | 0.98662 | 0.90825 | 0 | 0.97512 | 0.85375 | 3 |
| β_thm/16, γ = 1 | 0.91999 | 0.67625 | 10 | 0.87971 | 0.49175 | 13 |
| β_thm/64, γ = 5 | 0.90550 | 0.52750 | 10 | 0.84988 | 0.40600 | 17 |
| β_thm/64, γ = 3 | 0.82209 | 0.38300 | 18 | 0.74035 | 0.21750 | 24 |
| β_thm/64, γ = 1 | 0.60646 | 0.08375 | 33 | 0.48793 | 0.04075 | 34 |
| β_thm/256, γ_thm | 0.77535 | 0.09850 | 17 | 0.66340 | 0.07050 | 24 |
| β_thm/256, γ = 5 | 0.62179 | 0.08400 | 32 | 0.45571 | 0.02825 | 34 |
| β_thm/256, γ = 3 | 0.49074 | 0.03475 | 33 | 0.31774 | 0.00625 | 36 |
| β_thm/256, γ = 1 | 0.28015 | 0.00675 | 36 | 0.14015 | 0.00000 | 36 |
| β_thm/1024, γ = 5 | 0.37487 (31 inst.) | 0.00050 | 29 | 0.15591 | 0.00000 | 36 |
| β_thm/1024, γ = 3 | 0.28628 (31 inst.) | 0.00100 | 31 | 0.09874 | 0.00000 | 36 |
| β_thm/1024, γ = 1 | 0.16165 (31 inst.) | 0.00000 | 31 | 0.04294 | 0.00000 | 36 |

(For ε = 1/2, five instances have β_thm/1024 rounding to the same β as β_thm/256, so those rows are
not duplicated.) Reading: on these instances the 0.9 target is still met with **β 16 times smaller
than the theorem requires** when γ = γ_thm, and with β four times smaller without any median
(γ = 1); at β_thm/64 and below it fails on a growing share of instances, and at β_thm/1024 the
counter is useless. 456 of the 1,065 under-parameterised rows still reach 0.9. With β = β_thm and
no median at all (γ = 1), 267,252 of 267,253 runs were accurate. In 768 of the 858 rows with at
least one failure, the state that fails most often lies on the last level.

Per instance, empirical frequency of "all states accurate" (bold = below the 0.9 target; "–" =
setting coincides with another one for this instance):

**ε = 1/2**

| idx | β_thm | γ_thm | β/1,γ=1 | β/4,γ=1 | β/16,γ=1 | β/16,γ=3 | β/16,γ_thm | β/64,γ=1 | β/64,γ=3 | β/64,γ=5 | β/256,γ=1 | β/256,γ=3 | β/256,γ=5 | β/256,γ_thm | β/1024,γ=1 | β/1024,γ=3 | β/1024,γ=5 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 0 | 240 | 10 | 1.000 | 0.995 | **0.771** | 0.943 | 0.999 | **0.391** | **0.639** | **0.770** | **0.124** | **0.257** | **0.365** | **0.560** | – | – | – |
| 1 | 336 | 11 | 1.000 | 0.987 | **0.676** | 0.923 | 1.000 | **0.190** | **0.473** | **0.665** | **0.120** | **0.323** | **0.454** | **0.715** | **0.018** | **0.071** | **0.117** |
| 2 | 288 | 9 | 1.000 | 0.998 | **0.891** | 0.989 | 1.000 | **0.522** | **0.760** | **0.875** | **0.303** | **0.518** | **0.649** | **0.776** | **0.267** | **0.425** | **0.534** |
| 3 | 576 | 10 | 1.000 | 1.000 | 0.945 | 0.995 | 1.000 | **0.539** | **0.806** | 0.927 | **0.188** | **0.411** | **0.574** | **0.730** | **0.054** | **0.111** | **0.150** |
| 4 | 720 | 10 | 1.000 | 1.000 | **0.884** | 0.992 | 1.000 | **0.415** | **0.739** | **0.871** | **0.059** | **0.188** | **0.285** | **0.376** | **0.013** | **0.035** | **0.055** |
| 5 | 1152 | 11 | 1.000 | 1.000 | 0.953 | 0.997 | 1.000 | **0.482** | **0.815** | 0.938 | **0.084** | **0.273** | **0.447** | **0.753** | **0.017** | **0.069** | **0.114** |
| 6 | 768 | 10 | 1.000 | 1.000 | 0.932 | 0.995 | 1.000 | **0.494** | **0.794** | 0.907 | **0.113** | **0.283** | **0.408** | **0.512** | **0.020** | **0.043** | **0.059** |
| 7 | 1152 | 11 | 1.000 | 1.000 | 0.993 | 1.000 | 1.000 | **0.806** | 0.962 | 0.995 | **0.430** | **0.685** | **0.824** | 0.966 | **0.229** | **0.430** | **0.568** |
| 8 | 1344 | 11 | 1.000 | 1.000 | 0.998 | 1.000 | 1.000 | **0.837** | 0.980 | 0.995 | **0.442** | **0.715** | **0.879** | 0.985 | **0.222** | **0.441** | **0.606** |
| 9 | 192 | 10 | 1.000 | 0.986 | **0.684** | 0.908 | 0.997 | **0.157** | **0.383** | **0.527** | **0.021** | **0.058** | **0.086** | **0.099** | – | – | – |
| 10 | 1200 | 10 | 1.000 | 1.000 | 0.987 | 1.000 | 1.000 | **0.754** | 0.943 | 0.982 | **0.357** | **0.622** | **0.759** | 0.933 | **0.198** | **0.385** | **0.515** |
| 11 | 2688 | 11 | 1.000 | 1.000 | 0.998 | 1.000 | 1.000 | **0.831** | 0.979 | 0.996 | **0.371** | **0.692** | **0.856** | 0.976 | **0.093** | **0.261** | **0.397** |
| 12 | 720 | 10 | 1.000 | 1.000 | 0.934 | 0.998 | 1.000 | **0.523** | **0.829** | 0.933 | **0.098** | **0.261** | **0.394** | **0.561** | **0.011** | **0.023** | **0.041** |
| 13 | 720 | 10 | 1.000 | 1.000 | 0.914 | 0.991 | 1.000 | **0.504** | **0.789** | 0.909 | **0.098** | **0.270** | **0.404** | **0.570** | **0.000** | **0.001** | **0.001** |
| 14 | 1680 | 10 | 1.000 | 1.000 | 0.993 | 1.000 | 1.000 | **0.806** | 0.962 | 0.989 | **0.320** | **0.631** | **0.783** | 0.945 | **0.087** | **0.207** | **0.317** |
| 15 | 576 | 10 | 1.000 | 1.000 | 0.942 | 0.997 | 1.000 | **0.496** | **0.805** | 0.918 | **0.145** | **0.361** | **0.533** | **0.709** | **0.020** | **0.046** | **0.083** |
| 16 | 336 | 12 | 1.000 | 1.000 | 0.983 | 1.000 | 1.000 | **0.727** | 0.932 | 0.985 | **0.490** | **0.746** | **0.862** | 0.970 | **0.196** | **0.369** | **0.512** |
| 17 | 1344 | 13 | 1.000 | 1.000 | 0.996 | 1.000 | 1.000 | **0.618** | 0.936 | 0.990 | **0.077** | **0.354** | **0.603** | 0.957 | **0.004** | **0.030** | **0.082** |
| 18 | 192 | 10 | 1.000 | 0.995 | **0.839** | 0.968 | 0.999 | **0.462** | **0.700** | **0.827** | **0.259** | **0.433** | **0.557** | **0.797** | – | – | – |
| 19 | 192 | 12 | 1.000 | 0.997 | **0.743** | 0.959 | 1.000 | **0.119** | **0.394** | **0.625** | **0.007** | **0.035** | **0.084** | **0.236** | – | – | – |
| 20 | 1344 | 12 | 1.000 | 1.000 | 1.000 | 1.000 | 1.000 | 0.983 | 1.000 | 1.000 | **0.775** | 0.937 | 0.980 | 1.000 | **0.594** | **0.828** | 0.917 |
| 21 | 1344 | 13 | 1.000 | 1.000 | 0.990 | 1.000 | 1.000 | **0.615** | 0.915 | 0.980 | **0.119** | **0.385** | **0.621** | 0.938 | **0.010** | **0.059** | **0.125** |
| 22 | 432 | 10 | 1.000 | 1.000 | 0.997 | 1.000 | 1.000 | **0.832** | 0.969 | 0.994 | **0.562** | **0.764** | **0.865** | 0.916 | **0.332** | **0.534** | **0.647** |
| 23 | 432 | 12 | 1.000 | 1.000 | 0.994 | 1.000 | 1.000 | **0.854** | 0.973 | 0.991 | **0.618** | **0.843** | 0.931 | 0.996 | **0.464** | **0.689** | **0.799** |
| 24 | 288 | 9 | 1.000 | 1.000 | 0.955 | 0.996 | 1.000 | **0.624** | **0.848** | 0.939 | **0.294** | **0.516** | **0.640** | **0.788** | **0.183** | **0.333** | **0.453** |
| 25 | 336 | 13 | 1.000 | 1.000 | 0.981 | 0.999 | 1.000 | **0.823** | 0.953 | 0.984 | **0.745** | 0.902 | 0.958 | 0.999 | **0.393** | **0.567** | **0.677** |
| 26 | 1152 | 13 | 1.000 | 1.000 | 1.000 | 1.000 | 1.000 | **0.850** | 0.984 | 0.998 | **0.323** | **0.663** | **0.839** | 0.986 | **0.214** | **0.483** | **0.652** |
| 27 | 1344 | 13 | 1.000 | 1.000 | 0.999 | 1.000 | 1.000 | **0.846** | 0.985 | 0.997 | **0.388** | **0.693** | **0.874** | 0.995 | **0.180** | **0.397** | **0.564** |
| 28 | 720 | 13 | 1.000 | 1.000 | 0.984 | 1.000 | 1.000 | **0.665** | 0.924 | 0.982 | **0.118** | **0.367** | **0.596** | 0.905 | **0.009** | **0.049** | **0.108** |
| 29 | 1344 | 13 | 1.000 | 1.000 | 1.000 | 1.000 | 1.000 | 0.978 | 0.999 | 1.000 | **0.785** | 0.943 | 0.982 | 0.999 | **0.687** | **0.891** | 0.959 |
| 30 | 288 | 11 | 1.000 | 1.000 | 0.964 | 0.998 | 1.000 | **0.600** | **0.886** | 0.966 | **0.252** | **0.534** | **0.731** | 0.938 | **0.087** | **0.242** | **0.371** |
| 31 | 288 | 13 | 1.000 | 0.997 | **0.679** | 0.958 | 1.000 | **0.084** | **0.386** | **0.624** | **0.007** | **0.059** | **0.141** | **0.513** | **0.000** | **0.002** | **0.005** |
| 32 | 336 | 12 | 1.000 | 0.996 | **0.770** | 0.963 | 1.000 | **0.311** | **0.620** | **0.790** | **0.095** | **0.258** | **0.395** | **0.515** | **0.031** | **0.094** | **0.148** |
| 33 | 720 | 12 | 1.000 | 1.000 | 1.000 | 1.000 | 1.000 | **0.883** | 0.988 | 0.998 | **0.467** | **0.767** | **0.898** | 0.996 | **0.349** | **0.606** | **0.748** |
| 34 | 2688 | 13 | 1.000 | 1.000 | 1.000 | 1.000 | 1.000 | 0.921 | 0.992 | 1.000 | **0.357** | **0.750** | **0.898** | 0.998 | **0.026** | **0.157** | **0.298** |
| 35 | 240 | 11 | 1.000 | 0.992 | **0.752** | 0.950 | 1.000 | **0.292** | **0.554** | **0.733** | **0.075** | **0.170** | **0.231** | **0.306** | – | – | – |

**ε = 1/4**

| idx | β_thm | γ_thm | β/1,γ=1 | β/4,γ=1 | β/16,γ=1 | β/16,γ=3 | β/16,γ_thm | β/64,γ=1 | β/64,γ=3 | β/64,γ=5 | β/256,γ=1 | β/256,γ=3 | β/256,γ=5 | β/256,γ_thm | β/1024,γ=1 | β/1024,γ=3 | β/1024,γ=5 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 0 | 800 | 10 | 1.000 | 0.984 | **0.616** | **0.899** | 0.998 | **0.156** | **0.399** | **0.586** | **0.043** | **0.122** | **0.227** | **0.387** | **0.007** | **0.025** | **0.038** |
| 1 | 1120 | 11 | 1.000 | 0.973 | **0.492** | **0.854** | 0.998 | **0.046** | **0.217** | **0.406** | **0.002** | **0.013** | **0.046** | **0.172** | **0.000** | **0.001** | **0.003** |
| 2 | 960 | 9 | 1.000 | 0.995 | **0.839** | 0.969 | 1.000 | **0.400** | **0.670** | **0.814** | **0.127** | **0.253** | **0.376** | **0.566** | **0.000** | **0.000** | **0.000** |
| 3 | 1920 | 10 | 1.000 | 1.000 | **0.896** | 0.990 | 1.000 | **0.392** | **0.726** | **0.873** | **0.091** | **0.259** | **0.371** | **0.574** | **0.011** | **0.037** | **0.065** |
| 4 | 2400 | 10 | 1.000 | 0.999 | **0.820** | 0.977 | 1.000 | **0.274** | **0.604** | **0.771** | **0.033** | **0.121** | **0.209** | **0.379** | **0.002** | **0.010** | **0.015** |
| 5 | 3840 | 11 | 1.000 | 1.000 | 0.916 | 0.996 | 1.000 | **0.352** | **0.723** | **0.879** | **0.030** | **0.148** | **0.285** | **0.618** | **0.003** | **0.009** | **0.030** |
| 6 | 2560 | 10 | 1.000 | 0.999 | **0.894** | 0.988 | 1.000 | **0.407** | **0.717** | **0.875** | **0.085** | **0.228** | **0.350** | **0.509** | **0.012** | **0.037** | **0.062** |
| 7 | 3840 | 11 | 1.000 | 1.000 | 0.991 | 1.000 | 1.000 | **0.711** | 0.944 | 0.987 | **0.220** | **0.492** | **0.677** | 0.906 | **0.043** | **0.135** | **0.240** |
| 8 | 4480 | 11 | 1.000 | 1.000 | 0.998 | 1.000 | 1.000 | **0.778** | 0.966 | 0.996 | **0.225** | **0.546** | **0.752** | 0.956 | **0.028** | **0.118** | **0.216** |
| 9 | 640 | 10 | 1.000 | 0.964 | **0.597** | **0.867** | 0.994 | **0.148** | **0.342** | **0.512** | **0.006** | **0.024** | **0.050** | **0.070** | **0.019** | **0.058** | **0.097** |
| 10 | 4000 | 10 | 1.000 | 1.000 | 0.972 | 0.999 | 1.000 | **0.568** | **0.860** | 0.959 | **0.133** | **0.339** | **0.525** | **0.729** | **0.023** | **0.075** | **0.120** |
| 11 | 8960 | 11 | 1.000 | 1.000 | 0.995 | 1.000 | 1.000 | **0.714** | 0.950 | 0.990 | **0.143** | **0.451** | **0.669** | 0.922 | **0.013** | **0.056** | **0.116** |
| 12 | 2400 | 10 | 1.000 | 1.000 | 0.903 | 0.996 | 1.000 | **0.379** | **0.722** | **0.874** | **0.052** | **0.190** | **0.344** | **0.538** | **0.007** | **0.028** | **0.053** |
| 13 | 2400 | 10 | 1.000 | 0.999 | **0.851** | 0.981 | 1.000 | **0.299** | **0.628** | **0.807** | **0.036** | **0.138** | **0.260** | **0.416** | **0.003** | **0.018** | **0.027** |
| 14 | 5600 | 10 | 1.000 | 1.000 | 0.989 | 1.000 | 1.000 | **0.633** | 0.915 | 0.976 | **0.134** | **0.370** | **0.583** | **0.786** | **0.014** | **0.059** | **0.111** |
| 15 | 1920 | 10 | 1.000 | 1.000 | 0.907 | 0.992 | 1.000 | **0.425** | **0.732** | **0.876** | **0.083** | **0.236** | **0.380** | **0.563** | **0.010** | **0.035** | **0.069** |
| 16 | 1120 | 12 | 1.000 | 1.000 | 0.977 | 1.000 | 1.000 | **0.552** | **0.869** | 0.959 | **0.200** | **0.427** | **0.585** | **0.863** | **0.048** | **0.117** | **0.204** |
| 17 | 4480 | 13 | 1.000 | 1.000 | 0.989 | 1.000 | 1.000 | **0.498** | **0.892** | 0.976 | **0.018** | **0.168** | **0.395** | **0.879** | **0.000** | **0.002** | **0.009** |
| 18 | 640 | 10 | 1.000 | 0.990 | **0.701** | 0.923 | 0.999 | **0.209** | **0.466** | **0.624** | **0.013** | **0.037** | **0.070** | **0.117** | **0.036** | **0.100** | **0.156** |
| 19 | 640 | 12 | 1.000 | 0.992 | **0.660** | 0.927 | 1.000 | **0.097** | **0.337** | **0.568** | **0.004** | **0.027** | **0.064** | **0.185** | **0.001** | **0.002** | **0.003** |
| 20 | 4480 | 12 | 1.000 | 1.000 | 1.000 | 1.000 | 1.000 | 0.976 | 1.000 | 1.000 | **0.604** | **0.874** | 0.960 | 0.999 | **0.295** | **0.519** | **0.657** |
| 21 | 4480 | 13 | 1.000 | 1.000 | 0.971 | 1.000 | 1.000 | **0.412** | **0.824** | 0.960 | **0.014** | **0.134** | **0.318** | **0.820** | **0.000** | **0.001** | **0.010** |
| 22 | 1440 | 10 | 1.000 | 1.000 | 0.993 | 1.000 | 1.000 | **0.766** | 0.951 | 0.984 | **0.425** | **0.628** | **0.769** | 0.910 | **0.199** | **0.325** | **0.431** |
| 23 | 1440 | 12 | 1.000 | 1.000 | 0.989 | 1.000 | 1.000 | **0.647** | 0.920 | 0.979 | **0.207** | **0.503** | **0.702** | 0.904 | **0.103** | **0.291** | **0.473** |
| 24 | 960 | 9 | 1.000 | 1.000 | 0.925 | 0.994 | 1.000 | **0.505** | **0.780** | **0.888** | **0.189** | **0.368** | **0.506** | **0.690** | **0.114** | **0.242** | **0.344** |
| 25 | 1120 | 13 | 1.000 | 1.000 | 0.974 | 0.999 | 1.000 | **0.666** | **0.891** | 0.960 | **0.329** | **0.580** | **0.708** | 0.938 | **0.168** | **0.302** | **0.406** |
| 26 | 3840 | 13 | 1.000 | 1.000 | 1.000 | 1.000 | 1.000 | **0.804** | 0.975 | 0.997 | **0.150** | **0.478** | **0.739** | 0.982 | **0.020** | **0.097** | **0.233** |
| 27 | 4480 | 13 | 1.000 | 1.000 | 0.999 | 1.000 | 1.000 | **0.817** | 0.976 | 0.996 | **0.216** | **0.558** | **0.757** | 0.981 | **0.021** | **0.072** | **0.169** |
| 28 | 2400 | 13 | 1.000 | 1.000 | 0.967 | 1.000 | 1.000 | **0.438** | **0.826** | 0.939 | **0.023** | **0.173** | **0.370** | **0.811** | **0.000** | **0.006** | **0.018** |
| 29 | 4480 | 13 | 1.000 | 1.000 | 1.000 | 1.000 | 1.000 | 0.969 | 0.999 | 1.000 | **0.615** | **0.882** | 0.957 | 0.999 | **0.275** | **0.493** | **0.661** |
| 30 | 960 | 11 | 1.000 | 1.000 | 0.943 | 0.996 | 1.000 | **0.479** | **0.787** | 0.915 | **0.109** | **0.282** | **0.448** | **0.731** | **0.011** | **0.039** | **0.067** |
| 31 | 960 | 13 | 1.000 | 0.990 | **0.573** | 0.920 | 1.000 | **0.041** | **0.231** | **0.463** | **0.000** | **0.006** | **0.028** | **0.201** | **0.000** | **0.000** | **0.000** |
| 32 | 1120 | 12 | 1.000 | 0.992 | **0.693** | 0.932 | 1.000 | **0.166** | **0.437** | **0.630** | **0.018** | **0.069** | **0.133** | **0.340** | **0.006** | **0.025** | **0.044** |
| 33 | 2400 | 12 | 1.000 | 1.000 | 0.999 | 1.000 | 1.000 | **0.836** | 0.980 | 0.998 | **0.258** | **0.618** | **0.797** | 0.993 | **0.052** | **0.162** | **0.311** |
| 34 | 8960 | 13 | 1.000 | 1.000 | 0.999 | 1.000 | 1.000 | **0.855** | 0.986 | 0.998 | **0.183** | **0.578** | **0.781** | 0.987 | **0.003** | **0.048** | **0.127** |
| 35 | 800 | 11 | 1.000 | 0.987 | **0.647** | 0.912 | 0.999 | **0.152** | **0.411** | **0.583** | **0.030** | **0.117** | **0.217** | **0.462** | **0.002** | **0.013** | **0.027** |

Oracle sanity (every word that ever passed a child test is a member of L(q), pairwise
inequivalent, at most C(q) of them): OK for all 36 instances (23,630 distinct brute-force
membership queries, 11,797 rejections).

## 2. Part 2 — the sharpened moment inequalities with B* (exact)

Program `part2.cpp`; three runs (`part2 <seed> 330`, seeds 1–3; seed 1 also runs the structured
families). All decisions on GMP rationals. Notation: X = |S(q)|, μ = C(q)/h(q),
m(a) = h(st a)·D(a)/h(q), L_m = max over x ∈ N_q of Σ_{y on path(x), y ≠ root}(1−ρ(y))·m(y),
β = L_m/2, B* = μ + L_m.

* **Claim U** (unconditional): E[X^k] ≤ k!·[s^k] exp(μs/(1−sβ)), k = 1..8.
* **Claim C** (conditional): E[X^k | τ ∈ R] ≤ k!·[s^k] exp(μs/(1−sβ))·(1−sβ)^{−2}, k = 0..8,
  for every node τ with D(τ,q) > 0 (for the other τ the conditional law equals that of the deepest
  ancestor with D > 0; this reduction is included in the brute-force cross-check).
* **C2**: the right side of Claim C is ≤ (k+1)!·(B*/2)^k.
* **B***: max_τ E[X | τ ∈ R] = B* exactly.

Cases: 17,901 instances (canonical trees with 2–80 nodes; random 6,759, deterministic 4,823,
heavy-overlap 3,292, few-letters/many-runs 2,753, all-words 269, binary-product ω=2: 3, ω=3: 2);
8 weightings each (exact; 5 × perturbed within C·[1/2,3/2] on several grids; wild C·2^[−4,4]·[1,2];
random monotone) = 143,208 (instance, weights); 702,240 (q, weights) cases; **5,896,120
(τ, q, weights) cases** with D(τ,q) > 0.

**Violations: 0 in every check.** Self-checks: PGF mass 1 and first-moment formula 5,896,120/
5,896,120; DP laws against enumeration of all coin outcomes 38,264/38,264. No `VIOLATION`,
`FAILED`, `MISMATCH` or `INTERNAL` line in the three files.

Maximum ratio (left side)/(right side) per k, all weightings pooled. "Equalities" counts cases
where the two sides are exactly equal; "max below 1" is the largest ratio among the others.

| k | Claim U: # cases | equalities | max below 1 | Claim C: # cases | equalities | max below 1 | C2: # cases | equalities | max ratio |
|---|---|---|---|---|---|---|---|---|---|
| 0 | – | – | – | 5,896,120 | 5,896,120 | – | 702,240 | 702,240 | 1 |
| 1 | 702,240 | 702,240 | – | 5,896,120 | 2,346,543 | 0.999989 | 702,240 | 702,240 | 1 |
| 2 | 702,240 | 559,022 | 0.999975 | 5,896,120 | 288,623 | 0.999807 | 702,240 | 0 | 1.000000 (rounded; < 1) |
| 3 | 702,240 | 111,513 | 0.999807 | 5,896,120 | 288,623 | 0.999250 | 702,240 | 0 | 1.000000 (rounded; < 1) |
| 4 | 702,240 | 111,513 | 0.999250 | 5,896,120 | 288,623 | 0.998183 | 702,240 | 0 | 1.000000 (rounded; < 1) |
| 5 | 702,240 | 111,513 | 0.998183 | 5,896,120 | 288,623 | 0.996475 | 702,240 | 0 | 1.000000 (rounded; < 1) |
| 6 | 702,240 | 111,513 | 0.996475 | 5,896,120 | 288,623 | 0.994014 | 702,240 | 0 | 1.000000 (rounded; < 1) |
| 7 | 702,240 | 111,513 | 0.994014 | 5,896,120 | 288,623 | 0.990706 | 702,240 | 0 | 1.000000 (rounded; < 1) |
| 8 | 702,240 | 111,513 | 0.990706 | 5,896,120 | 288,623 | 0.986471 | 702,240 | 0 | 1.000000 (rounded; < 1) |

max_τ E[X | τ] = B*: 702,240 / 702,240 exact equalities.

So both claims are **attained with equality** in many cases and are within 10⁻⁴ of equality in
non-degenerate ones. The equalities for k ≥ 2 are the degenerate cases L_m = 0 (X is constant);
example printed by the program: `q=1 level=1 C(q)=1 mu=1 L_m=0 beta=0 B*=1`, all moments 1.
For Claim U at k = 2 the bound is μ·B*, attained whenever all nodes of N_q have the same
conditional mean (559,022 cases). The near-equalities come from the weightings far from the counts
(μ ≪ L_m). Restricted to the weightings the theorems are used with:

| k | Claim C, exact weights: max below 1 | Claim C, perturbed [1/2,3/2] | Claim U, exact | Claim U, perturbed | C2, exact | C2, perturbed |
|---|---|---|---|---|---|---|
| 2 | 0.911616 | 0.992423 | 0.993827 | 0.999731 | 0.990142 | 0.994309 |
| 3 | 0.793803 | 0.974152 | 0.907920 | 0.992423 | 0.972120 | 0.983669 |
| 4 | 0.668335 | 0.944283 | 0.783397 | 0.974152 | 0.947456 | 0.968768 |
| 5 | 0.547369 | 0.903310 | 0.650504 | 0.944283 | 0.917502 | 0.950232 |
| 6 | 0.437831 | 0.852603 | 0.522551 | 0.903310 | 0.883450 | 0.928638 |
| 7 | 0.342998 | 0.794047 | 0.408826 | 0.852603 | 0.846343 | 0.904506 |
| 8 | 0.263716 | 0.729790 | 0.315251 | 0.794047 | 0.807087 | 0.878309 |

(Trees have at most 80 nodes, so n is small; Part A shows the ratios approach 1 as n grows on
complete trees.) Note that Part 2 checks the stronger middle bound of the theorem; together with C2
it implies E[X^k | τ] ≤ (k+1)!·(B*/2)^k, which is therefore also verified on all cases.

## 3. T3 — end-to-end sampler (statistical)

Program `t3.cpp`, run as `t3 <idx> 200000 60 3e10` for idx = 0..15 (16 processes in parallel,
about 70 s wall): target 200,000 accepted samples per (instance, cap), wall-clock cap 60 s per
(instance, cap), exact a_t by the DP whenever its cost estimate is below 3·10¹⁰ (it was, in all 64
tiny-cap rows). The program's defaults are 200,000 / 240 s / 6·10¹⁰; only the time cap was reduced,
and it struck in two rows (instances 4 and 13 at the theorem's cap: 150,210 and 111,349 samples).

Pipeline per instance: one run of the level-restart counter with ε = 1/2, δ = 0.1 and the
theorem's β, γ (seed 424242 + 1000·idx) → weights h → sampler with cap M, repeated up to
r = ⌈2M ln(2/δ)⌉ attempts per sample (`t3` uses this r and no global query budget; Algorithm 4
uses r = ⌈3M ln(4/δ)/(2(1−η))⌉ and a budget 4r|T| — the budget and the preprocessing
medians of Algorithm 4 are **not** exercised). Caps: M_thm = ⌈2·B̄·ln(16/δ)⌉ with
B̄ = 2 + 3K·min(n, ln h(q_F)) (this is η = δ/4 = 0.025), and the tiny caps M = 1, 2, 4, 8.

### 3.1 The counter runs feeding the sampler

All 16 runs returned valid, ½-accurate weights (largest relative error 0.113).

| idx | instance | n, |Q|, |T|, K | C(q_F) | h(q_F) | valid | ½-accurate | max rel. err | β, γ | counter queries / bound | B̄ | M |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 0 | binprod w=2 (1 state/level) n=4 | 4, 5, 16, 3 | 80 | 78.4044 | yes | yes | 0.0199 | 576, 10 | 0.5013 | 38.00 | 386 |
| 1 | binprod w=2 (1 state/level) n=5 (order shuffled) | 5, 6, 20, 3 | 192 | 187.2190 | yes | yes | 0.0300 | 720, 10 | 0.5017 | 47.00 | 478 |
| 2 | binprod w=1 (1 state/level) n=6 | 6, 7, 12, 1 | 64 | 63.5046 | yes | yes | 0.0438 | 288, 11 | 0.4996 | 14.45 | 147 |
| 3 | allwords k=3 complete-I n=7 (order shuffled) | 7, 8, 21, 8 | 36 | 36.5490 | yes | yes | 0.0153 | 2688, 11 | 0.5016 | 88.37 | 897 |
| 4 | allwords k=4 complete-I n=6 | 6, 7, 24, 10 | 84 | 84.0020 | yes | yes | 0.0228 | 2880, 11 | 0.5015 | 134.93 | 1370 |
| 5 | allwords k=3 I={ab} n=4 (order shuffled) | 4, 5, 12, 3 | 55 | 54.8777 | yes | yes | 0.0202 | 576, 10 | 0.4998 | 38.00 | 386 |
| 6 | allwords k=4 I={ab,bc,cd} n=3 | 3, 4, 12, 2 | 40 | 35.4716 | yes | yes | 0.1132 | 288, 9 | 0.4860 | 20.00 | 204 |
| 7 | random#0 [heavy-overlap] | 4, 10, 54, 3 | 31 | 31.3369 | yes | yes | 0.0215 | 576, 12 | 0.4996 | 33.00 | 335 |
| 8 | random#1 [random] | 4, 5, 12, 4 | 34 | 33.4625 | yes | yes | 0.0164 | 768, 10 | 0.5006 | 44.13 | 448 |
| 9 | random#2 [heavy-overlap] | 3, 9, 30, 1 | 8 | 8.1080 | yes | yes | 0.0278 | 144, 11 | 0.5012 | 8.28 | 85 |
| 10 | random#3 [heavy-overlap] | 3, 10, 57, 2 | 48 | 48.7538 | yes | yes | 0.0231 | 288, 12 | 0.4998 | 20.00 | 204 |
| 11 | random#4 [heavy-overlap] | 6, 18, 100, 4 | 7 | 7.0796 | yes | yes | 0.0114 | 1152, 13 | 0.5011 | 25.49 | 259 |
| 12 | random#5 [random] | 4, 10, 40, 3 | 53 | 51.8885 | yes | yes | 0.0210 | 576, 12 | 0.4998 | 37.54 | 382 |
| 13 | random#6 [heavy-overlap] | 4, 14, 140, 3 | 164 | 164.5044 | yes | yes | 0.0160 | 576, 12 | 0.5012 | 38.00 | 386 |
| 14 | random#7 [heavy-overlap] | 7, 22, 104, 4 | 7 | 6.8935 | yes | yes | 0.0226 | 1344, 14 | 0.4999 | 25.17 | 256 |
| 15 | random#8 [deterministic] | 5, 6, 8, 1 | 8 | 8.1628 | yes | yes | 0.0203 | 240, 10 | 0.4987 | 8.30 | 85 |

### 3.2 At the theorem's cap

"TV observed" = ½·Σ_t|freq(t) − 1/C|; "noise scale" = √((C−1)/(2πN)), the expected TV of N uniform
samples; χ² is against the uniform law with C−1 degrees of freedom (p by the Wilson–Hilferty
approximation). "Predicted" success probability is C/(M·h(q_F)) (Lemma "one attempt" with a_t = 0);
z is the standardised difference. "Exact mean" is Σ_τ C(src τ)/h(src τ), the exact expected number
of child tests of an attempt.

| idx | C | M | successes | attempts | aborts/attempt | traces seen | TV observed | noise scale | χ² (df) | p | success/attempt observed | predicted C/(M·h) | z | queries/attempt | exact mean | |T|/(1−ε) |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 0 | 80 | 386 | 200000 | 75551047 | 0.000000 | 80/80 | 0.008385 | 0.007929 | 89.07 (79) | 0.2054 | 0.00264722 | 0.0026434 | 0.647 | 16.104 | 16.104 | 32.000 |
| 1 | 192 | 478 | 200000 | 93302050 | 0.000000 | 192/192 | 0.013112 | 0.012329 | 210.26 (191) | 0.1616 | 0.00214358 | 0.00214547 | -0.396 | 20.053 | 20.054 | 40.000 |
| 2 | 64 | 147 | 200000 | 29235548 | 0.000000 | 64/64 | 0.007005 | 0.007081 | 61.17 (63) | 0.542 | 0.00684099 | 0.00685579 | -0.970 | 11.934 | 11.932 | 24.000 |
| 3 | 36 | 897 | 200000 | 181738321 | 0.000000 | 36/36 | 0.004993 | 0.005278 | 34.15 (35) | 0.509 | 0.00110048 | 0.00109808 | 0.978 | 21.009 | 21.009 | 42.000 |
| 4 | 84 | 1370 | 150210 | 205682576 | 0.000000 | 84/84 | 0.010596 | 0.009378 | 101.37 (83) | 0.08324 | 0.0007303 | 0.00072991 | 0.207 | 23.902 | 23.904 | 48.000 |
| 5 | 55 | 386 | 200000 | 77409692 | 0.000000 | 55/55 | 0.005747 | 0.006555 | 45.58 (54) | 0.786 | 0.00258366 | 0.00259645 | -2.211 | 12.026 | 12.027 | 24.000 |
| 6 | 40 | 204 | 200000 | 36293106 | 0.000000 | 40/40 | 0.006985 | 0.005571 | 54.66 (39) | 0.04911 | 0.00551069 | 0.00552775 | -1.386 | 11.971 | 11.970 | 24.000 |
| 7 | 31 | 335 | 200000 | 67958377 | 0.000000 | 31/31 | 0.005739 | 0.004886 | 47.10 (30) | 0.02436 | 0.00294298 | 0.00295298 | -1.520 | 53.871 | 53.868 | 108.000 |
| 8 | 34 | 448 | 200000 | 87836687 | 0.000000 | 34/34 | 0.005569 | 0.005125 | 43.46 (33) | 0.1051 | 0.00227695 | 0.002268 | 1.765 | 12.073 | 12.072 | 24.000 |
| 9 | 8 | 85 | 200000 | 17210894 | 0.000000 | 8/8 | 0.002210 | 0.002360 | 5.92 (7) | 0.5509 | 0.0116205 | 0.011608 | 0.487 | 29.963 | 29.965 | 60.000 |
| 10 | 48 | 204 | 200000 | 41377281 | 0.000000 | 48/48 | 0.006817 | 0.006116 | 56.38 (47) | 0.164 | 0.00483357 | 0.00482617 | 0.687 | 57.163 | 57.160 | 114.000 |
| 11 | 7 | 259 | 200000 | 52601855 | 0.000000 | 7/7 | 0.002456 | 0.002185 | 6.61 (6) | 0.3584 | 0.00380215 | 0.00381757 | -1.814 | 100.329 | 100.335 | 200.000 |
| 12 | 53 | 382 | 200000 | 74912633 | 0.000000 | 53/53 | 0.006286 | 0.006433 | 47.46 (52) | 0.6531 | 0.00266978 | 0.00267387 | -0.687 | 39.903 | 39.900 | 80.000 |
| 13 | 164 | 386 | 111349 | 43098915 | 0.000000 | 164/164 | 0.014842 | 0.015264 | 161.80 (163) | 0.5118 | 0.00258357 | 0.00258273 | 0.109 | 139.584 | 139.574 | 280.000 |
| 14 | 7 | 256 | 200000 | 50351461 | 0.000000 | 7/7 | 0.000821 | 0.002185 | 0.91 (6) | 0.9871 | 0.00397208 | 0.0039666 | 0.618 | 104.262 | 104.276 | 208.000 |
| 15 | 8 | 85 | 200000 | 17374927 | 0.000000 | 8/8 | 0.002350 | 0.002360 | 7.21 (7) | 0.4081 | 0.0115108 | 0.0115301 | -0.753 | 7.966 | 7.965 | 16.000 |

* **Uniformity.** No trace is missing in any instance. TV is at the noise scale everywhere (largest
  0.0148 with noise scale 0.0153). Per-instance p-values range from 0.024 to 0.987; 2 of 16 are below
  0.05 (0.8 expected), none below the Bonferroni level 0.05/16 = 0.003. Pooled: χ² = 973.1 on 895
  degrees of freedom, one-sided p ≈ 0.035. This is on the high side but not significant after
  correcting for 16 tests; three independent replications with different sampler seeds were run to
  settle it (§3.4): the four runs together give p ≈ 0.23.
* **Truncation never happened**: 0 aborts in 1.15·10⁹ attempts, so a_t is far below the guaranteed
  η = 0.025 and the predicted law is exactly uniform.
* **Success probability per attempt** matches C/(M·h(q_F)): ratio observed/predicted between 0.9951
  and 1.0039, largest |z| = 2.21 (instance 5; the only one above 2 of 16). It also respects the
  theorem's lower bound (1−η)/((1+ε)M) = 0.65/M in every row (observed ≥ 0.97/M, since
  h(q_F) ≤ 1.03·C(q_F) here).
* **Queries per attempt** equal the exact mean to within 0.02% in every row (ratio 0.99987–1.00017)
  and are about half of the theorem's bound |T|/(1−ε).
* **Failed sample calls**: 7,150 of 3,068,709 calls returned ⊥ after r attempts, against
  Σ(1−σ)^r = 7,255 expected; per instance |z| ≤ 2.96, two of 16 above 2 (instance 4: 318 observed,
  375 expected, z = −2.96; instance 14: z = −2.02). Fewer failures than predicted is the harmless
  direction; in the first replication (§3.4) instance 4 has z = −1.20, and over the four runs
  26,254 failures were observed against 26,487 expected.

### 3.3 Tiny caps M = 1, 2, 4, 8

Here truncation is frequent and Lemma "one attempt" predicts a specific **non-uniform** law
π(t) ∝ 1 − a_t. a_t = Pr[abort | t ∈ S(q_F)] is computed for every terminal trace by a truncated
bivariate generating-polynomial DP on the canonical tree (double precision, so this is a
statistical comparison, not an exact check). 200,000 accepted samples in each of the 64 rows.

| idx | C | M | successes | aborts/attempt | mean a_t | max a_t | traces seen | TV to uniform: observed | predicted | χ² vs uniform (df) | χ² vs predicted law | p | success/attempt observed | predicted | z |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 0 | 80 | 1 | 200000 | 0.380428 | 0.9639 | 0.9936 | 80/80 | 0.432265 | 0.431494 | 210861.40 (79) | 86.40 | 0.2662 | 0.0368309 | 0.0368796 | -0.602 |
| 0 | 80 | 2 | 200000 | 0.180923 | 0.7421 | 0.8806 | 80/80 | 0.263960 | 0.265186 | 71288.71 (79) | 63.57 | 0.897 | 0.131315 | 0.131597 | -1.028 |
| 0 | 80 | 4 | 200000 | 0.062653 | 0.3921 | 0.5248 | 80/80 | 0.103920 | 0.104142 | 10849.83 (79) | 83.34 | 0.3473 | 0.154168 | 0.155061 | -2.813 |
| 0 | 80 | 8 | 200000 | 0.006927 | 0.0685 | 0.0967 | 80/80 | 0.014855 | 0.014121 | 234.92 (79) | 61.95 | 0.9214 | 0.118665 | 0.118807 | -0.573 |
| 1 | 192 | 1 | 200000 | 0.371119 | 0.9856 | 0.9979 | 192/192 | 0.363938 | 0.363659 | 176155.79 (191) | 210.09 | 0.1635 | 0.0147566 | 0.0147797 | -0.706 |
| 1 | 192 | 2 | 200000 | 0.193768 | 0.8073 | 0.9277 | 192/192 | 0.207655 | 0.208693 | 43727.91 (191) | 167.74 | 0.8865 | 0.0986125 | 0.0988107 | -0.946 |
| 1 | 192 | 4 | 200000 | 0.071369 | 0.4582 | 0.6418 | 192/192 | 0.108078 | 0.106892 | 11117.38 (191) | 189.32 | 0.5208 | 0.138638 | 0.138905 | -0.928 |
| 1 | 192 | 8 | 200000 | 0.010970 | 0.1109 | 0.1822 | 192/192 | 0.025628 | 0.024604 | 755.60 (191) | 233.91 | 0.01862 | 0.113646 | 0.113976 | -1.377 |
| 2 | 64 | 1 | 200000 | 0.400959 | 0.9846 | 0.9846 | 64/64 | 0.007860 | 0.000000 | 72.50 (63) | 72.50 | 0.1931 | 0.0155609 | 0.0154935 | 1.956 |
| 2 | 64 | 2 | 200000 | 0.190937 | 0.7521 | 0.7521 | 64/64 | 0.005945 | 0.000000 | 42.74 (63) | 42.74 | 0.9763 | 0.125341 | 0.124893 | 1.713 |
| 2 | 64 | 4 | 200000 | 0.057380 | 0.3519 | 0.3519 | 64/64 | 0.007375 | 0.000000 | 67.62 (63) | 67.62 | 0.3223 | 0.162558 | 0.16329 | -2.197 |
| 2 | 64 | 8 | 200000 | 0.004850 | 0.0484 | 0.0484 | 64/64 | 0.007905 | 0.000000 | 80.51 (63) | 80.51 | 0.06765 | 0.119375 | 0.119881 | -2.015 |
| 3 | 36 | 1 | 200000 | 0.376783 | 0.9888 | 0.9998 | 36/36 | 0.491619 | 0.492097 | 432771.49 (35) | 38.92 | 0.2974 | 0.0109981 | 0.0110356 | -1.532 |
| 3 | 36 | 2 | 200000 | 0.193672 | 0.7836 | 0.9570 | 36/36 | 0.325158 | 0.326847 | 102568.53 (35) | 35.76 | 0.4326 | 0.106644 | 0.10658 | 0.287 |
| 3 | 36 | 4 | 200000 | 0.066038 | 0.4102 | 0.6212 | 36/36 | 0.101168 | 0.102112 | 9876.03 (35) | 50.90 | 0.0402 | 0.145397 | 0.145226 | 0.568 |
| 3 | 36 | 8 | 200000 | 0.004933 | 0.0508 | 0.0809 | 36/36 | 0.008519 | 0.007708 | 78.39 (35) | 34.81 | 0.4773 | 0.117142 | 0.116866 | 1.124 |
| 4 | 84 | 1 | 200000 | 0.315728 | 0.9822 | 1.0000 | 80/84 | 0.754133 | 0.754366 | 2108096.98 (83) | 58.90 | 0.9791 | 0.0178342 | 0.0177606 | 1.866 |
| 4 | 84 | 2 | 200000 | 0.172051 | 0.8690 | 0.9992 | 84/84 | 0.482657 | 0.483071 | 318571.07 (83) | 70.47 | 0.835 | 0.0654648 | 0.0655125 | -0.337 |
| 4 | 84 | 4 | 200000 | 0.078593 | 0.6228 | 0.9758 | 84/84 | 0.297574 | 0.297106 | 95657.64 (83) | 103.54 | 0.06301 | 0.0941724 | 0.0943095 | -0.684 |
| 4 | 84 | 8 | 200000 | 0.025807 | 0.3034 | 0.7247 | 84/84 | 0.133467 | 0.134145 | 19163.33 (83) | 83.25 | 0.4716 | 0.086911 | 0.0870754 | -0.885 |
| 5 | 55 | 1 | 200000 | 0.406881 | 0.9597 | 0.9747 | 55/55 | 0.125050 | 0.122525 | 24035.07 (54) | 70.12 | 0.06912 | 0.0405753 | 0.0404234 | 1.712 |
| 5 | 55 | 2 | 200000 | 0.178993 | 0.6829 | 0.7333 | 55/55 | 0.053880 | 0.053730 | 3473.79 (54) | 40.03 | 0.9217 | 0.15882 | 0.158911 | -0.280 |
| 5 | 55 | 4 | 200000 | 0.046317 | 0.2753 | 0.3144 | 55/55 | 0.017224 | 0.015931 | 332.85 (54) | 49.76 | 0.6388 | 0.181211 | 0.181575 | -0.992 |
| 5 | 55 | 8 | 200000 | 0.002464 | 0.0248 | 0.0294 | 55/55 | 0.007050 | 0.001312 | 59.58 (54) | 59.76 | 0.2744 | 0.122689 | 0.122172 | 2.016 |
| 6 | 40 | 1 | 200000 | 0.407622 | 0.9304 | 0.9645 | 40/40 | 0.144435 | 0.145546 | 25075.12 (39) | 52.60 | 0.07151 | 0.0788056 | 0.0785151 | 1.720 |
| 6 | 40 | 2 | 200000 | 0.183891 | 0.6456 | 0.7483 | 40/40 | 0.077795 | 0.077188 | 6391.72 (39) | 38.48 | 0.4937 | 0.200445 | 0.199836 | 1.521 |
| 6 | 40 | 4 | 200000 | 0.048047 | 0.2515 | 0.3248 | 40/40 | 0.024410 | 0.023153 | 613.80 (39) | 33.48 | 0.7194 | 0.210819 | 0.211017 | -0.473 |
| 6 | 40 | 8 | 200000 | 0.002067 | 0.0177 | 0.0237 | 40/40 | 0.006430 | 0.001447 | 46.12 (39) | 47.27 | 0.1705 | 0.138525 | 0.138467 | 0.200 |
| 7 | 31 | 1 | 200000 | 0.497889 | 0.8792 | 0.9346 | 31/31 | 0.157906 | 0.157254 | 34191.30 (30) | 22.80 | 0.8236 | 0.119212 | 0.119542 | -1.316 |
| 7 | 31 | 2 | 200000 | 0.123338 | 0.4435 | 0.5424 | 31/31 | 0.057240 | 0.055445 | 3872.76 (30) | 26.26 | 0.6621 | 0.275692 | 0.275272 | 0.802 |
| 7 | 31 | 4 | 200000 | 0.017173 | 0.0944 | 0.1224 | 31/31 | 0.012450 | 0.009806 | 181.13 (30) | 32.97 | 0.3237 | 0.223766 | 0.22396 | -0.440 |
| 7 | 31 | 8 | 200000 | 0.000137 | 0.0012 | 0.0017 | 31/31 | 0.004447 | 0.000144 | 22.97 (30) | 23.41 | 0.7985 | 0.123426 | 0.123504 | -0.302 |
| 8 | 34 | 1 | 200000 | 0.406024 | 0.9522 | 0.9844 | 34/34 | 0.326302 | 0.325585 | 144509.78 (33) | 24.50 | 0.8575 | 0.0485059 | 0.0485248 | -0.179 |
| 8 | 34 | 2 | 200000 | 0.182075 | 0.6814 | 0.7895 | 34/34 | 0.154469 | 0.154940 | 28676.01 (33) | 28.15 | 0.7078 | 0.162061 | 0.161883 | 0.539 |
| 8 | 34 | 4 | 200000 | 0.046120 | 0.2700 | 0.3476 | 34/34 | 0.040875 | 0.040296 | 1955.23 (33) | 34.75 | 0.3845 | 0.185882 | 0.185424 | 1.223 |
| 8 | 34 | 8 | 200000 | 0.002242 | 0.0217 | 0.0290 | 34/34 | 0.005531 | 0.002891 | 36.05 (33) | 31.50 | 0.5419 | 0.124236 | 0.124252 | -0.062 |
| 9 | 8 | 1 | 200000 | 0.527968 | 0.7955 | 0.8476 | 8/8 | 0.102975 | 0.101375 | 10988.33 (7) | 8.54 | 0.2866 | 0.20165 | 0.201731 | -0.202 |
| 9 | 8 | 2 | 200000 | 0.072817 | 0.2367 | 0.2581 | 8/8 | 0.015975 | 0.014060 | 209.70 (7) | 8.43 | 0.2957 | 0.377398 | 0.37658 | 1.230 |
| 9 | 8 | 4 | 200000 | 0.001867 | 0.0097 | 0.0108 | 8/8 | 0.001960 | 0.000547 | 3.94 (7) | 3.67 | 0.8188 | 0.244195 | 0.24428 | -0.179 |
| 9 | 8 | 8 | 200000 | 0.000000 | -0.0000 | 0.0000 | 8/8 | 0.001580 | 0.000000 | 2.58 (7) | 2.58 | 0.921 | 0.123473 | 0.123335 | 0.537 |
| 10 | 48 | 1 | 200000 | 0.527141 | 0.8301 | 0.8946 | 48/48 | 0.133350 | 0.134734 | 21505.77 (47) | 39.15 | 0.7856 | 0.16724 | 0.167298 | -0.169 |
| 10 | 48 | 2 | 200000 | 0.095041 | 0.3264 | 0.3821 | 48/48 | 0.027082 | 0.027593 | 824.93 (47) | 55.03 | 0.1967 | 0.331021 | 0.331594 | -0.948 |
| 10 | 48 | 4 | 200000 | 0.007569 | 0.0411 | 0.0526 | 48/48 | 0.006833 | 0.003869 | 57.32 (47) | 62.02 | 0.06987 | 0.236613 | 0.236022 | 1.280 |
| 10 | 48 | 8 | 200000 | 0.000011 | 0.0001 | 0.0002 | 48/48 | 0.005150 | 0.000016 | 32.02 (47) | 32.03 | 0.9531 | 0.122656 | 0.123052 | -1.539 |
| 11 | 7 | 1 | 200000 | 0.533473 | 0.8927 | 0.9862 | 7/7 | 0.317286 | 0.318742 | 86366.68 (6) | 7.35 | 0.2891 | 0.106023 | 0.106106 | -0.369 |
| 11 | 7 | 2 | 200000 | 0.134561 | 0.4637 | 0.7545 | 7/7 | 0.221081 | 0.221614 | 40036.59 (6) | 7.78 | 0.2542 | 0.265856 | 0.265109 | 1.469 |
| 11 | 7 | 4 | 200000 | 0.011476 | 0.0587 | 0.0774 | 7/7 | 0.009701 | 0.008172 | 78.87 (6) | 4.66 | 0.5897 | 0.232265 | 0.232676 | -0.904 |
| 11 | 7 | 8 | 200000 | 0.000000 | -0.0000 | 0.0000 | 7/7 | 0.002876 | 0.000000 | 9.63 (6) | 9.63 | 0.1401 | 0.123596 | 0.123594 | 0.008 |
| 12 | 53 | 1 | 200000 | 0.508317 | 0.9016 | 0.9689 | 53/53 | 0.197074 | 0.197685 | 52151.51 (52) | 37.66 | 0.9325 | 0.100383 | 0.100509 | -0.590 |
| 12 | 53 | 2 | 200000 | 0.151165 | 0.5204 | 0.6656 | 53/53 | 0.067731 | 0.068972 | 5699.74 (52) | 45.86 | 0.713 | 0.244943 | 0.244914 | 0.060 |
| 12 | 53 | 4 | 200000 | 0.025487 | 0.1409 | 0.2118 | 53/53 | 0.018636 | 0.016898 | 449.21 (52) | 62.54 | 0.1501 | 0.219266 | 0.219374 | -0.250 |
| 12 | 53 | 8 | 200000 | 0.000441 | 0.0042 | 0.0068 | 53/53 | 0.006238 | 0.000529 | 58.16 (52) | 57.14 | 0.29 | 0.127053 | 0.127143 | -0.340 |
| 13 | 164 | 1 | 200000 | 0.500897 | 0.9171 | 0.9731 | 164/164 | 0.235771 | 0.237269 | 66292.90 (163) | 147.59 | 0.801 | 0.0826972 | 0.0826424 | 0.310 |
| 13 | 164 | 2 | 200000 | 0.158559 | 0.5672 | 0.6979 | 164/164 | 0.069553 | 0.070363 | 5756.48 (163) | 144.04 | 0.8547 | 0.215118 | 0.215732 | -1.441 |
| 13 | 164 | 4 | 200000 | 0.031154 | 0.1822 | 0.2598 | 164/164 | 0.023680 | 0.019735 | 688.52 (163) | 223.21 | 0.001227 | 0.204603 | 0.203814 | 1.936 |
| 13 | 164 | 8 | 200000 | 0.001059 | 0.0100 | 0.0161 | 164/164 | 0.011002 | 0.001239 | 152.24 (163) | 145.20 | 0.8383 | 0.1233 | 0.123365 | -0.252 |
| 14 | 7 | 1 | 200000 | 0.517351 | 0.9118 | 0.9641 | 7/7 | 0.323458 | 0.324664 | 176596.76 (6) | 4.15 | 0.6592 | 0.0894679 | 0.0895125 | -0.234 |
| 14 | 7 | 2 | 200000 | 0.127802 | 0.4232 | 0.4855 | 7/7 | 0.040999 | 0.040241 | 2153.54 (6) | 5.62 | 0.4683 | 0.292212 | 0.292865 | -1.187 |
| 14 | 7 | 4 | 200000 | 0.010809 | 0.0555 | 0.0631 | 7/7 | 0.004571 | 0.003822 | 24.39 (6) | 5.13 | 0.5287 | 0.239484 | 0.239785 | -0.644 |
| 14 | 7 | 8 | 200000 | 0.000000 | -0.0000 | 0.0000 | 7/7 | 0.002156 | 0.000000 | 6.56 (6) | 6.56 | 0.3637 | 0.127118 | 0.126931 | 0.703 |
| 15 | 8 | 1 | 200000 | 0.420262 | 0.8766 | 0.8766 | 8/8 | 0.001965 | 0.000000 | 5.05 (7) | 5.05 | 0.6551 | 0.120527 | 0.120931 | -1.595 |
| 15 | 8 | 2 | 200000 | 0.135143 | 0.4552 | 0.4552 | 8/8 | 0.003980 | 0.000000 | 15.67 (7) | 15.67 | 0.02819 | 0.266513 | 0.266953 | -0.862 |
| 15 | 8 | 4 | 200000 | 0.011718 | 0.0636 | 0.0636 | 8/8 | 0.002525 | 0.000000 | 7.73 (7) | 7.73 | 0.3567 | 0.229923 | 0.229425 | 1.105 |
| 15 | 8 | 8 | 200000 | 0.000000 | 0.0000 | 0.0000 | 8/8 | 0.001155 | 0.000000 | 1.33 (7) | 1.33 | 0.9863 | 0.12266 | 0.122508 | 0.593 |

* **The bias is real and is the predicted one.** With M = 1 the output is far from uniform
  (TV to uniform between 0.10 and 0.75 on the 14 instances whose terminals are not all symmetric;
  χ² against uniform in the tens of thousands or more), and the observed TV agrees with the TV of the predicted law to
  within 0.0098 in all 64 rows. Against the predicted law, χ² p-values are unremarkable: 4 of 64
  below 0.05 (3.2 expected), 1 below 0.01 (instance 13, M = 4: p = 0.0012; Bonferroni level for 64
  tests is 0.0008).
* **Traces can become unreachable.** Instance 4 (all words over 4 commuting letters, n = 6) with
  M = 1: 4 of the 84 traces have a_t = 1 and were never output in 200,000 samples (80/84 seen), as
  predicted.
* **Uniform exactly when the tree is symmetric.** Instances 2 and 15 (ω = 1, all terminals
  equivalent by symmetry): a_t is the same for all t (0.985 at M = 1 for instance 2), the predicted
  law is uniform for every M, and the samples agree (p = 0.19, 0.98, 0.32, 0.07 for instance 2).
  Truncation then costs success probability, not uniformity.
* **Bias decays quickly with M.** Mean a_t over the 16 instances drops from
  0.80–0.99 at M = 1 to 0–0.30 at M = 8; the slowest is instance 4 (K = 10, B̄ = 135): a_t up to
  0.72 and TV 0.134 still at M = 8.
* **Success probability per attempt** matches Σ_t(1−a_t)/(M·h(q_F)) in all 64 rows: ratio
  0.994–1.004, |z| ≤ 2.81, 4 rows above 2 (3 expected). Failed-call counts match (1−σ)^r
  (|z| ≤ 2.90); with M = 1 up to 94% of the calls return ⊥ because r = ⌈2M ln 20⌉ = 6.
* Output sanity (every output is a word of L(q_F); distinct word ids are distinct traces): OK in
  all 80 rows.

### 3.4 Independent replication

Because the pooled χ² of the main run was on the high side (p ≈ 0.035), the whole test was
repeated three times with different sampler seeds (`samplerSeedOffset` = 1, 2, 3; same counter
weights, so the comparison isolates the sampler's randomness). Runs 2 and 3 were executed
concurrently (32 processes on 16 cores), so more of their rows hit the 60 s cap and have fewer
samples. Theorem's cap, per run (z = Wilson–Hilferty normal score of the pooled χ²):

| run (seed offset) | accepted samples | attempts | aborts | pooled χ² (df 895) | z | instances with p < 0.05 | traces missing | max \|z\| of success rate | ⊥ calls observed / expected |
|---|---|---|---|---|---|---|---|---|---|
| main (0) | 3,061,559 | 1.152·10⁹ | 0 | 973.11 | +1.81 | 2 (inst. 6: 0.049; 7: 0.024) | 0 | 2.21 | 7,150 / 7,255 |
| 1 | 3,067,635 | 1.157·10⁹ | 0 | 947.75 | +1.24 | 2 (inst. 3: 0.013; 11: 0.027) | 0 | 2.02 | 7,136 / 7,270 |
| 2 | 2,611,181 | 0.927·10⁹ | 0 | 830.83 | −1.54 | 1 (inst. 4: 0.006) | 0 | 1.77 | 6,134 / 6,153 |
| 3 | 2,480,213 | 0.848·10⁹ | 0 | 889.25 | −0.12 | 1 (inst. 9: 0.014) | 0 | 2.28 | 5,834 / 5,809 |
| **all four** | **11,220,588** | **4.08·10⁹** | **0** | **3640.94 (df 3580)** | **+0.72** (p ≈ 0.23) | 6 of 64 (3.2 expected) | 0 | 2.28 | 26,254 / 26,487 |

The excess of the main run did not persist: the four runs pool to χ² = 3640.9 on 3580 degrees of
freedom (p ≈ 0.23), and **no instance has a small p-value in more than one run** (the smallest
p-value falls on a different instance each time: 7, 3, 4, 9). Pooling the four runs per instance,
the largest normal score is +2.22 (instance 7; the Bonferroni threshold for 16 instances is 2.73),
then +1.87 (instance 4). Six of 64 instance-level p-values are below 0.05 where 3.2 are expected
(binomial tail probability ≈ 0.10), the smallest being 0.006 against a Bonferroni level of 0.0008.
**Verdict: the output at the theorem's cap is statistically indistinguishable from uniform in
11.2 million samples**; a deviation would have to be well below the resolution of this test
(noise scale of the TV distance: 0.002–0.015 per instance and run).

Tiny caps over all four runs (256 rows, 51.2 million samples): χ² against the predicted law
∝ 1 − a_t has p < 0.05 in 11 rows (12.8 expected), p < 0.01 in 1 row (2.6 expected), smallest
p = 0.0012 (instance 13, M = 4, main run; the same row has p = 0.73 in run 1). Success probability
per attempt: |z| > 2 in 10 rows (11.6 expected), largest 2.87. Observed and predicted TV distance
to uniform differ by at most 0.0105. Output sanity OK in all 320 rows.

## 4. T4 — exact check of the counter's level step

Program `t4.cpp`, run as `t4 <seed> 20000 20 2000000` for seeds 1–4 (about 90 s each). For a tiny
random instance, valid weights h, and each level i: g(q) = max{h(q′) : (q′,s,q) ∈ T} and
X(q) = number of pairs (τ, w ∈ S(q′)) that pass the child test and a coin of bias h(q′)/g(q).
The literal `generate` (levels below i) and `levelCounts` (level i) of `pipe.hpp`, with the
brute-force oracle, are executed on **every coin sequence** (`EnumCoins`) with rational weights;
E[X(q)] and E[X(q)²] are accumulated exactly. Weightings: exact h = C (checked with ε = 0) and two
draws of C·[1/2,3/2] made monotone (ε = 1/2; the hypothesis "valid and ε-accurate" is asserted
exactly and held in all cases). K = exact factorization number at length n.

| seed | instances (tree nodes 3..20) | (instance, weights, level) cases | states checked | with Var > 0 | coin sequences enumerated | E[X] ≠ C/g | Var > bound | worst Var/((1+ε)Knμ²) |
|---|---|---|---|---|---|---|---|---|
| 1 | 20,000 | 148,014 | 212,907 | 79,962 | 15,354,915 | 0 | 0 | 31/72 = 0.4306 |
| 2 | 20,000 | 147,435 | 211,989 | 78,950 | 13,850,441 | 0 | 0 | 29/72 = 0.4028 |
| 3 | 20,000 | 147,612 | 212,313 | 79,550 | 13,165,426 | 0 | 0 | 11/27 = 0.4074 |
| 4 | 20,000 | 147,690 | 212,661 | 79,580 | 17,243,216 | 0 | 0 | 7/18 = 0.3889 |
| all | 80,000 | 590,751 | 849,870 | 318,042 | 59,613,998 | **0** | **0** | 31/72 |

Instances: alphabets of 2–3 letters, n ≤ 4, widths 1 / 2 / 3: 27,617 / 44,501 / 7,882; probability
mass 1 in every case; no case skipped. Both claims hold exactly in all 849,870 cases: the mean is
C(q)/g(q) **with equality**, and the variance bound holds with room (worst ratio 0.43; the largest
Var/μ² seen is 9/4). Worst case, verbatim:

```
state q=3 level=3 C(q)=6 g(q)=69/8 E[X]=16/23 E[X^2]=752/529 Var=496/529 K=1 n=3 eps=1/2 bound=1152/529
family=deterministic weights=perturbed[1/2,3/2]
k=3 I={} width=1
n=3 |Q|=4 qI=0 qF=3
levels: L0={0} L1={1} L2={2} L3={3}
transitions in ≺-order: (1,a,2) (0,a,1) (2,c,3) (1,c,2) (0,b,1) (1,b,2)
C(q): 0:1 1:2 2:6 3:6
h(q): 0:1 1:3 2:69/8 3:69/8
```

Limits of T4: instances are tiny (the enumeration is exponential in the number of coins), so the
bound is far from tight there; the check validates the identity E[X] = C/g and the direction of
the variance bound, not its sharpness.

## 5. Not run, and caveats

* **Algorithm 4 as a whole** was not run: no ξ independent budgeted counter runs with medians
  (Proposition "preprocessing"), no query budgets (Lemma "budgeted run", the 4r|T| budget of step 4).
  T3 runs one un-budgeted counter run and the attempt loop.
* **T1 and Part 2 were not re-run** in this session; T1's command line is inferred.
* T1 and T3 are **statistical** and use double-precision weights and coins; the T3 predictions for
  tiny caps use a double-precision DP. Only Part 2 and T4 are exact.
* All instances are small (n ≤ 7, C(q_F) ≤ 987), where the theorem's β and M are very conservative;
  nothing here probes whether the constants are tight at large n (Part A does, for the moment
  bounds).
* K is computed exactly by brute force in these tests, not by the formula
  min(ω n^ω, (n/ω+1)^{ω−1}) that Algorithm 4 uses (which is larger, hence safer).
