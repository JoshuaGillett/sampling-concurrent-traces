import CountingToSampling.Comparison

/-!
# More arithmetic for the cost comparison (Section 10, Appendix "Details of the cost comparison")

`Comparison.lean` checks the entries of the comparison table.  This file checks the statements
that the paper makes *about* these entries: the corrected column from the quoted primitives,
the simplifications at constant `δ`, the comparison of the two factorization bounds, the
comparison of the counters, the three improvements of the baseline, and the count "in equal
units".

**Arithmetic only.**  As in `Comparison.lean`, every cost formula of de Colnet–Meel–Mathur
([dCMM]) is a *definition* (`cnt`, `cntCorr`, `beta`, `gammaPub`, `runs`, `rounds`, `calls`,
`epsS`, `deltaS`, `V`, from `Comparison.lean`); nothing about their algorithms is proved, and
nothing here says that these formulas are their query complexity.  The formulas introduced here
are definitions as well:

* `gammaCorr n |Q| = 8 (ln(16 |Q|) + (n + 2) |Q| ln 2)`: the corrected number of batches of
  Remark `rem:gap`.
* `Kb ω n = ω n^ω` and `Kc ω n = (n/ω + 1)^(ω-1)`: the factorization bounds (b) and (c).
* `betaC ω n ε = ⌈8 (n/ω + 1)^(ω-1) n (1+ε) ε⁻²⌉`: the quoted `β` with (c) in place of (b).
* `sampleFirst K n m σ δ`, `sampleFurther K n m σ δ`: the bounds of
  `LNFA.adaptive_pipeline_queries_le_sizes` and `LNFA.sampling_queries_le_sizes`
  (`CostSizes.lean`) for the number of queries of `Sample`, restated as real expressions (the
  same terms, with `K` real and `σ = |Σ|`).  The pipeline is not imported.
* `countBound K n m ε δ = K n³ m² ε⁻² ln(n m) ln(1/δ)`: the table row "`Count`";
  `countSingle`: the same with `n²`.
* `cntGen K n m₁ d ε δ = K n² (m₁ d) ε⁻² ln(n m₁) ln(1/δ)`; `deltaU n σ δ = δ / calls`;
  `samplerImp ω n σ m δ`: the improved baseline.
* `kappa δ = ⌈7 ln(4/δ)⌉` (`Alg4.κ` restated); `dfac δ = (1 + D) D`.

Notation: `D = ln(1/δ)`, `H = ln(n m)`, `σ = |Σ|`, `ε' = 1/(16 n)`,
`δ' = δ / (2^n · 3 ⌈log₂(1/δ)⌉)`, `P = ω n^(ω+1) ε⁻²`.

## The corrected column from the quoted primitives

* **`counter_corrected`**: `β · γ_corr · n m₁² · ⌈8 ln(1/δ)⌉ ≤ 13770 · cntCorr ω n m₁ ε δ` for
  `ω, n ≥ 1`, `m₁ ≥ 2`, `0 < ε ≤ 1`, `0 < δ ≤ 1/2`, `1 ≤ |Q| ≤ (n + 1) m₁` (the counterpart of
  `counter_published`).  `counter_corrected_ceil`: the same with `⌈γ_corr⌉`;
  `counter_corrected_of_le`: with any `0 ≤ γ ≤ γ_corr + 1`.
* `counter_corrected_ge`: `320 · cntCorr ≤ β · γ_corr · n m₁² · ⌈8 ln(1/δ)⌉` for `|Q| ≥ n m₁`.
* `gammaCorr_bounds`, `gammaCorr_le_sizes`, `gammaCorr_ge_sizes`:
  `5 n |Q| ≤ γ_corr ≤ 40 n |Q|`, `γ_corr ≤ 80 n² m₁`, `γ_corr ≥ 5 n² m₁`.
* `beta_bounds`: `8 P ≤ β ≤ 17 P`; `runs_le`: `⌈8 ln(1/δ)⌉ ≤ 10 ln(1/δ)`.

## Constant `δ`

* **`sampler_published_const`**: `calls · cnt ω n m ε' δ' ≤ 6912 (1+σ) (1+D) D · ω n^(ω+6) m² H`.
* **`sampler_published_validator_const`** (`1 ≤ ω ≤ σ`, `m ≥ 2`):
  `calls · cnt ω n (m V) ε' δ' ≤ 6912 (1+σ)(1+7σ) σ² (2^σ)² (1+D) D · ω³ n^(3ω+6) m² H`.
* **`sampler_corrected_const`**: `calls · cntCorr ω n m ε' δ' ≤ 6912 (1+σ) (1+D) D · ω n^(ω+8) m³`.
* **`sampler_corrected_validator_const`**:
  `calls · cntCorr ω n (m V) ε' δ' ≤ 6912 (1+σ) σ³ (2^σ)³ (1+D) D · ω⁴ n^(4ω+8) m³`.
* **`sampleFirst_le`**: for `K ≤ (n/ω + 1)^(ω-1)`, `ω, n ≥ 1`, `m ≥ 2`, `0 < δ ≤ 1`,
  `sampleFirst ≤ (414720 D + 1608 D²) σ · 2^(ω-1) n^(ω+2) m² H`.
* **`sampleFurther_le`**: `sampleFurther ≤ 1072 D² σ · 2^(ω-1) n^(ω+1) m²`.
* `Kc_le`: `(n/ω + 1)^(ω-1) ≤ 2^(ω-1) n^(ω-1)`; `log_succ_mul_le`: `ln((n+1) m) ≤ 2 ln(n m)`.

## "(c) saves a factor of about `ω^ω n`, also in the `β` of [dCMM]"

* **`Kb_ge_mul_Kc`**, **`Kb_le_mul_Kc`**: for `n ≥ ω ≥ 1`,
  `(ω^ω n / 2^(ω-1)) · (n/ω + 1)^(ω-1) ≤ ω n^ω ≤ ω^ω n · (n/ω + 1)^(ω-1)` (the second
  inequality for all `n ≥ 0`).
* **`beta_betaC_bounds`**: for `n ≥ ω ≥ 1`, `0 < ε ≤ 1`: `(ω^ω n / 2^ω) β_c ≤ β ≤ 2 ω^ω n β_c`.
  `beta_eq_ceil_Kb`: the quoted `β` is `⌈8 K n (1+ε) ε⁻²⌉` with `K = ω n^ω`.

## The counters

* **`countBound_eq_mul_single`**: `countBound = n · countSingle`.
* **`countBound_Kb`**: with (b), `countBound (ω n^ω) n m ε δ = n · cnt ω n m ε δ`.
* **`countBound_le_cnt`**, `cnt_le_countBound`: for `(n/ω)^(ω-1) ≤ K ≤ (n/ω + 1)^(ω-1)`,
  `cnt / ω^ω ≤ countBound ≤ (2^(ω-1) / ω) · cnt`.
* **`countBound_le_cntCorr`**, `cntCorr_le_countBound`:
  `(H / (n² m)) cntCorr / ω^ω ≤ countBound ≤ (2^(ω-1) / ω) (H / (n² m)) cntCorr`;
  `cnt_eq_mul_cntCorr`: `cnt = (H / (n² m)) · cntCorr`.

## The three improvements of the baseline

* **`baseline_factorization`**: the entry "sampler, `m₁ = m V`, published `γ`" and `samplerImp`
  differ exactly by the product of `ω n^ω / (n/ω + 1)^(ω-1)`, `V / σ` and
  `ln(1/δ') / ln(1/δ'')`.
* **`baseline_ge_improved`**: for `1 ≤ ω ≤ n`, `σ, m ≥ 1`: that entry is at least
  `(ω^ω n / 2^(ω-1)) · (V / σ) · (n + D) / (2 (ln n + 2 D + σ + 2)) · samplerImp`.
* `log_inv_deltaU_le`, `log_inv_deltaU_ge`: `D ≤ ln(1/δ'') ≤ ln n + 2 D + σ + 2`.
* **`samplerImp_le`** (`1 ≤ ω ≤ σ`, `n ≥ 1`, `m ≥ 2`):
  `samplerImp ≤ 2304 (1+σ)(1+7σ) σ² 2^σ · ω 2^(ω-1) · D · n^(2ω+4) m² H (ln n + 2 D + σ + 2)`.
* `samplerImp_ge`: `768 σ D² · n^(2ω+4) m² H ≤ ω^(ω-1) · samplerImp`.
* **`improved_baseline_vs_sample`**: for `K ≤ (n/ω + 1)^(ω-1)`,
  `n^(ω+2) · sampleFirst K n m σ δ ≤ 813 (2ω)^(ω-1) · samplerImp ω n σ m δ`.

## In equal units

* **`runs_deltaS_bounds`**: `4 (n + D) ≤ ⌈8 ln(1/δ')⌉ ≤ 25 (n + D)`.
* **`calls_bounds`** (`σ ≥ 1`): `3 n D ≤ calls ≤ 9 (1+σ) n D`; `calls_ge`: `3 σ n D ≤ calls`.
* **`core_runs_bounds`**: `12 n D (n + D) ≤ calls · ⌈8 ln(1/δ')⌉ ≤ 225 (1+σ) n D (n + D)`.
* **`preprocessing_rounds_bounds`**: `7 n D ≤ κ n ≤ (45/2) n D`; `kappa_bounds`.
* `rounds_le_core_runs`: `8 (n + D) · κ n ≤ 15 · calls · ⌈8 ln(1/δ')⌉`.

## Deviations from the paper and added hypotheses

* `O(·)`, `Θ(·)`, `Õ(·)` and "a factor of about" are explicit inequalities.  The constants
  depend on `σ` where the paper fixes the alphabet, on `ω` where it fixes `ω`, and on `δ`
  (through `D`) where it takes `δ` constant.  The numerals are not optimized.
* `0 < δ ≤ 1/2` throughout the statements that involve `calls`, `δ'`, `δ''` or `κ` (then
  `⌈log₂(1/δ)⌉ ≥ 1` and `D ≥ ln 2`); `0 < δ ≤ 1` suffices where only `D ≥ 0` is used.
* `Õ(n^(ω+2) m²)` for `Sample`: the logarithm is `ln(n m)`, obtained from `ln((n+1) m)` of
  `CostSizes.lean` with `m ≥ 2`.  `K` is any real number with `K ≤ (n/ω + 1)^(ω-1)`; this
  covers the paper's `K = min(ω n^ω, (n/ω + 1)^(ω-1))` and the natural number `Alg4.Kw ω n`
  (a floor) of `FinalTheorem.lean`.
* "(c) saves a factor of about `ω^ω n`" is two-sided only for `n ≥ ω` (for `n < ω` the factor
  `n/ω + 1 ≤ 2n/ω` fails); the upper bound `ω n^ω ≤ ω^ω n (n/ω+1)^(ω-1)` holds for all `n`.
  For `β` the comparison is between the two ceilings, hence the constants `2^ω` and `2`.
* "Fresh randomness costs `Count` a factor `n` over a single pass" is the identity
  `countBound = n · countSingle` between two expressions; `countSingle` is a definition, and no
  single-pass counter is analyzed here.  (In `LevelCounter.lean` the factor comes from
  `∑_{i ≤ n} |T_{≤ i}| ≤ n |T|`, `lintegral_roundCost_le_transUpTo`.)
* "`Count` matches their published bound only for fixed `ω` and only because of (c)":
  `countBound_le_cnt` and `cnt_le_countBound` (constants `2^(ω-1) / ω` and `ω^ω`), and
  `countBound_Kb` (with (b) the bound is `n` times theirs).  "Its bound is proved" is not an
  arithmetic statement.
* The three improvements are properties of the *formulas*: `samplerImp` is defined by the three
  substitutions; that the algorithm of [dCMM] allows them (out-degree `m σ` of the product,
  a union bound over the calls made, their analysis with the bound (c)) is not proved here.
  Improvement (i) saves `V / σ` (a factor `V` for a fixed alphabet); improvement (ii) is
  stated as `ln(1/δ') ≥ (n + D)/2` against `ln(1/δ'') ≤ ln n + 2 D + σ + 2`, with
  `δ'' = δ / calls`, which is `δ / poly(n)` for fixed `δ`, `σ`.
* "`Õ(n^(2ω+4) m²)` … still a factor `n^(ω+2)` above `Sample`" is the pair `samplerImp_le`
  (upper bound for the improved baseline) and `improved_baseline_vs_sample` (a lower bound for
  it in terms of the bound for `Sample`, with no logarithm lost).  Both compare bound
  expressions, not running costs.  `samplerImp_le` assumes `1 ≤ ω ≤ σ` (as
  `sampler_published_validator`) and `m ≥ 2`.
* "In equal units": the lower bounds for `calls` need `σ ≥ 1`.  `kappa` restates `Alg4.κ`;
  that a run of `Count` consists of `n` rounds is the definition of `counterLaw`
  (`LevelCounter.lean`), not a statement of this file.
* `n`, `m`, `σ`, `ω` are natural numbers in the statements that involve `calls`, `ε'`, `δ'`,
  `V` (as in `Comparison.lean`) and real numbers otherwise.
-/

noncomputable section

namespace CountingToSampling

namespace Comparison

/-! ## Auxiliary inequalities -/

/-- Monotonicity of a product of four nonnegative factors. -/
lemma mul4_le {a b c d a' b' c' d' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h1 : a ≤ a') (h2 : b ≤ b') (h3 : c ≤ c') (h4 : d ≤ d') :
    a * b * c * d ≤ a' * b' * c' * d' :=
  mul_le_mul (mul_le_mul (mul_le_mul h1 h2 hb (ha.trans h1)) h3 hc
    (mul_nonneg (ha.trans h1) (hb.trans h2))) h4 hd
    (mul_nonneg (mul_nonneg (ha.trans h1) (hb.trans h2)) (hc.trans h3))

lemma pow_pred_mul_pow (x : ℝ) {ω : ℕ} (hω : 1 ≤ ω) (j : ℕ) :
    x ^ (ω - 1) * x ^ (j + 1) = x ^ (ω + j) := by
  rw [← pow_add]
  congr 1
  omega

lemma div_pow_mul_pow (x : ℝ) {w : ℝ} (hw : w ≠ 0) (k : ℕ) : (x / w) ^ k * w ^ k = x ^ k := by
  rw [← mul_pow, div_mul_cancel₀ _ hw]

lemma log_two_le_d4 : Real.log 2 ≤ 0.6932 := by
  have h := Real.log_two_lt_d9
  norm_num at h ⊢
  linarith

/-- `ln((n + 1) m) ≤ 2 ln(n m)` for `n ≥ 1`, `m ≥ 2`. -/
theorem log_succ_mul_le {n m : ℝ} (hn : 1 ≤ n) (hm : 2 ≤ m) :
    Real.log ((n + 1) * m) ≤ 2 * Real.log (n * m) := by
  have hnm : 2 ≤ n * m := by nlinarith
  have h : (n + 1) * m ≤ (n * m) ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ n * m) (sub_nonneg.2 hnm),
      mul_nonneg (by linarith : (0 : ℝ) ≤ m) (sub_nonneg.2 hn)]
  have h2 := Real.log_le_log (by nlinarith : (0 : ℝ) < (n + 1) * m) h
  rw [Real.log_pow] at h2
  exact_mod_cast h2

/-! ## The two factorization bounds -/

/-- The factorization bound (b) of Proposition `prop:fact`: `ω n^ω`. -/
def Kb (ω : ℕ) (n : ℝ) : ℝ := ω * n ^ ω

/-- The factorization bound (c) of Proposition `prop:fact`: `(n/ω + 1)^(ω-1)`. -/
def Kc (ω : ℕ) (n : ℝ) : ℝ := (n / ω + 1) ^ (ω - 1)

section Factorization

variable {ω : ℕ} {n : ℝ}

lemma one_le_Kc (ω : ℕ) (hn : 0 ≤ n) : 1 ≤ Kc ω n := by
  have h : 0 ≤ n / ω := div_nonneg hn (Nat.cast_nonneg ω)
  unfold Kc
  exact one_le_pow₀ (by linarith)

lemma Kc_pos (ω : ℕ) (hn : 0 ≤ n) : 0 < Kc ω n := lt_of_lt_of_le one_pos (one_le_Kc ω hn)

/-- `(n/ω + 1)^(ω-1) ≤ 2^(ω-1) n^(ω-1)` for `ω ≥ 1`, `n ≥ 1`. -/
theorem Kc_le (hω : 1 ≤ ω) (hn : 1 ≤ n) : Kc ω n ≤ 2 ^ (ω - 1) * n ^ (ω - 1) := by
  have hω' : (1 : ℝ) ≤ ω := by exact_mod_cast hω
  have hn0 : 0 ≤ n := by linarith
  have h0 : 0 ≤ n / ω := div_nonneg hn0 (by linarith)
  have hbase : n / ω + 1 ≤ 2 * n := by
    have : n / ω ≤ n := div_le_self hn0 hω'
    linarith
  unfold Kc
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by linarith) hbase _

/-- `(n/ω)^(ω-1) ≤ (n/ω + 1)^(ω-1)`. -/
theorem Kc_ge (ω : ℕ) (hn : 0 ≤ n) : (n / ω) ^ (ω - 1) ≤ Kc ω n := by
  unfold Kc
  exact pow_le_pow_left₀ (div_nonneg hn (Nat.cast_nonneg ω)) (by linarith) _

/-- `(n/ω + 1)^(ω-1) ≤ (2n/ω)^(ω-1)` for `n ≥ ω ≥ 1`. -/
theorem Kc_le_of_width (hω : 1 ≤ ω) (hnω : (ω : ℝ) ≤ n) :
    Kc ω n ≤ (2 * (n / ω)) ^ (ω - 1) := by
  have hω0 : (0 : ℝ) < ω := by exact_mod_cast hω
  have h1 : 1 ≤ n / ω := by
    rw [le_div_iff₀ hω0]
    linarith
  unfold Kc
  exact pow_le_pow_left₀ (by linarith) (by linarith) _

lemma aux_width {w x : ℝ} (hw : 0 < w) (k : ℕ) :
    w ^ (k + 1) * x / 2 ^ k * (2 * (x / w)) ^ k = w * x ^ (k + 1) := by
  rw [mul_pow, div_pow]
  field_simp
  ring

lemma aux_width' {w x : ℝ} (hw : 0 < w) (k : ℕ) :
    w ^ (k + 1) * x * (x / w) ^ k = w * x ^ (k + 1) := by
  rw [div_pow]
  field_simp
  ring

/-- **(c) improves (b) by a factor of at least `ω^ω n / 2^(ω-1)`**: for `n ≥ ω ≥ 1`,
`(ω^ω n / 2^(ω-1)) · (n/ω + 1)^(ω-1) ≤ ω n^ω`. -/
theorem Kb_ge_mul_Kc (hω : 1 ≤ ω) (hnω : (ω : ℝ) ≤ n) :
    (ω : ℝ) ^ ω * n / 2 ^ (ω - 1) * Kc ω n ≤ Kb ω n := by
  have hω0 : (0 : ℝ) < ω := by exact_mod_cast hω
  have hn0 : 0 < n := by linarith
  have h := Kc_le_of_width hω hnω
  have hc : 0 ≤ (ω : ℝ) ^ ω * n / 2 ^ (ω - 1) := by positivity
  have e := aux_width (x := n) hω0 (ω - 1)
  rw [Nat.sub_add_cancel hω] at e
  calc (ω : ℝ) ^ ω * n / 2 ^ (ω - 1) * Kc ω n
      ≤ (ω : ℝ) ^ ω * n / 2 ^ (ω - 1) * (2 * (n / ω)) ^ (ω - 1) :=
        mul_le_mul_of_nonneg_left h hc
    _ = Kb ω n := e

/-- **(c) improves (b) by a factor of at most `ω^ω n`**: for `ω ≥ 1`, `n ≥ 0`,
`ω n^ω ≤ ω^ω n · (n/ω + 1)^(ω-1)`. -/
theorem Kb_le_mul_Kc (hω : 1 ≤ ω) (hn : 0 ≤ n) : Kb ω n ≤ (ω : ℝ) ^ ω * n * Kc ω n := by
  have hω0 : (0 : ℝ) < ω := by exact_mod_cast hω
  have h := Kc_ge ω hn
  have hc : 0 ≤ (ω : ℝ) ^ ω * n := by positivity
  have e := aux_width' (x := n) hω0 (ω - 1)
  rw [Nat.sub_add_cancel hω] at e
  calc Kb ω n = (ω : ℝ) ^ ω * n * (n / ω) ^ (ω - 1) := e.symm
    _ ≤ (ω : ℝ) ^ ω * n * Kc ω n := mul_le_mul_of_nonneg_left h hc

end Factorization

/-! ## The quoted primitives of the counter -/

section Primitives

variable {ω : ℕ} {n ε δ : ℝ}

/-- `8 P ≤ β ≤ 17 P` for `P = ω n^(ω+1) ε⁻²`, when `ω, n ≥ 1` and `0 < ε ≤ 1`. -/
lemma beta_bounds (hω : 1 ≤ ω) (hn : 1 ≤ n) (hε0 : 0 < ε) (hε : ε ≤ 1) :
    8 * (ω * n ^ (ω + 1) * ε⁻¹ ^ 2) ≤ beta ω n ε
      ∧ beta ω n ε ≤ 17 * (ω * n ^ (ω + 1) * ε⁻¹ ^ 2) := by
  have hωr : (1 : ℝ) ≤ ω := by exact_mod_cast hω
  have hεinv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).2 hε
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ω * n ^ (ω + 1) * ε⁻¹ ^ 2 := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := by
    have h1 : (1 : ℝ) ≤ n ^ (ω + 1) := one_le_pow₀ hn
    have h2 : (1 : ℝ) ≤ ε⁻¹ ^ 2 := one_le_pow₀ hεinv
    have h3 : (1 : ℝ) ≤ ω * n ^ (ω + 1) := by nlinarith
    rw [hP]
    nlinarith
  have hx : 8 * ω * n ^ (ω + 1) * (1 + ε) * ε⁻¹ ^ 2 = 8 * P * (1 + ε) := by
    rw [hP]
    ring
  have hlo : 8 * ω * n ^ (ω + 1) * (1 + ε) * ε⁻¹ ^ 2 ≤ beta ω n ε := Int.le_ceil _
  have hhi : beta ω n ε < 8 * ω * n ^ (ω + 1) * (1 + ε) * ε⁻¹ ^ 2 + 1 := Int.ceil_lt_add_one _
  rw [hx] at hlo hhi
  rw [← hP]
  constructor <;> nlinarith

lemma runs_ge (δ : ℝ) : 8 * Real.log (1 / δ) ≤ runs δ := Int.le_ceil _

lemma runs_lt (δ : ℝ) : runs δ < 8 * Real.log (1 / δ) + 1 := Int.ceil_lt_add_one _

/-- `⌈8 ln(1/δ)⌉ ≤ 10 ln(1/δ)` for `δ ≤ 1/2`. -/
lemma runs_le (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) : runs δ ≤ 10 * Real.log (1 / δ) := by
  have h := runs_lt δ
  have hD := log_two_le_D hδ0 hδ
  have hl2 := two_thirds_le_log_two
  linarith

lemma runs_nonneg (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) : 0 ≤ runs δ := by
  have h := runs_ge δ
  have hD := D_pos hδ0 hδ
  linarith

end Primitives

/-! ## The counter with the corrected number of batches -/

/-- The corrected number of batches of Remark `rem:gap`,
`8 (ln(16 |Q|) + (n + 2) |Q| ln 2)`; `Qc` is `|Q|`.  (`GapRemark.corrected_gamma` and
`GapRemark.corrected_gamma_iff` show that this is the least `γ` with
`exp(-γ / 8) ≤ 1 / (16 |Q| · 2^((n+2) |Q|))`.) -/
def gammaCorr (n Qc : ℝ) : ℝ := 8 * (Real.log (16 * Qc) + (n + 2) * Qc * Real.log 2)

section Corrected

variable {ω : ℕ} {n m₁ ε δ Qc : ℝ}

/-- `5 n |Q| ≤ γ_corr ≤ 40 n |Q|` for `n, |Q| ≥ 1`. -/
lemma gammaCorr_bounds (hn : 1 ≤ n) (hQ : 1 ≤ Qc) :
    5 * n * Qc ≤ gammaCorr n Qc ∧ gammaCorr n Qc ≤ 40 * n * Qc := by
  have hQ0 : 0 < Qc := by linarith
  have hl2 := two_thirds_le_log_two
  have hl2' := log_two_le_d4
  have h16 : Real.log (16 * Qc) = 4 * Real.log 2 + Real.log Qc := by
    rw [Real.log_mul (by norm_num) hQ0.ne', show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  have h0 : 0 ≤ Real.log Qc := Real.log_nonneg hQ
  have hlog : Real.log Qc ≤ Qc - 1 := Real.log_le_sub_one_of_pos hQ0
  have hnQ : Qc ≤ n * Qc := by nlinarith
  have hc : 0 ≤ (n + 2) * Qc := mul_nonneg (by linarith) hQ0.le
  have h2 : (n + 2) * Qc * (2 / 3) ≤ (n + 2) * Qc * Real.log 2 :=
    mul_le_mul_of_nonneg_left hl2 hc
  have h3 : (n + 2) * Qc * Real.log 2 ≤ (n + 2) * Qc * 0.6932 :=
    mul_le_mul_of_nonneg_left hl2' hc
  unfold gammaCorr
  rw [h16]
  constructor <;> nlinarith

/-- `γ_corr ≤ 80 n² m₁` for `1 ≤ |Q| ≤ (n + 1) m₁`. -/
lemma gammaCorr_le_sizes (hn : 1 ≤ n) (hm : 0 ≤ m₁) (hQ1 : 1 ≤ Qc) (hQ : Qc ≤ (n + 1) * m₁) :
    gammaCorr n Qc ≤ 80 * n ^ 2 * m₁ := by
  have h := (gammaCorr_bounds hn hQ1).2
  have hnm : 0 ≤ n * m₁ := mul_nonneg (by linarith) hm
  have h1 : Qc ≤ 2 * (n * m₁) := by nlinarith
  have h2 : n * Qc ≤ n * (2 * (n * m₁)) := mul_le_mul_of_nonneg_left h1 (by linarith)
  nlinarith

/-- `γ_corr ≥ 5 n² m₁` for `|Q| ≥ n m₁`. -/
lemma gammaCorr_ge_sizes (hn : 1 ≤ n) (hm : 1 ≤ m₁) (hQ0 : n * m₁ ≤ Qc) :
    5 * n ^ 2 * m₁ ≤ gammaCorr n Qc := by
  have hnm : 1 ≤ n * m₁ := by nlinarith
  have h := (gammaCorr_bounds hn (hnm.trans hQ0)).1
  have h2 : n * (n * m₁) ≤ n * Qc := mul_le_mul_of_nonneg_left hQ0 (by linarith)
  nlinarith

/-- **The counter of [dCMM] with a corrected number of batches.**  For every `γ` with
`0 ≤ γ ≤ γ_corr + 1` (so for `γ_corr` itself and for `⌈γ_corr⌉`), the quoted cost `β γ n m₁²`
of one core run, times the number of core runs, is at most `13770 · cntCorr ω n m₁ ε δ`, for
`ω, n ≥ 1`, `m₁ ≥ 2`, `0 < ε ≤ 1`, `0 < δ ≤ 1/2` and `1 ≤ |Q| ≤ (n + 1) m₁`. -/
theorem counter_corrected_of_le {γ : ℝ} (hω : 1 ≤ ω) (hn : 1 ≤ n) (hm : 2 ≤ m₁)
    (hε0 : 0 < ε) (hε : ε ≤ 1) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (hQ1 : 1 ≤ Qc)
    (hQ : Qc ≤ (n + 1) * m₁) (hγ0 : 0 ≤ γ) (hγ : γ ≤ gammaCorr n Qc + 1) :
    beta ω n ε * γ * n * m₁ ^ 2 * runs δ ≤ 13770 * cntCorr ω n m₁ ε δ := by
  have hn0 : 0 < n := by linarith
  have hm0 : 0 < m₁ := by linarith
  obtain ⟨hβlo, hβhi⟩ := beta_bounds hω hn hε0 hε
  have hr := runs_le hδ0 hδ
  have hr0 := runs_nonneg hδ0 hδ
  have hG := gammaCorr_le_sizes hn hm0.le hQ1 hQ
  have hnm : 1 ≤ n ^ 2 * m₁ := by nlinarith
  have hγ' : γ ≤ 81 * (n ^ 2 * m₁) := by linarith
  have hP0 : 0 ≤ ω * n ^ (ω + 1) * ε⁻¹ ^ 2 := by positivity
  have hβ0 : 0 ≤ beta ω n ε := le_trans (by positivity) hβlo
  have h := mul4_le hβ0 hγ0 (by positivity : 0 ≤ n * m₁ ^ 2) hr0 hβhi hγ' le_rfl hr
  calc beta ω n ε * γ * n * m₁ ^ 2 * runs δ
      = beta ω n ε * γ * (n * m₁ ^ 2) * runs δ := by ring
    _ ≤ 17 * (ω * n ^ (ω + 1) * ε⁻¹ ^ 2) * (81 * (n ^ 2 * m₁)) * (n * m₁ ^ 2)
          * (10 * Real.log (1 / δ)) := h
    _ = 13770 * cntCorr ω n m₁ ε δ := by
        unfold cntCorr
        ring

lemma gammaCorr_nonneg (hn : 1 ≤ n) (hQ : 1 ≤ Qc) : 0 ≤ gammaCorr n Qc := by
  have h := (gammaCorr_bounds hn hQ).1
  have : 0 ≤ n * Qc := mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- **The counter of [dCMM], corrected `γ`** (the counterpart of `counter_published` for the
right column of the table): `β · γ_corr · n m₁² · runs ≤ 13770 · cntCorr ω n m₁ ε δ`. -/
theorem counter_corrected (hω : 1 ≤ ω) (hn : 1 ≤ n) (hm : 2 ≤ m₁)
    (hε0 : 0 < ε) (hε : ε ≤ 1) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (hQ1 : 1 ≤ Qc)
    (hQ : Qc ≤ (n + 1) * m₁) :
    beta ω n ε * gammaCorr n Qc * n * m₁ ^ 2 * runs δ ≤ 13770 * cntCorr ω n m₁ ε δ :=
  counter_corrected_of_le hω hn hm hε0 hε hδ0 hδ hQ1 hQ (gammaCorr_nonneg hn hQ1)
    (by linarith)

/-- The same with the integer number of batches `⌈γ_corr⌉`. -/
theorem counter_corrected_ceil (hω : 1 ≤ ω) (hn : 1 ≤ n) (hm : 2 ≤ m₁)
    (hε0 : 0 < ε) (hε : ε ≤ 1) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (hQ1 : 1 ≤ Qc)
    (hQ : Qc ≤ (n + 1) * m₁) :
    beta ω n ε * ((⌈gammaCorr n Qc⌉ : ℤ) : ℝ) * n * m₁ ^ 2 * runs δ
      ≤ 13770 * cntCorr ω n m₁ ε δ :=
  counter_corrected_of_le hω hn hm hε0 hε hδ0 hδ hQ1 hQ
    ((gammaCorr_nonneg hn hQ1).trans (Int.le_ceil _)) (Int.ceil_lt_add_one _).le

/-- The matching lower bound when the levels are full (`|Q| ≥ n m₁`):
`320 · cntCorr ω n m₁ ε δ ≤ β · γ_corr · n m₁² · runs`.  So `cntCorr` is what the quoted
primitives give with the corrected number of batches, up to a constant. -/
theorem counter_corrected_ge (hω : 1 ≤ ω) (hn : 1 ≤ n) (hm : 2 ≤ m₁)
    (hε0 : 0 < ε) (hε : ε ≤ 1) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (hQ0 : n * m₁ ≤ Qc) :
    320 * cntCorr ω n m₁ ε δ ≤ beta ω n ε * gammaCorr n Qc * n * m₁ ^ 2 * runs δ := by
  have hn0 : 0 < n := by linarith
  have hm0 : 0 < m₁ := by linarith
  obtain ⟨hβlo, -⟩ := beta_bounds hω hn hε0 hε
  have hr := runs_ge δ
  have hD := D_pos hδ0 hδ
  have hG := gammaCorr_ge_sizes hn (by linarith : (1 : ℝ) ≤ m₁) hQ0
  have h := mul4_le (by positivity : 0 ≤ 8 * (ω * n ^ (ω + 1) * ε⁻¹ ^ 2))
    (by positivity : 0 ≤ 5 * n ^ 2 * m₁) (by positivity : 0 ≤ n * m₁ ^ 2)
    (by linarith : 0 ≤ 8 * Real.log (1 / δ)) hβlo hG le_rfl hr
  calc 320 * cntCorr ω n m₁ ε δ
      = 8 * (ω * n ^ (ω + 1) * ε⁻¹ ^ 2) * (5 * n ^ 2 * m₁) * (n * m₁ ^ 2)
          * (8 * Real.log (1 / δ)) := by
        unfold cntCorr
        ring
    _ ≤ beta ω n ε * gammaCorr n Qc * (n * m₁ ^ 2) * runs δ := h
    _ = beta ω n ε * gammaCorr n Qc * n * m₁ ^ 2 * runs δ := by ring

end Corrected

/-! ## The baseline `β` with the factorization bound (c) -/

/-- The number of samples per state of [dCMM] when the factorization bound `ω n^ω` in it is
replaced by `(n/ω + 1)^(ω-1)`: `⌈8 (n/ω + 1)^(ω-1) n (1+ε) ε⁻²⌉`. -/
def betaC (ω : ℕ) (n ε : ℝ) : ℝ := ((⌈8 * Kc ω n * n * (1 + ε) * ε⁻¹ ^ 2⌉ : ℤ) : ℝ)

/-- The quoted `β = ⌈8 ω n^(ω+1) (1+ε) ε⁻²⌉` is `⌈8 K n (1+ε) ε⁻²⌉` with `K = ω n^ω`. -/
theorem beta_eq_ceil_Kb (ω : ℕ) (n ε : ℝ) :
    beta ω n ε = ((⌈8 * Kb ω n * n * (1 + ε) * ε⁻¹ ^ 2⌉ : ℤ) : ℝ) := by
  unfold beta Kb
  rw [show 8 * (ω : ℝ) * n ^ (ω + 1) * (1 + ε) * ε⁻¹ ^ 2
    = 8 * ((ω : ℝ) * n ^ ω) * n * (1 + ε) * ε⁻¹ ^ 2 by ring]

/-- **The bound (c) lowers the `β` of [dCMM] by the same factor**: for `n ≥ ω ≥ 1` and
`0 < ε ≤ 1`, `(ω^ω n / 2^ω) · β_c ≤ β ≤ 2 ω^ω n · β_c`. -/
theorem beta_betaC_bounds {ω : ℕ} {n ε : ℝ} (hω : 1 ≤ ω) (hnω : (ω : ℝ) ≤ n) (hε0 : 0 < ε)
    (hε : ε ≤ 1) :
    (ω : ℝ) ^ ω * n / 2 ^ ω * betaC ω n ε ≤ beta ω n ε
      ∧ beta ω n ε ≤ 2 * (ω : ℝ) ^ ω * n * betaC ω n ε := by
  have hω1 : (1 : ℝ) ≤ ω := by exact_mod_cast hω
  have hn1 : 1 ≤ n := by linarith
  have hn0 : 0 < n := by linarith
  have hεinv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).2 hε
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = (1 + ε) * ε⁻¹ ^ 2 := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := by
    have h2 : (1 : ℝ) ≤ ε⁻¹ ^ 2 := one_le_pow₀ hεinv
    rw [hE]
    nlinarith
  have hKc1 := one_le_Kc ω hn0.le
  have hKb1 : 1 ≤ Kb ω n := by
    have h : (1 : ℝ) ≤ n ^ ω := one_le_pow₀ hn1
    unfold Kb
    nlinarith
  have hxc : 8 * Kc ω n * n * (1 + ε) * ε⁻¹ ^ 2 = 8 * (Kc ω n * n * E) := by
    rw [hE]
    ring
  have hxb : 8 * ω * n ^ (ω + 1) * (1 + ε) * ε⁻¹ ^ 2 = 8 * (Kb ω n * n * E) := by
    rw [hE]
    unfold Kb
    ring
  have hc_lo : 8 * Kc ω n * n * (1 + ε) * ε⁻¹ ^ 2 ≤ betaC ω n ε := Int.le_ceil _
  have hc_hi : betaC ω n ε < 8 * Kc ω n * n * (1 + ε) * ε⁻¹ ^ 2 + 1 := Int.ceil_lt_add_one _
  have hb_lo : 8 * ω * n ^ (ω + 1) * (1 + ε) * ε⁻¹ ^ 2 ≤ beta ω n ε := Int.le_ceil _
  have hb_hi : beta ω n ε < 8 * ω * n ^ (ω + 1) * (1 + ε) * ε⁻¹ ^ 2 + 1 :=
    Int.ceil_lt_add_one _
  rw [hxc] at hc_lo hc_hi
  rw [hxb] at hb_lo hb_hi
  have hyc : 1 ≤ Kc ω n * n * E :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hKc1 hn1) hE1
  have hyb : 1 ≤ Kb ω n * n * E :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hKb1 hn1) hE1
  have hF := Kb_ge_mul_Kc hω hnω
  have hG := Kb_le_mul_Kc hω hn0.le
  have h2ω : (2 : ℝ) ^ ω = 2 ^ (ω - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hω]
  constructor
  · have hF0 : 0 ≤ (ω : ℝ) ^ ω * n / 2 ^ ω := by positivity
    have h1 : betaC ω n ε ≤ 16 * (Kc ω n * n * E) := by linarith
    have h2 : (ω : ℝ) ^ ω * n / 2 ^ ω * (16 * (Kc ω n * n * E))
        = 8 * ((ω : ℝ) ^ ω * n / 2 ^ (ω - 1) * Kc ω n * n * E) := by
      rw [h2ω]
      field_simp
      ring
    have h3 : (ω : ℝ) ^ ω * n / 2 ^ (ω - 1) * Kc ω n * n * E ≤ Kb ω n * n * E :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hF hn0.le) (by linarith)
    calc (ω : ℝ) ^ ω * n / 2 ^ ω * betaC ω n ε
        ≤ (ω : ℝ) ^ ω * n / 2 ^ ω * (16 * (Kc ω n * n * E)) :=
          mul_le_mul_of_nonneg_left h1 hF0
      _ = 8 * ((ω : ℝ) ^ ω * n / 2 ^ (ω - 1) * Kc ω n * n * E) := h2
      _ ≤ 8 * (Kb ω n * n * E) := by linarith
      _ ≤ beta ω n ε := hb_lo
  · have h1 : beta ω n ε ≤ 16 * (Kb ω n * n * E) := by linarith
    have h3 : Kb ω n * n * E ≤ (ω : ℝ) ^ ω * n * Kc ω n * n * E :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hG hn0.le) (by linarith)
    have hc0 : 0 ≤ 2 * (ω : ℝ) ^ ω * n := by positivity
    calc beta ω n ε ≤ 16 * (Kb ω n * n * E) := h1
      _ ≤ 16 * ((ω : ℝ) ^ ω * n * Kc ω n * n * E) := by linarith
      _ = 2 * (ω : ℝ) ^ ω * n * (8 * (Kc ω n * n * E)) := by ring
      _ ≤ 2 * (ω : ℝ) ^ ω * n * betaC ω n ε := mul_le_mul_of_nonneg_left hc_lo hc0

/-! ## Constant `δ`: the four entries for the baseline sampler -/

/-- The factor `(1 + D) D`, `D = ln(1/δ)`, through which the bounds for the baseline sampler
depend on `δ` once `n + D ≤ (1 + D) n` is used. -/
def dfac (δ : ℝ) : ℝ := (1 + Real.log (1 / δ)) * Real.log (1 / δ)

section ConstDelta

variable {ω n σ m : ℕ} {δ : ℝ}

/-- `(n + D) D ≤ (1 + D) D · n` for `n ≥ 1`. -/
lemma add_D_mul_D_le (hn : 1 ≤ n) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    ((n : ℝ) + Real.log (1 / δ)) * Real.log (1 / δ) ≤ dfac δ * n := by
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hD := D_pos hδ0 hδ
  unfold dfac
  nlinarith [mul_nonneg (mul_nonneg hD.le hD.le) (sub_nonneg.2 hnr)]

lemma const_step (hn : 1 ≤ n) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) {X : ℝ} (hX : 0 ≤ X) :
    X * (((n : ℝ) + Real.log (1 / δ)) * Real.log (1 / δ)) ≤ dfac δ * (X * n) := by
  have h := mul_le_mul_of_nonneg_left (add_D_mul_D_le hn hδ0 hδ) hX
  calc X * (((n : ℝ) + Real.log (1 / δ)) * Real.log (1 / δ)) ≤ X * (dfac δ * n) := h
    _ = dfac δ * (X * n) := by ring

/-- **Baseline sampler, `m₁ = m`, published `γ`, constant `δ`**: `Õ(n^(ω+6) m²)`, explicitly
`calls · cnt ω n m ε' δ' ≤ 6912 (1 + σ) (1 + D) D · ω n^(ω+6) m² ln(n m)`. -/
theorem sampler_published_const (ω σ : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 / 2) :
    calls n σ δ * cnt ω n m (epsS n) (deltaS n δ)
      ≤ 6912 * (1 + σ) * dfac δ
        * (ω * (n : ℝ) ^ (ω + 6) * (m : ℝ) ^ 2 * Real.log ((n : ℝ) * m)) := by
  refine (sampler_published ω σ hn hm hδ0 hδ).trans ?_
  have hH := H_nonneg hn hm
  have hX : (0 : ℝ) ≤ 6912 * (1 + σ)
      * (ω * (n : ℝ) ^ (ω + 5) * (m : ℝ) ^ 2 * Real.log ((n : ℝ) * m)) :=
    mul_nonneg (by positivity) (mul_nonneg (by positivity) hH)
  refine le_trans (le_of_eq ?_) ((const_step hn hδ0 hδ hX).trans (le_of_eq ?_)) <;> ring

/-- **Baseline sampler, `m₁ = m V`, published `γ`, constant `δ`**: `Õ(n^(3ω+6) m²)`, for
`1 ≤ ω ≤ σ` and `m ≥ 2`. -/
theorem sampler_published_validator_const (hω : 1 ≤ ω) (hωσ : ω ≤ σ) (hn : 1 ≤ n)
    (hm : 2 ≤ m) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    calls n σ δ * cnt ω n ((m : ℝ) * V ω n σ) (epsS n) (deltaS n δ)
      ≤ 6912 * (1 + σ) * (1 + 7 * σ) * (σ : ℝ) ^ 2 * ((2 : ℝ) ^ σ) ^ 2 * dfac δ
        * ((ω : ℝ) ^ 3 * (n : ℝ) ^ (3 * ω + 6) * (m : ℝ) ^ 2 * Real.log ((n : ℝ) * m)) := by
  refine (sampler_published_validator hω hωσ hn hm hδ0 hδ).trans ?_
  have hH := H_nonneg hn (le_trans (by norm_num) hm)
  have hX : (0 : ℝ) ≤ 6912 * (1 + σ) * (1 + 7 * σ) * (σ : ℝ) ^ 2 * ((2 : ℝ) ^ σ) ^ 2
      * ((ω : ℝ) ^ 3 * (n : ℝ) ^ (3 * ω + 5) * (m : ℝ) ^ 2 * Real.log ((n : ℝ) * m)) :=
    mul_nonneg (by positivity) (mul_nonneg (by positivity) hH)
  refine le_trans (le_of_eq ?_) ((const_step hn hδ0 hδ hX).trans (le_of_eq ?_)) <;> ring

/-- **Baseline sampler, `m₁ = m`, corrected `γ`, constant `δ`**: `O(n^(ω+8) m³)`. -/
theorem sampler_corrected_const (ω σ m : ℕ) (hn : 1 ≤ n) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    calls n σ δ * cntCorr ω n m (epsS n) (deltaS n δ)
      ≤ 6912 * (1 + σ) * dfac δ * (ω * (n : ℝ) ^ (ω + 8) * (m : ℝ) ^ 3) := by
  refine (sampler_corrected ω σ m hn hδ0 hδ).trans ?_
  have hX : (0 : ℝ) ≤ 6912 * (1 + σ) * (ω * (n : ℝ) ^ (ω + 7) * (m : ℝ) ^ 3) := by positivity
  refine le_trans (le_of_eq ?_) ((const_step hn hδ0 hδ hX).trans (le_of_eq ?_)) <;> ring

/-- **Baseline sampler, `m₁ = m V`, corrected `γ`, constant `δ`**: `O(n^(4ω+8) m³)`. -/
theorem sampler_corrected_validator_const (ω σ m : ℕ) (hn : 1 ≤ n) (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 / 2) :
    calls n σ δ * cntCorr ω n ((m : ℝ) * V ω n σ) (epsS n) (deltaS n δ)
      ≤ 6912 * (1 + σ) * (σ : ℝ) ^ 3 * ((2 : ℝ) ^ σ) ^ 3 * dfac δ
        * ((ω : ℝ) ^ 4 * (n : ℝ) ^ (4 * ω + 8) * (m : ℝ) ^ 3) := by
  refine (sampler_corrected_validator ω σ m hn hδ0 hδ).trans ?_
  have hX : (0 : ℝ) ≤ 6912 * (1 + σ) * (σ : ℝ) ^ 3 * ((2 : ℝ) ^ σ) ^ 3
      * ((ω : ℝ) ^ 4 * (n : ℝ) ^ (4 * ω + 7) * (m : ℝ) ^ 3) := by positivity
  refine le_trans (le_of_eq ?_) ((const_step hn hδ0 hδ hX).trans (le_of_eq ?_)) <;> ring

end ConstDelta

/-! ## Constant `δ`: the bounds of this paper with `K ≤ (n/ω + 1)^(ω-1)` -/

/-- The bound of `LNFA.adaptive_pipeline_queries_le_sizes` (`CostSizes.lean`) for the number of
membership queries of `Sample` for the first sample, restated as a real expression:
`207360 K n³ m² σ ln((n+1) m) D + 1072 K n² m² σ D²`, with `σ = |Σ|` and `D = ln(1/δ)`. -/
def sampleFirst (K n m σ δ : ℝ) : ℝ :=
  207360 * K * n ^ 3 * m ^ 2 * σ * Real.log ((n + 1) * m) * Real.log (1 / δ)
    + 1072 * K * n ^ 2 * m ^ 2 * σ * Real.log (1 / δ) ^ 2

/-- The bound of `LNFA.sampling_queries_le_sizes` (`CostSizes.lean`) for each further sample,
restated: `1072 K n² m² σ D²`. -/
def sampleFurther (K n m σ δ : ℝ) : ℝ := 1072 * K * n ^ 2 * m ^ 2 * σ * Real.log (1 / δ) ^ 2

section ThisPaper

variable {ω : ℕ} {K n m σ δ : ℝ}

/-- **Each further sample, with (c)**: for `K ≤ (n/ω + 1)^(ω-1)`, `ω, n ≥ 1`,
`1072 K n² m² σ D² ≤ 1072 D² σ · 2^(ω-1) n^(ω+1) m²`. -/
theorem sampleFurther_le (hω : 1 ≤ ω) (hn : 1 ≤ n) (hσ : 0 ≤ σ) (hK : K ≤ Kc ω n) :
    sampleFurther K n m σ δ
      ≤ 1072 * Real.log (1 / δ) ^ 2 * σ * (2 ^ (ω - 1) * n ^ (ω + 1) * m ^ 2) := by
  have hn0 : 0 < n := by linarith
  have hK' : K ≤ 2 ^ (ω - 1) * n ^ (ω - 1) := hK.trans (Kc_le hω hn)
  have e2 : n ^ (ω - 1) * n ^ 2 = n ^ (ω + 1) := pow_pred_mul_pow n hω 1
  have hc : 0 ≤ 1072 * n ^ 2 * m ^ 2 * σ * Real.log (1 / δ) ^ 2 := by positivity
  have h := mul_le_mul_of_nonneg_right hK' hc
  unfold sampleFurther
  calc 1072 * K * n ^ 2 * m ^ 2 * σ * Real.log (1 / δ) ^ 2
      = K * (1072 * n ^ 2 * m ^ 2 * σ * Real.log (1 / δ) ^ 2) := by ring
    _ ≤ 2 ^ (ω - 1) * n ^ (ω - 1) * (1072 * n ^ 2 * m ^ 2 * σ * Real.log (1 / δ) ^ 2) := h
    _ = 1072 * Real.log (1 / δ) ^ 2 * σ * (2 ^ (ω - 1) * (n ^ (ω - 1) * n ^ 2) * m ^ 2) := by
        ring
    _ = 1072 * Real.log (1 / δ) ^ 2 * σ * (2 ^ (ω - 1) * n ^ (ω + 1) * m ^ 2) := by rw [e2]

/-- **The first sample, with (c)**: for `K ≤ (n/ω + 1)^(ω-1)`, `ω, n ≥ 1`, `m ≥ 2`, `σ ≥ 0`
and `0 < δ ≤ 1`,
`sampleFirst ≤ (414720 D + 1608 D²) σ · 2^(ω-1) n^(ω+2) m² ln(n m)`. -/
theorem sampleFirst_le (hω : 1 ≤ ω) (hn : 1 ≤ n) (hm : 2 ≤ m) (hσ : 0 ≤ σ)
    (hK : K ≤ Kc ω n) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    sampleFirst K n m σ δ
      ≤ (414720 * Real.log (1 / δ) + 1608 * Real.log (1 / δ) ^ 2) * σ
        * (2 ^ (ω - 1) * n ^ (ω + 2) * m ^ 2 * Real.log (n * m)) := by
  have hn0 : 0 < n := by linarith
  have hm0 : 0 < m := by linarith
  have hnm : 2 ≤ n * m := by nlinarith
  have hl2 := two_thirds_le_log_two
  have hH : Real.log 2 ≤ Real.log (n * m) := Real.log_le_log (by norm_num) hnm
  have hH0 : 0 ≤ Real.log (n * m) := by linarith
  have hD0 : 0 ≤ Real.log (1 / δ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  have hL := log_succ_mul_le hn hm
  have hL0 : 0 ≤ Real.log ((n + 1) * m) := Real.log_nonneg (by nlinarith)
  have hK' : K ≤ 2 ^ (ω - 1) * n ^ (ω - 1) := hK.trans (Kc_le hω hn)
  have hK2 : (0 : ℝ) ≤ 2 ^ (ω - 1) * n ^ (ω - 1) := by positivity
  have e3 : n ^ (ω - 1) * n ^ 3 = n ^ (ω + 2) := pow_pred_mul_pow n hω 2
  have e2 : n ^ (ω - 1) * n ^ 2 = n ^ (ω + 1) := pow_pred_mul_pow n hω 1
  have e1 : n ^ (ω + 2) = n ^ (ω + 1) * n := pow_succ n (ω + 1)
  -- first term
  have t1 : K * Real.log ((n + 1) * m) ≤ 2 ^ (ω - 1) * n ^ (ω - 1) * (2 * Real.log (n * m)) :=
    mul_le_mul hK' hL hL0 hK2
  have c1 : 0 ≤ 207360 * n ^ 3 * m ^ 2 * σ * Real.log (1 / δ) := by positivity
  have T1 : 207360 * K * n ^ 3 * m ^ 2 * σ * Real.log ((n + 1) * m) * Real.log (1 / δ)
      ≤ 414720 * Real.log (1 / δ) * σ
        * (2 ^ (ω - 1) * n ^ (ω + 2) * m ^ 2 * Real.log (n * m)) := by
    have h := mul_le_mul_of_nonneg_right t1 c1
    calc 207360 * K * n ^ 3 * m ^ 2 * σ * Real.log ((n + 1) * m) * Real.log (1 / δ)
        = K * Real.log ((n + 1) * m) * (207360 * n ^ 3 * m ^ 2 * σ * Real.log (1 / δ)) := by
          ring
      _ ≤ 2 ^ (ω - 1) * n ^ (ω - 1) * (2 * Real.log (n * m))
            * (207360 * n ^ 3 * m ^ 2 * σ * Real.log (1 / δ)) := h
      _ = 414720 * Real.log (1 / δ) * σ
            * (2 ^ (ω - 1) * (n ^ (ω - 1) * n ^ 3) * m ^ 2 * Real.log (n * m)) := by ring
      _ = 414720 * Real.log (1 / δ) * σ
            * (2 ^ (ω - 1) * n ^ (ω + 2) * m ^ 2 * Real.log (n * m)) := by rw [e3]
  -- second term
  have c2 : 0 ≤ 1072 * n ^ 2 * m ^ 2 * σ * Real.log (1 / δ) ^ 2 := by positivity
  have hpow : n ^ (ω + 1) ≤ n ^ (ω + 2) * (3 / 2 * Real.log (n * m)) := by
    have hp : 0 ≤ n ^ (ω + 1) := by positivity
    have h1 : n ^ (ω + 1) * 1 ≤ n ^ (ω + 1) * n := mul_le_mul_of_nonneg_left hn hp
    have h2 : n ^ (ω + 2) * 1 ≤ n ^ (ω + 2) * (3 / 2 * Real.log (n * m)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [← e1] at h1
    linarith
  have T2 : 1072 * K * n ^ 2 * m ^ 2 * σ * Real.log (1 / δ) ^ 2
      ≤ 1608 * Real.log (1 / δ) ^ 2 * σ
        * (2 ^ (ω - 1) * n ^ (ω + 2) * m ^ 2 * Real.log (n * m)) := by
    have h := mul_le_mul_of_nonneg_right hK' c2
    have c3 : 0 ≤ 1072 * Real.log (1 / δ) ^ 2 * σ * 2 ^ (ω - 1) * m ^ 2 := by positivity
    have h' := mul_le_mul_of_nonneg_left hpow c3
    calc 1072 * K * n ^ 2 * m ^ 2 * σ * Real.log (1 / δ) ^ 2
        = K * (1072 * n ^ 2 * m ^ 2 * σ * Real.log (1 / δ) ^ 2) := by ring
      _ ≤ 2 ^ (ω - 1) * n ^ (ω - 1) * (1072 * n ^ 2 * m ^ 2 * σ * Real.log (1 / δ) ^ 2) := h
      _ = 1072 * Real.log (1 / δ) ^ 2 * σ * 2 ^ (ω - 1) * m ^ 2 * (n ^ (ω - 1) * n ^ 2) := by
          ring
      _ = 1072 * Real.log (1 / δ) ^ 2 * σ * 2 ^ (ω - 1) * m ^ 2 * n ^ (ω + 1) := by rw [e2]
      _ ≤ 1072 * Real.log (1 / δ) ^ 2 * σ * 2 ^ (ω - 1) * m ^ 2
            * (n ^ (ω + 2) * (3 / 2 * Real.log (n * m))) := h'
      _ = 1608 * Real.log (1 / δ) ^ 2 * σ
            * (2 ^ (ω - 1) * n ^ (ω + 2) * m ^ 2 * Real.log (n * m)) := by ring
  unfold sampleFirst
  linarith

end ThisPaper

/-! ## The counters: `Count` against the bounds for the counter of [dCMM] -/

/-- The table row "`Count` (`ε ≤ 1/2`)", which includes budgets and medians:
`K n³ m² ε⁻² ln(n m) ln(1/δ)`. -/
def countBound (K n m ε δ : ℝ) : ℝ :=
  K * n ^ 3 * m ^ 2 * ε⁻¹ ^ 2 * Real.log (n * m) * Real.log (1 / δ)

/-- The same expression for a single generation pass instead of one pass per level:
`K n² m² ε⁻² ln(n m) ln(1/δ)`. -/
def countSingle (K n m ε δ : ℝ) : ℝ :=
  K * n ^ 2 * m ^ 2 * ε⁻¹ ^ 2 * Real.log (n * m) * Real.log (1 / δ)

section Counters

variable {ω : ℕ} {K n m ε δ : ℝ}

/-- **Fresh randomness costs `Count` a factor `n` over a single pass.** -/
theorem countBound_eq_mul_single (K n m ε δ : ℝ) :
    countBound K n m ε δ = n * countSingle K n m ε δ := by
  unfold countBound countSingle
  ring

/-- With the factorization bound (b), `K = ω n^ω`, the bound for `Count` is `n` times the
published bound for the counter of [dCMM]: it matches the published bound only because of
(c). -/
theorem countBound_Kb (ω : ℕ) (n m ε δ : ℝ) :
    countBound (Kb ω n) n m ε δ = n * cnt ω n m ε δ := by
  unfold countBound cnt Kb
  ring

/-- `cnt = ω n^(ω-1) · n³ m² ε⁻² ln(n m) ln(1/δ)`. -/
lemma cnt_eq_pred (hω : 1 ≤ ω) (n m ε δ : ℝ) :
    cnt ω n m ε δ
      = ω * n ^ (ω - 1) * (n ^ 3 * m ^ 2 * ε⁻¹ ^ 2 * Real.log (n * m) * Real.log (1 / δ)) := by
  have e3 : n ^ (ω - 1) * n ^ 3 = n ^ (ω + 2) := pow_pred_mul_pow n hω 2
  unfold cnt
  rw [← e3]
  ring

/-- **`Count` matches the published bound for fixed `ω`** (upper bound): for
`K ≤ (n/ω + 1)^(ω-1)`, `ω, n, m ≥ 1` and `0 < δ ≤ 1`,
`countBound ≤ (2^(ω-1) / ω) · cnt ω n m ε δ`. -/
theorem countBound_le_cnt (hω : 1 ≤ ω) (hn : 1 ≤ n) (hm : 1 ≤ m) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hK : K ≤ Kc ω n) :
    countBound K n m ε δ ≤ 2 ^ (ω - 1) / ω * cnt ω n m ε δ := by
  have hω0 : (0 : ℝ) < ω := by exact_mod_cast hω
  have hn0 : 0 < n := by linarith
  have hH0 : 0 ≤ Real.log (n * m) := Real.log_nonneg (by nlinarith)
  have hD0 : 0 ≤ Real.log (1 / δ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  have hK' : K ≤ 2 ^ (ω - 1) * n ^ (ω - 1) := hK.trans (Kc_le hω hn)
  have hc : 0 ≤ n ^ 3 * m ^ 2 * ε⁻¹ ^ 2 * Real.log (n * m) * Real.log (1 / δ) :=
    mul_nonneg (mul_nonneg (by positivity) hH0) hD0
  have h := mul_le_mul_of_nonneg_right hK' hc
  rw [cnt_eq_pred hω]
  unfold countBound
  calc K * n ^ 3 * m ^ 2 * ε⁻¹ ^ 2 * Real.log (n * m) * Real.log (1 / δ)
      = K * (n ^ 3 * m ^ 2 * ε⁻¹ ^ 2 * Real.log (n * m) * Real.log (1 / δ)) := by ring
    _ ≤ 2 ^ (ω - 1) * n ^ (ω - 1)
          * (n ^ 3 * m ^ 2 * ε⁻¹ ^ 2 * Real.log (n * m) * Real.log (1 / δ)) := h
    _ = 2 ^ (ω - 1) / ω * (ω * n ^ (ω - 1)
          * (n ^ 3 * m ^ 2 * ε⁻¹ ^ 2 * Real.log (n * m) * Real.log (1 / δ))) := by
        field_simp

/-- **`Count` matches the published bound for fixed `ω`** (lower bound): for
`K ≥ (n/ω)^(ω-1)`, `cnt ω n m ε δ ≤ ω^ω · countBound`. -/
theorem cnt_le_countBound (hω : 1 ≤ ω) (hn : 1 ≤ n) (hm : 1 ≤ m) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hK : (n / ω) ^ (ω - 1) ≤ K) :
    cnt ω n m ε δ ≤ (ω : ℝ) ^ ω * countBound K n m ε δ := by
  have hω0 : (0 : ℝ) < ω := by exact_mod_cast hω
  have hn0 : 0 < n := by linarith
  have hH0 : 0 ≤ Real.log (n * m) := Real.log_nonneg (by nlinarith)
  have hD0 : 0 ≤ Real.log (1 / δ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  have hc : 0 ≤ (ω : ℝ) ^ ω
      * (n ^ 3 * m ^ 2 * ε⁻¹ ^ 2 * Real.log (n * m) * Real.log (1 / δ)) :=
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity) hH0) hD0)
  have h := mul_le_mul_of_nonneg_right hK hc
  have eω : (ω : ℝ) ^ ω = ω ^ (ω - 1) * ω := by rw [← pow_succ, Nat.sub_add_cancel hω]
  have e : (n / ω) ^ (ω - 1) * (ω : ℝ) ^ ω = ω * n ^ (ω - 1) := by
    rw [eω, ← mul_assoc, div_pow_mul_pow n hω0.ne']
    ring
  rw [cnt_eq_pred hω]
  unfold countBound
  calc ω * n ^ (ω - 1) * (n ^ 3 * m ^ 2 * ε⁻¹ ^ 2 * Real.log (n * m) * Real.log (1 / δ))
      = (n / ω) ^ (ω - 1) * ((ω : ℝ) ^ ω
          * (n ^ 3 * m ^ 2 * ε⁻¹ ^ 2 * Real.log (n * m) * Real.log (1 / δ))) := by
        rw [← e]
        ring
    _ ≤ K * ((ω : ℝ) ^ ω
          * (n ^ 3 * m ^ 2 * ε⁻¹ ^ 2 * Real.log (n * m) * Real.log (1 / δ))) := h
    _ = (ω : ℝ) ^ ω
          * (K * n ^ 3 * m ^ 2 * ε⁻¹ ^ 2 * Real.log (n * m) * Real.log (1 / δ)) := by ring

/-- The published bound is the corrected bound times `ln(n m) / (n² m)`. -/
theorem cnt_eq_mul_cntCorr (ω : ℕ) {n m : ℝ} (ε δ : ℝ) (hn : n ≠ 0) (hm : m ≠ 0) :
    cnt ω n m ε δ = Real.log (n * m) / (n ^ 2 * m) * cntCorr ω n m ε δ := by
  have hnm : n ^ 2 * m ≠ 0 := mul_ne_zero (pow_ne_zero 2 hn) hm
  have e : Real.log (n * m) / (n ^ 2 * m) * (n ^ 2 * m) = Real.log (n * m) :=
    div_mul_cancel₀ _ hnm
  unfold cnt cntCorr
  linear_combination (-(ω * n ^ (ω + 2) * m ^ 2 * ε⁻¹ ^ 2 * Real.log (1 / δ))) * e

/-- **`Count` is smaller than the corrected bound by a factor of about `n² m / ln(n m)`**:
for `K ≤ (n/ω + 1)^(ω-1)`, `ω, n, m ≥ 1` and `0 < δ ≤ 1`,
`countBound ≤ (2^(ω-1) / ω) · (ln(n m) / (n² m)) · cntCorr ω n m ε δ`. -/
theorem countBound_le_cntCorr (hω : 1 ≤ ω) (hn : 1 ≤ n) (hm : 1 ≤ m) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hK : K ≤ Kc ω n) :
    countBound K n m ε δ
      ≤ 2 ^ (ω - 1) / ω * (Real.log (n * m) / (n ^ 2 * m)) * cntCorr ω n m ε δ := by
  have h := countBound_le_cnt (ε := ε) hω hn hm hδ0 hδ1 hK
  rw [cnt_eq_mul_cntCorr ω ε δ (by linarith : n ≠ 0) (by linarith : m ≠ 0)] at h
  linarith

/-- The factor `n² m / ln(n m)` is attained up to the constant `ω^ω`: for `K ≥ (n/ω)^(ω-1)`,
`(ln(n m) / (n² m)) · cntCorr ω n m ε δ ≤ ω^ω · countBound`. -/
theorem cntCorr_le_countBound (hω : 1 ≤ ω) (hn : 1 ≤ n) (hm : 1 ≤ m) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hK : (n / ω) ^ (ω - 1) ≤ K) :
    Real.log (n * m) / (n ^ 2 * m) * cntCorr ω n m ε δ
      ≤ (ω : ℝ) ^ ω * countBound K n m ε δ := by
  have h := cnt_le_countBound (ε := ε) hω hn hm hδ0 hδ1 hK
  rw [cnt_eq_mul_cntCorr ω ε δ (by linarith : n ≠ 0) (by linarith : m ≠ 0)] at h
  exact h

end Counters

/-! ## The three improvements of the baseline sampler -/

/-- The confidence `δ'' = δ / (3 ⌈log₂(1/δ)⌉ (1 + n σ))` that a union bound over the calls
actually made allows (instead of `δ' = δ / (2^n · 3 ⌈log₂(1/δ)⌉)`). -/
def deltaU (n σ : ℕ) (δ : ℝ) : ℝ := δ / calls n σ δ

/-- The bound for the counter of [dCMM] with the published `γ`, written with the factorization
bound `K` and a bound `d` on the number of transitions leaving a state as parameters:
`K n² (m₁ d) ε⁻² ln(n m₁) ln(1/δ)`.  `cnt` is the instance `K = ω n^ω`, `d = m₁`
(`cnt_eq_cntGen`). -/
def cntGen (K n m₁ d ε δ : ℝ) : ℝ :=
  K * n ^ 2 * (m₁ * d) * ε⁻¹ ^ 2 * Real.log (n * m₁) * Real.log (1 / δ)

/-- `cnt` is `cntGen` with `K = ω n^ω` and `d = m₁`. -/
theorem cnt_eq_cntGen (ω : ℕ) (n m₁ ε δ : ℝ) :
    cnt ω n m₁ ε δ = cntGen (Kb ω n) n m₁ m₁ ε δ := by
  unfold cnt cntGen Kb
  ring

/-- **The improved baseline**: the entry "sampler, `m₁ = m V`, published `γ`" with the three
improvements: (i) `m₁² = m² V²` replaced by `m₁ · m σ = m² V σ` (a product state has at most
`m σ` outgoing transitions), (ii) the confidence `δ'` replaced by `δ'' = δ / calls`, (iii) the
factorization bound `ω n^ω` replaced by `(n/ω + 1)^(ω-1)`. -/
def samplerImp (ω n σ m : ℕ) (δ : ℝ) : ℝ :=
  calls n σ δ
    * cntGen (Kc ω n) n ((m : ℝ) * V ω n σ) ((m : ℝ) * σ) (epsS n) (deltaU n σ δ)

section Improved

variable {ω n σ m : ℕ} {δ : ℝ}

/-- `3 (1 + n σ) ≤ calls`, since `⌈log₂(1/δ)⌉ ≥ 1`. -/
lemma calls_ge_three (n σ : ℕ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    3 * (1 + (n : ℝ) * σ) ≤ calls n σ δ := by
  have hr := one_le_rounds hδ0 hδ
  have h1 : (0 : ℝ) ≤ 1 + (n : ℝ) * σ := by positivity
  unfold calls
  nlinarith [mul_nonneg (sub_nonneg.2 hr) h1]

lemma one_le_calls (n σ : ℕ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) : 1 ≤ calls n σ δ := by
  have h := calls_ge_three n σ hδ0 hδ
  have h1 : (0 : ℝ) ≤ (n : ℝ) * σ := by positivity
  linarith

/-- **Lower bound for the number of calls**: `3 σ n ln(1/δ) ≤ calls`. -/
theorem calls_ge (n σ : ℕ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    3 * σ * n * Real.log (1 / δ) ≤ calls n σ δ := by
  have hD := D_pos hδ0 hδ
  have hr : Real.log (1 / δ) ≤ rounds δ := by
    have h1 := div_le_rounds δ
    have h2 : Real.log (1 / δ) ≤ Real.log (1 / δ) / Real.log 2 := by
      rw [le_div_iff₀ log_two_pos']
      nlinarith [log_two_le_one]
    linarith
  have hnσ : (0 : ℝ) ≤ (n : ℝ) * σ := by positivity
  unfold calls
  nlinarith [mul_nonneg (sub_nonneg.2 hr) hnσ, mul_nonneg hD.le hnσ]

/-- `ln(1/δ'') = ln(calls) + ln(1/δ)`. -/
theorem log_inv_deltaU (n σ : ℕ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    Real.log (1 / deltaU n σ δ) = Real.log (calls n σ δ) + Real.log (1 / δ) := by
  have hc : 0 < calls n σ δ := lt_of_lt_of_le one_pos (one_le_calls n σ hδ0 hδ)
  unfold deltaU
  rw [one_div_div, Real.log_div hc.ne' hδ0.ne', one_div, Real.log_inv]
  ring

/-- `ln(1/δ) ≤ ln(1/δ'')`. -/
theorem log_inv_deltaU_ge (n σ : ℕ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    Real.log (1 / δ) ≤ Real.log (1 / deltaU n σ δ) := by
  have h : 0 ≤ Real.log (calls n σ δ) := Real.log_nonneg (one_le_calls n σ hδ0 hδ)
  rw [log_inv_deltaU n σ hδ0 hδ]
  linarith

/-- **Improvement (ii)**: `ln(1/δ'') ≤ ln n + 2 ln(1/δ) + σ + 2`, against
`ln(1/δ') ≥ (n + ln(1/δ)) / 2` (`log_inv_deltaS_ge`). -/
theorem log_inv_deltaU_le (hn : 1 ≤ n) (σ : ℕ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    Real.log (1 / deltaU n σ δ) ≤ Real.log n + 2 * Real.log (1 / δ) + σ + 2 := by
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hD := D_pos hδ0 hδ
  have hc : 0 < calls n σ δ := lt_of_lt_of_le one_pos (one_le_calls n σ hδ0 hδ)
  have h1 : Real.log (calls n σ δ) ≤ Real.log (9 * (1 + σ) * n * Real.log (1 / δ)) :=
    Real.log_le_log hc (calls_le hn σ hδ0 hδ)
  have h2 : Real.log (9 * (1 + (σ : ℝ)) * n * Real.log (1 / δ))
      = Real.log 9 + Real.log (1 + (σ : ℝ)) + Real.log n + Real.log (Real.log (1 / δ)) := by
    rw [Real.log_mul (by positivity) hD.ne', Real.log_mul (by positivity) hn0.ne',
      Real.log_mul (by norm_num) (by positivity)]
  have h9 : Real.log 9 ≤ 3 := by
    have h : Real.log 9 ≤ Real.log 16 := Real.log_le_log (by norm_num) (by norm_num)
    have h16 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      norm_num
    have := log_two_le_d4
    linarith
  have hσ : Real.log (1 + (σ : ℝ)) ≤ σ := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + σ)
    linarith
  have hlD : Real.log (Real.log (1 / δ)) ≤ Real.log (1 / δ) - 1 :=
    Real.log_le_sub_one_of_pos hD
  rw [log_inv_deltaU n σ hδ0 hδ]
  linarith

lemma one_le_V (hω : 1 ≤ ω) (hn : 1 ≤ n) (hσ : 1 ≤ σ) : 1 ≤ V ω n σ := by
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hωr : (1 : ℝ) ≤ ω := by exact_mod_cast hω
  have hσr : (1 : ℝ) ≤ σ := by exact_mod_cast hσ
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ω := one_le_pow₀ hnr
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ σ := one_le_pow₀ (by norm_num)
  unfold V
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hωr h1) hσr) h2

/-- `ln(n m) ≤ ln(n m V)`. -/
lemma log_le_log_mul_V (hω : 1 ≤ ω) (hn : 1 ≤ n) (hσ : 1 ≤ σ) (hm : 1 ≤ m) :
    Real.log ((n : ℝ) * m) ≤ Real.log ((n : ℝ) * ((m : ℝ) * V ω n σ)) := by
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hV := one_le_V hω hn hσ
  have h1 : (m : ℝ) ≤ (m : ℝ) * V ω n σ := le_mul_of_one_le_right (by linarith) hV
  exact Real.log_le_log (by nlinarith) (mul_le_mul_of_nonneg_left h1 (by linarith))

/-- The improved baseline as a product of the four factors that are bounded separately. -/
lemma samplerImp_eq (ω n σ m : ℕ) (δ : ℝ) :
    samplerImp ω n σ m δ
      = calls n σ δ * Kc ω n * Real.log ((n : ℝ) * ((m : ℝ) * V ω n σ))
          * Real.log (1 / deltaU n σ δ)
          * (256 * (n : ℝ) ^ 4 * (m : ℝ) ^ 2 * V ω n σ * σ) := by
  unfold samplerImp cntGen
  rw [epsS_inv_sq]
  ring

lemma samplerImp_nonneg (hω : 1 ≤ ω) (hn : 1 ≤ n) (hσ : 1 ≤ σ) (hm : 1 ≤ m) (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 / 2) : 0 ≤ samplerImp ω n σ m δ := by
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hD := D_pos hδ0 hδ
  have h1 := calls_nonneg n σ hδ0 hδ
  have h2 := (Kc_pos ω (by linarith : (0 : ℝ) ≤ n)).le
  have h3 : 0 ≤ Real.log ((n : ℝ) * ((m : ℝ) * V ω n σ)) :=
    (H_nonneg hn hm).trans (log_le_log_mul_V hω hn hσ hm)
  have h4 : 0 ≤ Real.log (1 / deltaU n σ δ) := hD.le.trans (log_inv_deltaU_ge n σ hδ0 hδ)
  have hV0 : 0 ≤ V ω n σ := (V_pos hω hn hσ).le
  rw [samplerImp_eq]
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) h4) (by positivity)

/-- **The improved baseline is `Õ(n^(2ω+4) m²)` for fixed `ω`, `σ`, `δ`**: for `1 ≤ ω ≤ σ`,
`n ≥ 1`, `m ≥ 2`, `0 < δ ≤ 1/2`,
`samplerImp ≤ 2304 (1+σ)(1+7σ) σ² 2^σ · ω 2^(ω-1) · D
  · n^(2ω+4) m² ln(n m) (ln n + 2 D + σ + 2)`. -/
theorem samplerImp_le (hω : 1 ≤ ω) (hωσ : ω ≤ σ) (hn : 1 ≤ n) (hm : 2 ≤ m) (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 / 2) :
    samplerImp ω n σ m δ
      ≤ 2304 * (1 + σ) * (1 + 7 * σ) * (σ : ℝ) ^ 2 * 2 ^ σ * (ω * 2 ^ (ω - 1))
          * Real.log (1 / δ)
        * ((n : ℝ) ^ (2 * ω + 4) * (m : ℝ) ^ 2 * Real.log ((n : ℝ) * m)
          * (Real.log n + 2 * Real.log (1 / δ) + σ + 2)) := by
  have hσ1 : 1 ≤ σ := hω.trans hωσ
  have hm1 : 1 ≤ m := le_trans (by norm_num) hm
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hD := D_pos hδ0 hδ
  have h1 := calls_le hn σ hδ0 hδ
  have h2 := Kc_le (n := (n : ℝ)) hω hnr
  have h3 := log_mul_V_le hω hωσ hn hm
  have h4 := log_inv_deltaU_le hn σ hδ0 hδ
  have h10 := calls_nonneg n σ hδ0 hδ
  have h20 := (Kc_pos ω hn0.le).le
  have h30 : 0 ≤ Real.log ((n : ℝ) * ((m : ℝ) * V ω n σ)) :=
    (H_nonneg hn hm1).trans (log_le_log_mul_V hω hn hσ1 hm1)
  have h40 : 0 ≤ Real.log (1 / deltaU n σ δ) := hD.le.trans (log_inv_deltaU_ge n σ hδ0 hδ)
  have hV0 : 0 ≤ V ω n σ := (V_pos hω hn hσ1).le
  have hc : (0 : ℝ) ≤ 256 * (n : ℝ) ^ 4 * (m : ℝ) ^ 2 * V ω n σ * σ := by positivity
  have h := mul_le_mul_of_nonneg_right (mul4_le h10 h20 h30 h40 h1 h2 h3 h4) hc
  have e1 : (n : ℝ) ^ (ω - 1) * n = (n : ℝ) ^ ω := by
    rw [← pow_succ, Nat.sub_add_cancel hω]
  rw [samplerImp_eq]
  refine h.trans (le_of_eq ?_)
  unfold V
  calc 9 * (1 + (σ : ℝ)) * n * Real.log (1 / δ) * (2 ^ (ω - 1) * (n : ℝ) ^ (ω - 1))
        * ((1 + 7 * σ) * Real.log ((n : ℝ) * m))
        * (Real.log n + 2 * Real.log (1 / δ) + σ + 2)
        * (256 * (n : ℝ) ^ 4 * (m : ℝ) ^ 2 * (ω * (n : ℝ) ^ ω * σ * 2 ^ σ) * σ)
      = 2304 * (1 + σ) * (1 + 7 * σ) * (σ : ℝ) ^ 2 * 2 ^ σ * (ω * 2 ^ (ω - 1))
          * Real.log (1 / δ)
        * (((n : ℝ) ^ (ω - 1) * n) * (n : ℝ) ^ ω * (n : ℝ) ^ 4 * (m : ℝ) ^ 2
          * Real.log ((n : ℝ) * m) * (Real.log n + 2 * Real.log (1 / δ) + σ + 2)) := by
        ring
    _ = 2304 * (1 + σ) * (1 + 7 * σ) * (σ : ℝ) ^ 2 * 2 ^ σ * (ω * 2 ^ (ω - 1))
          * Real.log (1 / δ)
        * ((n : ℝ) ^ (2 * ω + 4) * (m : ℝ) ^ 2 * Real.log ((n : ℝ) * m)
          * (Real.log n + 2 * Real.log (1 / δ) + σ + 2)) := by
        rw [e1]
        ring

/-- **Lower bound for the improved baseline**: for `1 ≤ ω ≤ σ`, `n, m ≥ 1`, `0 < δ ≤ 1/2`,
`768 σ D² · n^(2ω+4) m² ln(n m) ≤ ω^(ω-1) · samplerImp`. -/
theorem samplerImp_ge (hω : 1 ≤ ω) (hωσ : ω ≤ σ) (hn : 1 ≤ n) (hm : 1 ≤ m) (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 / 2) :
    768 * σ * Real.log (1 / δ) ^ 2
        * ((n : ℝ) ^ (2 * ω + 4) * (m : ℝ) ^ 2 * Real.log ((n : ℝ) * m))
      ≤ (ω : ℝ) ^ (ω - 1) * samplerImp ω n σ m δ := by
  have hσ1 : 1 ≤ σ := hω.trans hωσ
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hω0 : (0 : ℝ) < ω := by exact_mod_cast hω
  have hωr : (1 : ℝ) ≤ ω := by exact_mod_cast hω
  have hσr : (1 : ℝ) ≤ σ := by exact_mod_cast hσ1
  have hD := D_pos hδ0 hδ
  have hH := H_nonneg hn hm
  have h1 := calls_ge n σ hδ0 hδ
  have h2 := Kc_ge ω hn0.le
  have h3 := log_le_log_mul_V hω hn hσ1 hm
  have h4 := log_inv_deltaU_ge n σ hδ0 hδ
  have hV0 : 0 ≤ V ω n σ := (V_pos hω hn hσ1).le
  have hc : (0 : ℝ) ≤ 256 * (n : ℝ) ^ 4 * (m : ℝ) ^ 2 * V ω n σ * σ := by positivity
  have h := mul_le_mul_of_nonneg_right
    (mul4_le (by positivity : (0 : ℝ) ≤ 3 * σ * n * Real.log (1 / δ))
      (by positivity : (0 : ℝ) ≤ ((n : ℝ) / ω) ^ (ω - 1)) hH hD.le h1 h2 h3 h4) hc
  have h' := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (ω : ℝ) ^ (ω - 1))
  have e1 : (n : ℝ) ^ (ω - 1) * n = (n : ℝ) ^ ω := by
    rw [← pow_succ, Nat.sub_add_cancel hω]
  have hone : (1 : ℝ) ≤ (σ : ℝ) ^ 2 * 2 ^ σ * ω :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hσr)
      (one_le_pow₀ (by norm_num))) hωr
  have hX : (0 : ℝ) ≤ 768 * σ * Real.log (1 / δ) ^ 2
      * ((n : ℝ) ^ (2 * ω + 4) * (m : ℝ) ^ 2 * Real.log ((n : ℝ) * m)) :=
    mul_nonneg (by positivity) (mul_nonneg (by positivity) hH)
  rw [samplerImp_eq]
  refine le_trans ?_ h'
  unfold V
  calc 768 * σ * Real.log (1 / δ) ^ 2
        * ((n : ℝ) ^ (2 * ω + 4) * (m : ℝ) ^ 2 * Real.log ((n : ℝ) * m))
      ≤ (σ : ℝ) ^ 2 * 2 ^ σ * ω * (768 * σ * Real.log (1 / δ) ^ 2
        * ((n : ℝ) ^ (2 * ω + 4) * (m : ℝ) ^ 2 * Real.log ((n : ℝ) * m))) :=
        le_mul_of_one_le_left hX hone
    _ = (σ : ℝ) ^ 2 * 2 ^ σ * ω * (768 * σ * Real.log (1 / δ) ^ 2
        * (((((n : ℝ) / ω) ^ (ω - 1) * (ω : ℝ) ^ (ω - 1)) * n) * (n : ℝ) ^ ω * (n : ℝ) ^ 4
          * (m : ℝ) ^ 2 * Real.log ((n : ℝ) * m))) := by
        rw [div_pow_mul_pow _ hω0.ne', e1]
        ring
    _ = (ω : ℝ) ^ (ω - 1) * (3 * σ * n * Real.log (1 / δ) * ((n : ℝ) / ω) ^ (ω - 1)
          * Real.log ((n : ℝ) * m) * Real.log (1 / δ)
          * (256 * (n : ℝ) ^ 4 * (m : ℝ) ^ 2 * (ω * (n : ℝ) ^ ω * σ * 2 ^ σ) * σ)) := by
        ring

/-- **The improved baseline is still a factor `n^(ω+2)` above `Sample`**: for `1 ≤ ω ≤ σ`,
`n ≥ 1`, `m ≥ 2`, `0 < δ ≤ 1/2` and `K ≤ (n/ω + 1)^(ω-1)`,
`n^(ω+2) · sampleFirst K n m σ δ ≤ 813 · (2ω)^(ω-1) · samplerImp ω n σ m δ`. -/
theorem improved_baseline_vs_sample {K : ℝ} (hω : 1 ≤ ω) (hωσ : ω ≤ σ) (hn : 1 ≤ n)
    (hm : 2 ≤ m) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (hK : K ≤ Kc ω n) :
    (n : ℝ) ^ (ω + 2) * sampleFirst K n m σ δ
      ≤ 813 * ((2 : ℝ) ^ (ω - 1) * (ω : ℝ) ^ (ω - 1)) * samplerImp ω n σ m δ := by
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hmr : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : 1 ≤ m := le_trans (by norm_num) hm
  have hD := D_pos hδ0 hδ
  have hD23 : 2 / 3 ≤ Real.log (1 / δ) := two_thirds_le_log_two.trans (log_two_le_D hδ0 hδ)
  have hH := H_nonneg hn hm1
  have h1 := sampleFirst_le (K := K) (n := (n : ℝ)) (m := (m : ℝ)) (σ := (σ : ℝ)) (δ := δ)
    hω hnr hmr (Nat.cast_nonneg σ) hK hδ0 (by linarith)
  have h2 := samplerImp_ge hω hωσ hn hm1 hδ0 hδ
  have hDD : 414720 * Real.log (1 / δ) + 1608 * Real.log (1 / δ) ^ 2
      ≤ 623688 * Real.log (1 / δ) ^ 2 := by nlinarith
  have hY : (0 : ℝ) ≤ (σ : ℝ)
      * ((2 : ℝ) ^ (ω - 1) * (n : ℝ) ^ (ω + 2) * (m : ℝ) ^ 2 * Real.log ((n : ℝ) * m)) :=
    mul_nonneg (by positivity) (mul_nonneg (by positivity) hH)
  have h3 : sampleFirst K n m σ δ ≤ 623688 * Real.log (1 / δ) ^ 2 * σ
      * ((2 : ℝ) ^ (ω - 1) * (n : ℝ) ^ (ω + 2) * (m : ℝ) ^ 2 * Real.log ((n : ℝ) * m)) := by
    have h := mul_le_mul_of_nonneg_right hDD hY
    calc sampleFirst K n m σ δ
        ≤ (414720 * Real.log (1 / δ) + 1608 * Real.log (1 / δ) ^ 2) * σ
          * ((2 : ℝ) ^ (ω - 1) * (n : ℝ) ^ (ω + 2) * (m : ℝ) ^ 2 * Real.log ((n : ℝ) * m)) :=
          h1
      _ = (414720 * Real.log (1 / δ) + 1608 * Real.log (1 / δ) ^ 2) * ((σ : ℝ)
          * ((2 : ℝ) ^ (ω - 1) * (n : ℝ) ^ (ω + 2) * (m : ℝ) ^ 2
            * Real.log ((n : ℝ) * m))) := by ring
      _ ≤ 623688 * Real.log (1 / δ) ^ 2 * ((σ : ℝ)
          * ((2 : ℝ) ^ (ω - 1) * (n : ℝ) ^ (ω + 2) * (m : ℝ) ^ 2
            * Real.log ((n : ℝ) * m))) := h
      _ = 623688 * Real.log (1 / δ) ^ 2 * σ
          * ((2 : ℝ) ^ (ω - 1) * (n : ℝ) ^ (ω + 2) * (m : ℝ) ^ 2
            * Real.log ((n : ℝ) * m)) := by ring
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (ω + 2))
  have h5 := mul_le_mul_of_nonneg_left h2
    (by positivity : (0 : ℝ) ≤ 813 * (2 : ℝ) ^ (ω - 1))
  have hX : (0 : ℝ) ≤ (2 : ℝ) ^ (ω - 1) * (σ * Real.log (1 / δ) ^ 2
      * ((n : ℝ) ^ (2 * ω + 4) * (m : ℝ) ^ 2 * Real.log ((n : ℝ) * m))) :=
    mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg (by positivity) hH))
  calc (n : ℝ) ^ (ω + 2) * sampleFirst K n m σ δ
      ≤ (n : ℝ) ^ (ω + 2) * (623688 * Real.log (1 / δ) ^ 2 * σ
          * ((2 : ℝ) ^ (ω - 1) * (n : ℝ) ^ (ω + 2) * (m : ℝ) ^ 2
            * Real.log ((n : ℝ) * m))) := h4
    _ = 623688 * ((2 : ℝ) ^ (ω - 1) * (σ * Real.log (1 / δ) ^ 2
          * ((n : ℝ) ^ (2 * ω + 4) * (m : ℝ) ^ 2 * Real.log ((n : ℝ) * m)))) := by ring
    _ ≤ 624384 * ((2 : ℝ) ^ (ω - 1) * (σ * Real.log (1 / δ) ^ 2
          * ((n : ℝ) ^ (2 * ω + 4) * (m : ℝ) ^ 2 * Real.log ((n : ℝ) * m)))) := by linarith
    _ = 813 * (2 : ℝ) ^ (ω - 1) * (768 * σ * Real.log (1 / δ) ^ 2
          * ((n : ℝ) ^ (2 * ω + 4) * (m : ℝ) ^ 2 * Real.log ((n : ℝ) * m))) := by ring
    _ ≤ 813 * (2 : ℝ) ^ (ω - 1) * ((ω : ℝ) ^ (ω - 1) * samplerImp ω n σ m δ) := h5
    _ = 813 * ((2 : ℝ) ^ (ω - 1) * (ω : ℝ) ^ (ω - 1)) * samplerImp ω n σ m δ := by ring

/-- **The three improvements as exact factors.**  The entry "sampler, `m₁ = m V`, published
`γ`" and the improved baseline differ exactly by the three ratios `ω n^ω / (n/ω + 1)^(ω-1)`
(factorization bound), `V / σ` (transitions) and `ln(1/δ') / ln(1/δ'')` (confidence). -/
theorem baseline_factorization (ω n σ m : ℕ) (δ : ℝ) :
    calls n σ δ * cnt ω n ((m : ℝ) * V ω n σ) (epsS n) (deltaS n δ)
        * (Kc ω n * σ * Real.log (1 / deltaU n σ δ))
      = samplerImp ω n σ m δ * (Kb ω n * V ω n σ * Real.log (1 / deltaS n δ)) := by
  unfold samplerImp cnt cntGen Kb
  ring

/-- **What the three improvements save**: for `1 ≤ ω ≤ n`, `σ, m ≥ 1`, `0 < δ ≤ 1/2`, the entry
"sampler, `m₁ = m V`, published `γ`" is at least the improved baseline times
`ω^ω n / 2^(ω-1)` (factorization bound (c)), times `V / σ` (deterministic validator), times
`(n + D) / (2 (ln n + 2 D + σ + 2))` (confidence `δ / poly(n)`). -/
theorem baseline_ge_improved (hω : 1 ≤ ω) (hωn : ω ≤ n) (hσ : 1 ≤ σ) (hm : 1 ≤ m)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    (ω : ℝ) ^ ω * n / 2 ^ (ω - 1) * (V ω n σ / σ)
        * (((n : ℝ) + Real.log (1 / δ)) / (2 * (Real.log n + 2 * Real.log (1 / δ) + σ + 2)))
        * samplerImp ω n σ m δ
      ≤ calls n σ δ * cnt ω n ((m : ℝ) * V ω n σ) (epsS n) (deltaS n δ) := by
  have hn : 1 ≤ n := hω.trans hωn
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hωnr : (ω : ℝ) ≤ n := by exact_mod_cast hωn
  have hσ0 : (0 : ℝ) < σ := by exact_mod_cast hσ
  have hD := D_pos hδ0 hδ
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnr
  have hΛ0 : 0 < Real.log (n : ℝ) + 2 * Real.log (1 / δ) + σ + 2 := by linarith
  have hImp := samplerImp_nonneg hω hn hσ hm hδ0 hδ
  have hV0 : 0 ≤ V ω n σ := (V_pos hω hn hσ).le
  have hKc := Kc_pos ω hn0.le
  have hL''0 : 0 < Real.log (1 / deltaU n σ δ) :=
    lt_of_lt_of_le hD (log_inv_deltaU_ge n σ hδ0 hδ)
  have hL'' := log_inv_deltaU_le hn σ hδ0 hδ
  have hL' := log_inv_deltaS_ge n hδ0 hδ
  have hF := Kb_ge_mul_Kc (n := (n : ℝ)) hω hωnr
  have hP : 0 < Kc ω n * σ * Real.log (1 / deltaU n σ δ) :=
    mul_pos (mul_pos hKc hσ0) hL''0
  obtain ⟨F, hFdef⟩ : ∃ F : ℝ, F = (ω : ℝ) ^ ω * n / 2 ^ (ω - 1) := ⟨_, rfl⟩
  have hF0 : 0 ≤ F := by
    rw [hFdef]
    positivity
  rw [← hFdef] at hF ⊢
  refine le_of_mul_le_mul_right ?_ hP
  rw [baseline_factorization]
  have h3 : Real.log (1 / deltaU n σ δ)
      / (Real.log (n : ℝ) + 2 * Real.log (1 / δ) + σ + 2) ≤ 1 := (div_le_one hΛ0).2 hL''
  have h2 : ((n : ℝ) + Real.log (1 / δ)) / 2 ≤ Real.log (1 / deltaS n δ) := by linarith
  have h := mul4_le (mul_nonneg hImp hV0) (mul_nonneg hF0 hKc.le)
    (by positivity : (0 : ℝ) ≤ ((n : ℝ) + Real.log (1 / δ)) / 2)
    (div_nonneg hL''0.le hΛ0.le) le_rfl hF h2 h3
  calc F * (V ω n σ / σ)
        * (((n : ℝ) + Real.log (1 / δ)) / (2 * (Real.log n + 2 * Real.log (1 / δ) + σ + 2)))
        * samplerImp ω n σ m δ * (Kc ω n * σ * Real.log (1 / deltaU n σ δ))
      = samplerImp ω n σ m δ * V ω n σ * (F * Kc ω n) * (((n : ℝ) + Real.log (1 / δ)) / 2)
          * (Real.log (1 / deltaU n σ δ)
            / (Real.log (n : ℝ) + 2 * Real.log (1 / δ) + σ + 2)) := by
        field_simp
    _ ≤ samplerImp ω n σ m δ * V ω n σ * Kb ω n * Real.log (1 / deltaS n δ) * 1 := h
    _ = samplerImp ω n σ m δ * (Kb ω n * V ω n σ * Real.log (1 / deltaS n δ)) := by ring

end Improved

/-! ## In equal units: core runs of the baseline and rounds of `Count` -/

/-- The number `κ = ⌈7 ln(4/δ)⌉` of runs of `Count` in `Sample` (`Alg4.κ` of
`BudgetPipeline.lean`, restated as a real number). -/
def kappa (δ : ℝ) : ℝ := ((⌈7 * Real.log (4 / δ)⌉₊ : ℕ) : ℝ)

section Units

variable {n σ : ℕ} {δ : ℝ}

/-- **A call to the FPRAS of [dCMM] is `Θ(n + ln(1/δ))` core runs**:
`4 (n + D) ≤ ⌈8 ln(1/δ')⌉ ≤ 25 (n + D)`. -/
theorem runs_deltaS_bounds (hn : 1 ≤ n) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    4 * ((n : ℝ) + Real.log (1 / δ)) ≤ runs (deltaS n δ)
      ∧ runs (deltaS n δ) ≤ 25 * ((n : ℝ) + Real.log (1 / δ)) := by
  have h1 := log_inv_deltaS_ge n hδ0 hδ
  have h2 := log_inv_deltaS_le hn hδ0 hδ
  have h3 := runs_ge (deltaS n δ)
  have h4 := runs_lt (deltaS n δ)
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hD := D_pos hδ0 hδ
  constructor <;> linarith

/-- **The number of calls is `Θ(n ln(1/δ))`** for a fixed alphabet with `σ ≥ 1`:
`3 n D ≤ calls ≤ 9 (1 + σ) n D`. -/
theorem calls_bounds (hn : 1 ≤ n) (hσ : 1 ≤ σ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    3 * ((n : ℝ) * Real.log (1 / δ)) ≤ calls n σ δ
      ∧ calls n σ δ ≤ 9 * (1 + σ) * ((n : ℝ) * Real.log (1 / δ)) := by
  have hσr : (1 : ℝ) ≤ σ := by exact_mod_cast hσ
  have hD := D_pos hδ0 hδ
  have h1 := calls_ge n σ hδ0 hδ
  have h2 := calls_le hn σ hδ0 hδ
  have hnD : (0 : ℝ) ≤ (n : ℝ) * Real.log (1 / δ) := by positivity
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 hσr) hnD]
  · linarith

/-- **The baseline sampler makes `Θ(n ln(1/δ) (n + ln(1/δ)))` core runs**:
`12 n D (n + D) ≤ calls · ⌈8 ln(1/δ')⌉ ≤ 225 (1 + σ) n D (n + D)`. -/
theorem core_runs_bounds (hn : 1 ≤ n) (hσ : 1 ≤ σ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    12 * ((n : ℝ) * Real.log (1 / δ) * (n + Real.log (1 / δ)))
        ≤ calls n σ δ * runs (deltaS n δ)
      ∧ calls n σ δ * runs (deltaS n δ)
        ≤ 225 * (1 + σ) * ((n : ℝ) * Real.log (1 / δ) * (n + Real.log (1 / δ))) := by
  have hD := D_pos hδ0 hδ
  obtain ⟨hc1, hc2⟩ := calls_bounds hn hσ hδ0 hδ
  obtain ⟨hr1, hr2⟩ := runs_deltaS_bounds hn hδ0 hδ
  have hnD : (0 : ℝ) ≤ (n : ℝ) * Real.log (1 / δ) := by positivity
  have hnpD : (0 : ℝ) ≤ (n : ℝ) + Real.log (1 / δ) := by positivity
  have hc0 := calls_nonneg n σ hδ0 hδ
  have hr0 : 0 ≤ runs (deltaS n δ) := le_trans (by positivity) hr1
  constructor
  · calc 12 * ((n : ℝ) * Real.log (1 / δ) * (n + Real.log (1 / δ)))
        = 3 * ((n : ℝ) * Real.log (1 / δ)) * (4 * ((n : ℝ) + Real.log (1 / δ))) := by ring
      _ ≤ calls n σ δ * runs (deltaS n δ) :=
          mul_le_mul hc1 hr1 (by positivity) hc0
  · calc calls n σ δ * runs (deltaS n δ)
        ≤ 9 * (1 + σ) * ((n : ℝ) * Real.log (1 / δ)) * (25 * ((n : ℝ) + Real.log (1 / δ))) :=
          mul_le_mul hc2 hr2 hr0 (by positivity)
      _ = 225 * (1 + σ) * ((n : ℝ) * Real.log (1 / δ) * (n + Real.log (1 / δ))) := by ring

/-- `7 ln(1/δ) ≤ κ ≤ (45/2) ln(1/δ)` for `δ ≤ 1/2`. -/
theorem kappa_bounds (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    7 * Real.log (1 / δ) ≤ kappa δ ∧ kappa δ ≤ 45 / 2 * Real.log (1 / δ) := by
  have hD := log_two_le_D hδ0 hδ
  have hl2 := two_thirds_le_log_two
  have h4 : Real.log (4 / δ) = 2 * Real.log 2 + Real.log (1 / δ) := by
    rw [show (4 : ℝ) / δ = 2 ^ 2 * (1 / δ) by ring,
      Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    norm_num
  have h0 : 0 ≤ 7 * Real.log (4 / δ) := by
    rw [h4]
    linarith
  have hlo : 7 * Real.log (4 / δ) ≤ kappa δ := Nat.le_ceil _
  have hhi : kappa δ < 7 * Real.log (4 / δ) + 1 := Nat.ceil_lt_add_one h0
  rw [h4] at hlo hhi
  constructor <;> linarith

/-- **The preprocessing of `Sample` makes `κ n = Θ(n ln(1/δ))` rounds**:
`7 n D ≤ κ n ≤ (45/2) n D`. -/
theorem preprocessing_rounds_bounds (n : ℕ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    7 * ((n : ℝ) * Real.log (1 / δ)) ≤ kappa δ * n
      ∧ kappa δ * n ≤ 45 / 2 * ((n : ℝ) * Real.log (1 / δ)) := by
  obtain ⟨h1, h2⟩ := kappa_bounds hδ0 hδ
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right h1 hn0]
  · nlinarith [mul_le_mul_of_nonneg_right h2 hn0]

/-- **In equal units**: the number of rounds of the whole preprocessing of `Sample`, times
`8 (n + D) / 15`, is at most the number of core runs that the baseline sampler makes for one
sample. -/
theorem rounds_le_core_runs (hn : 1 ≤ n) (hσ : 1 ≤ σ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    8 * ((n : ℝ) + Real.log (1 / δ)) * (kappa δ * n)
      ≤ 15 * (calls n σ δ * runs (deltaS n δ)) := by
  have hD := D_pos hδ0 hδ
  have h1 := (preprocessing_rounds_bounds n hδ0 hδ).2
  have h2 := (core_runs_bounds hn hσ hδ0 hδ).1
  have hnpD : (0 : ℝ) ≤ 8 * ((n : ℝ) + Real.log (1 / δ)) := by positivity
  have h3 := mul_le_mul_of_nonneg_left h1 hnpD
  calc 8 * ((n : ℝ) + Real.log (1 / δ)) * (kappa δ * n)
      ≤ 8 * ((n : ℝ) + Real.log (1 / δ)) * (45 / 2 * ((n : ℝ) * Real.log (1 / δ))) := h3
    _ = 15 * (12 * ((n : ℝ) * Real.log (1 / δ) * (n + Real.log (1 / δ)))) := by ring
    _ ≤ 15 * (calls n σ δ * runs (deltaS n δ)) := by linarith

end Units

end Comparison

end CountingToSampling

#print axioms CountingToSampling.Comparison.counter_corrected
#print axioms CountingToSampling.Comparison.counter_corrected_ceil
#print axioms CountingToSampling.Comparison.counter_corrected_ge
#print axioms CountingToSampling.Comparison.sampler_published_const
#print axioms CountingToSampling.Comparison.sampler_published_validator_const
#print axioms CountingToSampling.Comparison.sampler_corrected_const
#print axioms CountingToSampling.Comparison.sampler_corrected_validator_const
#print axioms CountingToSampling.Comparison.sampleFirst_le
#print axioms CountingToSampling.Comparison.sampleFurther_le
#print axioms CountingToSampling.Comparison.Kb_ge_mul_Kc
#print axioms CountingToSampling.Comparison.Kb_le_mul_Kc
#print axioms CountingToSampling.Comparison.beta_betaC_bounds
#print axioms CountingToSampling.Comparison.countBound_eq_mul_single
#print axioms CountingToSampling.Comparison.countBound_Kb
#print axioms CountingToSampling.Comparison.countBound_le_cnt
#print axioms CountingToSampling.Comparison.cnt_le_countBound
#print axioms CountingToSampling.Comparison.countBound_le_cntCorr
#print axioms CountingToSampling.Comparison.cntCorr_le_countBound
#print axioms CountingToSampling.Comparison.baseline_factorization
#print axioms CountingToSampling.Comparison.baseline_ge_improved
#print axioms CountingToSampling.Comparison.samplerImp_le
#print axioms CountingToSampling.Comparison.samplerImp_ge
#print axioms CountingToSampling.Comparison.improved_baseline_vs_sample
#print axioms CountingToSampling.Comparison.runs_deltaS_bounds
#print axioms CountingToSampling.Comparison.calls_bounds
#print axioms CountingToSampling.Comparison.core_runs_bounds
#print axioms CountingToSampling.Comparison.preprocessing_rounds_bounds
#print axioms CountingToSampling.Comparison.rounds_le_core_runs
