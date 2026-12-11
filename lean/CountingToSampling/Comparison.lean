import Mathlib

/-!
# The arithmetic of the comparison table (Section 10, "Comparison with [dCMM]")

The table of Section 10 compares query bounds.  The entries for the baseline are obtained by
substituting parameters into cost formulas quoted from de Colnet–Meel–Mathur.

**This file formalizes the arithmetic only.**  The quoted cost formulas are *definitions* here
(`cnt`, `cntCorr`, `rounds`, `calls`, `epsS`, `deltaS`, `V`); nothing about the algorithms of
[dCMM] is proved, and nothing here says that these formulas are their query complexity.

Notation: `D = ln(1/δ)`, `H = ln(n m)`, `σ = |Σ|`.

## Quoted formulas (definitions)

* `cnt ω n m₁ ε δ = ω n^(ω+2) m₁² ε⁻² ln(n m₁) ln(1/δ)`: the bound for their counter on an
  automaton with `m₁` states per level, with the published `γ` (table row 1, left).
* `cntCorr ω n m₁ ε δ`: the same with the factor `ln(n m₁)` replaced by `n² m₁` (the corrected
  `γ = Θ(n² m₁)` multiplies the bound by `n² m₁ / ln(n m₁)`); `cntCorr_eq`: it is
  `ω n^(ω+4) m₁³ ε⁻² ln(1/δ)` (table row 1, right); `cntCorr_eq_cnt_mul`: it is
  `cnt · n² m₁ / ln(n m₁)`.
* `rounds δ = ⌈log₂(1/δ)⌉` and `calls n σ δ = 3 ⌈log₂(1/δ)⌉ (1 + n σ)`: the number of calls of
  their sampler to the counter.
* `epsS n = 1/(16 n)` and `deltaS n δ = δ / (2^n · 3 ⌈log₂(1/δ)⌉)`: the accuracy `ε'` and the
  confidence `δ'` of these calls.
* `V ω n σ = ω n^ω σ 2^σ`: the size bound for the prefix-validator automaton.

## Results (`0 < δ ≤ 1/2`, `n ≥ 1`)

* **`epsS_inv_sq`**: `ε'⁻² = 256 n²`.
* **`log_inv_deltaS_le`**, `log_inv_deltaS_ge`: `(1/2)(n + D) ≤ ln(1/δ') ≤ 3 (n + D)`, that is
  `ln(1/δ') = Θ(n + ln(1/δ))`; `log_inv_deltaS` is the exact value
  `n ln 2 + ln 3 + ln ⌈log₂(1/δ)⌉ + D`.
* `rounds_le`, `calls_le`: `⌈log₂(1/δ)⌉ ≤ 3 D` and `calls ≤ 9 (1 + σ) n D`.
* **`sampler_published`** (row "sampler, `m₁ = m`", published `γ`), for `m ≥ 1`:
  `calls · cnt ω n m ε' δ' ≤ 6912 (1 + σ) · ω n^(ω+5) m² (n + D) H D`.
* **`sampler_published_validator`** (row "sampler, `m₁ = m V`", published `γ`), for `m ≥ 2` and
  `1 ≤ ω ≤ σ`:
  `calls · cnt ω n (m V) ε' δ' ≤ 6912 (1 + σ)(1 + 7σ) σ² (2^σ)² · ω³ n^(3ω+5) m² (n + D) H D`.
* **`sampler_corrected`** (row "sampler, `m₁ = m`", corrected `γ`):
  `calls · cntCorr ω n m ε' δ' ≤ 6912 (1 + σ) · ω n^(ω+7) m³ (n + D) D`.
* **`sampler_corrected_validator`** (row "sampler, `m₁ = m V`", corrected `γ`):
  `calls · cntCorr ω n (m V) ε' δ' ≤ 6912 (1 + σ) σ³ (2^σ)³ · ω⁴ n^(4ω+7) m³ (n + D) D`.
* `log_mul_V_le`: `ln(n m V) ≤ (1 + 7σ) ln(n m)` for `1 ≤ ω ≤ σ`, `n ≥ 1`, `m ≥ 2`.
* `counter_published` (an addition, not an entry of the table): with the quoted primitives
  `beta ω n ε = ⌈8 ω n^(ω+1) (1+ε) ε⁻²⌉`, `gammaPub |Q| = ⌈2 ln(16 |Q|)⌉` and
  `runs δ = ⌈8 ln(1/δ)⌉` (also definitions), the product `β γ n m₁² · runs` is at most
  `2380 · cnt ω n m₁ ε δ`, for `ω, n ≥ 1`, `m₁ ≥ 2`, `0 < ε ≤ 1`, `0 < δ ≤ 1/2` and
  `1 ≤ |Q| ≤ (n + 1) m₁`.  So `cnt` is an upper bound, up to a constant, for what the quoted
  parameters give.

## Deviations from the paper and added hypotheses

* The table entries are `O(·)`; here the constants are explicit, and they depend on `σ` (the
  table is for a fixed alphabet).
* `sampler_published_validator` assumes `1 ≤ ω ≤ σ`: the logarithm `ln(n m V)` contains the term
  `ω ln n`, which is `O(ln(n m))` only because the width is at most the alphabet size.  The
  paper does not state this hypothesis next to the table (it holds in its setting, where `ω` is
  the size of a largest set of pairwise independent letters).  It also assumes `m ≥ 2`, so that
  `ln(n m) ≥ ln 2` absorbs the constant terms of `ln V`.
* `0 < δ ≤ 1/2` is assumed throughout (then `⌈log₂(1/δ)⌉ ≥ 1` and `D ≥ ln 2`); the paper's table
  is asymptotic in `δ → 0`.
* `ω`, `n`, `σ`, `m` are natural numbers, cast to `ℝ` in the formulas.
-/

open scoped BigOperators

noncomputable section

namespace CountingToSampling

namespace Comparison

/-! ## The quoted formulas -/

/-- The query bound quoted for the counter of [dCMM] with the published `γ`, on an automaton with
`n` levels and `m₁` states per level: `ω n^(ω+2) m₁² ε⁻² ln(n m₁) ln(1/δ)`. -/
def cnt (ω : ℕ) (n m₁ ε δ : ℝ) : ℝ :=
  ω * n ^ (ω + 2) * m₁ ^ 2 * ε⁻¹ ^ 2 * Real.log (n * m₁) * Real.log (1 / δ)

/-- The same bound with the corrected `γ = Θ(n² m₁)`: the factor `ln(n m₁)` is replaced by
`n² m₁`. -/
def cntCorr (ω : ℕ) (n m₁ ε δ : ℝ) : ℝ :=
  ω * n ^ (ω + 2) * m₁ ^ 2 * ε⁻¹ ^ 2 * (n ^ 2 * m₁) * Real.log (1 / δ)

/-- The number of rounds `⌈log₂(1/δ)⌉` of the sampler of [dCMM]. -/
def rounds (δ : ℝ) : ℝ := ((⌈Real.logb 2 (1 / δ)⌉ : ℤ) : ℝ)

/-- The number of calls `3 ⌈log₂(1/δ)⌉ (1 + n σ)` of the sampler of [dCMM] to the counter. -/
def calls (n σ : ℕ) (δ : ℝ) : ℝ := 3 * rounds δ * (1 + n * σ)

/-- The accuracy `ε' = 1/(16 n)` of these calls. -/
def epsS (n : ℕ) : ℝ := 1 / (16 * n)

/-- The confidence `δ' = δ / (2^n · 3 ⌈log₂(1/δ)⌉)` of these calls. -/
def deltaS (n : ℕ) (δ : ℝ) : ℝ := δ / (2 ^ n * (3 * rounds δ))

/-- The size bound `V = ω n^ω σ 2^σ` for the prefix-validator automaton. -/
def V (ω n σ : ℕ) : ℝ := ω * (n : ℝ) ^ ω * σ * 2 ^ σ

/-! ## The counter rows -/

/-- The corrected counter bound is `ω n^(ω+4) m₁³ ε⁻² ln(1/δ)`. -/
theorem cntCorr_eq (ω : ℕ) (n m₁ ε δ : ℝ) :
    cntCorr ω n m₁ ε δ = ω * n ^ (ω + 4) * m₁ ^ 3 * ε⁻¹ ^ 2 * Real.log (1 / δ) := by
  unfold cntCorr
  ring

/-- The corrected `γ` multiplies the published bound by `n² m₁ / ln(n m₁)`. -/
theorem cntCorr_eq_cnt_mul (ω : ℕ) (n m₁ ε δ : ℝ) (h : Real.log (n * m₁) ≠ 0) :
    cntCorr ω n m₁ ε δ = cnt ω n m₁ ε δ * (n ^ 2 * m₁ / Real.log (n * m₁)) := by
  have e : Real.log (n * m₁) * (n ^ 2 * m₁ / Real.log (n * m₁)) = n ^ 2 * m₁ :=
    mul_div_cancel₀ _ h
  unfold cntCorr cnt
  linear_combination (-(ω * n ^ (ω + 2) * m₁ ^ 2 * ε⁻¹ ^ 2 * Real.log (1 / δ))) * e

/-! ## The parameters of the sampler -/

/-- **`ε'⁻² = 256 n²`.** -/
theorem epsS_inv_sq (n : ℕ) : (epsS n)⁻¹ ^ 2 = 256 * (n : ℝ) ^ 2 := by
  unfold epsS
  rw [one_div, inv_inv]
  ring

lemma two_thirds_le_log_two : (2 : ℝ) / 3 ≤ Real.log 2 := by
  have h := Real.log_two_gt_d9
  norm_num at h
  linarith

lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_two_lt_d9
  norm_num at h
  linarith

lemma log_two_pos' : 0 < Real.log 2 := by
  have := two_thirds_le_log_two
  linarith

section Delta

variable {δ : ℝ}

/-- `D = ln(1/δ) ≥ ln 2` for `δ ≤ 1/2`. -/
lemma log_two_le_D (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) : Real.log 2 ≤ Real.log (1 / δ) := by
  apply Real.log_le_log (by norm_num)
  rw [le_div_iff₀ hδ0]
  linarith

lemma D_pos (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) : 0 < Real.log (1 / δ) :=
  lt_of_lt_of_le log_two_pos' (log_two_le_D hδ0 hδ)

lemma logb_eq (δ : ℝ) : Real.logb 2 (1 / δ) = Real.log (1 / δ) / Real.log 2 :=
  (Real.log_div_log).symm

/-- `ln(1/δ) / ln 2 ≤ ⌈log₂(1/δ)⌉`. -/
lemma div_le_rounds (δ : ℝ) : Real.log (1 / δ) / Real.log 2 ≤ rounds δ := by
  rw [← logb_eq]
  exact Int.le_ceil _

/-- `⌈log₂(1/δ)⌉ < ln(1/δ) / ln 2 + 1`. -/
lemma rounds_lt (δ : ℝ) : rounds δ < Real.log (1 / δ) / Real.log 2 + 1 := by
  rw [← logb_eq]
  exact Int.ceil_lt_add_one _

/-- `ln(1/δ) / ln 2 ≤ (3/2) ln(1/δ)`. -/
lemma D_div_le (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    Real.log (1 / δ) / Real.log 2 ≤ 3 / 2 * Real.log (1 / δ) := by
  rw [div_le_iff₀ log_two_pos']
  nlinarith [D_pos hδ0 hδ, two_thirds_le_log_two]

/-- `⌈log₂(1/δ)⌉ ≥ 1` for `δ ≤ 1/2`. -/
lemma one_le_rounds (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) : 1 ≤ rounds δ := by
  refine le_trans ?_ (div_le_rounds δ)
  rw [le_div_iff₀ log_two_pos', one_mul]
  exact log_two_le_D hδ0 hδ

/-- `⌈log₂(1/δ)⌉ ≤ 3 ln(1/δ)` for `δ ≤ 1/2`. -/
theorem rounds_le (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) : rounds δ ≤ 3 * Real.log (1 / δ) := by
  have h1 := rounds_lt δ
  have h2 := D_div_le hδ0 hδ
  have h3 : 1 ≤ Real.log (1 / δ) / Real.log 2 := by
    rw [le_div_iff₀ log_two_pos', one_mul]
    exact log_two_le_D hδ0 hδ
  linarith

/-- `calls ≥ 0`. -/
lemma calls_nonneg (n σ : ℕ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) : 0 ≤ calls n σ δ := by
  have hr := one_le_rounds hδ0 hδ
  unfold calls
  have h1 : (0 : ℝ) ≤ 1 + (n : ℝ) * σ := by positivity
  have h2 : (0 : ℝ) ≤ 3 * rounds δ := by linarith
  exact mul_nonneg h2 h1

/-- **The number of calls**: `3 ⌈log₂(1/δ)⌉ (1 + n σ) ≤ 9 (1 + σ) n ln(1/δ)`. -/
theorem calls_le {n : ℕ} (hn : 1 ≤ n) (σ : ℕ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    calls n σ δ ≤ 9 * (1 + σ) * n * Real.log (1 / δ) := by
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hσ : (0 : ℝ) ≤ σ := Nat.cast_nonneg σ
  have hr1 := one_le_rounds hδ0 hδ
  have hr := rounds_le hδ0 hδ
  have h1 : 1 + (n : ℝ) * σ ≤ (1 + σ) * n := by nlinarith
  have h1' : (0 : ℝ) ≤ 1 + (n : ℝ) * σ := by positivity
  unfold calls
  calc 3 * rounds δ * (1 + (n : ℝ) * σ)
      ≤ 3 * (3 * Real.log (1 / δ)) * ((1 + σ) * n) :=
        mul_le_mul (by linarith) h1 h1' (by linarith [D_pos hδ0 hδ])
    _ = 9 * (1 + σ) * n * Real.log (1 / δ) := by ring

/-- The exact value of `ln(1/δ')`: `n ln 2 + ln 3 + ln ⌈log₂(1/δ)⌉ + ln(1/δ)`. -/
theorem log_inv_deltaS (n : ℕ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    Real.log (1 / deltaS n δ)
      = n * Real.log 2 + Real.log 3 + Real.log (rounds δ) + Real.log (1 / δ) := by
  have hr : 0 < rounds δ := lt_of_lt_of_le zero_lt_one (one_le_rounds hδ0 hδ)
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  unfold deltaS
  rw [one_div_div, Real.log_div (mul_pos h2n (mul_pos (by norm_num) hr)).ne' hδ0.ne',
    Real.log_mul h2n.ne' (mul_pos (by norm_num) hr).ne', Real.log_mul (by norm_num) hr.ne',
    Real.log_pow, one_div, Real.log_inv]
  ring

/-- **`ln(1/δ') ≤ 3 (n + ln(1/δ))`.** -/
theorem log_inv_deltaS_le {n : ℕ} (hn : 1 ≤ n) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    Real.log (1 / deltaS n δ) ≤ 3 * (n + Real.log (1 / δ)) := by
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : 0 < rounds δ := lt_of_lt_of_le zero_lt_one (one_le_rounds hδ0 hδ)
  have h1 : Real.log (rounds δ) ≤ rounds δ - 1 := Real.log_le_sub_one_of_pos hr
  have h2 := rounds_lt δ
  have h3 := D_div_le hδ0 hδ
  have h4 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith
  have h5 : (n : ℝ) * Real.log 2 ≤ n := by
    nlinarith [log_two_le_one]
  have hD := D_pos hδ0 hδ
  rw [log_inv_deltaS n hδ0 hδ]
  linarith

/-- `ln(1/δ') ≥ (1/2)(n + ln(1/δ))`: with `log_inv_deltaS_le`, `ln(1/δ') = Θ(n + ln(1/δ))`. -/
theorem log_inv_deltaS_ge (n : ℕ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    1 / 2 * (n + Real.log (1 / δ)) ≤ Real.log (1 / deltaS n δ) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : 0 ≤ Real.log (rounds δ) := Real.log_nonneg (one_le_rounds hδ0 hδ)
  have h3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have h5 : 1 / 2 * (n : ℝ) ≤ n * Real.log 2 := by
    nlinarith [two_thirds_le_log_two]
  have hD := D_pos hδ0 hδ
  rw [log_inv_deltaS n hδ0 hδ]
  linarith

lemma log_inv_deltaS_nonneg (n : ℕ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    0 ≤ Real.log (1 / deltaS n δ) := by
  have h := log_inv_deltaS_ge n hδ0 hδ
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hD := D_pos hδ0 hδ
  linarith

/-- The common step of the four sampler entries: if the counter bound is `K · ln(1/δ')` with
`0 ≤ K ≤ K'`, then `calls · K · ln(1/δ') ≤ 27 (1 + σ) n D · K' (n + D)`. -/
lemma calls_mul_le {n : ℕ} (hn : 1 ≤ n) (σ : ℕ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) {K K' : ℝ}
    (hK0 : 0 ≤ K) (hK : K ≤ K') :
    calls n σ δ * (K * Real.log (1 / deltaS n δ))
      ≤ 27 * (1 + σ) * n * Real.log (1 / δ) * (K' * (n + Real.log (1 / δ))) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hσ : (0 : ℝ) ≤ σ := Nat.cast_nonneg σ
  have hD := D_pos hδ0 hδ
  have h9 : (0 : ℝ) ≤ 9 * (1 + σ) * n * Real.log (1 / δ) := by positivity
  have hKL : K * Real.log (1 / deltaS n δ) ≤ K' * (3 * (n + Real.log (1 / δ))) :=
    mul_le_mul hK (log_inv_deltaS_le hn hδ0 hδ) (log_inv_deltaS_nonneg n hδ0 hδ)
      (hK0.trans hK)
  calc calls n σ δ * (K * Real.log (1 / deltaS n δ))
      ≤ (9 * (1 + σ) * n * Real.log (1 / δ)) * (K' * (3 * (n + Real.log (1 / δ)))) :=
        mul_le_mul (calls_le hn σ hδ0 hδ) hKL
          (mul_nonneg hK0 (log_inv_deltaS_nonneg n hδ0 hδ)) h9
    _ = 27 * (1 + σ) * n * Real.log (1 / δ) * (K' * (n + Real.log (1 / δ))) := by ring

end Delta

/-! ## The sampler rows -/

section Rows

variable {ω n σ m : ℕ} {δ : ℝ}

/-- `H = ln(n m) ≥ 0` for `n, m ≥ 1`. -/
lemma H_nonneg (hn : 1 ≤ n) (hm : 1 ≤ m) : 0 ≤ Real.log ((n : ℝ) * m) := by
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  exact Real.log_nonneg (by nlinarith)

/-- **Sampler of [dCMM], `m₁ = m`, published `γ`**:
`calls · cnt ω n m ε' δ' ≤ 6912 (1 + σ) · ω n^(ω+5) m² (n + D) H D`. -/
theorem sampler_published (ω σ : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    calls n σ δ * cnt ω n m (epsS n) (deltaS n δ)
      ≤ 6912 * (1 + σ) * (ω * (n : ℝ) ^ (ω + 5) * (m : ℝ) ^ 2 * (n + Real.log (1 / δ))
          * Real.log ((n : ℝ) * m) * Real.log (1 / δ)) := by
  have hH := H_nonneg hn hm
  have hK0 : (0 : ℝ) ≤ ω * (n : ℝ) ^ (ω + 2) * (m : ℝ) ^ 2 * (256 * (n : ℝ) ^ 2)
      * Real.log ((n : ℝ) * m) := mul_nonneg (by positivity) hH
  have h := calls_mul_le hn σ hδ0 hδ hK0 le_rfl
  unfold cnt
  rw [epsS_inv_sq]
  calc calls n σ δ * (ω * (n : ℝ) ^ (ω + 2) * (m : ℝ) ^ 2 * (256 * (n : ℝ) ^ 2)
          * Real.log ((n : ℝ) * m) * Real.log (1 / deltaS n δ))
      ≤ 27 * (1 + σ) * n * Real.log (1 / δ)
        * (ω * (n : ℝ) ^ (ω + 2) * (m : ℝ) ^ 2 * (256 * (n : ℝ) ^ 2)
          * Real.log ((n : ℝ) * m) * (n + Real.log (1 / δ))) := h
    _ = 6912 * (1 + σ) * (ω * (n : ℝ) ^ (ω + 5) * (m : ℝ) ^ 2 * (n + Real.log (1 / δ))
          * Real.log ((n : ℝ) * m) * Real.log (1 / δ)) := by ring

/-- **Sampler of [dCMM], `m₁ = m`, corrected `γ`**:
`calls · cntCorr ω n m ε' δ' ≤ 6912 (1 + σ) · ω n^(ω+7) m³ (n + D) D`. -/
theorem sampler_corrected (ω σ m : ℕ) (hn : 1 ≤ n) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    calls n σ δ * cntCorr ω n m (epsS n) (deltaS n δ)
      ≤ 6912 * (1 + σ) * (ω * (n : ℝ) ^ (ω + 7) * (m : ℝ) ^ 3 * (n + Real.log (1 / δ))
          * Real.log (1 / δ)) := by
  have hK0 : (0 : ℝ) ≤ ω * (n : ℝ) ^ (ω + 2) * (m : ℝ) ^ 2 * (256 * (n : ℝ) ^ 2)
      * ((n : ℝ) ^ 2 * m) := by positivity
  have h := calls_mul_le hn σ hδ0 hδ hK0 le_rfl
  unfold cntCorr
  rw [epsS_inv_sq]
  calc calls n σ δ * (ω * (n : ℝ) ^ (ω + 2) * (m : ℝ) ^ 2 * (256 * (n : ℝ) ^ 2)
          * ((n : ℝ) ^ 2 * m) * Real.log (1 / deltaS n δ))
      ≤ 27 * (1 + σ) * n * Real.log (1 / δ)
        * (ω * (n : ℝ) ^ (ω + 2) * (m : ℝ) ^ 2 * (256 * (n : ℝ) ^ 2)
          * ((n : ℝ) ^ 2 * m) * (n + Real.log (1 / δ))) := h
    _ = 6912 * (1 + σ) * (ω * (n : ℝ) ^ (ω + 7) * (m : ℝ) ^ 3 * (n + Real.log (1 / δ))
          * Real.log (1 / δ)) := by ring

lemma V_pos (hω : 1 ≤ ω) (hn : 1 ≤ n) (hσ : 1 ≤ σ) : 0 < V ω n σ := by
  have h1 : (0 : ℝ) < ω := by exact_mod_cast hω
  have h2 : (0 : ℝ) < n := by exact_mod_cast hn
  have h3 : (0 : ℝ) < σ := by exact_mod_cast hσ
  unfold V
  positivity

/-- `ln(n m V) ≤ (1 + 7σ) ln(n m)` for `1 ≤ ω ≤ σ`, `n ≥ 1`, `m ≥ 2`. -/
theorem log_mul_V_le (hω : 1 ≤ ω) (hωσ : ω ≤ σ) (hn : 1 ≤ n) (hm : 2 ≤ m) :
    Real.log ((n : ℝ) * ((m : ℝ) * V ω n σ)) ≤ (1 + 7 * σ) * Real.log ((n : ℝ) * m) := by
  have hσ1 : 1 ≤ σ := le_trans hω hωσ
  have hωr : (0 : ℝ) < ω := by exact_mod_cast hω
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hmr : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hσr : (0 : ℝ) < σ := by exact_mod_cast hσ1
  have hωσr : (ω : ℝ) ≤ σ := by exact_mod_cast hωσ
  have hn0 : (0 : ℝ) < n := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have hnm : (2 : ℝ) ≤ (n : ℝ) * m := by nlinarith
  -- `H ≥ ln 2 ≥ 2/3`
  have hH : Real.log 2 ≤ Real.log ((n : ℝ) * m) := Real.log_le_log (by norm_num) hnm
  have hlogn0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnr
  have hlogn : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) * m) :=
    Real.log_le_log hn0 (by nlinarith)
  have hlogω : Real.log (ω : ℝ) ≤ σ := by
    have := Real.log_le_sub_one_of_pos hωr
    linarith
  have hlogσ : Real.log (σ : ℝ) ≤ σ := by
    have := Real.log_le_sub_one_of_pos hσr
    linarith
  have hV : Real.log (V ω n σ)
      = Real.log (ω : ℝ) + ω * Real.log (n : ℝ) + Real.log (σ : ℝ) + σ * Real.log 2 := by
    unfold V
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hσr.ne',
      Real.log_mul hωr.ne' (by positivity), Real.log_pow, Real.log_pow]
  have hsplit : Real.log ((n : ℝ) * ((m : ℝ) * V ω n σ))
      = Real.log ((n : ℝ) * m) + Real.log (V ω n σ) := by
    rw [← mul_assoc, Real.log_mul (by positivity) (V_pos hω hn hσ1).ne']
  have h1 : (ω : ℝ) * Real.log (n : ℝ) ≤ σ * Real.log ((n : ℝ) * m) :=
    mul_le_mul hωσr hlogn hlogn0 hσr.le
  have h2 : (σ : ℝ) * Real.log 2 ≤ σ := by nlinarith [log_two_le_one]
  have h3 : (3 : ℝ) * σ ≤ 6 * σ * Real.log ((n : ℝ) * m) := by
    nlinarith [two_thirds_le_log_two]
  rw [hsplit, hV]
  nlinarith

/-- **Sampler of [dCMM], `m₁ = m V`, published `γ`**, for `1 ≤ ω ≤ σ` and `m ≥ 2`:
`calls · cnt ω n (m V) ε' δ' ≤ 6912 (1 + σ)(1 + 7σ) σ² (2^σ)² · ω³ n^(3ω+5) m² (n + D) H D`. -/
theorem sampler_published_validator (hω : 1 ≤ ω) (hωσ : ω ≤ σ) (hn : 1 ≤ n) (hm : 2 ≤ m)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    calls n σ δ * cnt ω n ((m : ℝ) * V ω n σ) (epsS n) (deltaS n δ)
      ≤ 6912 * (1 + σ) * (1 + 7 * σ) * (σ : ℝ) ^ 2 * ((2 : ℝ) ^ σ) ^ 2
        * ((ω : ℝ) ^ 3 * (n : ℝ) ^ (3 * ω + 5) * (m : ℝ) ^ 2 * (n + Real.log (1 / δ))
          * Real.log ((n : ℝ) * m) * Real.log (1 / δ)) := by
  have hσ1 : 1 ≤ σ := le_trans hω hωσ
  have hV0 := (V_pos hω hn hσ1).le
  have hlog := log_mul_V_le hω hωσ hn hm
  have hH := H_nonneg hn (le_trans (by norm_num) hm)
  have hnmV : (1 : ℝ) ≤ (n : ℝ) * ((m : ℝ) * V ω n σ) := by
    have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hmr : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hωr : (1 : ℝ) ≤ ω := by exact_mod_cast hω
    have hσr : (1 : ℝ) ≤ σ := by exact_mod_cast hσ1
    have hV1 : (1 : ℝ) ≤ V ω n σ := by
      unfold V
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ω := one_le_pow₀ hnr
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ σ := one_le_pow₀ (by norm_num)
      have h3 : (1 : ℝ) ≤ ω * (n : ℝ) ^ ω := by nlinarith
      have h4 : (1 : ℝ) ≤ ω * (n : ℝ) ^ ω * σ := by nlinarith
      nlinarith
    have hmV : (1 : ℝ) ≤ (m : ℝ) * V ω n σ := by nlinarith
    nlinarith
  have hcoef : (0 : ℝ) ≤ ω * (n : ℝ) ^ (ω + 2) * ((m : ℝ) * V ω n σ) ^ 2
      * (256 * (n : ℝ) ^ 2) := by positivity
  have hK0 : (0 : ℝ) ≤ ω * (n : ℝ) ^ (ω + 2) * ((m : ℝ) * V ω n σ) ^ 2 * (256 * (n : ℝ) ^ 2)
      * Real.log ((n : ℝ) * ((m : ℝ) * V ω n σ)) :=
    mul_nonneg hcoef (Real.log_nonneg hnmV)
  have hK : ω * (n : ℝ) ^ (ω + 2) * ((m : ℝ) * V ω n σ) ^ 2 * (256 * (n : ℝ) ^ 2)
        * Real.log ((n : ℝ) * ((m : ℝ) * V ω n σ))
      ≤ ω * (n : ℝ) ^ (ω + 2) * ((m : ℝ) * V ω n σ) ^ 2 * (256 * (n : ℝ) ^ 2)
        * ((1 + 7 * σ) * Real.log ((n : ℝ) * m)) :=
    mul_le_mul_of_nonneg_left hlog hcoef
  have h := calls_mul_le hn σ hδ0 hδ hK0 hK
  unfold cnt
  rw [epsS_inv_sq]
  refine h.trans (le_of_eq ?_)
  unfold V
  ring

/-- **Sampler of [dCMM], `m₁ = m V`, corrected `γ`**:
`calls · cntCorr ω n (m V) ε' δ' ≤ 6912 (1 + σ) σ³ (2^σ)³ · ω⁴ n^(4ω+7) m³ (n + D) D`. -/
theorem sampler_corrected_validator (ω σ m : ℕ) (hn : 1 ≤ n) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    calls n σ δ * cntCorr ω n ((m : ℝ) * V ω n σ) (epsS n) (deltaS n δ)
      ≤ 6912 * (1 + σ) * (σ : ℝ) ^ 3 * ((2 : ℝ) ^ σ) ^ 3
        * ((ω : ℝ) ^ 4 * (n : ℝ) ^ (4 * ω + 7) * (m : ℝ) ^ 3 * (n + Real.log (1 / δ))
          * Real.log (1 / δ)) := by
  have hV0 : 0 ≤ V ω n σ := by
    unfold V
    positivity
  have hK0 : (0 : ℝ) ≤ ω * (n : ℝ) ^ (ω + 2) * ((m : ℝ) * V ω n σ) ^ 2 * (256 * (n : ℝ) ^ 2)
      * ((n : ℝ) ^ 2 * ((m : ℝ) * V ω n σ)) := by positivity
  have h := calls_mul_le hn σ hδ0 hδ hK0 le_rfl
  unfold cntCorr
  rw [epsS_inv_sq]
  refine h.trans (le_of_eq ?_)
  unfold V
  ring

end Rows

/-! ## The counter row from the quoted primitives -/

section Counter

/-- The number of samples per state `β = ⌈8 ω n^(ω+1) (1+ε) ε⁻²⌉` quoted from [dCMM],
Lemma 5.11. -/
def beta (ω : ℕ) (n ε : ℝ) : ℝ := ((⌈8 * ω * n ^ (ω + 1) * (1 + ε) * ε⁻¹ ^ 2⌉ : ℤ) : ℝ)

/-- The published number of repetitions `γ = ⌈2 ln(16 |Q|)⌉` of [dCMM]; `Qc` is `|Q|`. -/
def gammaPub (Qc : ℝ) : ℝ := ((⌈2 * Real.log (16 * Qc)⌉ : ℤ) : ℝ)

/-- The number `⌈8 ln(1/δ)⌉` of core runs of the FPRAS of [dCMM]. -/
def runs (δ : ℝ) : ℝ := ((⌈8 * Real.log (1 / δ)⌉ : ℤ) : ℝ)

/-- **The counter of [dCMM], published `γ`.**  The quoted cost `β γ n m₁²` of one core run, times
the number of core runs, is at most `2380 · cnt ω n m₁ ε δ`, for `ω, n ≥ 1`, `m₁ ≥ 2`,
`0 < ε ≤ 1`, `0 < δ ≤ 1/2` and `1 ≤ |Q| ≤ (n + 1) m₁`. -/
theorem counter_published {ω : ℕ} {n m₁ ε δ Qc : ℝ} (hω : 1 ≤ ω) (hn : 1 ≤ n) (hm : 2 ≤ m₁)
    (hε0 : 0 < ε) (hε : ε ≤ 1) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (hQ1 : 1 ≤ Qc)
    (hQ : Qc ≤ (n + 1) * m₁) :
    beta ω n ε * gammaPub Qc * n * m₁ ^ 2 * runs δ ≤ 2380 * cnt ω n m₁ ε δ := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hm0 : (0 : ℝ) < m₁ := by linarith
  have hωr : (1 : ℝ) ≤ ω := by exact_mod_cast hω
  have hD := D_pos hδ0 hδ
  have hDge := log_two_le_D hδ0 hδ
  have hl2 := two_thirds_le_log_two
  -- `P = ω n^(ω+1) ε⁻² ≥ 1`
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ω * n ^ (ω + 1) * ε⁻¹ ^ 2 := ⟨_, rfl⟩
  have hεinv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).2 hε
  have hP1 : 1 ≤ P := by
    have h1 : (1 : ℝ) ≤ n ^ (ω + 1) := one_le_pow₀ hn
    have h2 : (1 : ℝ) ≤ ε⁻¹ ^ 2 := one_le_pow₀ hεinv
    have h3 : (1 : ℝ) ≤ ω * n ^ (ω + 1) := by nlinarith
    rw [hP]
    nlinarith
  have hx : 8 * ω * n ^ (ω + 1) * (1 + ε) * ε⁻¹ ^ 2 = 8 * P * (1 + ε) := by
    rw [hP]
    ring
  have hβ0 : 0 ≤ beta ω n ε := by
    have h : 8 * ω * n ^ (ω + 1) * (1 + ε) * ε⁻¹ ^ 2 ≤ beta ω n ε := Int.le_ceil _
    rw [hx] at h
    have h' : 0 ≤ 8 * P * (1 + ε) := by positivity
    linarith
  have hβ : beta ω n ε ≤ 17 * P := by
    have h : beta ω n ε < 8 * ω * n ^ (ω + 1) * (1 + ε) * ε⁻¹ ^ 2 + 1 := Int.ceil_lt_add_one _
    rw [hx] at h
    nlinarith
  -- `γ ≤ 14 ln(n m₁)`
  have hnm : 2 ≤ n * m₁ := by nlinarith
  have hH : Real.log 2 ≤ Real.log (n * m₁) := Real.log_le_log (by norm_num) hnm
  have hlogQ : Real.log (16 * Qc) ≤ 6 * Real.log (n * m₁) := by
    have h1 : 16 * Qc ≤ 32 * (n * m₁) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hn) hm0.le]
    have h2 : Real.log (16 * Qc) ≤ Real.log (32 * (n * m₁)) :=
      Real.log_le_log (by linarith) h1
    have h3 : Real.log (32 * (n * m₁)) = 5 * Real.log 2 + Real.log (n * m₁) := by
      rw [Real.log_mul (by norm_num) (by positivity), show (32 : ℝ) = 2 ^ 5 by norm_num,
        Real.log_pow]
      norm_num
    linarith
  have hγ0 : 0 ≤ gammaPub Qc := by
    have h : 2 * Real.log (16 * Qc) ≤ gammaPub Qc := Int.le_ceil _
    have h' : 0 ≤ Real.log (16 * Qc) := Real.log_nonneg (by linarith)
    linarith
  have hγ : gammaPub Qc ≤ 14 * Real.log (n * m₁) := by
    have h : gammaPub Qc < 2 * Real.log (16 * Qc) + 1 := Int.ceil_lt_add_one _
    linarith
  -- `runs ≤ 10 ln(1/δ)`
  have hr0 : 0 ≤ runs δ := by
    have h : 8 * Real.log (1 / δ) ≤ runs δ := Int.le_ceil _
    linarith
  have hr : runs δ ≤ 10 * Real.log (1 / δ) := by
    have h : runs δ < 8 * Real.log (1 / δ) + 1 := Int.ceil_lt_add_one _
    linarith
  have hH0 : 0 ≤ Real.log (n * m₁) := by linarith
  have s1 : beta ω n ε * gammaPub Qc ≤ (17 * P) * (14 * Real.log (n * m₁)) :=
    mul_le_mul hβ hγ hγ0 (by linarith)
  have s2 : beta ω n ε * gammaPub Qc * n * m₁ ^ 2
      ≤ (17 * P) * (14 * Real.log (n * m₁)) * n * m₁ ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right s1 hn0.le) (by positivity)
  have s3 : 0 ≤ (17 * P) * (14 * Real.log (n * m₁)) * n * m₁ ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hn0.le) (by positivity)
  calc beta ω n ε * gammaPub Qc * n * m₁ ^ 2 * runs δ
      ≤ ((17 * P) * (14 * Real.log (n * m₁)) * n * m₁ ^ 2) * (10 * Real.log (1 / δ)) :=
        mul_le_mul s2 hr hr0 s3
    _ = 2380 * cnt ω n m₁ ε δ := by
        unfold cnt
        rw [hP]
        ring

end Counter

end Comparison

end CountingToSampling

#print axioms CountingToSampling.Comparison.cntCorr_eq
#print axioms CountingToSampling.Comparison.cntCorr_eq_cnt_mul
#print axioms CountingToSampling.Comparison.epsS_inv_sq
#print axioms CountingToSampling.Comparison.rounds_le
#print axioms CountingToSampling.Comparison.calls_le
#print axioms CountingToSampling.Comparison.log_inv_deltaS
#print axioms CountingToSampling.Comparison.log_inv_deltaS_le
#print axioms CountingToSampling.Comparison.log_inv_deltaS_ge
#print axioms CountingToSampling.Comparison.sampler_published
#print axioms CountingToSampling.Comparison.sampler_corrected
#print axioms CountingToSampling.Comparison.log_mul_V_le
#print axioms CountingToSampling.Comparison.sampler_published_validator
#print axioms CountingToSampling.Comparison.sampler_corrected_validator
#print axioms CountingToSampling.Comparison.counter_published
