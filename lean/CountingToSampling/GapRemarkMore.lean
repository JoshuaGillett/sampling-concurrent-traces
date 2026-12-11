import CountingToSampling.GapRemark
import CountingToSampling.Comparison

/-!
# Remark `rem:gap`: the corrected number of batches is needed, and its order

`GapRemark.lean` proves that `γ ≥ 8 (ln(16 |Q|) + (n + 2) |Q| ln 2)` is *sufficient* for
`exp(-γ / 8) ≤ 1 / (16 |Q| · 2^((n+2) |Q|))`.  This file adds the converse, the order of this
number, and its ratio to the published number of batches `⌈2 ln(16 |Q|)⌉`
(`Comparison.gammaPub`, a definition quoted from de Colnet–Meel–Mathur).

Write `G(n, q) = 8 (ln(16 q) + (n + 2) q ln 2)`.

## "The argument needs `γ ≥ G(n, |Q|)`"

* **`corrected_gamma_iff`**: for `q ≥ 1`,
  `exp(-γ / 8) ≤ 1 / (16 q · 2^((n+2) q)) ↔ G(n, q) ≤ γ`.
* `corrected_gamma_necessary`: for `γ < G(n, q)` the rate `exp(-γ / 8)` is larger than the
  required `1 / (16 q · 2^((n+2) q))`.
* `corrected_bound_iff`: the same equivalence for the Hoeffding bound `exp(-γ (1 - 2p)² / 2)`
  at `p = 1/4`, the largest batch failure probability that the analysis allows.
* `gammaPub_lt_corrected`, `published_gamma_insufficient`: the published
  `γ = ⌈2 ln(16 q)⌉` is smaller than `G(n, q)`, so with it the rate `exp(-γ / 8)` is larger
  than the required bound.

## `G(n, q) = Θ(n q)`

* **`corrected_gamma_ge`**, **`corrected_gamma_le`**: `5 n q ≤ G(n, q) ≤ 40 n q` for
  `n, q ≥ 1` (the lower bound for `n ≥ 0`); `corrected_gamma_theta` is the instance for natural
  numbers `n`, `q`, with the expression of `GapRemark.corrected_gamma`.
* `corrected_gamma_ge_sizes`, `corrected_gamma_le_sizes`: `5 n² m₁ ≤ G(n, q) ≤ 80 n² m₁` for
  `n m₁ ≤ q ≤ (n + 1) m₁` ("`Θ(n |Q|) = Θ(n² m₁)`"; the upper bound needs only
  `1 ≤ q ≤ (n + 1) m₁`).

## The ratio `G(n, q) / ⌈2 ln(16 q)⌉`

* **`gamma_ratio_bounds`**: for `n ≥ 1`, `q ≥ 2`,
  `(5/12) · n q / ln q ≤ G(n, q) / ⌈2 ln(16 q)⌉ ≤ 20 · n q / ln q`.
* **`gamma_ratio_le_sizes`**: for `n ≥ 1`, `m₁ ≥ 2`, `1 ≤ q ≤ (n + 1) m₁`,
  `G(n, q) / ⌈2 ln(16 q)⌉ ≤ 60 · n² m₁ / ln(n m₁)`.
* **`gamma_ratio_ge_sizes`**: for `n ≥ 1`, `m₁ ≥ 2`, `n m₁ ≤ q ≤ (n + 1) m₁`,
  `(5/14) · n² m₁ / ln(n m₁) ≤ G(n, q) / ⌈2 ln(16 q)⌉`.
* `div_log_le`: `x / ln x ≤ (3/2) · y / ln y` for `2 ≤ x ≤ y` (the function `x / ln x` is not
  monotone on `[2, ∞)`, so a constant is needed).

## Deviations from the paper and added hypotheses

* `Θ(·)` is replaced by two inequalities with numerals; the numerals are not optimized.
* The statements about the order are for real `n`, `q`, `m₁` (the natural numbers of the paper
  are instances: `corrected_gamma_theta`).
* "`Θ(n |Q| / log |Q|)`" needs `|Q| ≥ 2` (for `|Q| = 1` the logarithm is `0`).
* "`Θ(n |Q|) = Θ(n² m₁)`" and the lower bound `Ω(n² m₁ / log(n m₁))` for the ratio need a lower
  bound on `|Q|`; they are proved for `n m₁ ≤ |Q| ≤ (n + 1) m₁`, which holds when every level
  `1, …, n` has `m₁` states.  The paper states only `|Q| ≤ (n + 1) m`.  The upper bounds
  `O(n² m₁)` and `O(n² m₁ / log(n m₁))` hold for every `1 ≤ |Q| ≤ (n + 1) m₁`; this is the
  direction that the comparison table uses.
* `m₁ ≥ 2` is assumed where `ln(n m₁)` is a denominator.
* Nothing here is about the algorithm of de Colnet–Meel–Mathur: `⌈2 ln(16 |Q|)⌉` is a quoted
  parameter (the definition `Comparison.gammaPub`), and the statements are arithmetic.
-/

noncomputable section

namespace CountingToSampling

namespace GapRemark

open Comparison (gammaPub)

/-! ## The corrected parameter is needed -/

/-- `exp(ln(16 q) + (n + 2) q ln 2) = 16 q · 2^((n+2) q)`. -/
lemma exp_corrected {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    Real.exp (Real.log (16 * q) + ((n : ℝ) + 2) * q * Real.log 2)
      = 16 * q * 2 ^ ((n + 2) * q) := by
  have hq0 : (0 : ℝ) < 16 * q := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hcast : ((n : ℝ) + 2) * q * Real.log 2 = (((n + 2) * q : ℕ) : ℝ) * Real.log 2 := by
    push_cast
    ring
  rw [Real.exp_add, Real.exp_log hq0, hcast, Real.exp_natCast_mul,
    Real.exp_log (by norm_num)]

/-- **The corrected parameter, as an equivalence** (Remark `rem:gap`: "the argument needs
`γ ≥ 8 (ln(16 |Q|) + (n + 2) |Q| ln 2)`").  The rate `exp(-γ / 8)` is at most the bound
`1 / (16 |Q| · 2^((n+2) |Q|))` required for each history if and only if
`γ ≥ 8 (ln(16 |Q|) + (n + 2) |Q| ln 2)`. -/
theorem corrected_gamma_iff {γ : ℝ} {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    Real.exp (-γ / 8) ≤ 1 / (16 * q * 2 ^ ((n + 2) * q))
      ↔ 8 * (Real.log (16 * q) + ((n : ℝ) + 2) * q * Real.log 2) ≤ γ := by
  rw [one_div, ← exp_corrected hq n, ← Real.exp_neg, Real.exp_le_exp]
  constructor <;> intro h <;> linarith

/-- For `γ` below the corrected value, the rate `exp(-γ / 8)` exceeds the required bound. -/
theorem corrected_gamma_necessary {γ : ℝ} {q : ℕ} (hq : 1 ≤ q) (n : ℕ)
    (hγ : γ < 8 * (Real.log (16 * q) + ((n : ℝ) + 2) * q * Real.log 2)) :
    1 / (16 * q * 2 ^ ((n + 2) * q)) < Real.exp (-γ / 8) :=
  lt_of_not_ge fun h => absurd ((corrected_gamma_iff hq n).1 h) (not_le.2 hγ)

/-- The same equivalence for the Hoeffding bound `exp(-γ (1 - 2p)² / 2)` at `p = 1/4`, the
largest failure probability of one batch that the analysis allows. -/
theorem corrected_bound_iff {γ : ℝ} {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    Real.exp (-γ * (1 - 2 * (1 / 4 : ℝ)) ^ 2 / 2) ≤ 1 / (16 * q * 2 ^ ((n + 2) * q))
      ↔ 8 * (Real.log (16 * q) + ((n : ℝ) + 2) * q * Real.log 2) ≤ γ := by
  have e : -γ * (1 - 2 * (1 / 4 : ℝ)) ^ 2 / 2 = -γ / 8 := by ring
  rw [e]
  exact corrected_gamma_iff hq n

/-! ## The order of the corrected parameter -/

section Theta

variable {n m₁ Qc : ℝ}

/-- `ln(16 q) = 4 ln 2 + ln q`. -/
lemma log_sixteen_mul (hQ : 0 < Qc) :
    Real.log (16 * Qc) = 4 * Real.log 2 + Real.log Qc := by
  rw [Real.log_mul (by norm_num) hQ.ne', show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
  norm_num

lemma log_two_le_d4 : Real.log 2 ≤ 0.6932 := by
  have h := Real.log_two_lt_d9
  norm_num at h ⊢
  linarith

/-- **Lower bound**: `5 n q ≤ 8 (ln(16 q) + (n + 2) q ln 2)` for `n ≥ 0`, `q ≥ 1`. -/
theorem corrected_gamma_ge (hn : 0 ≤ n) (hQ : 1 ≤ Qc) :
    5 * n * Qc ≤ 8 * (Real.log (16 * Qc) + (n + 2) * Qc * Real.log 2) := by
  have hQ0 : 0 < Qc := by linarith
  have hl2 := Comparison.two_thirds_le_log_two
  have h1 : 0 ≤ Real.log (16 * Qc) := Real.log_nonneg (by linarith)
  have hnQ : 0 ≤ n * Qc := mul_nonneg hn hQ0.le
  have h2 : (n + 2) * Qc * (2 / 3) ≤ (n + 2) * Qc * Real.log 2 :=
    mul_le_mul_of_nonneg_left hl2 (mul_nonneg (by linarith) hQ0.le)
  nlinarith

/-- **Upper bound**: `8 (ln(16 q) + (n + 2) q ln 2) ≤ 40 n q` for `n, q ≥ 1`. -/
theorem corrected_gamma_le (hn : 1 ≤ n) (hQ : 1 ≤ Qc) :
    8 * (Real.log (16 * Qc) + (n + 2) * Qc * Real.log 2) ≤ 40 * n * Qc := by
  have hQ0 : 0 < Qc := by linarith
  have hl2 := log_two_le_d4
  have hlog : Real.log Qc ≤ Qc - 1 := Real.log_le_sub_one_of_pos hQ0
  have hnQ : Qc ≤ n * Qc := by nlinarith
  have h2 : (n + 2) * Qc * Real.log 2 ≤ (n + 2) * Qc * 0.6932 :=
    mul_le_mul_of_nonneg_left hl2 (mul_nonneg (by linarith) hQ0.le)
  rw [log_sixteen_mul hQ0]
  nlinarith

/-- **`8 (ln(16 q) + (n + 2) q ln 2) = Θ(n q)`** for natural numbers `n, q ≥ 1`, with the
expression of `corrected_gamma`. -/
theorem corrected_gamma_theta {n q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q) :
    5 * (n : ℝ) * q ≤ 8 * (Real.log (16 * q) + ((n : ℝ) + 2) * q * Real.log 2)
      ∧ 8 * (Real.log (16 * q) + ((n : ℝ) + 2) * q * Real.log 2) ≤ 40 * (n : ℝ) * q := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  exact ⟨corrected_gamma_ge (by linarith) hq', corrected_gamma_le hn' hq'⟩

/-- `8 (ln(16 q) + (n + 2) q ln 2) ≥ 5 n² m₁` for `q ≥ n m₁` (`n, m₁ ≥ 1`). -/
theorem corrected_gamma_ge_sizes (hn : 1 ≤ n) (hm : 1 ≤ m₁) (hQ0 : n * m₁ ≤ Qc) :
    5 * n ^ 2 * m₁ ≤ 8 * (Real.log (16 * Qc) + (n + 2) * Qc * Real.log 2) := by
  have hnm : 1 ≤ n * m₁ := by nlinarith
  have h := corrected_gamma_ge (n := n) (Qc := Qc) (by linarith) (by linarith)
  have h2 : n * (n * m₁) ≤ n * Qc := mul_le_mul_of_nonneg_left hQ0 (by linarith)
  nlinarith

/-- `8 (ln(16 q) + (n + 2) q ln 2) ≤ 80 n² m₁` for `1 ≤ q ≤ (n + 1) m₁` (`n ≥ 1`, `m₁ ≥ 0`). -/
theorem corrected_gamma_le_sizes (hn : 1 ≤ n) (hm : 0 ≤ m₁) (hQ1 : 1 ≤ Qc)
    (hQ : Qc ≤ (n + 1) * m₁) :
    8 * (Real.log (16 * Qc) + (n + 2) * Qc * Real.log 2) ≤ 80 * n ^ 2 * m₁ := by
  have h := corrected_gamma_le hn hQ1
  have hnm : 0 ≤ n * m₁ := mul_nonneg (by linarith) hm
  have h1 : Qc ≤ 2 * (n * m₁) := by nlinarith
  have h2 : n * Qc ≤ n * (2 * (n * m₁)) := mul_le_mul_of_nonneg_left h1 (by linarith)
  nlinarith

/-! ## The published number of batches -/

lemma gammaPub_ge (Qc : ℝ) : 2 * Real.log (16 * Qc) ≤ gammaPub Qc := Int.le_ceil _

lemma gammaPub_lt (Qc : ℝ) : gammaPub Qc < 2 * Real.log (16 * Qc) + 1 :=
  Int.ceil_lt_add_one _

lemma gammaPub_pos (hQ : 1 ≤ Qc) : 0 < gammaPub Qc := by
  have h := gammaPub_ge Qc
  have hl2 := Comparison.two_thirds_le_log_two
  rw [log_sixteen_mul (by linarith)] at h
  have h0 : 0 ≤ Real.log Qc := Real.log_nonneg hQ
  linarith

/-- The published number of batches is smaller than the corrected one, for `n ≥ 0`, `q ≥ 1`. -/
theorem gammaPub_lt_corrected (hn : 0 ≤ n) (hQ : 1 ≤ Qc) :
    gammaPub Qc < 8 * (Real.log (16 * Qc) + (n + 2) * Qc * Real.log 2) := by
  have hQ0 : 0 < Qc := by linarith
  have h1 := gammaPub_lt Qc
  have hl2 := Comparison.two_thirds_le_log_two
  have h0 : 0 ≤ Real.log Qc := Real.log_nonneg hQ
  have h2 : 0 ≤ (n + 2) * Qc * Real.log 2 :=
    mul_nonneg (mul_nonneg (by linarith) hQ0.le) (by linarith)
  rw [log_sixteen_mul hQ0] at h1 ⊢
  linarith

/-- With the published `γ = ⌈2 ln(16 |Q|)⌉`, the corrected rate `exp(-γ / 8)` is larger than
the bound `1 / (16 |Q| · 2^((n+2) |Q|))` required for each history. -/
theorem published_gamma_insufficient {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    1 / (16 * q * 2 ^ ((n + 2) * q)) < Real.exp (-gammaPub q / 8) := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  exact corrected_gamma_necessary hq n
    (gammaPub_lt_corrected (n := (n : ℝ)) (Nat.cast_nonneg n) hq')

/-! ## The ratio of the corrected to the published number of batches -/

/-- `2 ln q ≤ ⌈2 ln(16 q)⌉ ≤ 12 ln q` for `q ≥ 2`. -/
lemma gammaPub_bounds (hQ : 2 ≤ Qc) :
    2 * Real.log Qc ≤ gammaPub Qc ∧ gammaPub Qc ≤ 12 * Real.log Qc := by
  have hQ0 : 0 < Qc := by linarith
  have hl2 := Comparison.two_thirds_le_log_two
  have hlQ : Real.log 2 ≤ Real.log Qc := Real.log_le_log (by norm_num) hQ
  have hge := gammaPub_ge Qc
  have hlt := gammaPub_lt Qc
  rw [log_sixteen_mul hQ0] at hge hlt
  constructor <;> linarith

/-- **The ratio is `Θ(n q / ln q)`**: for `n ≥ 1` and `q ≥ 2`,
`(5/12) · n q / ln q ≤ 8 (ln(16 q) + (n + 2) q ln 2) / ⌈2 ln(16 q)⌉ ≤ 20 · n q / ln q`. -/
theorem gamma_ratio_bounds (hn : 1 ≤ n) (hQ : 2 ≤ Qc) :
    5 / 12 * (n * Qc / Real.log Qc)
        ≤ 8 * (Real.log (16 * Qc) + (n + 2) * Qc * Real.log 2) / gammaPub Qc
      ∧ 8 * (Real.log (16 * Qc) + (n + 2) * Qc * Real.log 2) / gammaPub Qc
        ≤ 20 * (n * Qc / Real.log Qc) := by
  have hQ0 : 0 < Qc := by linarith
  have hn0 : 0 ≤ n := by linarith
  have hl2 := Comparison.two_thirds_le_log_two
  have hlQ : Real.log 2 ≤ Real.log Qc := Real.log_le_log (by norm_num) hQ
  have hlQ0 : 0 < Real.log Qc := by linarith
  obtain ⟨hP_lo, hP_hi⟩ := gammaPub_bounds hQ
  have hP0 : 0 < gammaPub Qc := by linarith
  have hG_lo := corrected_gamma_ge (n := n) (Qc := Qc) hn0 (by linarith)
  have hG_hi := corrected_gamma_le (n := n) (Qc := Qc) hn (by linarith)
  have hc : 0 ≤ n * Qc / Real.log Qc := div_nonneg (mul_nonneg hn0 hQ0.le) hlQ0.le
  have e : n * Qc / Real.log Qc * Real.log Qc = n * Qc := div_mul_cancel₀ _ hlQ0.ne'
  constructor
  · rw [le_div_iff₀ hP0]
    calc 5 / 12 * (n * Qc / Real.log Qc) * gammaPub Qc
        ≤ 5 / 12 * (n * Qc / Real.log Qc) * (12 * Real.log Qc) :=
          mul_le_mul_of_nonneg_left hP_hi (by linarith)
      _ = 5 * n * Qc := by linear_combination 5 * e
      _ ≤ _ := hG_lo
  · rw [div_le_iff₀ hP0]
    calc 8 * (Real.log (16 * Qc) + (n + 2) * Qc * Real.log 2)
        ≤ 40 * n * Qc := hG_hi
      _ = 20 * (n * Qc / Real.log Qc) * (2 * Real.log Qc) := by linear_combination -40 * e
      _ ≤ 20 * (n * Qc / Real.log Qc) * gammaPub Qc :=
          mul_le_mul_of_nonneg_left hP_lo (by linarith)

/-- `x / ln x ≤ (3/2) · y / ln y` for `2 ≤ x ≤ y`. -/
lemma div_log_le {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    x / Real.log x ≤ 3 / 2 * (y / Real.log y) := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hlx : 2 / 3 ≤ Real.log x :=
    Comparison.two_thirds_le_log_two.trans (Real.log_le_log (by norm_num) hx)
  have hlx0 : 0 < Real.log x := by linarith
  have hly : Real.log x ≤ Real.log y := Real.log_le_log hx0 hxy
  have hly0 : 0 < Real.log y := by linarith
  have h1 : Real.log y ≤ Real.log x + (y / x - 1) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
    rw [Real.log_div hy0.ne' hx0.ne'] at h
    linarith
  have e : x * (y / x) = y := mul_div_cancel₀ _ hx0.ne'
  have h2 : x * Real.log y ≤ x * Real.log x + y - x := by
    have h := mul_le_mul_of_nonneg_left h1 hx0.le
    nlinarith
  have h3 : x * Real.log y ≤ 3 / 2 * y * Real.log x := by
    nlinarith [mul_nonneg (sub_nonneg.2 hxy) (show (0 : ℝ) ≤ 3 / 2 * Real.log x - 1 by linarith),
      mul_nonneg hx0.le hlx0.le]
  rw [div_le_iff₀ hlx0,
    show 3 / 2 * (y / Real.log y) * Real.log x = 3 / 2 * y * Real.log x / Real.log y by ring,
    le_div_iff₀ hly0]
  exact h3

/-- **The ratio is `O(n² m₁ / ln(n m₁))`**: for `n ≥ 1`, `m₁ ≥ 2` and `1 ≤ q ≤ (n + 1) m₁`,
`8 (ln(16 q) + (n + 2) q ln 2) / ⌈2 ln(16 q)⌉ ≤ 60 · n² m₁ / ln(n m₁)`. -/
theorem gamma_ratio_le_sizes (hn : 1 ≤ n) (hm : 2 ≤ m₁) (hQ1 : 1 ≤ Qc)
    (hQ : Qc ≤ (n + 1) * m₁) :
    8 * (Real.log (16 * Qc) + (n + 2) * Qc * Real.log 2) / gammaPub Qc
      ≤ 60 * (n ^ 2 * m₁ / Real.log (n * m₁)) := by
  have hn0 : 0 < n := by linarith
  have hm0 : 0 < m₁ := by linarith
  have hnm : 2 ≤ n * m₁ := by nlinarith
  have hl2 := Comparison.two_thirds_le_log_two
  have hH : Real.log 2 ≤ Real.log (n * m₁) := Real.log_le_log (by norm_num) hnm
  have hH0 : 0 < Real.log (n * m₁) := by linarith
  have hP0 := gammaPub_pos hQ1
  have hge := gammaPub_ge Qc
  have hG_hi := corrected_gamma_le hn hQ1
  -- `ℓ = ln(16 q) > 0`
  have hℓ : 2 / 3 ≤ Real.log (16 * Qc) :=
    hl2.trans (Real.log_le_log (by norm_num) (by linarith))
  have hℓ0 : 0 < Real.log (16 * Qc) := by linarith
  -- `16 q ≤ 32 n m₁`
  have hy : 16 * Qc ≤ 32 * (n * m₁) := by nlinarith
  have hdl := div_log_le (x := 16 * Qc) (y := 32 * (n * m₁)) (by linarith) hy
  have hH32 : Real.log (n * m₁) ≤ Real.log (32 * (n * m₁)) :=
    Real.log_le_log (by linarith) (by linarith)
  have h3 : 32 * (n * m₁) / Real.log (32 * (n * m₁)) ≤ 32 * (n * m₁) / Real.log (n * m₁) :=
    div_le_div_of_nonneg_left (by linarith) hH0 hH32
  have h4 : 16 * Qc / Real.log (16 * Qc) ≤ 48 * (n * m₁ / Real.log (n * m₁)) := by
    have e : 3 / 2 * (32 * (n * m₁) / Real.log (n * m₁))
        = 48 * (n * m₁ / Real.log (n * m₁)) := by ring
    linarith
  have h5 : Qc ≤ 3 * (n * m₁ / Real.log (n * m₁)) * Real.log (16 * Qc) := by
    have h := (div_le_iff₀ hℓ0).1 h4
    linarith
  have hc : 0 ≤ n * m₁ / Real.log (n * m₁) := div_nonneg (by linarith) hH0.le
  have hc2 : 0 ≤ n ^ 2 * m₁ / Real.log (n * m₁) := div_nonneg (by positivity) hH0.le
  rw [div_le_iff₀ hP0]
  calc 8 * (Real.log (16 * Qc) + (n + 2) * Qc * Real.log 2)
      ≤ 40 * n * Qc := hG_hi
    _ ≤ 40 * n * (3 * (n * m₁ / Real.log (n * m₁)) * Real.log (16 * Qc)) :=
        mul_le_mul_of_nonneg_left h5 (by linarith)
    _ = 60 * (n ^ 2 * m₁ / Real.log (n * m₁)) * (2 * Real.log (16 * Qc)) := by ring
    _ ≤ 60 * (n ^ 2 * m₁ / Real.log (n * m₁)) * gammaPub Qc :=
        mul_le_mul_of_nonneg_left hge (by linarith)

/-- **The matching lower bound when the levels are full**: for `n ≥ 1`, `m₁ ≥ 2` and
`n m₁ ≤ q ≤ (n + 1) m₁`,
`(5/14) · n² m₁ / ln(n m₁) ≤ 8 (ln(16 q) + (n + 2) q ln 2) / ⌈2 ln(16 q)⌉`. -/
theorem gamma_ratio_ge_sizes (hn : 1 ≤ n) (hm : 2 ≤ m₁) (hQ0 : n * m₁ ≤ Qc)
    (hQ : Qc ≤ (n + 1) * m₁) :
    5 / 14 * (n ^ 2 * m₁ / Real.log (n * m₁))
      ≤ 8 * (Real.log (16 * Qc) + (n + 2) * Qc * Real.log 2) / gammaPub Qc := by
  have hn0 : 0 < n := by linarith
  have hm0 : 0 < m₁ := by linarith
  have hnm : 2 ≤ n * m₁ := by nlinarith
  have hQ1 : 1 ≤ Qc := by linarith
  have hl2 := Comparison.two_thirds_le_log_two
  have hH : Real.log 2 ≤ Real.log (n * m₁) := Real.log_le_log (by norm_num) hnm
  have hH0 : 0 < Real.log (n * m₁) := by linarith
  have hP0 := gammaPub_pos hQ1
  have hlt := gammaPub_lt Qc
  have hG_lo := corrected_gamma_ge_sizes (n := n) (m₁ := m₁) (Qc := Qc) hn (by linarith) hQ0
  -- `ln(16 q) ≤ ln(32 n m₁) = 5 ln 2 + ln(n m₁)`
  have hy : 16 * Qc ≤ 32 * (n * m₁) := by nlinarith
  have hℓ : Real.log (16 * Qc) ≤ 5 * Real.log 2 + Real.log (n * m₁) := by
    have h1 : Real.log (16 * Qc) ≤ Real.log (32 * (n * m₁)) :=
      Real.log_le_log (by linarith) hy
    have h2 : Real.log (32 * (n * m₁)) = 5 * Real.log 2 + Real.log (n * m₁) := by
      rw [Real.log_mul (by norm_num) (by linarith), show (32 : ℝ) = 2 ^ 5 by norm_num,
        Real.log_pow]
      norm_num
    linarith
  have hP_hi : gammaPub Qc ≤ 14 * Real.log (n * m₁) := by linarith
  have hc2 : 0 ≤ n ^ 2 * m₁ / Real.log (n * m₁) := div_nonneg (by positivity) hH0.le
  have e : n ^ 2 * m₁ / Real.log (n * m₁) * Real.log (n * m₁) = n ^ 2 * m₁ :=
    div_mul_cancel₀ _ hH0.ne'
  rw [le_div_iff₀ hP0]
  calc 5 / 14 * (n ^ 2 * m₁ / Real.log (n * m₁)) * gammaPub Qc
      ≤ 5 / 14 * (n ^ 2 * m₁ / Real.log (n * m₁)) * (14 * Real.log (n * m₁)) :=
        mul_le_mul_of_nonneg_left hP_hi (by linarith)
    _ = 5 * n ^ 2 * m₁ := by linear_combination 5 * e
    _ ≤ _ := hG_lo

end Theta

end GapRemark

end CountingToSampling

#print axioms CountingToSampling.GapRemark.corrected_gamma_iff
#print axioms CountingToSampling.GapRemark.corrected_gamma_necessary
#print axioms CountingToSampling.GapRemark.corrected_bound_iff
#print axioms CountingToSampling.GapRemark.published_gamma_insufficient
#print axioms CountingToSampling.GapRemark.corrected_gamma_ge
#print axioms CountingToSampling.GapRemark.corrected_gamma_le
#print axioms CountingToSampling.GapRemark.corrected_gamma_theta
#print axioms CountingToSampling.GapRemark.corrected_gamma_ge_sizes
#print axioms CountingToSampling.GapRemark.corrected_gamma_le_sizes
#print axioms CountingToSampling.GapRemark.gammaPub_lt_corrected
#print axioms CountingToSampling.GapRemark.gamma_ratio_bounds
#print axioms CountingToSampling.GapRemark.div_log_le
#print axioms CountingToSampling.GapRemark.gamma_ratio_le_sizes
#print axioms CountingToSampling.GapRemark.gamma_ratio_ge_sizes
