import CountingToSampling.CostSizes
import CountingToSampling.PreGeneral
import CountingToSampling.BudgetStop

/-!
# The FPRAS of Section 9.3 for general `ε`, and its query cost

The paper states (Section "Budget and amplification"): for `0 < ε < 1`,
`β = ⌈8(1+ε)Kn/ε²⌉`, `γ₀ = ⌈2 ln(8|Q|)/ln(16/7)⌉` and the budget `b = 8 β γ₀ n |T| / (1-ε)`,
coordinatewise medians of `κ = ⌈7 ln(1/δ)⌉` independent budgeted runs of `Count`, followed by
the monotonicity correction, give valid weights that are `ε`-accurate at every state with
probability at least `1 - δ`; "the FPRAS query cost is
`O(K n² |T| ε⁻² (1-ε)⁻¹ log|Q| log(1/δ))`", and the row `Count` of the cost table reads
`K n³ m² ε⁻² H D` with `H = log(n m)`, `D = log(1/δ)`.  `AdaptiveCost.lean` has the closed form
of `κ b` only for `ε = 1/2`.  This file proves the statements for general `ε`.

## The parameters

`Fpras.β ε K n = ⌈8(1+ε)Kn/ε²⌉`, `Alg4.γ Q = ⌈2 ln(8|Q|)/ln(16/7)⌉` (as in Algorithm 4),
`Fpras.b A ε K n = 8 β γ₀ n |T| / (1-ε)`, `Fpras.κ δ = ⌈7 ln(1/δ)⌉`.

## Results

* **Accuracy** `fpras_fail_le`, `fpras_accurate`, `fpras_estimate`: the weights `medW` of
  `κ` independent budgeted runs (`budgetedCounterLaw`) are `ε`-accurate at every state except
  with probability `δ`; in particular `h(qF) ∈ (1 ± ε) C(qF)` with probability at least
  `1 - δ`.
* **Accuracy and cost for runs that stop, any medians** `fpras_stopped_fail_le`: for `κ`
  independent runs of the stopped counter of `BudgetStop.lean`, except with probability `δ`
  *every* vector of coordinatewise medians gives `ε`-accurate weights (`PreGeneral.lean`);
  `fpras_stopped_queries_le`: almost surely the `κ` runs make at most `κ b` queries;
  **`fpras_stopped`**: both at once (failure probability at most `δ` for "accurate and at most
  `κ b` queries"); `fpras_stopped_closed`: the same with the closed form of `κ b`.
* **The cost in closed form** (`0 < ε < 1`, `K, n ≥ 1`, `0 < δ ≤ 1/2`):
  `Fpras.κ_le`: `κ ≤ (17/2) ln(1/δ)`; `Fpras.β_le`: `β ≤ 17 K n / ε²`;
  **`Fpras.queries_le`**: for `|Q| ≥ 2`,
  `κ b ≤ 13872 · K n² |T| ln|Q| ln(1/δ) / (ε² (1-ε))`;
  **`Fpras.queries_le_sizes`**: for levels at most `n ≥ 1` and at most `m ≥ 2` states per
  level, `κ b ≤ 17340 · K n³ m² |Σ| ln(n m) ln(1/δ) / (ε² (1-ε))`
  (`Fpras.γ_le_sizes`: `γ₀ ≤ 15 ln(n m)`, without a hypothesis on `|Q|`).
* `log_succ_mul_natCast_le`: `ln((n+1) m) ≤ 2 ln(n m)` for `n ≥ 1`, `m ≥ 2`.
  **`adaptive_pipeline_queries_le_sizes_log`**: the first-sample bound of `CostSizes.lean`
  with `ln(n m)` in place of `ln((n+1) m)`: at most
  `414720 · K n³ m² |Σ| ln(n m) ln(1/δ) + 1072 · K n² m² |Σ| ln²(1/δ)` queries.

## Modelling choices and deviations from the paper

* The `O(·)` statements are inequalities with explicit numerals (not optimized).
* `K` is a natural number (a factorization bound), as in `BudgetCounter.lean`.
* "Using at most `κ b` queries": for the stopped runs this is a statement about the same
  probability space as the accuracy statement (`fpras_stopped`), almost surely; the stopping
  granularity is the round (see `BudgetStop.lean`).
* In `fpras_stopped_fail_le` the medians are arbitrary (`IsMedian`), a stopped run counting as
  `0`; the event "some vector of medians fails" is bounded in outer measure.
* The sizes `n`, `m` are a bound on the levels and a bound on the number of states per level
  (`levelCard`), `|Σ| = Nat.card α`.

There is no `sorry` and no axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable section

namespace CountingToSampling

/-- If `p` fails with probability at most `a` and `q` holds almost surely, then `p ∧ q` fails
with probability at most `a`. -/
lemma measureReal_not_and_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (p q : Ω → Prop) {a : ℝ} (hp : μ.real {x | ¬ p x} ≤ a)
    (hq : ∀ᵐ x ∂μ, q x) : μ.real {x | ¬ (p x ∧ q x)} ≤ a := by
  have h0 : μ.real {x | ¬ q x} = 0 := by
    rw [ae_iff] at hq
    rw [measureReal_def, hq, ENNReal.toReal_zero]
  have hsub : {x | ¬ (p x ∧ q x)} ⊆ {x | ¬ p x} ∪ {x | ¬ q x} := by
    intro x hx
    by_contra hcon
    refine hx ⟨?_, ?_⟩
    · by_contra hA
      exact hcon (Or.inl hA)
    · by_contra hB
      exact hcon (Or.inr hB)
  calc μ.real {x | ¬ (p x ∧ q x)}
      ≤ μ.real ({x | ¬ p x} ∪ {x | ¬ q x}) := measureReal_mono hsub
    _ ≤ μ.real {x | ¬ p x} + μ.real {x | ¬ q x} := measureReal_union_le _ _
    _ ≤ a := by
        rw [h0, add_zero]
        exact hp

namespace LNFA

/-- `ln((n+1) m) ≤ 2 ln(n m)` for `n ≥ 1` and `m ≥ 2`, since `(n+1) m ≤ (n m)²`. -/
lemma log_succ_mul_natCast_le {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m) :
    Real.log (((n : ℝ) + 1) * m) ≤ 2 * Real.log ((n : ℝ) * m) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hnm : (2 : ℝ) ≤ n * m := by nlinarith
  have hm_le : (m : ℝ) ≤ n * m := by nlinarith
  have h2 : 2 * ((n : ℝ) * m) ≤ (n * m) * (n * m) := by nlinarith
  have h1 : ((n : ℝ) + 1) * m ≤ ((n : ℝ) * m) ^ 2 := by
    rw [sq]
    nlinarith
  have hpos : 0 < ((n : ℝ) + 1) * m := by positivity
  calc Real.log (((n : ℝ) + 1) * m) ≤ Real.log (((n : ℝ) * m) ^ 2) := Real.log_le_log hpos h1
    _ = 2 * Real.log ((n : ℝ) * m) := by
        rw [Real.log_pow]
        norm_num

variable {α Q : Type*} [Finite α] [Finite Q] {A : LNFA α Q} {I : Indep α}

/-! ## The parameters of the FPRAS -/

namespace Fpras

/-- `β = ⌈8 (1+ε) K n / ε²⌉`: the number of runs per batch. -/
def β (ε : ℝ) (K n : ℕ) : ℕ := ⌈8 * (1 + ε) * K * n / ε ^ 2⌉₊

/-- `b = 8 β γ₀ n |T| / (1 - ε)`: the query budget of one run of the counter. -/
def b (A : LNFA α Q) (ε : ℝ) (K n : ℕ) : ℝ :=
  8 * (β ε K n : ℝ) * Alg4.γ Q * n * Fintype.card A.Trans / (1 - ε)

/-- `κ = ⌈7 ln(1/δ)⌉`: the number of budgeted runs. -/
def κ (δ : ℝ) : ℕ := ⌈7 * Real.log (1 / δ)⌉₊

/-- The choice of `β` satisfies the hypothesis of Theorem `thm:count`. -/
lemma β_spec {ε : ℝ} (hε0 : 0 < ε) (K n : ℕ) :
    8 * (1 + ε) * K * n ≤ (β ε K n : ℝ) * ε ^ 2 := by
  have hε2 : 0 < ε ^ 2 := by positivity
  exact (div_le_iff₀ hε2).1 (Nat.le_ceil _)

/-- The budget is `8` times the bound of Corollary `cor:fpras` on the restricted expected
cost. -/
lemma b_spec (A : LNFA α Q) (ε : ℝ) (K n : ℕ) :
    8 * ((Alg4.γ Q * β ε K n * n * Fintype.card A.Trans : ℝ) / (1 - ε)) ≤ b A ε K n := by
  unfold b
  exact le_of_eq (by ring)

lemma b_nonneg (A : LNFA α Q) {ε : ℝ} (hε1 : ε < 1) (K n : ℕ) : 0 ≤ b A ε K n := by
  have h1ε : 0 < 1 - ε := by linarith
  unfold b
  exact div_nonneg (by positivity) h1ε.le

/-- `κ = ⌈7 ln(1/δ)⌉ ≤ (17/2) ln(1/δ)` for `δ ≤ 1/2`. -/
lemma κ_le {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) : (κ δ : ℝ) ≤ 17 / 2 * Real.log (1 / δ) := by
  have hL := two_thirds_le_log_inv hδ0 hδ
  have h0 : 0 ≤ 7 * Real.log (1 / δ) := by linarith
  have hc := (Nat.ceil_lt_add_one h0).le
  unfold κ
  linarith

/-- `β = ⌈8 (1+ε) K n / ε²⌉ ≤ 17 K n / ε²` for `0 < ε < 1` and `K, n ≥ 1`. -/
lemma β_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {K n : ℕ} (hK : 1 ≤ K) (hn : 1 ≤ n) :
    (β ε K n : ℝ) ≤ 17 * (K * n) / ε ^ 2 := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hKn : (1 : ℝ) ≤ K * n := by nlinarith
  have hε2 : 0 < ε ^ 2 := by positivity
  have hε2' : ε ^ 2 ≤ 1 := by nlinarith
  have hβ0 : 0 ≤ 8 * (1 + ε) * K * n / ε ^ 2 := by positivity
  have hc := (Nat.ceil_lt_add_one hβ0).le
  have h8 : 8 * (1 + ε) * K * n / ε ^ 2 ≤ 16 * (K * n) / ε ^ 2 := by
    rw [div_le_div_iff_of_pos_right hε2]
    nlinarith
  have h1 : (1 : ℝ) ≤ (K * n) / ε ^ 2 := by
    rw [le_div_iff₀ hε2]
    linarith
  have e : 17 * ((K : ℝ) * n) / ε ^ 2 = 16 * (K * n) / ε ^ 2 + (K * n) / ε ^ 2 := by ring
  unfold β
  linarith

omit [Finite α] in
/-- `γ₀ = ⌈2 ln(8|Q|) / ln(16/7)⌉ ≤ 15 ln(n m)` for an automaton with levels at most `n ≥ 1`
and at most `m ≥ 2` states per level. -/
lemma γ_le_sizes {n m : ℕ} (hn : ∀ q, A.level q ≤ n) (hm : ∀ i, A.levelCard i ≤ m)
    (hn1 : 1 ≤ n) (hm2 : 2 ≤ m) : (Alg4.γ Q : ℝ) ≤ 15 * Real.log ((n : ℝ) * m) := by
  have hne : Nonempty Q := ⟨A.init⟩
  have hQpos : (0 : ℝ) < Nat.card Q := by exact_mod_cast Nat.card_pos
  have hQ1 : (1 : ℝ) ≤ Nat.card Q := by exact_mod_cast Nat.card_pos (α := Q)
  have hQle : (Nat.card Q : ℝ) ≤ ((n : ℝ) + 1) * m := by
    exact_mod_cast card_states_le hn hm
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hnm : (2 : ℝ) ≤ n * m := by nlinarith
  have hl2 := two_thirds_le_log_two
  have hX : Real.log 2 ≤ Real.log ((n : ℝ) * m) := Real.log_le_log (by norm_num) hnm
  have hlogQ : Real.log (Nat.card Q) ≤ 2 * Real.log ((n : ℝ) * m) :=
    (Real.log_le_log hQpos hQle).trans (log_succ_mul_natCast_le hn1 hm2)
  have hlogQ0 : 0 ≤ Real.log (Nat.card Q : ℝ) := Real.log_nonneg hQ1
  have h8 : Real.log (8 * Nat.card Q) = 3 * Real.log 2 + Real.log (Nat.card Q) := by
    have e : (8 : ℝ) * Nat.card Q = 2 * (2 * (2 * Nat.card Q)) := by ring
    rw [e, Real.log_mul (by norm_num) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_mul (by norm_num) hQpos.ne']
    ring
  have h167 : 18 / 23 ≤ Real.log (16 / 7) := by
    have h := Real.le_log_one_add_of_nonneg (x := 9 / 7) (by norm_num)
    norm_num at h
    linarith
  have hdiv : 2 * Real.log (8 * Nat.card Q) / Real.log (16 / 7)
      ≤ 13 * Real.log ((n : ℝ) * m) := by
    rw [div_le_iff₀ (by linarith), h8]
    nlinarith [mul_le_mul_of_nonneg_left h167
      (show (0 : ℝ) ≤ Real.log ((n : ℝ) * m) by linarith)]
  have h0 : 0 ≤ 2 * Real.log (8 * Nat.card Q) / Real.log (16 / 7) := by
    refine div_nonneg ?_ (by linarith)
    rw [h8]
    linarith
  have hc := (Nat.ceil_lt_add_one h0).le
  unfold Alg4.γ
  linarith

/-- `b ≤ 1632 · K n² |T| ln|Q| / (ε² (1 - ε))` for `0 < ε < 1`, `K, n ≥ 1`, `|Q| ≥ 2`. -/
theorem b_le (A : LNFA α Q) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {K n : ℕ} (hK : 1 ≤ K)
    (hn : 1 ≤ n) (hQ : 2 ≤ Nat.card Q) :
    b A ε K n ≤ 1632 * K * n ^ 2 * Fintype.card A.Trans * Real.log (Nat.card Q)
      / (ε ^ 2 * (1 - ε)) := by
  have hβ := β_le hε0 hε1 hK hn
  have hγ := Alg4.γ_le (Q := Q) hQ
  have h1ε : 0 < 1 - ε := by linarith
  have hQ' : (2 : ℝ) ≤ Nat.card Q := by exact_mod_cast hQ
  have hlogQ0 : 0 ≤ Real.log (Nat.card Q : ℝ) := Real.log_nonneg (by linarith)
  have hβb0 : (0 : ℝ) ≤ 17 * (K * n) / ε ^ 2 := by positivity
  have hprod : (β ε K n : ℝ) * (Alg4.γ Q : ℝ)
      ≤ 17 * (K * n) / ε ^ 2 * (12 * Real.log (Nat.card Q)) :=
    mul_le_mul hβ hγ (Nat.cast_nonneg _) hβb0
  have hc : (0 : ℝ) ≤ 8 * n * Fintype.card A.Trans / (1 - ε) :=
    div_nonneg (by positivity) h1ε.le
  unfold b
  calc 8 * (β ε K n : ℝ) * Alg4.γ Q * n * Fintype.card A.Trans / (1 - ε)
      = (β ε K n : ℝ) * (Alg4.γ Q : ℝ) * (8 * n * Fintype.card A.Trans / (1 - ε)) := by ring
    _ ≤ 17 * (K * n) / ε ^ 2 * (12 * Real.log (Nat.card Q))
          * (8 * n * Fintype.card A.Trans / (1 - ε)) := mul_le_mul_of_nonneg_right hprod hc
    _ = 1632 * K * n ^ 2 * Fintype.card A.Trans * Real.log (Nat.card Q)
          / (ε ^ 2 * (1 - ε)) := by
        rw [← div_div]
        ring

/-- **The FPRAS query cost** (Section 9.3): `κ b = O(K n² |T| ε⁻² (1-ε)⁻¹ log|Q| log(1/δ))`,
explicitly `κ b ≤ 13872 · K n² |T| ln|Q| ln(1/δ) / (ε² (1 - ε))` for `0 < ε < 1`,
`K, n ≥ 1`, `|Q| ≥ 2` and `0 < δ ≤ 1/2`. -/
theorem queries_le (A : LNFA α Q) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {K n : ℕ} (hK : 1 ≤ K)
    (hn : 1 ≤ n) (hQ : 2 ≤ Nat.card Q) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    (κ δ : ℝ) * b A ε K n
      ≤ 13872 * K * n ^ 2 * Fintype.card A.Trans * Real.log (Nat.card Q) * Real.log (1 / δ)
        / (ε ^ 2 * (1 - ε)) := by
  have hκ := κ_le hδ0 hδ
  have hb := b_le A hε0 hε1 hK hn hQ
  have hb0 := b_nonneg A hε1 K n
  have hL := two_thirds_le_log_inv hδ0 hδ
  have hκ0 : (0 : ℝ) ≤ 17 / 2 * Real.log (1 / δ) := by linarith
  calc (κ δ : ℝ) * b A ε K n
      ≤ 17 / 2 * Real.log (1 / δ)
          * (1632 * K * n ^ 2 * Fintype.card A.Trans * Real.log (Nat.card Q)
            / (ε ^ 2 * (1 - ε))) := mul_le_mul hκ hb hb0 hκ0
    _ = 13872 * K * n ^ 2 * Fintype.card A.Trans * Real.log (Nat.card Q) * Real.log (1 / δ)
          / (ε ^ 2 * (1 - ε)) := by ring

/-- `b ≤ 2040 · K n³ m² |Σ| ln(n m) / (ε² (1 - ε))` in terms of the sizes. -/
theorem b_le_sizes {n m : ℕ} (hn : ∀ q, A.level q ≤ n) (hm : ∀ i, A.levelCard i ≤ m)
    (hn1 : 1 ≤ n) (hm2 : 2 ≤ m) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {K : ℕ} (hK : 1 ≤ K) :
    b A ε K n ≤ 2040 * K * n ^ 3 * m ^ 2 * Nat.card α * Real.log ((n : ℝ) * m)
      / (ε ^ 2 * (1 - ε)) := by
  have hβ := β_le hε0 hε1 hK hn1
  have hγ := γ_le_sizes hn hm hn1 hm2
  have hT : (Fintype.card A.Trans : ℝ) ≤ n * m ^ 2 * Nat.card α := by
    exact_mod_cast card_trans_le hn hm
  have h1ε : 0 < 1 - ε := by linarith
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hnm : (2 : ℝ) ≤ n * m := by nlinarith
  have hX0 : 0 ≤ Real.log ((n : ℝ) * m) := Real.log_nonneg (by linarith)
  have hβb0 : (0 : ℝ) ≤ 17 * (K * n) / ε ^ 2 := by positivity
  have h1 : (β ε K n : ℝ) * (Alg4.γ Q : ℝ)
      ≤ 17 * (K * n) / ε ^ 2 * (15 * Real.log ((n : ℝ) * m)) :=
    mul_le_mul hβ hγ (Nat.cast_nonneg _) hβb0
  have h2 : (β ε K n : ℝ) * (Alg4.γ Q : ℝ) * Fintype.card A.Trans
      ≤ 17 * (K * n) / ε ^ 2 * (15 * Real.log ((n : ℝ) * m)) * (n * m ^ 2 * Nat.card α) :=
    mul_le_mul h1 hT (Nat.cast_nonneg _) (mul_nonneg hβb0 (by linarith))
  have hc : (0 : ℝ) ≤ 8 * n / (1 - ε) := div_nonneg (by positivity) h1ε.le
  unfold b
  calc 8 * (β ε K n : ℝ) * Alg4.γ Q * n * Fintype.card A.Trans / (1 - ε)
      = (β ε K n : ℝ) * (Alg4.γ Q : ℝ) * Fintype.card A.Trans * (8 * n / (1 - ε)) := by ring
    _ ≤ 17 * (K * n) / ε ^ 2 * (15 * Real.log ((n : ℝ) * m)) * (n * m ^ 2 * Nat.card α)
          * (8 * n / (1 - ε)) := mul_le_mul_of_nonneg_right h2 hc
    _ = 2040 * K * n ^ 3 * m ^ 2 * Nat.card α * Real.log ((n : ℝ) * m)
          / (ε ^ 2 * (1 - ε)) := by
        rw [← div_div]
        ring

/-- **The FPRAS query cost in terms of the sizes** (cost table, row `Count`):
`κ b ≤ 17340 · K n³ m² |Σ| ln(n m) ln(1/δ) / (ε² (1 - ε))` for an automaton with levels at
most `n ≥ 1` and at most `m ≥ 2` states per level, `0 < ε < 1`, `K ≥ 1`, `0 < δ ≤ 1/2`. -/
theorem queries_le_sizes {n m : ℕ} (hn : ∀ q, A.level q ≤ n) (hm : ∀ i, A.levelCard i ≤ m)
    (hn1 : 1 ≤ n) (hm2 : 2 ≤ m) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {K : ℕ} (hK : 1 ≤ K)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    (κ δ : ℝ) * b A ε K n
      ≤ 17340 * K * n ^ 3 * m ^ 2 * Nat.card α * Real.log ((n : ℝ) * m) * Real.log (1 / δ)
        / (ε ^ 2 * (1 - ε)) := by
  have hκ := κ_le hδ0 hδ
  have hb := b_le_sizes hn hm hn1 hm2 hε0 hε1 hK
  have hb0 := b_nonneg A hε1 K n
  have hL := two_thirds_le_log_inv hδ0 hδ
  have hκ0 : (0 : ℝ) ≤ 17 / 2 * Real.log (1 / δ) := by linarith
  calc (κ δ : ℝ) * b A ε K n
      ≤ 17 / 2 * Real.log (1 / δ)
          * (2040 * K * n ^ 3 * m ^ 2 * Nat.card α * Real.log ((n : ℝ) * m)
            / (ε ^ 2 * (1 - ε))) := mul_le_mul hκ hb hb0 hκ0
    _ = 17340 * K * n ^ 3 * m ^ 2 * Nat.card α * Real.log ((n : ℝ) * m) * Real.log (1 / δ)
          / (ε ^ 2 * (1 - ε)) := by ring

end Fpras

/-! ## Accuracy of the FPRAS -/

/-- **The FPRAS of Section 9.3, failure form.**  For `0 < ε < 1`, a factorization bound `K`
and `δ > 0`: the weights computed from `κ = ⌈7 ln(1/δ)⌉` independent budgeted runs of the
counter with `β = ⌈8(1+ε)Kn/ε²⌉`, `γ₀ = ⌈2 ln(8|Q|)/ln(16/7)⌉` and `b = 8 β γ₀ n |T|/(1-ε)`
(coordinatewise medians, monotone weights) fail to be `ε`-accurate with probability at most
`δ`. -/
theorem fpras_fail_le {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {K : ℕ}
    (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t) {δ : ℝ}
    (hδ0 : 0 < δ) :
    (Measure.pi fun _ : Fin (Fpras.κ δ) =>
        A.budgetedCounterLaw I n (Alg4.γ Q) (Fpras.β ε K n) (Fpras.b A ε K n)).real
      {out | ¬ Accurate I ε (medW out)} ≤ δ :=
  preprocess_fail_le hn hreach hε0 hε1 hK (Fpras.β_spec hε0 K n) (Nat.le_ceil _)
    (Fpras.b_spec A ε K n) hδ0 (Nat.le_ceil _)

/-- **The FPRAS of Section 9.3.**  With probability at least `1 - δ` the weights are
`ε`-accurate at every state. -/
theorem fpras_accurate {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {K : ℕ}
    (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t) {δ : ℝ}
    (hδ0 : 0 < δ) :
    1 - δ ≤ (Measure.pi fun _ : Fin (Fpras.κ δ) =>
        A.budgetedCounterLaw I n (Alg4.γ Q) (Fpras.β ε K n) (Fpras.b A ε K n)).real
      {out | Accurate I ε (medW out)} := by
  have hbad := fpras_fail_le (I := I) hn hreach hε0 hε1 hK hδ0
  have hcover : (Measure.pi fun _ : Fin (Fpras.κ δ) =>
        A.budgetedCounterLaw I n (Alg4.γ Q) (Fpras.β ε K n) (Fpras.b A ε K n)).real Set.univ
      ≤ (Measure.pi fun _ : Fin (Fpras.κ δ) =>
          A.budgetedCounterLaw I n (Alg4.γ Q) (Fpras.β ε K n) (Fpras.b A ε K n)).real
          {out | Accurate I ε (medW out)}
        + (Measure.pi fun _ : Fin (Fpras.κ δ) =>
          A.budgetedCounterLaw I n (Alg4.γ Q) (Fpras.β ε K n) (Fpras.b A ε K n)).real
          {out | ¬ Accurate I ε (medW out)} := by
    refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
    intro out _
    exact Classical.em _
  rw [probReal_univ] at hcover
  linarith

/-- **The estimate of the FPRAS.**  With probability at least `1 - δ`,
`h(qF) ∈ (1 ± ε) C(qF)`, where `C(qF) = |𝒯(qF)|` is the number of traces. -/
theorem fpras_estimate {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {K : ℕ}
    (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t) {δ : ℝ}
    (hδ0 : 0 < δ) (qF : Q) :
    1 - δ ≤ (Measure.pi fun _ : Fin (Fpras.κ δ) =>
        A.budgetedCounterLaw I n (Alg4.γ Q) (Fpras.β ε K n) (Fpras.b A ε K n)).real
      {out | (1 - ε) * (A.C I qF : ℝ) ≤ (medW out).h qF
        ∧ (medW out).h qF ≤ (1 + ε) * (A.C I qF : ℝ)} := by
  refine (fpras_accurate (I := I) hn hreach hε0 hε1 hK hδ0).trans (measureReal_mono ?_)
  intro out hout
  exact hout qF

/-! ## The FPRAS with runs that stop, any medians, and its number of queries -/

/-- **Lemma `lem:budget` for the stopped run, in the form needed by Proposition `prop:pre`**:
the stopped run fails to return `ε`-accurate weights with probability at most `1/4`. -/
theorem stopped_counter_fail_le {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {K : ℕ}
    (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t) {β : ℕ}
    (hβ : 8 * (1 + ε) * K * n ≤ β * ε ^ 2) {γ : ℕ}
    (hγ : 2 * Real.log (8 * Nat.card Q) / Real.log (16 / 7) ≤ γ) {b : ℝ}
    (hb : 8 * ((γ * β * n * Fintype.card A.Trans : ℝ) / (1 - ε)) ≤ b) :
    (A.stoppedAlgCounterLaw I n γ β b).real
        {t | ¬ ∃ N', (stopOut t).map ValidW.h = some N' ∧ A.AccVec I ε N'} ≤ 1 / 4 := by
  have h := stopped_counter_accurate hn hreach hε0 hε1 hK hβ hγ hb
  have hsub : {t : Halting (CState A) | ¬ ∃ N', (stopOut t).map ValidW.h = some N'
        ∧ A.AccVec I ε N'}
      ⊆ {t | ∃ W, stopOut t = some W ∧ Accurate I ε W}ᶜ := by
    rintro t ht ⟨W, hW, hacc⟩
    refine ht ⟨W.h, ?_, hacc⟩
    rw [hW]
    rfl
  have h1 := measureReal_mono (μ := A.stoppedAlgCounterLaw I n γ β b) hsub
  rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete] at h1
  linarith

/-- **The FPRAS with runs that stop and arbitrary medians, accuracy.**  Make
`κ = ⌈7 ln(1/δ)⌉` independent runs of the counter that stop before exceeding the budget `b`.
Except with probability `δ`, **every** vector `h₀` of coordinatewise medians of the `κ`
outputs (a stopped run counting as `0`) gives valid weights `monoW h₀` that are `ε`-accurate
at every state. -/
theorem fpras_stopped_fail_le {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {K : ℕ}
    (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t) {δ : ℝ}
    (hδ0 : 0 < δ) :
    (Measure.pi fun _ : Fin (Fpras.κ δ) =>
        A.stoppedAlgCounterLaw I n (Alg4.γ Q) (Fpras.β ε K n) (Fpras.b A ε K n)).real
      {t | ¬ ∀ h₀ : Q → ℝ,
        (∀ q, IsMedian (fun i => outVal ((stopOut (t i)).map ValidW.h) q) (h₀ q)) →
          Accurate I ε (monoW h₀ : ValidW A)} ≤ δ := by
  have hfail := stopped_counter_fail_le (I := I) hn hreach hε0 hε1 hK (Fpras.β_spec hε0 K n)
    (Nat.le_ceil _) (Fpras.b_spec A ε K n)
  have h := pre_general_fail_le (A := A) (I := I)
    (A.stoppedAlgCounterLaw I n (Alg4.γ Q) (Fpras.β ε K n) (Fpras.b A ε K n))
    (fun t => (stopOut t).map ValidW.h) (fun _ => Measurable.of_discrete) hreach hε0.le
    (p := 1 / 4) (by norm_num) (by norm_num) hfail (Fpras.κ δ)
  have h34 : (4 * (1 / 4) * (1 - 1 / 4) : ℝ) = 3 / 4 := by norm_num
  rw [h34] at h
  exact h.trans (sqrt_three_quarters_pow_le hδ0 (Nat.le_ceil _))

/-- **The FPRAS with runs that stop makes at most `κ b` queries**, almost surely. -/
theorem fpras_stopped_queries_le (I : Indep α) (n : ℕ) {ε : ℝ} (hε1 : ε < 1) (K : ℕ) (δ : ℝ) :
    ∀ᵐ t ∂(Measure.pi fun _ : Fin (Fpras.κ δ) =>
        A.stoppedAlgCounterLaw I n (Alg4.γ Q) (Fpras.β ε K n) (Fpras.b A ε K n)),
      ∑ i, (stopQueries (t i) : ℝ) ≤ Fpras.κ δ * Fpras.b A ε K n :=
  stopped_runs_queries_le_ae I n (Alg4.γ Q) (Fpras.β ε K n) (Fpras.b_nonneg A hε1 K n) _

/-- **The FPRAS of Section 9.3, output and number of queries on one probability space.**
Make `κ = ⌈7 ln(1/δ)⌉` independent stopped runs of the counter with
`β = ⌈8(1+ε)Kn/ε²⌉`, `γ₀ = ⌈2 ln(8|Q|)/ln(16/7)⌉` and the budget `b = 8 β γ₀ n |T|/(1-ε)`.
Except with probability `δ`, every vector of coordinatewise medians gives `ε`-accurate
weights **and** the runs have made at most `κ b` membership queries in total. -/
theorem fpras_stopped {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {K : ℕ}
    (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t) {δ : ℝ}
    (hδ0 : 0 < δ) :
    (Measure.pi fun _ : Fin (Fpras.κ δ) =>
        A.stoppedAlgCounterLaw I n (Alg4.γ Q) (Fpras.β ε K n) (Fpras.b A ε K n)).real
      {t | ¬ ((∀ h₀ : Q → ℝ,
          (∀ q, IsMedian (fun i => outVal ((stopOut (t i)).map ValidW.h) q) (h₀ q)) →
            Accurate I ε (monoW h₀ : ValidW A))
        ∧ ∑ i, (stopQueries (t i) : ℝ) ≤ Fpras.κ δ * Fpras.b A ε K n)} ≤ δ := by
  have h1 := fpras_stopped_fail_le (I := I) hn hreach hε0 hε1 hK hδ0
  have hae := fpras_stopped_queries_le (A := A) I n hε1 K δ
  exact measureReal_not_and_le _ _ _ h1 hae

/-- **The FPRAS of Section 9.3 with its cost in closed form.**  For `0 < ε < 1`, `K, n ≥ 1`,
`|Q| ≥ 2` and `0 < δ ≤ 1/2`: except with probability `δ`, every vector of coordinatewise
medians of the `κ` stopped runs gives `ε`-accurate weights and the runs have made at most
`13872 · K n² |T| ln|Q| ln(1/δ) / (ε² (1 - ε))` membership queries. -/
theorem fpras_stopped_closed {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {K : ℕ}
    (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t) (hn1 : 1 ≤ n)
    (hQ : 2 ≤ Nat.card Q) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    (Measure.pi fun _ : Fin (Fpras.κ δ) =>
        A.stoppedAlgCounterLaw I n (Alg4.γ Q) (Fpras.β ε K n) (Fpras.b A ε K n)).real
      {t | ¬ ((∀ h₀ : Q → ℝ,
          (∀ q, IsMedian (fun i => outVal ((stopOut (t i)).map ValidW.h) q) (h₀ q)) →
            Accurate I ε (monoW h₀ : ValidW A))
        ∧ ∑ i, (stopQueries (t i) : ℝ)
          ≤ 13872 * K * n ^ 2 * Fintype.card A.Trans * Real.log (Nat.card Q)
            * Real.log (1 / δ) / (ε ^ 2 * (1 - ε)))} ≤ δ := by
  have hK1 : 1 ≤ K := one_le_factBound hreach hK
  have hcost := Fpras.queries_le A hε0 hε1 hK1 hn1 hQ hδ0 hδ
  refine le_trans (measureReal_mono ?_) (fpras_stopped (I := I) hn hreach hε0 hε1 hK hδ0)
  intro t ht hgood
  exact ht ⟨hgood.1, hgood.2.trans hcost⟩

/-! ## The first-sample bound of Algorithm 4 with `ln(n m)` -/

/-- **The number of queries of Algorithm 4 in terms of `n`, `m`, `|Σ|`, with `H = ln(n m)`**
(cost table, row "`Sample`, first").  For levels at most `n ≥ 1` and at most `m ≥ 2` states per
level, on every sample point Algorithm 4 makes at most
`414720 · K n³ m² |Σ| ln(n m) ln(1/δ) + 1072 · K n² m² |Σ| ln²(1/δ)` membership queries. -/
theorem adaptive_pipeline_queries_le_sizes_log {K n m : ℕ} (hK : 1 ≤ K) (hn1 : 1 ≤ n)
    (hm2 : 2 ≤ m) (hn : ∀ q, A.level q ≤ n) (hm : ∀ i, A.levelCard i ≤ m) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (hQ : 2 ≤ Nat.card Q)
    (s : Fin (Alg4.κ δ) → CState A) (I : Indep α) (qF : Q)
    (x : Fin (Alg4.Rhat K n δ qF (medW fun i => budgetOut (Alg4.b A K n) (s i)))
      → A.Tape n × Fin (Alg4.Mhat K n δ qF (medW fun i => budgetOut (Alg4.b A K n) (s i)))) :
    preQueries (Alg4.b A K n) s
        + (A.budgetSampleQueries I n qF
            (Alg4.Mhat K n δ qF (medW fun i => budgetOut (Alg4.b A K n) (s i)))
            (4 * Alg4.Rhat K n δ qF (medW fun i => budgetOut (Alg4.b A K n) (s i))
              * Fintype.card A.Trans) x : ℝ)
      ≤ 414720 * K * n ^ 3 * m ^ 2 * Nat.card α * Real.log ((n : ℝ) * m) * Real.log (1 / δ)
        + 1072 * K * n ^ 2 * m ^ 2 * Nat.card α * Real.log (1 / δ) ^ 2 := by
  have h := adaptive_pipeline_queries_le_sizes hK hn1 hn hm hδ0 hδ hQ s I qF x
  have hlog := log_succ_mul_natCast_le hn1 hm2
  have hD0 : 0 ≤ Real.log (1 / δ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  have hc : (0 : ℝ) ≤ 207360 * K * n ^ 3 * m ^ 2 * Nat.card α := by positivity
  have h1 : 207360 * (K : ℝ) * n ^ 3 * m ^ 2 * Nat.card α * Real.log (((n : ℝ) + 1) * m)
        * Real.log (1 / δ)
      ≤ 207360 * K * n ^ 3 * m ^ 2 * Nat.card α * (2 * Real.log ((n : ℝ) * m))
        * Real.log (1 / δ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hc) hD0
  have e : 207360 * (K : ℝ) * n ^ 3 * m ^ 2 * Nat.card α * (2 * Real.log ((n : ℝ) * m))
        * Real.log (1 / δ)
      = 414720 * K * n ^ 3 * m ^ 2 * Nat.card α * Real.log ((n : ℝ) * m)
        * Real.log (1 / δ) := by ring
  linarith

end LNFA

end CountingToSampling

/-! ## Axiom audit -/

#print axioms CountingToSampling.LNFA.log_succ_mul_natCast_le
#print axioms CountingToSampling.LNFA.Fpras.κ_le
#print axioms CountingToSampling.LNFA.Fpras.β_le
#print axioms CountingToSampling.LNFA.Fpras.γ_le_sizes
#print axioms CountingToSampling.LNFA.Fpras.b_le
#print axioms CountingToSampling.LNFA.Fpras.queries_le
#print axioms CountingToSampling.LNFA.Fpras.b_le_sizes
#print axioms CountingToSampling.LNFA.Fpras.queries_le_sizes
#print axioms CountingToSampling.LNFA.fpras_fail_le
#print axioms CountingToSampling.LNFA.fpras_accurate
#print axioms CountingToSampling.LNFA.fpras_estimate
#print axioms CountingToSampling.LNFA.stopped_counter_fail_le
#print axioms CountingToSampling.LNFA.fpras_stopped_fail_le
#print axioms CountingToSampling.LNFA.fpras_stopped_queries_le
#print axioms CountingToSampling.LNFA.fpras_stopped
#print axioms CountingToSampling.LNFA.fpras_stopped_closed
#print axioms CountingToSampling.LNFA.adaptive_pipeline_queries_le_sizes_log
