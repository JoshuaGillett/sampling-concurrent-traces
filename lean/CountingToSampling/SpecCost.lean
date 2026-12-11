import CountingToSampling.ComparisonBridge
import CountingToSampling.Alg4RealKMore
import CountingToSampling.FinalCost
import CountingToSampling.CostFurther
import CountingToSampling.GapRemarkMore
import CountingToSampling.Oracle

/-!
# Paper forms: costs and the comparison

This file states the cost claims of the paper (version 2) in the paper's own parameters and
for the parameters that its Algorithm 4 computes, where the earlier files prove them in another
form.  It covers: the abstract (`Õ(n^(ω+2) m²)` for the first sample, `Õ(n^(ω+1) m²)` for
each further one), the "Cost" paragraph of Section 8 (`|T| ≤ n m² |Σ|`, the oracle time, the
two `Õ` statements), the rows `Count`, "`Sample`, first" and "`Sample`, further" of Table 2,
the four baseline sampler rows of Table 2 derived from the parameters printed in
de Colnet–Meel–Mathur ([8]), and four sentences of Appendix B.

What was missing before, and is proved here:

* **The real `K`.**  Algorithm 4 computes its parameters from the real number
  `K = min(ω n^ω, (n/ω + 1)^(ω-1))` (`Alg4.Kreal`).  The closed-form costs in `n`, `m`, `|Σ|`
  were proved for the rounded constant `Alg4.Kw` (`CostSizes.lean`, `CostExponents.lean`,
  `FinalCost.lean`); for the real `K` only the forms in `n`, `|T|`, `|Q|` existed
  (`Alg4RealKMore.lean`).  Here all forms are for a real `K ≥ 1`.
* **`H = log(n m)` without `m ≥ 2`.**  The logarithm is `ln(n m)` under `n m ≥ 2`, and no lower
  bound on `|Q|` is assumed.
* **`|Σ|` without the end marker.**  `withMarker_card_trans_le`: the automaton with the end
  marker has at most `(n₀ + 1) m² |Σ|` transitions, with `Σ` the alphabet of the input, so the
  costs for the language are stated with `|Σ|` and not `|Σ| + 1`.
* **The word length.**  `abstract_first_sample_wordLength`, `nfa_abstract_first_sample`: the
  cost in the length `n₀ ≥ 1` of the words (the abstract), not in the depth `n = n₀ + 1`.
* **The baseline rows from the printed parameters.**  `table2_sampler_published` and the three
  theorems after it start from the quoted `β`, `γ`, the number of core runs and the number of
  calls, not from the bound `cnt` for the counter.

## Definitions

* `preWeights A K n s`, `AttemptPoints A K n δ qF W`: the weights computed by the
  preprocessing from the final states `s` of the counter runs, and the type of the sample
  points of the sampling phase.
* `firstQueries A I K n δ qF s x`: the number of membership queries of Algorithm 4 with the
  real `K` on the sample point `(s, x)` (the left side of `LNFA.realK_queries_le`).
  `furtherQueries A I K n δ qF W x`: the queries of the sampling phase alone, for weights `W`.
* `countBudget A ε K n = 8 ⌈8(1+ε)Kn/ε²⌉ γ₀ n |T| / (1 - ε)`: the budget of Section 7.2 for a
  real `K` (`countBudget_natCast`: it is `Fpras.b` for a natural `K`).

## Results (`0 < δ ≤ 1/2` throughout; `D = ln(1/δ)`, `H = ln(n m)`)

Sizes ("Cost" paragraph):
* `withMarker_card_trans_le`, `finalAut_card_trans_le_sizes`: `|T| ≤ n m² |Σ|` with
  `n = n₀ + 1`, `|Σ|` without the end marker (needs `Σ ≠ ∅`).
* `finalAut_card_states_le_sizes`: `|Q| ≤ (n + 1) m`.  `oracle_time_final`: `ω |Q| |w|^ω ≤
  2 ω m n^(ω+1)`.

Table 2, for a layered automaton with levels `≤ n`, at most `m` states per level, `n m ≥ 2`:
* **`table2_sample_first`**: `firstQueries ≤ 264600 K n³ m² |Σ| H D + 1072 K n² m² |Σ| D²`.
* **`table2_sample_further`**: `furtherQueries ≤ 1072 K n² m² |Σ| D²`.
* **`table2_count_row`**: `κ b ≤ 34680 |Σ| · K n³ m² ε⁻² H D` for `0 < ε ≤ 1/2`.
* **`table2_sampler_published`**, `table2_sampler_corrected`,
  `table2_sampler_published_validator`, `table2_sampler_corrected_validator`: the four entries
  for the sampler of [8], from the quoted parameters.  `summary_sampler_published` and the
  three theorems after it: the same at constant `δ` (`Õ(n^(ω+6) m²)`, `Õ(n^(3ω+6) m²)`,
  `Õ(n^(ω+8) m³)`, `Õ(n^(4ω+8) m³)`).

"Cost" paragraph and abstract:
* **`cost_first_sample`**, **`cost_further_sample`**: for `1 ≤ K ≤ (n/ω + 1)^(ω-1)`,
  `264600 · 2^(ω-1) n^(ω+2) m² |Σ| H D + 1072 · 2^(ω-1) n^(ω+1) m² |Σ| D²` and
  `1072 · 2^(ω-1) n^(ω+1) m² |Σ| D²`.
* **`abstract_first_sample`**, `abstract_further_sample`: with the `K` of Algorithm 4,
  `firstQueries ≤ 398508 · 2^(ω-1) |Σ| · n^(ω+2) m² · H D²`.
* **`final_first_sample`**, `final_further_sample`: the same for the automaton of Algorithm 4
  (end marker, pruning), in the parameters of the unrolled input.
* **`abstract_first_sample_wordLength`**, `abstract_further_sample_wordLength`,
  `nfa_abstract_first_sample`, `nfa_abstract_further_sample`: in the word length `n₀ ≥ 1`:
  `1589208 · 4^ω |Σ| · n₀^(ω+2) m² · ln(n₀ m) D²` and `1072 · 4^ω |Σ| · n₀^(ω+1) m² · D²`.
* `thm81_forms_le_of_card`, `thm81_forms_le_exponents_of_card`, **`final_thm81_forms_le`**:
  the closed form `211680 K n² |T| ln|Q| D + 1072 K n |T| D²` of Theorem 8.1 is at most
  `423360 · 2^(ω-1) n^(ω+2) m² |Σ| H D + 1072 · 2^(ω-1) n^(ω+1) m² |Σ| D²` (an inequality
  between bound expressions, for use with the statements about the process that stops).

Appendix B:
* `card_level_product_le`: `m₁ ≤ m V`.  `count_le_published_bound`,
  `count_le_corrected_bound`: the queries of `Count` against the two bounds for the counter of
  [8].  `sample_rounds_le`, `kappa_eq`: `κ n ≤ (45/2) n D` rounds.
  `improved_baseline_vs_sample_realK`: `n^(ω+2) · firstQueries ≤ 1038 (2ω)^(ω-1) · samplerImp`.

## Conventions and deviations from the paper

* `O(·)` and `Õ(·)` are inequalities with explicit numerals (not optimized).  The constants
  depend on `|Σ|` and, in the forms with exponents, on `ω` through `2^(ω-1)` or `4^ω`; the
  paper fixes the alphabet, and `ω ≤ |Σ|` for the width.  The factor hidden by `Õ` for the
  first sample is `ln(n m) ln²(1/δ)`; for a further sample it is `ln²(1/δ)`.
* Costs are statements about every sample point (deterministic bounds), as in
  `LNFA.realK_queries_le`; the sample point of the first sample is `(s, x)`, that of a further
  sample is `x`, for arbitrary weights `W`.
* `m` is a bound on the number of states per level (`LNFA.levelCard`); for an NFA with state
  set `S` one can take `m = |S|`.  `n` is a bound on the levels, `n ≥ 1`.
* Side conditions that the paper does not print: `n m ≥ 2` (so that `ln(n m) ≥ ln 2`),
  `δ ≤ 1/2` (printed in Theorem 8.1 and in the "Cost" paragraph), `Σ ≠ ∅` for the bound on
  `|T|` without the end marker, `n₀ ≥ 1` for the forms in the word length, `1 ≤ ω ≤ |Σ|` and
  `m ≥ 2` for the rows with the validator automaton, `1 ≤ |Q| ≤ (n + 1) m₁` for the baseline
  rows.
* The cost formulas of [8] are definitions (`Comparison.lean`); nothing about the algorithms
  of [8] is proved.  `samplerImp` is defined by three substitutions.

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open MeasureTheory ProbabilityTheory
open CountingToSampling.LNFA

noncomputable section

namespace CountingToSampling.SpecCost

/-! ## Sizes -/

section Sizes

variable {α Q : Type*} [Finite α] [Finite Q] {A : LNFA α Q}

/-- `ln((n + 1) m) ≤ 2 ln(n m)` for natural numbers with `n ≥ 1` and `n m ≥ 2`, since
`(n + 1) m ≤ 2 n m ≤ (n m)²`. -/
lemma log_succ_mul_le_two_log {n m : ℕ} (hn : 1 ≤ n) (hnm : 2 ≤ n * m) :
    Real.log (((n : ℝ) + 1) * m) ≤ 2 * Real.log ((n : ℝ) * m) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnm' : (2 : ℝ) ≤ (n : ℝ) * m := by exact_mod_cast hnm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmpos : (0 : ℝ) < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, Nat.mul_zero] at hnm
      omega
    · exact_mod_cast h
  have h1 : ((n : ℝ) + 1) * m ≤ ((n : ℝ) * m) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hn') hm0,
      mul_nonneg (sub_nonneg.2 hnm') (by linarith : (0 : ℝ) ≤ (n : ℝ) * m)]
  have hpos : 0 < ((n : ℝ) + 1) * m := by positivity
  calc Real.log (((n : ℝ) + 1) * m) ≤ Real.log (((n : ℝ) * m) ^ 2) := Real.log_le_log hpos h1
    _ = 2 * Real.log ((n : ℝ) * m) := by
        rw [Real.log_pow]
        norm_num

/-- `γ₀ = ⌈2 ln(8|Q|) / ln(16/7)⌉ ≤ 15 ln(n m)` when `|Q| ≤ (n + 1) m`, `n ≥ 1` and
`n m ≥ 2`. -/
lemma gamma_le_of_card {Q : Type*} [Finite Q] [Nonempty Q] {n m : ℕ}
    (hQle : Nat.card Q ≤ (n + 1) * m) (hn1 : 1 ≤ n) (hnm : 2 ≤ n * m) :
    (Alg4.γ Q : ℝ) ≤ 15 * Real.log ((n : ℝ) * m) := by
  have hQpos : (0 : ℝ) < Nat.card Q := by exact_mod_cast Nat.card_pos (α := Q)
  have hQ1 : (1 : ℝ) ≤ Nat.card Q := by exact_mod_cast Nat.card_pos (α := Q)
  have hQle' : (Nat.card Q : ℝ) ≤ ((n : ℝ) + 1) * m := by exact_mod_cast hQle
  have hnm' : (2 : ℝ) ≤ (n : ℝ) * m := by exact_mod_cast hnm
  have hl2 := Comparison.two_thirds_le_log_two
  have hX : Real.log 2 ≤ Real.log ((n : ℝ) * m) := Real.log_le_log (by norm_num) hnm'
  have hlogQ : Real.log (Nat.card Q) ≤ 2 * Real.log ((n : ℝ) * m) :=
    (Real.log_le_log hQpos hQle').trans (log_succ_mul_le_two_log hn1 hnm)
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

/-- The transitions of the automaton with the end marker are the transitions of `A` and one
transition `(f, #, qF)` for each final state `f` of level `n₀`. -/
def markerTrans (A : LNFA α Q) (F : Set Q) (n₀ : ℕ) :
    A.Trans ⊕ {f : Q // f ∈ F ∧ A.level f = n₀} → (A.withMarker F n₀).Trans
  | Sum.inl τ => ⟨(some τ.1.1, some τ.1.2.1, some τ.1.2.2), withMarker_δ_some.2 τ.2⟩
  | Sum.inr f => ⟨(some f.1, none, none), withMarker_δ_marker.2 f.2⟩

/-- Every transition of the automaton with the end marker is of one of these two kinds. -/
lemma markerTrans_surjective (A : LNFA α Q) (F : Set Q) (n₀ : ℕ) :
    Function.Surjective (markerTrans A F n₀) := by
  rintro ⟨⟨p, a, q⟩, h⟩
  rcases withMarker_δ_iff.1 h with ⟨p', a', q', rfl, rfl, rfl, h'⟩ | ⟨f, rfl, rfl, rfl, hF, hf⟩
  · exact ⟨Sum.inl ⟨(p', a', q'), h'⟩, rfl⟩
  · exact ⟨Sum.inr ⟨f, hF, hf⟩, rfl⟩

/-- **Paper, Section 8, "Cost": `|T| ≤ n m² |Σ|`, for the automaton with the end marker and
the alphabet `Σ` of the input** (`n = n₀ + 1`; the end marker is not counted in `|Σ|`).  If
`A` has levels at most `n₀` and at most `m` states per level, and `Σ` is not empty, the
automaton with the end marker has at most `(n₀ + 1) m² |Σ|` transitions: at most `n₀ m² |Σ|`
transitions of `A` and at most `m` transitions labelled `#`. -/
theorem withMarker_card_trans_le [Nonempty α] {n₀ m : ℕ} (hn : ∀ q, A.level q ≤ n₀)
    (hm : ∀ i, A.levelCard i ≤ m) (F : Set Q) :
    Fintype.card (A.withMarker F n₀).Trans ≤ (n₀ + 1) * m ^ 2 * Nat.card α := by
  have h1 : Nat.card (A.withMarker F n₀).Trans
      ≤ Nat.card (A.Trans ⊕ {f : Q // f ∈ F ∧ A.level f = n₀}) :=
    Nat.card_le_card_of_surjective _ (markerTrans_surjective A F n₀)
  rw [Nat.card_sum, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h1
  have h2 : Nat.card {f : Q // f ∈ F ∧ A.level f = n₀} ≤ m := by
    refine le_trans ?_ (hm n₀)
    unfold LNFA.levelCard
    exact Nat.card_le_card_of_injective
      (fun f : {f : Q // f ∈ F ∧ A.level f = n₀} => (⟨f.1, f.2.2⟩ : {q : Q // A.level q = n₀}))
      (fun f g h => Subtype.ext
        (congrArg (fun y : {q : Q // A.level q = n₀} => (y : Q)) h))
  have h3 := card_trans_le hn hm
  have hσ : 1 ≤ Nat.card α := Nat.card_pos
  have h4 : m ≤ m ^ 2 * Nat.card α := by
    calc m ≤ m * m := Nat.le_mul_self m
      _ = m ^ 2 * 1 := by ring
      _ ≤ m ^ 2 * Nat.card α := Nat.mul_le_mul_left _ hσ
  calc Fintype.card (A.withMarker F n₀).Trans
      ≤ Fintype.card A.Trans + Nat.card {f : Q // f ∈ F ∧ A.level f = n₀} := h1
    _ ≤ n₀ * m ^ 2 * Nat.card α + m ^ 2 * Nat.card α := Nat.add_le_add h3 (h2.trans h4)
    _ = (n₀ + 1) * m ^ 2 * Nat.card α := by ring

end Sizes

/-! ## The queries of `Sample` with the real `K` of Algorithm 4 -/

section Queries

variable {α Q : Type*} [Finite α] [Finite Q]

/-- The weights `h` that steps 5–6 of Algorithm 4 compute, for a real constant `K`, from the
final states `s` of the `κ` counter runs: coordinatewise medians of the budgeted outputs, made
monotone. -/
abbrev preWeights (A : LNFA α Q) (K : ℝ) (n : ℕ) {κ : ℕ} (s : Fin κ → CState A) : ValidW A :=
  medW fun i => budgetOut (Alg4.bR A K n) (s i)

/-- A sample point of the sampling phase of Algorithm 4 (steps 7–15) for the weights `W` and a
real constant `K`: one pair (tape of coins, index of the acceptance test) for each of the
`r = ⌈3M / (2(1-η)) ln(4/δ)⌉` attempts, with `M = ⌈2 B̄ ln(4/η)⌉`,
`B̄ = 2 + 3 K min(n, ln h(qF))`, `η = δ/4`. -/
abbrev AttemptPoints (A : LNFA α Q) (K : ℝ) (n : ℕ) (δ : ℝ) (qF : Q) (W : ValidW A) :
    Type _ :=
  Fin (Alg4.RhatR K n δ qF W) → A.Tape n × Fin (Alg4.MhatR K n δ qF W)

/-- **The number of membership queries of one sample from given weights `W`** (steps 7–15 of
Algorithm 4 with the real `K`, on the sample point `x`): the queries of the attempts, stopped
before they exceed `4 r |T|` in total.  This is the cost of "each further sample". -/
def furtherQueries (A : LNFA α Q) (I : Indep α) (K : ℝ) (n : ℕ) (δ : ℝ) (qF : Q)
    (W : ValidW A) (x : AttemptPoints A K n δ qF W) : ℝ :=
  (A.budgetSampleQueries I n qF (Alg4.MhatR K n δ qF W)
    (4 * Alg4.RhatR K n δ qF W * Fintype.card A.Trans) x : ℝ)

/-- **The number of membership queries of the first sample** (all of Algorithm 4 with the real
`K`, on the sample point `(s, x)`): the queries of the `κ = ⌈7 ln(4/δ)⌉` counter runs with
budget `b = 16 β γ₀ n |T|`, `β = ⌈48 K n⌉`, plus the queries of the sampling phase with the
weights computed from these runs.  It is the left-hand side of `LNFA.realK_queries_le`. -/
def firstQueries (A : LNFA α Q) (I : Indep α) (K : ℝ) (n : ℕ) (δ : ℝ) (qF : Q)
    (s : Fin (Alg4.κ δ) → CState A) (x : AttemptPoints A K n δ qF (preWeights A K n s)) : ℝ :=
  preQueries (Alg4.bR A K n) s + furtherQueries A I K n δ qF (preWeights A K n s) x

variable {A : LNFA α Q}

/-- **Paper, Theorem 8.1** ("it makes at most `κ b + 4 r |T|` membership queries"), for the
quantity `firstQueries`: a restatement of `LNFA.realK_queries_le`. -/
theorem firstQueries_le (I : Indep α) (K : ℝ) (n : ℕ) (δ : ℝ) (qF : Q)
    (s : Fin (Alg4.κ δ) → CState A) (x : AttemptPoints A K n δ qF (preWeights A K n s)) :
    firstQueries A I K n δ qF s x
      ≤ Alg4.κ δ * Alg4.bR A K n
        + 4 * Alg4.RhatR K n δ qF (preWeights A K n s) * Fintype.card A.Trans :=
  realK_queries_le K n δ s I qF x

/-- The sampling phase makes at most `4 r |T|` queries. -/
theorem furtherQueries_le (I : Indep α) (K : ℝ) (n : ℕ) (δ : ℝ) (qF : Q) (W : ValidW A)
    (x : AttemptPoints A K n δ qF W) :
    furtherQueries A I K n δ qF W x
      ≤ 4 * Alg4.RhatR K n δ qF W * Fintype.card A.Trans := by
  have h := A.budgetSampleQueries_le I n qF (Alg4.MhatR K n δ qF W)
    (4 * Alg4.RhatR K n δ qF W * Fintype.card A.Trans) x
  unfold furtherQueries
  exact_mod_cast h

/-- `κ b ≤ 264600 · K n² |T| ln(n m) ln(1/δ)` for a real `K ≥ 1`, when `|Q| ≤ (n + 1) m`,
`n ≥ 1`, `n m ≥ 2` and `0 < δ ≤ 1/2` (no lower bound on `|Q|` is needed). -/
lemma preprocessing_le_log_mul (A : LNFA α Q) {K : ℝ} (hK : 1 ≤ K) {n m : ℕ} (hn1 : 1 ≤ n)
    (hnm : 2 ≤ n * m) (hQle : Nat.card Q ≤ (n + 1) * m) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 / 2) :
    (Alg4.κ δ : ℝ) * Alg4.bR A K n
      ≤ 264600 * K * n ^ 2 * Fintype.card A.Trans * Real.log ((n : ℝ) * m)
        * Real.log (1 / δ) := by
  have hne : Nonempty Q := ⟨A.init⟩
  have hκ := Alg4.κ_le hδ0 hδ
  have hγ := gamma_le_of_card (Q := Q) hQle hn1 hnm
  have hL := two_thirds_le_log_inv hδ0 hδ
  have hβ := βR_le hK hn1
  have hK0 : (0 : ℝ) ≤ K := by linarith
  have hprod : (Alg4.βR K n : ℝ) * (Alg4.γ Q : ℝ)
      ≤ 49 * K * n * (15 * Real.log ((n : ℝ) * m)) :=
    mul_le_mul hβ hγ (Nat.cast_nonneg _) (by positivity)
  have hc : (0 : ℝ) ≤ 16 * n * Fintype.card A.Trans := by positivity
  have hb : Alg4.bR A K n
      ≤ 49 * K * n * (15 * Real.log ((n : ℝ) * m)) * (16 * n * Fintype.card A.Trans) := by
    have e : Alg4.bR A K n
        = (Alg4.βR K n : ℝ) * (Alg4.γ Q : ℝ) * (16 * n * Fintype.card A.Trans) := by
      unfold Alg4.bR
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hprod hc
  have hb0 : 0 ≤ Alg4.bR A K n := by
    unfold Alg4.bR
    positivity
  calc (Alg4.κ δ : ℝ) * Alg4.bR A K n
      ≤ 45 / 2 * Real.log (1 / δ)
          * (49 * K * n * (15 * Real.log ((n : ℝ) * m)) * (16 * n * Fintype.card A.Trans)) :=
        mul_le_mul hκ hb hb0 (by linarith)
    _ = 264600 * K * n ^ 2 * Fintype.card A.Trans * Real.log ((n : ℝ) * m)
          * Real.log (1 / δ) := by ring

/-- The cost of the first sample from bounds on `|Q|` and `|T|`: if `|Q| ≤ (n + 1) m` and
`|T| ≤ n m² σ`, then for a real `K ≥ 1`, `n ≥ 1`, `n m ≥ 2`, `0 < δ ≤ 1/2`, on every sample
point `firstQueries ≤ 264600 · K n³ m² σ ln(n m) ln(1/δ) + 1072 · K n² m² σ ln²(1/δ)`. -/
theorem firstQueries_le_of_card {K : ℝ} (hK : 1 ≤ K) {n m σ : ℕ} (hn1 : 1 ≤ n)
    (hnm : 2 ≤ n * m) (hQle : Nat.card Q ≤ (n + 1) * m)
    (hT : Fintype.card A.Trans ≤ n * m ^ 2 * σ) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
    (I : Indep α) (qF : Q) (s : Fin (Alg4.κ δ) → CState A)
    (x : AttemptPoints A K n δ qF (preWeights A K n s)) :
    firstQueries A I K n δ qF s x
      ≤ 264600 * K * n ^ 3 * m ^ 2 * σ * Real.log ((n : ℝ) * m) * Real.log (1 / δ)
        + 1072 * K * n ^ 2 * m ^ 2 * σ * Real.log (1 / δ) ^ 2 := by
  have h1 := firstQueries_le I K n δ qF s x
  have h2 := preprocessing_le_log_mul A hK hn1 hnm hQle hδ0 hδ
  have h3 := sampling_queries_le_realK A hK hn1 hδ0 hδ qF (preWeights A K n s)
  have hT' : (Fintype.card A.Trans : ℝ) ≤ n * m ^ 2 * σ := by exact_mod_cast hT
  have hK0 : (0 : ℝ) ≤ K := by linarith
  have hnm' : (2 : ℝ) ≤ (n : ℝ) * m := by exact_mod_cast hnm
  have hH0 : 0 ≤ Real.log ((n : ℝ) * m) := Real.log_nonneg (by linarith)
  have hD0 : 0 ≤ Real.log (1 / δ) := (Comparison.D_pos hδ0 hδ).le
  have h4 : 264600 * K * n ^ 2 * Fintype.card A.Trans * Real.log ((n : ℝ) * m)
        * Real.log (1 / δ)
      ≤ 264600 * K * n ^ 2 * (n * m ^ 2 * σ) * Real.log ((n : ℝ) * m) * Real.log (1 / δ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hT' (by positivity)) hH0) hD0
  have h5 : 1072 * K * n * Fintype.card A.Trans * Real.log (1 / δ) ^ 2
      ≤ 1072 * K * n * (n * m ^ 2 * σ) * Real.log (1 / δ) ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT' (by positivity)) (by positivity)
  have e1 : 264600 * K * (n : ℝ) ^ 2 * (n * m ^ 2 * σ) * Real.log ((n : ℝ) * m)
        * Real.log (1 / δ)
      = 264600 * K * n ^ 3 * m ^ 2 * σ * Real.log ((n : ℝ) * m) * Real.log (1 / δ) := by ring
  have e2 : 1072 * K * (n : ℝ) * (n * m ^ 2 * σ) * Real.log (1 / δ) ^ 2
      = 1072 * K * n ^ 2 * m ^ 2 * σ * Real.log (1 / δ) ^ 2 := by ring
  linarith

/-- The cost of each further sample from a bound on `|T|`: if `|T| ≤ n m² σ`, then for a real
`K ≥ 1`, `n ≥ 1`, `0 < δ ≤ 1/2`, every weight vector and every sample point,
`furtherQueries ≤ 1072 · K n² m² σ ln²(1/δ)`. -/
theorem furtherQueries_le_of_card {K : ℝ} (hK : 1 ≤ K) {n m σ : ℕ} (hn1 : 1 ≤ n)
    (hT : Fintype.card A.Trans ≤ n * m ^ 2 * σ) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
    (I : Indep α) (qF : Q) (W : ValidW A) (x : AttemptPoints A K n δ qF W) :
    furtherQueries A I K n δ qF W x
      ≤ 1072 * K * n ^ 2 * m ^ 2 * σ * Real.log (1 / δ) ^ 2 := by
  have h1 := furtherQueries_le I K n δ qF W x
  have h3 := sampling_queries_le_realK A hK hn1 hδ0 hδ qF W
  have hT' : (Fintype.card A.Trans : ℝ) ≤ n * m ^ 2 * σ := by exact_mod_cast hT
  have hK0 : (0 : ℝ) ≤ K := by linarith
  have h5 : 1072 * K * n * Fintype.card A.Trans * Real.log (1 / δ) ^ 2
      ≤ 1072 * K * n * (n * m ^ 2 * σ) * Real.log (1 / δ) ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT' (by positivity)) (by positivity)
  have e2 : 1072 * K * (n : ℝ) * (n * m ^ 2 * σ) * Real.log (1 / δ) ^ 2
      = 1072 * K * n ^ 2 * m ^ 2 * σ * Real.log (1 / δ) ^ 2 := by ring
  linarith

/-- "Using `K ≤ (n/ω + 1)^(ω-1)`": `K n^(j+1) c ≤ 2^(ω-1) n^(ω+j) c` for `ω ≥ 1`, `n ≥ 1`,
`c ≥ 0`. -/
lemma mul_pow_le_of_le_Kc {ω : ℕ} (hω : 1 ≤ ω) {K n : ℝ} (hn : 1 ≤ n)
    (hK : K ≤ (n / ω + 1) ^ (ω - 1)) (j : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    K * n ^ (j + 1) * c ≤ 2 ^ (ω - 1) * n ^ (ω + j) * c := by
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have h1 : K ≤ 2 ^ (ω - 1) * n ^ (ω - 1) := hK.trans (Comparison.Kc_le hω hn)
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h1 (pow_nonneg hn0 (j + 1))) hc
  have e := Comparison.pow_pred_mul_pow n hω j
  calc K * n ^ (j + 1) * c ≤ 2 ^ (ω - 1) * n ^ (ω - 1) * n ^ (j + 1) * c := h2
    _ = 2 ^ (ω - 1) * (n ^ (ω - 1) * n ^ (j + 1)) * c := by ring
    _ = 2 ^ (ω - 1) * n ^ (ω + j) * c := by rw [e]

/-- The step from a two-term bound to a single product with the factor `H D²`: for
`0 ≤ b ≤ a`, `H ≥ 2/3`, `D ≥ 2/3` and `c₁, c₂ ≥ 0`,
`c₁ a H D + c₂ b D² ≤ (3/2)(c₁ + c₂) · a · (H D²)`. -/
lemma two_terms_le_product {a b H D c₁ c₂ : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (hH : 2 / 3 ≤ H)
    (hD : 2 / 3 ≤ D) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    c₁ * a * H * D + c₂ * b * D ^ 2 ≤ 3 / 2 * (c₁ + c₂) * a * (H * D ^ 2) := by
  have ha : 0 ≤ a := hb.trans hba
  have hD1 : D ≤ 3 / 2 * D ^ 2 := by nlinarith
  have t1 : c₁ * a * H * D ≤ c₁ * a * H * (3 / 2 * D ^ 2) :=
    mul_le_mul_of_nonneg_left hD1 (mul_nonneg (mul_nonneg hc₁ ha) (by linarith))
  have h : b ≤ a * (3 / 2 * H) := by nlinarith
  have t2 : c₂ * b * D ^ 2 ≤ c₂ * (a * (3 / 2 * H)) * D ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hc₂) (by positivity)
  linarith

/-- The cost of the first sample with explicit exponents, from bounds on `|Q|` and `|T|`: for
`1 ≤ K ≤ (n/ω + 1)^(ω-1)`, `firstQueries ≤ 264600 · 2^(ω-1) n^(ω+2) m² σ ln(n m) ln(1/δ)
  + 1072 · 2^(ω-1) n^(ω+1) m² σ ln²(1/δ)`. -/
theorem firstQueries_le_exponents_of_card {A : LNFA α Q} {ω : ℕ} (hω : 1 ≤ ω) {K : ℝ}
    (hK : 1 ≤ K) {n m σ : ℕ} (hKc : K ≤ ((n : ℝ) / ω + 1) ^ (ω - 1)) (hn1 : 1 ≤ n)
    (hnm : 2 ≤ n * m) (hQle : Nat.card Q ≤ (n + 1) * m)
    (hT : Fintype.card A.Trans ≤ n * m ^ 2 * σ) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
    (I : Indep α) (qF : Q) (s : Fin (Alg4.κ δ) → CState A)
    (x : AttemptPoints A K n δ qF (preWeights A K n s)) :
    firstQueries A I K n δ qF s x
      ≤ 264600 * 2 ^ (ω - 1) * (n : ℝ) ^ (ω + 2) * m ^ 2 * σ * Real.log ((n : ℝ) * m)
            * Real.log (1 / δ)
        + 1072 * 2 ^ (ω - 1) * (n : ℝ) ^ (ω + 1) * m ^ 2 * σ * Real.log (1 / δ) ^ 2 := by
  have h := firstQueries_le_of_card hK hn1 hnm hQle hT hδ0 hδ I qF s x
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnm' : (2 : ℝ) ≤ (n : ℝ) * m := by exact_mod_cast hnm
  have hH0 : 0 ≤ Real.log ((n : ℝ) * m) := Real.log_nonneg (by linarith)
  have hD0 : 0 ≤ Real.log (1 / δ) := (Comparison.D_pos hδ0 hδ).le
  have a1 := mul_pow_le_of_le_Kc hω hn' hKc 2
    (c := 264600 * (m : ℝ) ^ 2 * σ * Real.log ((n : ℝ) * m) * Real.log (1 / δ))
    (by positivity)
  have a2 := mul_pow_le_of_le_Kc hω hn' hKc 1
    (c := 1072 * (m : ℝ) ^ 2 * σ * Real.log (1 / δ) ^ 2) (by positivity)
  have e1 : 264600 * K * (n : ℝ) ^ 3 * m ^ 2 * σ * Real.log ((n : ℝ) * m) * Real.log (1 / δ)
      = K * (n : ℝ) ^ (2 + 1)
        * (264600 * (m : ℝ) ^ 2 * σ * Real.log ((n : ℝ) * m) * Real.log (1 / δ)) := by ring
  have e2 : 1072 * K * (n : ℝ) ^ 2 * m ^ 2 * σ * Real.log (1 / δ) ^ 2
      = K * (n : ℝ) ^ (1 + 1) * (1072 * (m : ℝ) ^ 2 * σ * Real.log (1 / δ) ^ 2) := by ring
  rw [e1, e2] at h
  linarith

/-- The cost of each further sample with explicit exponents, from a bound on `|T|`: for
`1 ≤ K ≤ (n/ω + 1)^(ω-1)`, `furtherQueries ≤ 1072 · 2^(ω-1) n^(ω+1) m² σ ln²(1/δ)`. -/
theorem furtherQueries_le_exponents_of_card {A : LNFA α Q} {ω : ℕ} (hω : 1 ≤ ω) {K : ℝ}
    (hK : 1 ≤ K) {n m σ : ℕ} (hKc : K ≤ ((n : ℝ) / ω + 1) ^ (ω - 1)) (hn1 : 1 ≤ n)
    (hT : Fintype.card A.Trans ≤ n * m ^ 2 * σ) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
    (I : Indep α) (qF : Q) (W : ValidW A) (x : AttemptPoints A K n δ qF W) :
    furtherQueries A I K n δ qF W x
      ≤ 1072 * 2 ^ (ω - 1) * (n : ℝ) ^ (ω + 1) * m ^ 2 * σ * Real.log (1 / δ) ^ 2 := by
  have h := furtherQueries_le_of_card (m := m) hK hn1 hT hδ0 hδ I qF W x
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have a2 := mul_pow_le_of_le_Kc hω hn' hKc 1
    (c := 1072 * (m : ℝ) ^ 2 * σ * Real.log (1 / δ) ^ 2) (by positivity)
  have e2 : 1072 * K * (n : ℝ) ^ 2 * m ^ 2 * σ * Real.log (1 / δ) ^ 2
      = K * (n : ℝ) ^ (1 + 1) * (1072 * (m : ℝ) ^ 2 * σ * Real.log (1 / δ) ^ 2) := by ring
  rw [e2] at h
  linarith

/-- The cost of the first sample as one product, from bounds on `|Q|` and `|T|`: for
`1 ≤ K ≤ (n/ω + 1)^(ω-1)`,
`firstQueries ≤ 398508 · 2^(ω-1) σ · n^(ω+2) m² · ln(n m) ln²(1/δ)`. -/
theorem firstQueries_le_product_of_card {A : LNFA α Q} {ω : ℕ} (hω : 1 ≤ ω) {K : ℝ}
    (hK : 1 ≤ K) {n m σ : ℕ} (hKc : K ≤ ((n : ℝ) / ω + 1) ^ (ω - 1)) (hn1 : 1 ≤ n)
    (hnm : 2 ≤ n * m) (hQle : Nat.card Q ≤ (n + 1) * m)
    (hT : Fintype.card A.Trans ≤ n * m ^ 2 * σ) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
    (I : Indep α) (qF : Q) (s : Fin (Alg4.κ δ) → CState A)
    (x : AttemptPoints A K n δ qF (preWeights A K n s)) :
    firstQueries A I K n δ qF s x
      ≤ 398508 * 2 ^ (ω - 1) * σ * ((n : ℝ) ^ (ω + 2) * m ^ 2)
        * (Real.log ((n : ℝ) * m) * Real.log (1 / δ) ^ 2) := by
  have h := firstQueries_le_exponents_of_card hω hK hKc hn1 hnm hQle hT hδ0 hδ I qF s x
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnm' : (2 : ℝ) ≤ (n : ℝ) * m := by exact_mod_cast hnm
  have hH : 2 / 3 ≤ Real.log ((n : ℝ) * m) :=
    Comparison.two_thirds_le_log_two.trans (Real.log_le_log (by norm_num) hnm')
  have hD := two_thirds_le_log_inv hδ0 hδ
  have hpow : (n : ℝ) ^ (ω + 1) ≤ (n : ℝ) ^ (ω + 2) :=
    pow_le_pow_right₀ hn' (Nat.le_succ _)
  have hc : (0 : ℝ) ≤ 2 ^ (ω - 1) * (m : ℝ) ^ 2 * σ := by positivity
  have hba : 2 ^ (ω - 1) * (m : ℝ) ^ 2 * σ * (n : ℝ) ^ (ω + 1)
      ≤ 2 ^ (ω - 1) * (m : ℝ) ^ 2 * σ * (n : ℝ) ^ (ω + 2) :=
    mul_le_mul_of_nonneg_left hpow hc
  have ht := two_terms_le_product (c₁ := 264600) (c₂ := 1072) (by positivity) hba hH hD
    (by norm_num) (by norm_num)
  linarith

/-- **Paper, Theorem 8.1 with the "Cost" paragraph: the two `O(·)` forms of Theorem 8.1 in
`n`, `m`, `|Σ|`.**  The closed forms `211680 · K n² |T| ln|Q| ln(1/δ)` (for `κ b`) and
`1072 · K n |T| ln²(1/δ)` (for `4 r |T|`) of `LNFA.preprocessing_queries_le_realK` and
`LNFA.sampling_queries_le_realK` are together at most
`423360 · K n³ m² σ ln(n m) ln(1/δ) + 1072 · K n² m² σ ln²(1/δ)`, when `|Q| ≤ (n + 1) m`,
`|T| ≤ n m² σ`, `K ≥ 0`, `n ≥ 1`, `n m ≥ 2` and `0 < δ ≤ 1/2`.  This is an inequality between
bound expressions; it applies to every statement that bounds a number of queries by the left
side. -/
theorem thm81_forms_le_of_card {A : LNFA α Q} {K : ℝ} (hK0 : 0 ≤ K) {n m σ : ℕ} (hn1 : 1 ≤ n)
    (hnm : 2 ≤ n * m) (hQle : Nat.card Q ≤ (n + 1) * m)
    (hT : Fintype.card A.Trans ≤ n * m ^ 2 * σ) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    211680 * K * (n : ℝ) ^ 2 * Fintype.card A.Trans * Real.log (Nat.card Q) * Real.log (1 / δ)
        + 1072 * K * n * Fintype.card A.Trans * Real.log (1 / δ) ^ 2
      ≤ 423360 * K * n ^ 3 * m ^ 2 * σ * Real.log ((n : ℝ) * m) * Real.log (1 / δ)
        + 1072 * K * n ^ 2 * m ^ 2 * σ * Real.log (1 / δ) ^ 2 := by
  have hne : Nonempty Q := ⟨A.init⟩
  have hQpos : (0 : ℝ) < Nat.card Q := by exact_mod_cast Nat.card_pos (α := Q)
  have hQ1 : (1 : ℝ) ≤ Nat.card Q := by exact_mod_cast Nat.card_pos (α := Q)
  have hQle' : (Nat.card Q : ℝ) ≤ ((n : ℝ) + 1) * m := by exact_mod_cast hQle
  have hT' : (Fintype.card A.Trans : ℝ) ≤ n * m ^ 2 * σ := by exact_mod_cast hT
  have hT0 : (0 : ℝ) ≤ Fintype.card A.Trans := Nat.cast_nonneg _
  have hlogQ : Real.log (Nat.card Q) ≤ 2 * Real.log ((n : ℝ) * m) :=
    (Real.log_le_log hQpos hQle').trans (log_succ_mul_le_two_log hn1 hnm)
  have hlogQ0 : 0 ≤ Real.log (Nat.card Q : ℝ) := Real.log_nonneg hQ1
  have hD0 : 0 ≤ Real.log (1 / δ) := (Comparison.D_pos hδ0 hδ).le
  have s1 : (Fintype.card A.Trans : ℝ) * Real.log (Nat.card Q)
      ≤ n * m ^ 2 * σ * (2 * Real.log ((n : ℝ) * m)) :=
    mul_le_mul hT' hlogQ hlogQ0 (by positivity)
  have h4 : 211680 * K * (n : ℝ) ^ 2 * (Fintype.card A.Trans * Real.log (Nat.card Q))
        * Real.log (1 / δ)
      ≤ 211680 * K * (n : ℝ) ^ 2 * (n * m ^ 2 * σ * (2 * Real.log ((n : ℝ) * m)))
        * Real.log (1 / δ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s1 (by positivity)) hD0
  have h5 : 1072 * K * n * Fintype.card A.Trans * Real.log (1 / δ) ^ 2
      ≤ 1072 * K * n * (n * m ^ 2 * σ) * Real.log (1 / δ) ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT' (by positivity)) (by positivity)
  have e0 : 211680 * K * (n : ℝ) ^ 2 * Fintype.card A.Trans * Real.log (Nat.card Q)
        * Real.log (1 / δ)
      = 211680 * K * (n : ℝ) ^ 2 * (Fintype.card A.Trans * Real.log (Nat.card Q))
        * Real.log (1 / δ) := by ring
  have e1 : 211680 * K * (n : ℝ) ^ 2 * (n * m ^ 2 * σ * (2 * Real.log ((n : ℝ) * m)))
        * Real.log (1 / δ)
      = 423360 * K * n ^ 3 * m ^ 2 * σ * Real.log ((n : ℝ) * m) * Real.log (1 / δ) := by ring
  have e2 : 1072 * K * (n : ℝ) * (n * m ^ 2 * σ) * Real.log (1 / δ) ^ 2
      = 1072 * K * n ^ 2 * m ^ 2 * σ * Real.log (1 / δ) ^ 2 := by ring
  linarith

/-- The two `O(·)` forms of Theorem 8.1 with explicit exponents: for `0 ≤ K ≤ (n/ω + 1)^(ω-1)`
the left side of `thm81_forms_le_of_card` is at most
`423360 · 2^(ω-1) n^(ω+2) m² σ ln(n m) ln(1/δ) + 1072 · 2^(ω-1) n^(ω+1) m² σ ln²(1/δ)`. -/
theorem thm81_forms_le_exponents_of_card {A : LNFA α Q} {ω : ℕ} (hω : 1 ≤ ω) {K : ℝ}
    (hK0 : 0 ≤ K) {n m σ : ℕ} (hKc : K ≤ ((n : ℝ) / ω + 1) ^ (ω - 1)) (hn1 : 1 ≤ n)
    (hnm : 2 ≤ n * m) (hQle : Nat.card Q ≤ (n + 1) * m)
    (hT : Fintype.card A.Trans ≤ n * m ^ 2 * σ) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    211680 * K * (n : ℝ) ^ 2 * Fintype.card A.Trans * Real.log (Nat.card Q) * Real.log (1 / δ)
        + 1072 * K * n * Fintype.card A.Trans * Real.log (1 / δ) ^ 2
      ≤ 423360 * 2 ^ (ω - 1) * (n : ℝ) ^ (ω + 2) * m ^ 2 * σ * Real.log ((n : ℝ) * m)
            * Real.log (1 / δ)
        + 1072 * 2 ^ (ω - 1) * (n : ℝ) ^ (ω + 1) * m ^ 2 * σ * Real.log (1 / δ) ^ 2 := by
  have h := thm81_forms_le_of_card hK0 hn1 hnm hQle hT hδ0 hδ
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnm' : (2 : ℝ) ≤ (n : ℝ) * m := by exact_mod_cast hnm
  have hH0 : 0 ≤ Real.log ((n : ℝ) * m) := Real.log_nonneg (by linarith)
  have hD0 : 0 ≤ Real.log (1 / δ) := (Comparison.D_pos hδ0 hδ).le
  have a1 := mul_pow_le_of_le_Kc hω hn' hKc 2
    (c := 423360 * (m : ℝ) ^ 2 * σ * Real.log ((n : ℝ) * m) * Real.log (1 / δ))
    (by positivity)
  have a2 := mul_pow_le_of_le_Kc hω hn' hKc 1
    (c := 1072 * (m : ℝ) ^ 2 * σ * Real.log (1 / δ) ^ 2) (by positivity)
  have e1 : 423360 * K * (n : ℝ) ^ 3 * m ^ 2 * σ * Real.log ((n : ℝ) * m) * Real.log (1 / δ)
      = K * (n : ℝ) ^ (2 + 1)
        * (423360 * (m : ℝ) ^ 2 * σ * Real.log ((n : ℝ) * m) * Real.log (1 / δ)) := by ring
  have e2 : 1072 * K * (n : ℝ) ^ 2 * m ^ 2 * σ * Real.log (1 / δ) ^ 2
      = K * (n : ℝ) ^ (1 + 1) * (1072 * (m : ℝ) ^ 2 * σ * Real.log (1 / δ) ^ 2) := by ring
  rw [e1, e2] at h
  linarith

end Queries

/-! ## The rows of Table 2 for `Sample`, and the costs of the abstract -/

section Rows

variable {α Q : Type*} [Finite α] [Finite Q] {A : LNFA α Q}

/-- **Paper, Table 2, row "Sample, first"**: `O(K n³ m² H D + K n² m² D²)` membership queries,
`H = log(n m)`, `D = log(1/δ)`.  For a layered automaton with levels at most `n ≥ 1` and at
most `m` states per level, `n m ≥ 2`, the parameters of Algorithm 4 computed from any real
`K ≥ 1`, and `0 < δ ≤ 1/2`: on every sample point the first sample costs at most
`264600 · K n³ m² |Σ| ln(n m) ln(1/δ) + 1072 · K n² m² |Σ| ln²(1/δ)` queries.  The constant of
the `O` is `264600 |Σ|`; `|Σ|` is the alphabet of the layered automaton. -/
theorem table2_sample_first {K : ℝ} (hK : 1 ≤ K) {n m : ℕ} (hn1 : 1 ≤ n) (hnm : 2 ≤ n * m)
    (hn : ∀ q, A.level q ≤ n) (hm : ∀ i, A.levelCard i ≤ m) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 / 2) (I : Indep α) (qF : Q) (s : Fin (Alg4.κ δ) → CState A)
    (x : AttemptPoints A K n δ qF (preWeights A K n s)) :
    firstQueries A I K n δ qF s x
      ≤ 264600 * K * n ^ 3 * m ^ 2 * Nat.card α * Real.log ((n : ℝ) * m) * Real.log (1 / δ)
        + 1072 * K * n ^ 2 * m ^ 2 * Nat.card α * Real.log (1 / δ) ^ 2 :=
  firstQueries_le_of_card hK hn1 hnm (card_states_le hn hm) (card_trans_le hn hm) hδ0 hδ I qF
    s x

/-- **Paper, Table 2, row "Sample, further"**: `O(K n² m² D²)` membership queries.  For every
weight vector `W` (the frozen weights) and every sample point, a sample costs at most
`1072 · K n² m² |Σ| ln²(1/δ)` queries, for any real `K ≥ 1`, `n ≥ 1`, `0 < δ ≤ 1/2`. -/
theorem table2_sample_further {K : ℝ} (hK : 1 ≤ K) {n m : ℕ} (hn1 : 1 ≤ n)
    (hn : ∀ q, A.level q ≤ n) (hm : ∀ i, A.levelCard i ≤ m) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 / 2) (I : Indep α) (qF : Q) (W : ValidW A) (x : AttemptPoints A K n δ qF W) :
    furtherQueries A I K n δ qF W x
      ≤ 1072 * K * n ^ 2 * m ^ 2 * Nat.card α * Real.log (1 / δ) ^ 2 :=
  furtherQueries_le_of_card hK hn1 (card_trans_le hn hm) hδ0 hδ I qF W x

/-- **Paper, Section 8, "Cost"** ("using `K ≤ (n/ω + 1)^(ω-1)` gives `Õ(n^(ω+2) m²)` for the
first sample"), with both terms: for `1 ≤ K ≤ (n/ω + 1)^(ω-1)` the first sample costs at most
`264600 · 2^(ω-1) n^(ω+2) m² |Σ| ln(n m) ln(1/δ) + 1072 · 2^(ω-1) n^(ω+1) m² |Σ| ln²(1/δ)`
queries.  The constant depends on `ω` (through `2^(ω-1)`) and on `|Σ|`. -/
theorem cost_first_sample {ω : ℕ} (hω : 1 ≤ ω) {K : ℝ} (hK : 1 ≤ K) {n m : ℕ}
    (hKc : K ≤ ((n : ℝ) / ω + 1) ^ (ω - 1)) (hn1 : 1 ≤ n) (hnm : 2 ≤ n * m)
    (hn : ∀ q, A.level q ≤ n) (hm : ∀ i, A.levelCard i ≤ m) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 / 2) (I : Indep α) (qF : Q) (s : Fin (Alg4.κ δ) → CState A)
    (x : AttemptPoints A K n δ qF (preWeights A K n s)) :
    firstQueries A I K n δ qF s x
      ≤ 264600 * 2 ^ (ω - 1) * (n : ℝ) ^ (ω + 2) * m ^ 2 * Nat.card α
            * Real.log ((n : ℝ) * m) * Real.log (1 / δ)
        + 1072 * 2 ^ (ω - 1) * (n : ℝ) ^ (ω + 1) * m ^ 2 * Nat.card α
            * Real.log (1 / δ) ^ 2 :=
  firstQueries_le_exponents_of_card hω hK hKc hn1 hnm (card_states_le hn hm)
    (card_trans_le hn hm) hδ0 hδ I qF s x

/-- **Paper, Section 8, "Cost"** ("… and `Õ(n^(ω+1) m²)` for each further sample (fixed
alphabet)"): for `1 ≤ K ≤ (n/ω + 1)^(ω-1)`, every weight vector and every sample point, a
sample costs at most `1072 · 2^(ω-1) |Σ| · n^(ω+1) m² · ln²(1/δ)` queries.  No logarithm of
`n m` is hidden. -/
theorem cost_further_sample {ω : ℕ} (hω : 1 ≤ ω) {K : ℝ} (hK : 1 ≤ K) {n m : ℕ}
    (hKc : K ≤ ((n : ℝ) / ω + 1) ^ (ω - 1)) (hn1 : 1 ≤ n)
    (hn : ∀ q, A.level q ≤ n) (hm : ∀ i, A.levelCard i ≤ m) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 / 2) (I : Indep α) (qF : Q) (W : ValidW A) (x : AttemptPoints A K n δ qF W) :
    furtherQueries A I K n δ qF W x
      ≤ 1072 * 2 ^ (ω - 1) * (n : ℝ) ^ (ω + 1) * m ^ 2 * Nat.card α * Real.log (1 / δ) ^ 2 :=
  furtherQueries_le_exponents_of_card hω hK hKc hn1 (card_trans_le hn hm) hδ0 hδ I qF W x

/-- The constant `K = min(ω n^ω, (n/ω + 1)^(ω-1))` of Algorithm 4 is at most
`(n/ω + 1)^(ω-1)`. -/
lemma Kreal_le_Kc (ω n : ℕ) : Alg4.Kreal ω n ≤ ((n : ℝ) / ω + 1) ^ (ω - 1) :=
  min_le_right _ _

/-- **Paper, abstract and Section 8, "Cost"**: "the first sample can be obtained in
`Õ(n^(ω+2) m²)` membership queries (where `Õ` hides `polylog(n m, 1/δ)` factors for fixed
alphabet)".  With the `K = min(ω n^ω, (n/ω + 1)^(ω-1))` of Algorithm 4, levels at most
`n ≥ 1`, at most `m` states per level, `n m ≥ 2` and `0 < δ ≤ 1/2`, on every sample point the
first sample costs at most `398508 · 2^(ω-1) |Σ| · n^(ω+2) m² · ln(n m) ln²(1/δ)` queries.
The hidden factor is `ln(n m) ln²(1/δ)`; the constant is `398508 · 2^(ω-1) |Σ|`. -/
theorem abstract_first_sample {ω : ℕ} (hω : 1 ≤ ω) {n m : ℕ} (hn1 : 1 ≤ n) (hnm : 2 ≤ n * m)
    (hn : ∀ q, A.level q ≤ n) (hm : ∀ i, A.levelCard i ≤ m) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 / 2) (I : Indep α) (qF : Q) (s : Fin (Alg4.κ δ) → CState A)
    (x : AttemptPoints A (Alg4.Kreal ω n) n δ qF (preWeights A (Alg4.Kreal ω n) n s)) :
    firstQueries A I (Alg4.Kreal ω n) n δ qF s x
      ≤ 398508 * 2 ^ (ω - 1) * Nat.card α * ((n : ℝ) ^ (ω + 2) * m ^ 2)
        * (Real.log ((n : ℝ) * m) * Real.log (1 / δ) ^ 2) :=
  firstQueries_le_product_of_card hω (Alg4.one_le_Kreal hω hn1) (Kreal_le_Kc ω n) hn1 hnm
    (card_states_le hn hm) (card_trans_le hn hm) hδ0 hδ I qF s x

/-- **Paper, abstract**: "any subsequent samples can be obtained in `Õ(n^(ω+1) m²)`".  With
the `K` of Algorithm 4, for every weight vector and every sample point a sample costs at most
`1072 · 2^(ω-1) |Σ| · n^(ω+1) m² · ln²(1/δ)` queries. -/
theorem abstract_further_sample {ω : ℕ} (hω : 1 ≤ ω) {n m : ℕ} (hn1 : 1 ≤ n)
    (hn : ∀ q, A.level q ≤ n) (hm : ∀ i, A.levelCard i ≤ m) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 / 2) (I : Indep α) (qF : Q) (W : ValidW A)
    (x : AttemptPoints A (Alg4.Kreal ω n) n δ qF W) :
    furtherQueries A I (Alg4.Kreal ω n) n δ qF W x
      ≤ 1072 * 2 ^ (ω - 1) * Nat.card α * ((n : ℝ) ^ (ω + 1) * m ^ 2)
        * Real.log (1 / δ) ^ 2 := by
  have h := cost_further_sample hω (Alg4.one_le_Kreal hω hn1) (Kreal_le_Kc ω n) hn1 hn hm hδ0
    hδ I qF W x
  refine h.trans (le_of_eq ?_)
  ring

end Rows

/-! ## The same costs for the language: end marker, pruning, `n = n₀ + 1` -/

section Final

variable {α Q : Type*} [Finite α] [Finite Q] {A : LNFA α Q} {I : Indep α} {F : Set Q} {n₀ : ℕ}

omit [Finite α] in
/-- A bound `m` on the number of states per level is at least `1` (level `0` has the initial
state). -/
lemma one_le_of_levelCard_le {m : ℕ} (hm : ∀ i, A.levelCard i ≤ m) : 1 ≤ m := by
  have hne : Nonempty {q : Q // A.level q = 0} := ⟨⟨A.init, A.level_init⟩⟩
  exact le_trans (Nat.card_pos (α := {q : Q // A.level q = 0})) (hm 0)

omit [Finite α] [Finite Q] in
/-- If some word of length `n₀ ≥ 1` is accepted, the alphabet is not empty. -/
lemma nonempty_alphabet (hne : (A.langTraces I F n₀).Nonempty) (hn₀ : 1 ≤ n₀) : Nonempty α := by
  obtain ⟨t, f, -, hfn, w, hw, -⟩ := hne
  have hlen : w.length = n₀ := hw.length_eq.trans hfn
  cases w with
  | nil =>
    rw [List.length_nil] at hlen
    omega
  | cons a _ => exact ⟨a⟩

/-- **Paper, Section 8, "Cost": `|T| ≤ n m² |Σ|`**, for the automaton on which Algorithm 4
runs (end marker, states that reach `qF`), with `n = n₀ + 1`, `m` a bound on the number of
states per level of the unrolled input and `Σ` the alphabet of the input, without the end
marker. -/
theorem finalAut_card_trans_le_sizes [Nonempty α] {m : ℕ} (hn : ∀ q, A.level q ≤ n₀)
    (hm : ∀ i, A.levelCard i ≤ m) (hne : (A.langTraces I F n₀).Nonempty) :
    Fintype.card (A.finalAut F n₀ hne).Trans ≤ (n₀ + 1) * m ^ 2 * Nat.card α :=
  (finalAut_card_trans_le hne).trans (withMarker_card_trans_le hn hm F)

/-- **Paper, Section 8, "Cost": `|Q| ≤ (n + 1) m`**, for the automaton on which Algorithm 4
runs, with `n = n₀ + 1` and `m` a bound on the number of states per level of the unrolled
input. -/
theorem finalAut_card_states_le_sizes {m : ℕ} (hn : ∀ q, A.level q ≤ n₀)
    (hm : ∀ i, A.levelCard i ≤ m) (hne : (A.langTraces I F n₀).Nonempty) :
    Nat.card ((A.withMarker F n₀).CoState none) ≤ (n₀ + 1 + 1) * m :=
  card_states_le (A := A.finalAut F n₀ hne) (finalAut_level_le hn hne)
    (FinalCost.finalAut_levelCard_le hn hm (one_le_of_levelCard_le hm) hne)

/-- **Paper, Section 8, "Cost"**: "each query on our automaton takes `O(ω m n^(ω+1))` time"
(the arithmetic only).  The cited bound `ω M |w|^ω` for one membership query, with `M` the
number of states of the automaton on which Algorithm 4 runs, `n = n₀ + 1` and `|w| ≤ n`, is at
most `2 ω m n^(ω+1)`.  The running time of the cited algorithm is not formalized. -/
theorem oracle_time_final {m : ℕ} (hn : ∀ q, A.level q ≤ n₀) (hm : ∀ i, A.levelCard i ≤ m)
    (hne : (A.langTraces I F n₀).Nonempty) (ω : ℕ) {len : ℕ} (hlen : len ≤ n₀ + 1) :
    ω * Nat.card ((A.withMarker F n₀).CoState none) * len ^ ω
      ≤ 2 * ω * m * (n₀ + 1) ^ (ω + 1) :=
  oracle_time_unrolled (Nat.succ_pos n₀) (finalAut_card_states_le_sizes hn hm hne) hlen

/-- **Paper, Theorem 8.1 with the "Cost" paragraph, first sample, for the language.**  Let `A`
be the unrolled input (levels at most `n₀`, at most `m` states per level, alphabet `Σ ≠ ∅`)
with a nonempty slice, and `n = n₀ + 1`, `n m ≥ 2`, `0 < δ ≤ 1/2`.  Algorithm 4 (end marker,
pruning, `K = min(ω n^ω, (n/ω + 1)^(ω-1))`) makes on every sample point at most
`264600 · 2^(ω-1) n^(ω+2) m² |Σ| ln(n m) ln(1/δ) + 1072 · 2^(ω-1) n^(ω+1) m² |Σ| ln²(1/δ)`
membership queries.  Here `|Σ|` does not count the end marker. -/
theorem final_first_sample [Nonempty α] {m : ℕ} (hn : ∀ q, A.level q ≤ n₀)
    (hm : ∀ i, A.levelCard i ≤ m) (hnm : 2 ≤ (n₀ + 1) * m)
    (hne : (A.langTraces I F n₀).Nonempty) {ω : ℕ} (hω : 1 ≤ ω) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 / 2) (s : Fin (Alg4.κ δ) → CState (A.finalAut F n₀ hne))
    (x : AttemptPoints (A.finalAut F n₀ hne) (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1) δ
      (finalState A F n₀) (preWeights (A.finalAut F n₀ hne) (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1) s)) :
    firstQueries (A.finalAut F n₀ hne) I.withMarker (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1) δ
        (finalState A F n₀) s x
      ≤ 264600 * 2 ^ (ω - 1) * ((n₀ + 1 : ℕ) : ℝ) ^ (ω + 2) * m ^ 2 * Nat.card α
            * Real.log (((n₀ + 1 : ℕ) : ℝ) * m) * Real.log (1 / δ)
        + 1072 * 2 ^ (ω - 1) * ((n₀ + 1 : ℕ) : ℝ) ^ (ω + 1) * m ^ 2 * Nat.card α
            * Real.log (1 / δ) ^ 2 :=
  firstQueries_le_exponents_of_card hω (Alg4.one_le_Kreal hω (Nat.succ_pos n₀))
    (Kreal_le_Kc ω (n₀ + 1)) (Nat.succ_pos n₀) hnm (finalAut_card_states_le_sizes hn hm hne)
    (finalAut_card_trans_le_sizes hn hm hne) hδ0 hδ I.withMarker (finalState A F n₀) s x

/-- **Paper, "Cost" paragraph, each further sample, for the language.**  With the automaton
and the constant `K` of Algorithm 4, `n = n₀ + 1`, every weight vector `W` and every sample
point: at most `1072 · 2^(ω-1) n^(ω+1) m² |Σ| ln²(1/δ)` membership queries, `|Σ|` without the
end marker. -/
theorem final_further_sample [Nonempty α] {m : ℕ} (hn : ∀ q, A.level q ≤ n₀)
    (hm : ∀ i, A.levelCard i ≤ m) (hne : (A.langTraces I F n₀).Nonempty) {ω : ℕ} (hω : 1 ≤ ω)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (W : ValidW (A.finalAut F n₀ hne))
    (x : AttemptPoints (A.finalAut F n₀ hne) (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1) δ
      (finalState A F n₀) W) :
    furtherQueries (A.finalAut F n₀ hne) I.withMarker (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1) δ
        (finalState A F n₀) W x
      ≤ 1072 * 2 ^ (ω - 1) * ((n₀ + 1 : ℕ) : ℝ) ^ (ω + 1) * m ^ 2 * Nat.card α
          * Real.log (1 / δ) ^ 2 :=
  furtherQueries_le_exponents_of_card hω (Alg4.one_le_Kreal hω (Nat.succ_pos n₀))
    (Kreal_le_Kc ω (n₀ + 1)) (Nat.succ_pos n₀) (finalAut_card_trans_le_sizes hn hm hne) hδ0 hδ
    I.withMarker (finalState A F n₀) W x

/-- **Paper, Theorem 8.1 with the "Cost" paragraph, for the language: the two `O(·)` forms of
Theorem 8.1 in `n`, `m`, `|Σ|`.**  For the automaton and the constant
`K = min(ω n^ω, (n/ω + 1)^(ω-1))` of Algorithm 4, `n = n₀ + 1`, the closed form
`211680 · K n² |T| ln|Q| ln(1/δ) + 1072 · K n |T| ln²(1/δ)` of the bound `κ b + 4 r |T|` is at
most `423360 · 2^(ω-1) n^(ω+2) m² |Σ| ln(n m) ln(1/δ) + 1072 · 2^(ω-1) n^(ω+1) m² |Σ| ln²(1/δ)`,
where `m` bounds the number of states per level of the unrolled input and `|Σ|` does not count
the end marker.  An inequality between bound expressions: it turns every bound on a number of
queries by the left side (for the pipeline or for the process that stops) into a bound in
`n`, `m`, `|Σ|`. -/
theorem final_thm81_forms_le [Nonempty α] {m : ℕ} (hn : ∀ q, A.level q ≤ n₀)
    (hm : ∀ i, A.levelCard i ≤ m) (hnm : 2 ≤ (n₀ + 1) * m)
    (hne : (A.langTraces I F n₀).Nonempty) {ω : ℕ} (hω : 1 ≤ ω) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 / 2) :
    211680 * Alg4.Kreal ω (n₀ + 1) * ((n₀ + 1 : ℕ) : ℝ) ^ 2
          * Fintype.card (A.finalAut F n₀ hne).Trans
          * Real.log (Nat.card ((A.withMarker F n₀).CoState none)) * Real.log (1 / δ)
        + 1072 * Alg4.Kreal ω (n₀ + 1) * ((n₀ + 1 : ℕ) : ℝ)
          * Fintype.card (A.finalAut F n₀ hne).Trans * Real.log (1 / δ) ^ 2
      ≤ 423360 * 2 ^ (ω - 1) * ((n₀ + 1 : ℕ) : ℝ) ^ (ω + 2) * m ^ 2 * Nat.card α
            * Real.log (((n₀ + 1 : ℕ) : ℝ) * m) * Real.log (1 / δ)
        + 1072 * 2 ^ (ω - 1) * ((n₀ + 1 : ℕ) : ℝ) ^ (ω + 1) * m ^ 2 * Nat.card α
            * Real.log (1 / δ) ^ 2 :=
  thm81_forms_le_exponents_of_card (A := A.finalAut F n₀ hne) hω
    (Alg4.Kreal_nonneg ω (n₀ + 1)) (Kreal_le_Kc ω (n₀ + 1)) (Nat.succ_pos n₀) hnm
    (finalAut_card_states_le_sizes hn hm hne) (finalAut_card_trans_le_sizes hn hm hne) hδ0 hδ

/-- `2^(ω-1) · 2^(ω+1) = 4^ω` for `ω ≥ 1`. -/
lemma two_pow_pred_mul_two_pow_succ {ω : ℕ} (hω : 1 ≤ ω) :
    (2 : ℝ) ^ (ω - 1) * 2 ^ (ω + 1) = 4 ^ ω := by
  have h1 : (2 : ℝ) ^ (ω - 1) * 2 = 2 ^ ω := by rw [← pow_succ, Nat.sub_add_cancel hω]
  have h2 : (2 : ℝ) ^ ω * 2 ^ ω = 4 ^ ω := by
    rw [← mul_pow]
    norm_num
  calc (2 : ℝ) ^ (ω - 1) * 2 ^ (ω + 1) = (2 : ℝ) ^ (ω - 1) * 2 * 2 ^ ω := by
        rw [pow_succ]
        ring
    _ = 4 ^ ω := by rw [h1, h2]

/-- `(n₀ + 1)^k ≤ 2^k n₀^k` for `n₀ ≥ 1`. -/
lemma succ_pow_le (k : ℕ) (hn₀ : 1 ≤ n₀) :
    ((n₀ + 1 : ℕ) : ℝ) ^ k ≤ 2 ^ k * (n₀ : ℝ) ^ k := by
  have h : (1 : ℝ) ≤ n₀ := by exact_mod_cast hn₀
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ k
  push_cast
  linarith

/-- **Paper, abstract, in the length of the words**: "an almost-uniform sampler for traces of
length-`n` words … the first sample can be obtained in `Õ(n^(ω+2) m²)` membership queries
(where `Õ` hides `polylog(n m, 1/δ)` factors for fixed alphabet)".  For words of length
`n₀ ≥ 1` (the automaton of Algorithm 4 has depth `n₀ + 1`), an unrolled input with at most `m`
states per level, `n₀ m ≥ 2` and `0 < δ ≤ 1/2`, on every sample point Algorithm 4 makes at
most `1589208 · 4^ω |Σ| · n₀^(ω+2) m² · ln(n₀ m) ln²(1/δ)` membership queries; `|Σ|` does not
count the end marker. -/
theorem abstract_first_sample_wordLength {m : ℕ} (hn : ∀ q, A.level q ≤ n₀)
    (hm : ∀ i, A.levelCard i ≤ m) (hn₀ : 1 ≤ n₀) (hnm : 2 ≤ n₀ * m)
    (hne : (A.langTraces I F n₀).Nonempty) {ω : ℕ} (hω : 1 ≤ ω) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 / 2) (s : Fin (Alg4.κ δ) → CState (A.finalAut F n₀ hne))
    (x : AttemptPoints (A.finalAut F n₀ hne) (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1) δ
      (finalState A F n₀) (preWeights (A.finalAut F n₀ hne) (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1) s)) :
    firstQueries (A.finalAut F n₀ hne) I.withMarker (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1) δ
        (finalState A F n₀) s x
      ≤ 1589208 * 4 ^ ω * Nat.card α * ((n₀ : ℝ) ^ (ω + 2) * m ^ 2)
        * (Real.log ((n₀ : ℝ) * m) * Real.log (1 / δ) ^ 2) := by
  have hα : Nonempty α := nonempty_alphabet hne hn₀
  have hnm1 : 2 ≤ (n₀ + 1) * m := hnm.trans (Nat.mul_le_mul_right m (Nat.le_succ n₀))
  have h := final_first_sample hn hm hnm1 hne hω hδ0 hδ s x
  have hn' : (1 : ℝ) ≤ n₀ := by exact_mod_cast hn₀
  have hnm' : (2 : ℝ) ≤ (n₀ : ℝ) * m := by exact_mod_cast hnm
  have hH : 2 / 3 ≤ Real.log ((n₀ : ℝ) * m) :=
    Comparison.two_thirds_le_log_two.trans (Real.log_le_log (by norm_num) hnm')
  have hD := two_thirds_le_log_inv hδ0 hδ
  have hlog : Real.log (((n₀ + 1 : ℕ) : ℝ) * m) ≤ 2 * Real.log ((n₀ : ℝ) * m) := by
    have h0 := log_succ_mul_le_two_log hn₀ hnm
    rwa [← Nat.cast_succ] at h0
  have hlog0 : 0 ≤ Real.log (((n₀ + 1 : ℕ) : ℝ) * m) := by
    refine Real.log_nonneg ?_
    have : (2 : ℝ) ≤ ((n₀ + 1 : ℕ) : ℝ) * m := by exact_mod_cast hnm1
    linarith
  have hp2 := succ_pow_le (n₀ := n₀) (ω + 2) hn₀
  have hp1 := succ_pow_le (n₀ := n₀) (ω + 1) hn₀
  have e4 := two_pow_pred_mul_two_pow_succ hω
  have hc : (0 : ℝ) ≤ 2 ^ (ω - 1) * (m : ℝ) ^ 2 * Nat.card α := by positivity
  -- first term
  have t1 : 264600 * 2 ^ (ω - 1) * ((n₀ + 1 : ℕ) : ℝ) ^ (ω + 2) * m ^ 2 * Nat.card α
        * Real.log (((n₀ + 1 : ℕ) : ℝ) * m) * Real.log (1 / δ)
      ≤ 1058400 * (4 ^ ω * (m : ℝ) ^ 2 * Nat.card α * (n₀ : ℝ) ^ (ω + 2))
        * Real.log ((n₀ : ℝ) * m) * Real.log (1 / δ) := by
    have s1 : ((n₀ + 1 : ℕ) : ℝ) ^ (ω + 2) * Real.log (((n₀ + 1 : ℕ) : ℝ) * m)
        ≤ 2 ^ (ω + 2) * (n₀ : ℝ) ^ (ω + 2) * (2 * Real.log ((n₀ : ℝ) * m)) :=
      mul_le_mul hp2 hlog hlog0 (by positivity)
    have s2 := mul_le_mul_of_nonneg_left s1
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 264600) hc)
    have s3 := mul_le_mul_of_nonneg_right s2 (by linarith : (0 : ℝ) ≤ Real.log (1 / δ))
    have e : (2 : ℝ) ^ (ω + 2) = 2 ^ (ω + 1) * 2 := pow_succ 2 (ω + 1)
    calc 264600 * 2 ^ (ω - 1) * ((n₀ + 1 : ℕ) : ℝ) ^ (ω + 2) * m ^ 2 * Nat.card α
          * Real.log (((n₀ + 1 : ℕ) : ℝ) * m) * Real.log (1 / δ)
        = 264600 * (2 ^ (ω - 1) * (m : ℝ) ^ 2 * Nat.card α)
          * (((n₀ + 1 : ℕ) : ℝ) ^ (ω + 2) * Real.log (((n₀ + 1 : ℕ) : ℝ) * m))
          * Real.log (1 / δ) := by ring
      _ ≤ 264600 * (2 ^ (ω - 1) * (m : ℝ) ^ 2 * Nat.card α)
          * (2 ^ (ω + 2) * (n₀ : ℝ) ^ (ω + 2) * (2 * Real.log ((n₀ : ℝ) * m)))
          * Real.log (1 / δ) := s3
      _ = 1058400 * ((2 ^ (ω - 1) * 2 ^ (ω + 1)) * (m : ℝ) ^ 2 * Nat.card α
            * (n₀ : ℝ) ^ (ω + 2)) * Real.log ((n₀ : ℝ) * m) * Real.log (1 / δ) := by
          rw [e]
          ring
      _ = 1058400 * (4 ^ ω * (m : ℝ) ^ 2 * Nat.card α * (n₀ : ℝ) ^ (ω + 2))
          * Real.log ((n₀ : ℝ) * m) * Real.log (1 / δ) := by rw [e4]
  -- second term
  have t2 : 1072 * 2 ^ (ω - 1) * ((n₀ + 1 : ℕ) : ℝ) ^ (ω + 1) * m ^ 2 * Nat.card α
        * Real.log (1 / δ) ^ 2
      ≤ 1072 * (4 ^ ω * (m : ℝ) ^ 2 * Nat.card α * (n₀ : ℝ) ^ (ω + 1))
        * Real.log (1 / δ) ^ 2 := by
    have s2 := mul_le_mul_of_nonneg_left hp1
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1072) hc)
    have s3 := mul_le_mul_of_nonneg_right s2 (sq_nonneg (Real.log (1 / δ)))
    calc 1072 * 2 ^ (ω - 1) * ((n₀ + 1 : ℕ) : ℝ) ^ (ω + 1) * m ^ 2 * Nat.card α
          * Real.log (1 / δ) ^ 2
        = 1072 * (2 ^ (ω - 1) * (m : ℝ) ^ 2 * Nat.card α) * ((n₀ + 1 : ℕ) : ℝ) ^ (ω + 1)
          * Real.log (1 / δ) ^ 2 := by ring
      _ ≤ 1072 * (2 ^ (ω - 1) * (m : ℝ) ^ 2 * Nat.card α)
          * (2 ^ (ω + 1) * (n₀ : ℝ) ^ (ω + 1)) * Real.log (1 / δ) ^ 2 := s3
      _ = 1072 * ((2 ^ (ω - 1) * 2 ^ (ω + 1)) * (m : ℝ) ^ 2 * Nat.card α
            * (n₀ : ℝ) ^ (ω + 1)) * Real.log (1 / δ) ^ 2 := by ring
      _ = 1072 * (4 ^ ω * (m : ℝ) ^ 2 * Nat.card α * (n₀ : ℝ) ^ (ω + 1))
          * Real.log (1 / δ) ^ 2 := by rw [e4]
  have hpow : (n₀ : ℝ) ^ (ω + 1) ≤ (n₀ : ℝ) ^ (ω + 2) := pow_le_pow_right₀ hn' (Nat.le_succ _)
  have hc4 : (0 : ℝ) ≤ 4 ^ ω * (m : ℝ) ^ 2 * Nat.card α := by positivity
  have hba := mul_le_mul_of_nonneg_left hpow hc4
  have ht := two_terms_le_product (c₁ := 1058400) (c₂ := 1072) (by positivity) hba hH hD
    (by norm_num) (by norm_num)
  linarith

/-- **Paper, abstract, in the length of the words**: "any subsequent samples can be obtained
in `Õ(n^(ω+1) m²)`".  For words of length `n₀ ≥ 1`, every weight vector and every sample
point: at most `1072 · 4^ω |Σ| · n₀^(ω+1) m² · ln²(1/δ)` membership queries. -/
theorem abstract_further_sample_wordLength {m : ℕ} (hn : ∀ q, A.level q ≤ n₀)
    (hm : ∀ i, A.levelCard i ≤ m) (hn₀ : 1 ≤ n₀) (hne : (A.langTraces I F n₀).Nonempty)
    {ω : ℕ} (hω : 1 ≤ ω) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
    (W : ValidW (A.finalAut F n₀ hne))
    (x : AttemptPoints (A.finalAut F n₀ hne) (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1) δ
      (finalState A F n₀) W) :
    furtherQueries (A.finalAut F n₀ hne) I.withMarker (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1) δ
        (finalState A F n₀) W x
      ≤ 1072 * 4 ^ ω * Nat.card α * ((n₀ : ℝ) ^ (ω + 1) * m ^ 2) * Real.log (1 / δ) ^ 2 := by
  have hα : Nonempty α := nonempty_alphabet hne hn₀
  have h := final_further_sample hn hm hne hω hδ0 hδ W x
  have hp1 := succ_pow_le (n₀ := n₀) (ω + 1) hn₀
  have e4 := two_pow_pred_mul_two_pow_succ hω
  have hc : (0 : ℝ) ≤ 2 ^ (ω - 1) * (m : ℝ) ^ 2 * Nat.card α := by positivity
  have s2 := mul_le_mul_of_nonneg_left hp1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1072) hc)
  have s3 := mul_le_mul_of_nonneg_right s2 (sq_nonneg (Real.log (1 / δ)))
  calc furtherQueries (A.finalAut F n₀ hne) I.withMarker (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1) δ
        (finalState A F n₀) W x
      ≤ 1072 * 2 ^ (ω - 1) * ((n₀ + 1 : ℕ) : ℝ) ^ (ω + 1) * m ^ 2 * Nat.card α
          * Real.log (1 / δ) ^ 2 := h
    _ = 1072 * (2 ^ (ω - 1) * (m : ℝ) ^ 2 * Nat.card α) * ((n₀ + 1 : ℕ) : ℝ) ^ (ω + 1)
          * Real.log (1 / δ) ^ 2 := by ring
    _ ≤ 1072 * (2 ^ (ω - 1) * (m : ℝ) ^ 2 * Nat.card α)
          * (2 ^ (ω + 1) * (n₀ : ℝ) ^ (ω + 1)) * Real.log (1 / δ) ^ 2 := s3
    _ = 1072 * (2 ^ (ω - 1) * 2 ^ (ω + 1)) * Nat.card α * ((n₀ : ℝ) ^ (ω + 1) * m ^ 2)
          * Real.log (1 / δ) ^ 2 := by ring
    _ = 1072 * 4 ^ ω * Nat.card α * ((n₀ : ℝ) ^ (ω + 1) * m ^ 2) * Real.log (1 / δ) ^ 2 := by
        rw [e4]

end Final

/-! ## The same costs for an NFA with `|S|` states -/

section NFACost

variable {α S : Type*} [Finite α] [Finite S] (N : NFA α S) (I : Indep α)

/-- **Paper, abstract, for an NFA**: the first sample of traces of words of length `n₀ ≥ 1`
accepted by an NFA with `|S|` states (so at most `m = |S|` states per level after unrolling)
costs at most `1589208 · 4^ω |Σ| · n₀^(ω+2) |S|² · ln(n₀ |S|) ln²(1/δ)` membership queries, on
every sample point, for `n₀ |S| ≥ 2` and `0 < δ ≤ 1/2`. -/
theorem nfa_abstract_first_sample {n₀ : ℕ} (hn₀ : 1 ≤ n₀) (hnS : 2 ≤ n₀ * Nat.card S)
    (hne : ((N.unroll n₀).langTraces I (N.ufinal n₀) n₀).Nonempty) {ω : ℕ} (hω : 1 ≤ ω)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
    (s : Fin (Alg4.κ δ) → CState ((N.unroll n₀).finalAut (N.ufinal n₀) n₀ hne))
    (x : AttemptPoints ((N.unroll n₀).finalAut (N.ufinal n₀) n₀ hne) (Alg4.Kreal ω (n₀ + 1))
      (n₀ + 1) δ (finalState (N.unroll n₀) (N.ufinal n₀) n₀)
      (preWeights ((N.unroll n₀).finalAut (N.ufinal n₀) n₀ hne) (Alg4.Kreal ω (n₀ + 1))
        (n₀ + 1) s)) :
    firstQueries ((N.unroll n₀).finalAut (N.ufinal n₀) n₀ hne) I.withMarker
        (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1) δ (finalState (N.unroll n₀) (N.ufinal n₀) n₀) s x
      ≤ 1589208 * 4 ^ ω * Nat.card α * ((n₀ : ℝ) ^ (ω + 2) * (Nat.card S : ℝ) ^ 2)
        * (Real.log ((n₀ : ℝ) * Nat.card S) * Real.log (1 / δ) ^ 2) :=
  abstract_first_sample_wordLength (NFA.unroll_level_le n₀) (FinalCost.unroll_levelCard_le N n₀)
    hn₀ hnS hne hω hδ0 hδ s x

/-- **Paper, abstract, for an NFA**: each further sample costs at most
`1072 · 4^ω |Σ| · n₀^(ω+1) |S|² · ln²(1/δ)` membership queries, for every weight vector and
every sample point. -/
theorem nfa_abstract_further_sample {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (hne : ((N.unroll n₀).langTraces I (N.ufinal n₀) n₀).Nonempty) {ω : ℕ} (hω : 1 ≤ ω)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
    (W : ValidW ((N.unroll n₀).finalAut (N.ufinal n₀) n₀ hne))
    (x : AttemptPoints ((N.unroll n₀).finalAut (N.ufinal n₀) n₀ hne) (Alg4.Kreal ω (n₀ + 1))
      (n₀ + 1) δ (finalState (N.unroll n₀) (N.ufinal n₀) n₀) W) :
    furtherQueries ((N.unroll n₀).finalAut (N.ufinal n₀) n₀ hne) I.withMarker
        (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1) δ (finalState (N.unroll n₀) (N.ufinal n₀) n₀) W x
      ≤ 1072 * 4 ^ ω * Nat.card α * ((n₀ : ℝ) ^ (ω + 1) * (Nat.card S : ℝ) ^ 2)
        * Real.log (1 / δ) ^ 2 :=
  abstract_further_sample_wordLength (NFA.unroll_level_le n₀)
    (FinalCost.unroll_levelCard_le N n₀) hn₀ hne hω hδ0 hδ W x

end NFACost

/-! ## The row `Count` of Table 2, for a real `K` -/

section Count

variable {α Q : Type*} [Finite α] [Finite Q] {A : LNFA α Q}

/-- The budget `b = 8 β γ₀ n |T| / (1 - ε)` of Section 7.2 with `β = ⌈8 (1+ε) K n / ε²⌉` and
`γ₀ = ⌈2 ln(8|Q|) / ln(16/7)⌉`, for a real upper bound `K` on the factorization numbers.  For
a natural number `K` it is `Fpras.b` (`countBudget_natCast`). -/
def countBudget (A : LNFA α Q) (ε K : ℝ) (n : ℕ) : ℝ :=
  8 * ((⌈8 * (1 + ε) * K * n / ε ^ 2⌉₊ : ℕ) : ℝ) * Alg4.γ Q * n * Fintype.card A.Trans
    / (1 - ε)

/-- For a natural number `K` the budget is `Fpras.b` of `FprasCost.lean`. -/
lemma countBudget_natCast (A : LNFA α Q) (ε : ℝ) (K n : ℕ) :
    countBudget A ε (K : ℝ) n = Fpras.b A ε K n := rfl

/-- The budget is nonnegative for `ε < 1`. -/
lemma countBudget_nonneg (A : LNFA α Q) {ε : ℝ} (hε1 : ε < 1) (K : ℝ) (n : ℕ) :
    0 ≤ countBudget A ε K n := by
  have h1ε : 0 < 1 - ε := by linarith
  unfold countBudget
  exact div_nonneg (by positivity) h1ε.le

/-- `β = ⌈8 (1+ε) K n / ε²⌉ ≤ 17 K n / ε²` for `0 < ε < 1`, a real `K ≥ 1` and `n ≥ 1`. -/
lemma ceil_beta_le {ε K : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hK : 1 ≤ K) {n : ℕ} (hn : 1 ≤ n) :
    ((⌈8 * (1 + ε) * K * n / ε ^ 2⌉₊ : ℕ) : ℝ) ≤ 17 * (K * n) / ε ^ 2 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hK0 : (0 : ℝ) ≤ K := by linarith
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
  have e : 17 * (K * n) / ε ^ 2 = 16 * (K * n) / ε ^ 2 + (K * n) / ε ^ 2 := by ring
  linarith

/-- **Paper, Table 2, row "Count (`ε ≤ 1/2`)"**: `O(K n³ m² ε⁻² H D)` membership queries,
"including budgets and medians", for a real `K`.  For levels at most `n ≥ 1`, at most `m`
states per level, `n m ≥ 2`, `0 < ε ≤ 1/2`, a real `K ≥ 1` and `0 < δ ≤ 1/2`, the
`κ = ⌈7 ln(1/δ)⌉` budgeted runs of `Count` make at most
`κ b ≤ 34680 |Σ| · K n³ m² ε⁻² ln(n m) ln(1/δ)` queries (`Comparison.countBound` is the
expression `K n³ m² ε⁻² ln(n m) ln(1/δ)`).  The constant of the `O` is `34680 |Σ|`. -/
theorem table2_count_row {n m : ℕ} (hn : ∀ q, A.level q ≤ n) (hm : ∀ i, A.levelCard i ≤ m)
    (hn1 : 1 ≤ n) (hnm : 2 ≤ n * m) {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) {K : ℝ}
    (hK : 1 ≤ K) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    (Fpras.κ δ : ℝ) * countBudget A ε K n
      ≤ 34680 * Nat.card α * Comparison.countBound K n m ε δ := by
  have hQne : Nonempty Q := ⟨A.init⟩
  have hε1 : ε < 1 := by linarith
  have h1ε : 0 < 1 - ε := by linarith
  have hβ := ceil_beta_le hε0 hε1 hK hn1
  have hγ := gamma_le_of_card (Q := Q) (card_states_le hn hm) hn1 hnm
  have hκ := Fpras.κ_le hδ0 hδ
  have hL := two_thirds_le_log_inv hδ0 hδ
  have hT : (Fintype.card A.Trans : ℝ) ≤ n * m ^ 2 * Nat.card α := by
    exact_mod_cast card_trans_le hn hm
  have hK0 : (0 : ℝ) ≤ K := by linarith
  have hnm' : (2 : ℝ) ≤ (n : ℝ) * m := by exact_mod_cast hnm
  have hH0 : 0 ≤ Real.log ((n : ℝ) * m) := Real.log_nonneg (by linarith)
  have hD0 : 0 ≤ Real.log (1 / δ) := by linarith
  have hε2 : 0 < ε ^ 2 := by positivity
  have hβb0 : (0 : ℝ) ≤ 17 * (K * n) / ε ^ 2 := by positivity
  have h1 : ((⌈8 * (1 + ε) * K * n / ε ^ 2⌉₊ : ℕ) : ℝ) * (Alg4.γ Q : ℝ)
      ≤ 17 * (K * n) / ε ^ 2 * (15 * Real.log ((n : ℝ) * m)) :=
    mul_le_mul hβ hγ (Nat.cast_nonneg _) hβb0
  have h2 : ((⌈8 * (1 + ε) * K * n / ε ^ 2⌉₊ : ℕ) : ℝ) * (Alg4.γ Q : ℝ)
        * Fintype.card A.Trans
      ≤ 17 * (K * n) / ε ^ 2 * (15 * Real.log ((n : ℝ) * m)) * (n * m ^ 2 * Nat.card α) :=
    mul_le_mul h1 hT (Nat.cast_nonneg _) (mul_nonneg hβb0 (by linarith))
  have hc : (0 : ℝ) ≤ 8 * n / (1 - ε) := div_nonneg (by positivity) h1ε.le
  have hb : countBudget A ε K n
      ≤ 2040 * K * n ^ 3 * m ^ 2 * Nat.card α * Real.log ((n : ℝ) * m)
        / (ε ^ 2 * (1 - ε)) := by
    unfold countBudget
    calc 8 * ((⌈8 * (1 + ε) * K * n / ε ^ 2⌉₊ : ℕ) : ℝ) * Alg4.γ Q * n
          * Fintype.card A.Trans / (1 - ε)
        = ((⌈8 * (1 + ε) * K * n / ε ^ 2⌉₊ : ℕ) : ℝ) * (Alg4.γ Q : ℝ)
          * Fintype.card A.Trans * (8 * n / (1 - ε)) := by ring
      _ ≤ 17 * (K * n) / ε ^ 2 * (15 * Real.log ((n : ℝ) * m)) * (n * m ^ 2 * Nat.card α)
            * (8 * n / (1 - ε)) := mul_le_mul_of_nonneg_right h2 hc
      _ = 2040 * K * n ^ 3 * m ^ 2 * Nat.card α * Real.log ((n : ℝ) * m)
            / (ε ^ 2 * (1 - ε)) := by
          rw [← div_div]
          ring
  have hb0 := countBudget_nonneg A hε1 K n
  have hκ0 : (0 : ℝ) ≤ 17 / 2 * Real.log (1 / δ) := by linarith
  have h3 : (Fpras.κ δ : ℝ) * countBudget A ε K n
      ≤ 17340 * K * n ^ 3 * m ^ 2 * Nat.card α * Real.log ((n : ℝ) * m) * Real.log (1 / δ)
        / (ε ^ 2 * (1 - ε)) := by
    calc (Fpras.κ δ : ℝ) * countBudget A ε K n
        ≤ 17 / 2 * Real.log (1 / δ)
            * (2040 * K * n ^ 3 * m ^ 2 * Nat.card α * Real.log ((n : ℝ) * m)
              / (ε ^ 2 * (1 - ε))) := mul_le_mul hκ hb hb0 hκ0
      _ = 17340 * K * n ^ 3 * m ^ 2 * Nat.card α * Real.log ((n : ℝ) * m) * Real.log (1 / δ)
            / (ε ^ 2 * (1 - ε)) := by ring
  refine h3.trans ?_
  have hX : (0 : ℝ) ≤ 17340 * K * n ^ 3 * m ^ 2 * Nat.card α * Real.log ((n : ℝ) * m)
      * Real.log (1 / δ) := mul_nonneg (mul_nonneg (by positivity) hH0) hD0
  have hden : (0 : ℝ) < ε ^ 2 * (1 - ε) := mul_pos hε2 h1ε
  have e : ε⁻¹ ^ 2 * ε ^ 2 = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hε0.ne', one_pow]
  rw [div_le_iff₀ hden]
  unfold Comparison.countBound
  have hkey : 34680 * (Nat.card α : ℝ)
        * (K * (n : ℝ) ^ 3 * (m : ℝ) ^ 2 * ε⁻¹ ^ 2 * Real.log ((n : ℝ) * m) * Real.log (1 / δ))
        * (ε ^ 2 * (1 - ε))
      = 17340 * K * n ^ 3 * m ^ 2 * Nat.card α * Real.log ((n : ℝ) * m) * Real.log (1 / δ)
        * (2 * (1 - ε)) * (ε⁻¹ ^ 2 * ε ^ 2) := by ring
  rw [hkey, e, mul_one]
  nlinarith [mul_nonneg hX (by linarith : (0 : ℝ) ≤ 1 - 2 * ε)]

/-- **Paper, Appendix B**: "so `Count` matches their published bound for fixed alphabet".  For
`1 ≤ K ≤ (n/ω + 1)^(ω-1)` (and the hypotheses of `table2_count_row`), the queries `κ b` of
`Count` are at most `34680 |Σ| · (2^(ω-1) / ω)` times the bound
`ω n^(ω+2) m² ε⁻² ln(n m) ln(1/δ)` printed for the counter of [8] (`Comparison.cnt`). -/
theorem count_le_published_bound {ω n m : ℕ} (hω : 1 ≤ ω) (hn : ∀ q, A.level q ≤ n)
    (hm : ∀ i, A.levelCard i ≤ m) (hn1 : 1 ≤ n) (hnm : 2 ≤ n * m) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε ≤ 1 / 2) {K : ℝ} (hK : 1 ≤ K) (hKc : K ≤ ((n : ℝ) / ω + 1) ^ (ω - 1)) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    (Fpras.κ δ : ℝ) * countBudget A ε K n
      ≤ 34680 * Nat.card α * (2 ^ (ω - 1) / ω * Comparison.cnt ω n m ε δ) := by
  have h1 := table2_count_row hn hm hn1 hnm hε0 hε hK hδ0 hδ
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast one_le_of_levelCard_le hm
  have h2 := Comparison.countBound_le_cnt (ω := ω) (n := (n : ℝ)) (m := (m : ℝ)) (ε := ε)
    (δ := δ) (K := K) hω (by exact_mod_cast hn1) hm1 hδ0 (by linarith) hKc
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

/-- **Paper, Appendix B**: "… while remaining lower than their corrected bound by a factor of
about `n² m / log(n m)` for fixed alphabet".  For `1 ≤ K ≤ (n/ω + 1)^(ω-1)`, the queries `κ b`
of `Count` are at most `34680 |Σ| · (2^(ω-1) / ω) · ln(n m) / (n² m)` times the bound
`ω n^(ω+4) m³ ε⁻² ln(1/δ)` for the counter of [8] with the corrected `γ`
(`Comparison.cntCorr`). -/
theorem count_le_corrected_bound {ω n m : ℕ} (hω : 1 ≤ ω) (hn : ∀ q, A.level q ≤ n)
    (hm : ∀ i, A.levelCard i ≤ m) (hn1 : 1 ≤ n) (hnm : 2 ≤ n * m) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε ≤ 1 / 2) {K : ℝ} (hK : 1 ≤ K) (hKc : K ≤ ((n : ℝ) / ω + 1) ^ (ω - 1)) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    (Fpras.κ δ : ℝ) * countBudget A ε K n
      ≤ 34680 * Nat.card α
        * (2 ^ (ω - 1) / ω * (Real.log ((n : ℝ) * m) / ((n : ℝ) ^ 2 * m))
          * Comparison.cntCorr ω n m ε δ) := by
  have h1 := table2_count_row hn hm hn1 hnm hε0 hε hK hδ0 hδ
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast one_le_of_levelCard_le hm
  have h2 := Comparison.countBound_le_cntCorr (ω := ω) (n := (n : ℝ)) (m := (m : ℝ)) (ε := ε)
    (δ := δ) (K := K) hω (by exact_mod_cast hn1) hm1 hδ0 (by linarith) hKc
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

end Count

/-! ## The baseline rows of Table 2 from the parameters printed in [8] -/

section Baseline

open Comparison

variable {ω n σ m : ℕ} {δ Qc : ℝ}

/-- `ε' = 1/(16 n) > 0` for `n ≥ 1`. -/
lemma epsS_pos (hn : 1 ≤ n) : 0 < epsS n := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  unfold epsS
  positivity

/-- `ε' = 1/(16 n) ≤ 1` for `n ≥ 1`. -/
lemma epsS_le_one (hn : 1 ≤ n) : epsS n ≤ 1 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  unfold epsS
  rw [div_le_one (by positivity)]
  linarith

/-- `δ' = δ / (2^n · 3 ⌈log₂(1/δ)⌉) > 0` for `0 < δ ≤ 1/2`. -/
lemma deltaS_pos (n : ℕ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) : 0 < deltaS n δ := by
  have hr : 0 < rounds δ := lt_of_lt_of_le one_pos (one_le_rounds hδ0 hδ)
  unfold deltaS
  positivity

/-- `δ' ≤ 1/2` for `0 < δ ≤ 1/2`: the denominator `2^n · 3 ⌈log₂(1/δ)⌉` is at least `1`. -/
lemma deltaS_le_half (n : ℕ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) : deltaS n δ ≤ 1 / 2 := by
  have hr := one_le_rounds hδ0 hδ
  have h2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hd : (1 : ℝ) ≤ 2 ^ n * (3 * rounds δ) := by nlinarith
  have h := div_le_div_of_nonneg_left hδ0.le one_pos hd
  unfold deltaS
  rw [div_one] at h
  linarith

/-- If one call costs `a ≤ c · b`, and `calls · b ≤ X`, then `calls · a ≤ c · X`. -/
lemma calls_mul_le_of_le {a b c X : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (h1 : a ≤ c * b)
    (hc : 0 ≤ c) (h2 : calls n σ δ * b ≤ X) : calls n σ δ * a ≤ c * X := by
  have hcalls := calls_nonneg n σ hδ0 hδ
  calc calls n σ δ * a ≤ calls n σ δ * (c * b) := mul_le_mul_of_nonneg_left h1 hcalls
    _ = c * (calls n σ δ * b) := by ring
    _ ≤ c * X := mul_le_mul_of_nonneg_left h2 hc

/-- **Paper, Table 2, row "Sampler (`m₁ = m`)", published `γ`, from the printed parameters**
(Appendix B, "Their counter" and "Their sampler").  The number `3 ⌈log₂(1/δ)⌉ (1 + n |Σ|)` of
calls to the FPRAS, times the queries `β γ n m²` of one core run (their Lemma 5.11) with
`β = ⌈8 ω n^(ω+1) (1+ε') ε'⁻²⌉`, `γ = ⌈2 ln(16 |Q|)⌉`, times the `⌈8 ln(1/δ')⌉` core runs of
one call, at `ε' = 1/(16 n)` and `δ' = δ / (2^n · 3 ⌈log₂(1/δ)⌉)`, is at most
`16450560 (1 + |Σ|) · ω n^(ω+5) m² (n + D) H D`, for `ω, n ≥ 1`, `m ≥ 2`, `0 < δ ≤ 1/2` and
`1 ≤ |Q| ≤ (n + 1) m`.  The quoted formulas are the definitions of `Comparison.lean`. -/
theorem table2_sampler_published (hω : 1 ≤ ω) (hn : 1 ≤ n) (hm : 2 ≤ m) (σ : ℕ)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (hQ1 : 1 ≤ Qc) (hQ : Qc ≤ ((n : ℝ) + 1) * m) :
    calls n σ δ * (beta ω n (epsS n) * gammaPub Qc * n * (m : ℝ) ^ 2 * runs (deltaS n δ))
      ≤ 16450560 * (1 + σ) * (ω * (n : ℝ) ^ (ω + 5) * (m : ℝ) ^ 2 * (n + Real.log (1 / δ))
          * Real.log ((n : ℝ) * m) * Real.log (1 / δ)) := by
  have h1 := counter_published (ω := ω) (n := (n : ℝ)) (m₁ := (m : ℝ)) (ε := epsS n)
    (δ := deltaS n δ) (Qc := Qc) hω (by exact_mod_cast hn) (by exact_mod_cast hm)
    (epsS_pos hn) (epsS_le_one hn) (deltaS_pos n hδ0 hδ) (deltaS_le_half n hδ0 hδ) hQ1 hQ
  have h2 := sampler_published ω σ hn (le_trans (by norm_num) hm) hδ0 hδ
  refine (calls_mul_le_of_le hδ0 hδ h1 (by norm_num) h2).trans (le_of_eq ?_)
  ring

/-- **Paper, Table 2, row "Sampler (`m₁ = m`)", corrected `γ`, from the printed parameters**:
the same product with the corrected number of batches
`γ = 8 (ln(16 |Q|) + (n + 2) |Q| ln 2)` of Remark 7.1 is at most
`95178240 (1 + |Σ|) · ω n^(ω+7) m³ (n + D) D`. -/
theorem table2_sampler_corrected (hω : 1 ≤ ω) (hn : 1 ≤ n) (hm : 2 ≤ m) (σ : ℕ)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (hQ1 : 1 ≤ Qc) (hQ : Qc ≤ ((n : ℝ) + 1) * m) :
    calls n σ δ * (beta ω n (epsS n) * gammaCorr n Qc * n * (m : ℝ) ^ 2 * runs (deltaS n δ))
      ≤ 95178240 * (1 + σ) * (ω * (n : ℝ) ^ (ω + 7) * (m : ℝ) ^ 3 * (n + Real.log (1 / δ))
          * Real.log (1 / δ)) := by
  have h1 := counter_corrected (ω := ω) (n := (n : ℝ)) (m₁ := (m : ℝ)) (ε := epsS n)
    (δ := deltaS n δ) (Qc := Qc) hω (by exact_mod_cast hn) (by exact_mod_cast hm)
    (epsS_pos hn) (epsS_le_one hn) (deltaS_pos n hδ0 hδ) (deltaS_le_half n hδ0 hδ) hQ1 hQ
  have h2 := sampler_corrected ω σ m hn hδ0 hδ
  refine (calls_mul_le_of_le hδ0 hδ h1 (by norm_num) h2).trans (le_of_eq ?_)
  ring

/-- `m V ≥ 2` for `m ≥ 2` and `ω, n, σ ≥ 1`. -/
lemma two_le_mul_V (hω : 1 ≤ ω) (hn : 1 ≤ n) (hσ : 1 ≤ σ) (hm : 2 ≤ m) :
    (2 : ℝ) ≤ (m : ℝ) * V ω n σ := by
  have hV := one_le_V hω hn hσ
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  nlinarith

/-- **Paper, Table 2, row "Sampler (`m₁ = m V`)", published `γ`, from the printed
parameters**: with `m₁ = m V`, `V = ω n^ω |Σ| 2^|Σ|` (their Lemma 4.9), the product of the
number of calls, the queries `β γ n m₁²` of a core run and the number of core runs of a call
is at most `16450560 (1+|Σ|)(1+7|Σ|) |Σ|² (2^|Σ|)² · ω³ n^(3ω+5) m² (n + D) H D`, for
`1 ≤ ω ≤ |Σ|`, `n ≥ 1`, `m ≥ 2`, `0 < δ ≤ 1/2` and `1 ≤ |Q| ≤ (n + 1) m V`. -/
theorem table2_sampler_published_validator (hω : 1 ≤ ω) (hωσ : ω ≤ σ) (hn : 1 ≤ n)
    (hm : 2 ≤ m) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (hQ1 : 1 ≤ Qc)
    (hQ : Qc ≤ ((n : ℝ) + 1) * ((m : ℝ) * V ω n σ)) :
    calls n σ δ * (beta ω n (epsS n) * gammaPub Qc * n * ((m : ℝ) * V ω n σ) ^ 2
        * runs (deltaS n δ))
      ≤ 16450560 * (1 + σ) * (1 + 7 * σ) * (σ : ℝ) ^ 2 * ((2 : ℝ) ^ σ) ^ 2
        * ((ω : ℝ) ^ 3 * (n : ℝ) ^ (3 * ω + 5) * (m : ℝ) ^ 2 * (n + Real.log (1 / δ))
          * Real.log ((n : ℝ) * m) * Real.log (1 / δ)) := by
  have h1 := counter_published (ω := ω) (n := (n : ℝ)) (m₁ := (m : ℝ) * V ω n σ)
    (ε := epsS n) (δ := deltaS n δ) (Qc := Qc) hω (by exact_mod_cast hn)
    (two_le_mul_V hω hn (le_trans hω hωσ) hm) (epsS_pos hn) (epsS_le_one hn)
    (deltaS_pos n hδ0 hδ) (deltaS_le_half n hδ0 hδ) hQ1 hQ
  have h2 := sampler_published_validator hω hωσ hn hm hδ0 hδ
  refine (calls_mul_le_of_le hδ0 hδ h1 (by norm_num) h2).trans (le_of_eq ?_)
  ring

/-- **Paper, Table 2, row "Sampler (`m₁ = m V`)", corrected `γ`, from the printed
parameters**: at most `95178240 (1+|Σ|) |Σ|³ (2^|Σ|)³ · ω⁴ n^(4ω+7) m³ (n + D) D`, for
`ω, n, |Σ| ≥ 1`, `m ≥ 2`, `0 < δ ≤ 1/2` and `1 ≤ |Q| ≤ (n + 1) m V`. -/
theorem table2_sampler_corrected_validator (hω : 1 ≤ ω) (hσ : 1 ≤ σ) (hn : 1 ≤ n)
    (hm : 2 ≤ m) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (hQ1 : 1 ≤ Qc)
    (hQ : Qc ≤ ((n : ℝ) + 1) * ((m : ℝ) * V ω n σ)) :
    calls n σ δ * (beta ω n (epsS n) * gammaCorr n Qc * n * ((m : ℝ) * V ω n σ) ^ 2
        * runs (deltaS n δ))
      ≤ 95178240 * (1 + σ) * (σ : ℝ) ^ 3 * ((2 : ℝ) ^ σ) ^ 3
        * ((ω : ℝ) ^ 4 * (n : ℝ) ^ (4 * ω + 7) * (m : ℝ) ^ 3 * (n + Real.log (1 / δ))
          * Real.log (1 / δ)) := by
  have h1 := counter_corrected (ω := ω) (n := (n : ℝ)) (m₁ := (m : ℝ) * V ω n σ)
    (ε := epsS n) (δ := deltaS n δ) (Qc := Qc) hω (by exact_mod_cast hn)
    (two_le_mul_V hω hn hσ hm) (epsS_pos hn) (epsS_le_one hn)
    (deltaS_pos n hδ0 hδ) (deltaS_le_half n hδ0 hδ) hQ1 hQ
  have h2 := sampler_corrected_validator ω σ m hn hδ0 hδ
  refine (calls_mul_le_of_le hδ0 hδ h1 (by norm_num) h2).trans (le_of_eq ?_)
  ring

/-- **Paper, paragraph after Table 2 and Appendix B**: "for constant `δ` and fixed alphabet,
the published-parameter bounds are `Õ(n^(ω+6) m²)` and `Õ(n^(3ω+6) m²)`, respectively", first
part (`m₁ = m`), from the printed parameters: at most
`16450560 (1 + |Σ|) (1 + D) D · ω n^(ω+6) m² ln(n m)`.  The constant depends on `δ` through
`dfac δ = (1 + D) D`; the factor hidden by `Õ` is `ln(n m)`. -/
theorem summary_sampler_published (hω : 1 ≤ ω) (hn : 1 ≤ n) (hm : 2 ≤ m) (σ : ℕ)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (hQ1 : 1 ≤ Qc) (hQ : Qc ≤ ((n : ℝ) + 1) * m) :
    calls n σ δ * (beta ω n (epsS n) * gammaPub Qc * n * (m : ℝ) ^ 2 * runs (deltaS n δ))
      ≤ 16450560 * (1 + σ) * dfac δ
        * (ω * (n : ℝ) ^ (ω + 6) * (m : ℝ) ^ 2 * Real.log ((n : ℝ) * m)) := by
  have h1 := counter_published (ω := ω) (n := (n : ℝ)) (m₁ := (m : ℝ)) (ε := epsS n)
    (δ := deltaS n δ) (Qc := Qc) hω (by exact_mod_cast hn) (by exact_mod_cast hm)
    (epsS_pos hn) (epsS_le_one hn) (deltaS_pos n hδ0 hδ) (deltaS_le_half n hδ0 hδ) hQ1 hQ
  have h2 := sampler_published_const ω σ hn (le_trans (by norm_num) hm) hδ0 hδ
  refine (calls_mul_le_of_le hδ0 hδ h1 (by norm_num) h2).trans (le_of_eq ?_)
  ring

/-- **Paper, paragraph after Table 2 and Appendix B**: `Õ(n^(3ω+6) m²)` for the sampler of [8]
on the products with the validator automaton (`m₁ = m V`), published `γ`, constant `δ`, from
the printed parameters: at most
`16450560 (1+|Σ|)(1+7|Σ|) |Σ|² (2^|Σ|)² (1 + D) D · ω³ n^(3ω+6) m² ln(n m)`. -/
theorem summary_sampler_published_validator (hω : 1 ≤ ω) (hωσ : ω ≤ σ) (hn : 1 ≤ n)
    (hm : 2 ≤ m) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (hQ1 : 1 ≤ Qc)
    (hQ : Qc ≤ ((n : ℝ) + 1) * ((m : ℝ) * V ω n σ)) :
    calls n σ δ * (beta ω n (epsS n) * gammaPub Qc * n * ((m : ℝ) * V ω n σ) ^ 2
        * runs (deltaS n δ))
      ≤ 16450560 * (1 + σ) * (1 + 7 * σ) * (σ : ℝ) ^ 2 * ((2 : ℝ) ^ σ) ^ 2 * dfac δ
        * ((ω : ℝ) ^ 3 * (n : ℝ) ^ (3 * ω + 6) * (m : ℝ) ^ 2 * Real.log ((n : ℝ) * m)) := by
  have h1 := counter_published (ω := ω) (n := (n : ℝ)) (m₁ := (m : ℝ) * V ω n σ)
    (ε := epsS n) (δ := deltaS n δ) (Qc := Qc) hω (by exact_mod_cast hn)
    (two_le_mul_V hω hn (le_trans hω hωσ) hm) (epsS_pos hn) (epsS_le_one hn)
    (deltaS_pos n hδ0 hδ) (deltaS_le_half n hδ0 hδ) hQ1 hQ
  have h2 := sampler_published_validator_const hω hωσ hn hm hδ0 hδ
  refine (calls_mul_le_of_le hδ0 hδ h1 (by norm_num) h2).trans (le_of_eq ?_)
  ring

/-- **Paper, Appendix B**: "… and `Õ(n^(ω+8) m³)` or `Õ(n^(4ω+8) m³)` with the corrected
ones", first part (`m₁ = m`), constant `δ`, from the printed parameters and the corrected
number of batches: at most `95178240 (1 + |Σ|) (1 + D) D · ω n^(ω+8) m³` (no logarithm of
`n m`). -/
theorem summary_sampler_corrected (hω : 1 ≤ ω) (hn : 1 ≤ n) (hm : 2 ≤ m) (σ : ℕ)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (hQ1 : 1 ≤ Qc) (hQ : Qc ≤ ((n : ℝ) + 1) * m) :
    calls n σ δ * (beta ω n (epsS n) * gammaCorr n Qc * n * (m : ℝ) ^ 2 * runs (deltaS n δ))
      ≤ 95178240 * (1 + σ) * dfac δ * (ω * (n : ℝ) ^ (ω + 8) * (m : ℝ) ^ 3) := by
  have h1 := counter_corrected (ω := ω) (n := (n : ℝ)) (m₁ := (m : ℝ)) (ε := epsS n)
    (δ := deltaS n δ) (Qc := Qc) hω (by exact_mod_cast hn) (by exact_mod_cast hm)
    (epsS_pos hn) (epsS_le_one hn) (deltaS_pos n hδ0 hδ) (deltaS_le_half n hδ0 hδ) hQ1 hQ
  have h2 := sampler_corrected_const ω σ m hn hδ0 hδ
  refine (calls_mul_le_of_le hδ0 hδ h1 (by norm_num) h2).trans (le_of_eq ?_)
  ring

/-- **Paper, Appendix B**: `Õ(n^(4ω+8) m³)` for the sampler of [8] on the products with the
validator automaton, corrected `γ`, constant `δ`, from the printed parameters: at most
`95178240 (1+|Σ|) |Σ|³ (2^|Σ|)³ (1 + D) D · ω⁴ n^(4ω+8) m³`. -/
theorem summary_sampler_corrected_validator (hω : 1 ≤ ω) (hσ : 1 ≤ σ) (hn : 1 ≤ n)
    (hm : 2 ≤ m) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (hQ1 : 1 ≤ Qc)
    (hQ : Qc ≤ ((n : ℝ) + 1) * ((m : ℝ) * V ω n σ)) :
    calls n σ δ * (beta ω n (epsS n) * gammaCorr n Qc * n * ((m : ℝ) * V ω n σ) ^ 2
        * runs (deltaS n δ))
      ≤ 95178240 * (1 + σ) * (σ : ℝ) ^ 3 * ((2 : ℝ) ^ σ) ^ 3 * dfac δ
        * ((ω : ℝ) ^ 4 * (n : ℝ) ^ (4 * ω + 8) * (m : ℝ) ^ 3) := by
  have h1 := counter_corrected (ω := ω) (n := (n : ℝ)) (m₁ := (m : ℝ) * V ω n σ)
    (ε := epsS n) (δ := deltaS n δ) (Qc := Qc) hω (by exact_mod_cast hn)
    (two_le_mul_V hω hn hσ hm) (epsS_pos hn) (epsS_le_one hn)
    (deltaS_pos n hδ0 hδ) (deltaS_le_half n hδ0 hδ) hQ1 hQ
  have h2 := sampler_corrected_validator_const ω σ m hn hδ0 hδ
  refine (calls_mul_le_of_le hδ0 hδ h1 (by norm_num) h2).trans (le_of_eq ?_)
  ring

end Baseline

/-! ## Appendix B: the product bound, rounds, and the improved baseline -/

section AppendixB

variable {α Q : Type*} [Finite α] [Finite Q] {A : LNFA α Q}

omit [Finite α] in
/-- **Paper, Section 8, "Comparison with [8]": `m₁ ≤ m V`.**  In a product of a layered
automaton with at most `m` states per level and an automaton with at most `V` states, there
are at most `m V` product states `(q, d)` whose first component has level `i`. -/
theorem card_level_product_le {D : Type*} [Finite D] {m V : ℕ} (hm : ∀ i, A.levelCard i ≤ m)
    (hV : Nat.card D ≤ V) (i : ℕ) :
    Nat.card {x : Q × D // A.level x.1 = i} ≤ m * V := by
  have hinj : Function.Injective
      (fun x : {x : Q × D // A.level x.1 = i} =>
        ((⟨x.1.1, x.2⟩, x.1.2) : {q : Q // A.level q = i} × D)) := by
    rintro ⟨⟨q, d⟩, h⟩ ⟨⟨q', d'⟩, h'⟩ heq
    have h1 : q = q' := congrArg (fun y : {q : Q // A.level q = i} × D => (y.1 : Q)) heq
    have h2 : d = d' := congrArg (fun y : {q : Q // A.level q = i} × D => y.2) heq
    subst h1 h2
    rfl
  calc Nat.card {x : Q × D // A.level x.1 = i}
      ≤ Nat.card ({q : Q // A.level q = i} × D) := Nat.card_le_card_of_injective _ hinj
    _ = A.levelCard i * Nat.card D := by
        rw [Nat.card_prod]
        rfl
    _ ≤ m * V := Nat.mul_le_mul (hm i) hV

/-- `Comparison.kappa` is the number `κ = ⌈7 ln(4/δ)⌉` of counter runs of Algorithm 4. -/
theorem kappa_eq (δ : ℝ) : Comparison.kappa δ = (Alg4.κ δ : ℝ) := rfl

/-- **Paper, Appendix B**: "`Sample` makes `O(n log(1/δ))` rounds of accuracy `1/2` on the
original automaton, only once".  The `κ = ⌈7 ln(4/δ)⌉` runs of `Count`, of `n` rounds each,
are at most `(45/2) n ln(1/δ)` rounds, for `0 < δ ≤ 1/2`.  (That a run consists of `n` rounds
is the definition of the counter.) -/
theorem sample_rounds_le (n : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    (Alg4.κ δ : ℝ) * n ≤ 45 / 2 * ((n : ℝ) * Real.log (1 / δ)) := by
  have h := Alg4.κ_le hδ0 hδ
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [mul_le_mul_of_nonneg_right h hn]

/-- **Paper, Appendix B**: with the three improvements "their sampler would still make
roughly `Õ(n^(2ω+4) m²)` queries for fixed alphabet, which remains a factor of `n^(ω+2)` more
than `Sample`", for the queries of Algorithm 4 with its real `K`.  On every sample point,
`n^(ω+2)` times the number of queries of the first sample is at most
`1038 · (2ω)^(ω-1)` times the bound expression `Comparison.samplerImp` of the improved
baseline, for `1 ≤ ω ≤ |Σ|`, `n ≥ 1`, `m ≥ 2`, `0 < δ ≤ 1/2`.  (`samplerImp` is defined by the
three substitutions; that the algorithm of [8] admits them is not proved.) -/
theorem improved_baseline_vs_sample_realK {ω n m : ℕ} (hω : 1 ≤ ω) (hωσ : ω ≤ Nat.card α)
    (hn1 : 1 ≤ n) (hm2 : 2 ≤ m) (hn : ∀ q, A.level q ≤ n) (hm : ∀ i, A.levelCard i ≤ m)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (I : Indep α) (qF : Q)
    (s : Fin (Alg4.κ δ) → CState A)
    (x : AttemptPoints A (Alg4.Kreal ω n) n δ qF (preWeights A (Alg4.Kreal ω n) n s)) :
    (n : ℝ) ^ (ω + 2) * firstQueries A I (Alg4.Kreal ω n) n δ qF s x
      ≤ 1038 * ((2 : ℝ) ^ (ω - 1) * (ω : ℝ) ^ (ω - 1))
        * Comparison.samplerImp ω n (Nat.card α) m δ := by
  have hnm : 2 ≤ n * m := le_trans hm2 (Nat.le_mul_of_pos_left m hn1)
  have h1 := table2_sample_first (Alg4.one_le_Kreal hω hn1) hn1 hnm hn hm hδ0 hδ I qF s x
  have h2 := Comparison.improved_baseline_vs_sample (σ := Nat.card α) (m := m)
    (K := Alg4.Kreal ω n) hω hωσ hn1 hm2 hδ0 hδ (Kreal_le_Kc ω n)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hK0 : (0 : ℝ) ≤ Alg4.Kreal ω n := Alg4.Kreal_nonneg ω n
  have hD0 : 0 ≤ Real.log (1 / δ) := (Comparison.D_pos hδ0 hδ).le
  have hH0 : 0 ≤ Real.log ((n : ℝ) * m) := Real.log_nonneg (by nlinarith)
  have hHH : Real.log ((n : ℝ) * m) ≤ Real.log (((n : ℝ) + 1) * m) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have hX : (0 : ℝ) ≤ 264600 * Alg4.Kreal ω n * (n : ℝ) ^ 3 * (m : ℝ) ^ 2 * Nat.card α := by
    positivity
  have hY : (0 : ℝ) ≤ 1072 * Alg4.Kreal ω n * (n : ℝ) ^ 2 * (m : ℝ) ^ 2 * Nat.card α
      * Real.log (1 / δ) ^ 2 := by positivity
  have t1 : 264600 * Alg4.Kreal ω n * (n : ℝ) ^ 3 * (m : ℝ) ^ 2 * Nat.card α
        * Real.log ((n : ℝ) * m) * Real.log (1 / δ)
      ≤ 264600 * Alg4.Kreal ω n * (n : ℝ) ^ 3 * (m : ℝ) ^ 2 * Nat.card α
        * Real.log (((n : ℝ) + 1) * m) * Real.log (1 / δ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hHH hX) hD0
  have t0 : 0 ≤ 264600 * Alg4.Kreal ω n * (n : ℝ) ^ 3 * (m : ℝ) ^ 2 * Nat.card α
      * Real.log (((n : ℝ) + 1) * m) * Real.log (1 / δ) :=
    le_trans (mul_nonneg (mul_nonneg hX hH0) hD0) t1
  have h3 : firstQueries A I (Alg4.Kreal ω n) n δ qF s x
      ≤ 1038 / 813 * Comparison.sampleFirst (Alg4.Kreal ω n) n m (Nat.card α) δ := by
    unfold Comparison.sampleFirst
    linarith
  calc (n : ℝ) ^ (ω + 2) * firstQueries A I (Alg4.Kreal ω n) n δ qF s x
      ≤ (n : ℝ) ^ (ω + 2)
          * (1038 / 813 * Comparison.sampleFirst (Alg4.Kreal ω n) n m (Nat.card α) δ) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 1038 / 813 * ((n : ℝ) ^ (ω + 2)
          * Comparison.sampleFirst (Alg4.Kreal ω n) n m (Nat.card α) δ) := by ring
    _ ≤ 1038 / 813 * (813 * ((2 : ℝ) ^ (ω - 1) * (ω : ℝ) ^ (ω - 1))
          * Comparison.samplerImp ω n (Nat.card α) m δ) :=
        mul_le_mul_of_nonneg_left h2 (by norm_num)
    _ = 1038 * ((2 : ℝ) ^ (ω - 1) * (ω : ℝ) ^ (ω - 1))
          * Comparison.samplerImp ω n (Nat.card α) m δ := by ring

end AppendixB

end CountingToSampling.SpecCost

#print axioms CountingToSampling.SpecCost.withMarker_card_trans_le
#print axioms CountingToSampling.SpecCost.firstQueries_le_of_card
#print axioms CountingToSampling.SpecCost.furtherQueries_le_of_card
#print axioms CountingToSampling.SpecCost.firstQueries_le
#print axioms CountingToSampling.SpecCost.furtherQueries_le
#print axioms CountingToSampling.SpecCost.firstQueries_le_exponents_of_card
#print axioms CountingToSampling.SpecCost.furtherQueries_le_exponents_of_card
#print axioms CountingToSampling.SpecCost.firstQueries_le_product_of_card
#print axioms CountingToSampling.SpecCost.thm81_forms_le_of_card
#print axioms CountingToSampling.SpecCost.thm81_forms_le_exponents_of_card
#print axioms CountingToSampling.SpecCost.final_thm81_forms_le
#print axioms CountingToSampling.SpecCost.table2_sample_first
#print axioms CountingToSampling.SpecCost.table2_sample_further
#print axioms CountingToSampling.SpecCost.cost_first_sample
#print axioms CountingToSampling.SpecCost.cost_further_sample
#print axioms CountingToSampling.SpecCost.abstract_first_sample
#print axioms CountingToSampling.SpecCost.abstract_further_sample
#print axioms CountingToSampling.SpecCost.finalAut_card_trans_le_sizes
#print axioms CountingToSampling.SpecCost.finalAut_card_states_le_sizes
#print axioms CountingToSampling.SpecCost.oracle_time_final
#print axioms CountingToSampling.SpecCost.final_first_sample
#print axioms CountingToSampling.SpecCost.final_further_sample
#print axioms CountingToSampling.SpecCost.abstract_first_sample_wordLength
#print axioms CountingToSampling.SpecCost.abstract_further_sample_wordLength
#print axioms CountingToSampling.SpecCost.nfa_abstract_first_sample
#print axioms CountingToSampling.SpecCost.nfa_abstract_further_sample
#print axioms CountingToSampling.SpecCost.table2_count_row
#print axioms CountingToSampling.SpecCost.count_le_published_bound
#print axioms CountingToSampling.SpecCost.count_le_corrected_bound
#print axioms CountingToSampling.SpecCost.table2_sampler_published
#print axioms CountingToSampling.SpecCost.table2_sampler_corrected
#print axioms CountingToSampling.SpecCost.table2_sampler_published_validator
#print axioms CountingToSampling.SpecCost.table2_sampler_corrected_validator
#print axioms CountingToSampling.SpecCost.summary_sampler_published
#print axioms CountingToSampling.SpecCost.summary_sampler_published_validator
#print axioms CountingToSampling.SpecCost.summary_sampler_corrected
#print axioms CountingToSampling.SpecCost.summary_sampler_corrected_validator
#print axioms CountingToSampling.SpecCost.card_level_product_le
#print axioms CountingToSampling.SpecCost.kappa_eq
#print axioms CountingToSampling.SpecCost.sample_rounds_le
#print axioms CountingToSampling.SpecCost.improved_baseline_vs_sample_realK
