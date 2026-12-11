import CountingToSampling.FprasCost
import CountingToSampling.BudgetStopFine
import CountingToSampling.Alg4RealK
import CountingToSampling.MajorityIndep
import CountingToSampling.GapRemarkRange
import CountingToSampling.FactNumber
import CountingToSampling.CondMean
import CountingToSampling.Basics

/-!
# The level-restart counter and the preprocessing phase, in the paper's form

This file restates, with the hypotheses and constants of the paper (version 2), the results of
Section 7 ("Counting with Fresh Randomness") and of the appendix sections A.20 to A.26 and
A.28.  The proofs are in `Counter.lean`, `LevelCounter.lean`, `Median.lean`,
`MajorityIndep.lean`, `BudgetCounter.lean`, `BudgetStopFine.lean`, `PreGeneral.lean`,
`FprasCost.lean` and `GapRemark*.lean`; every statement here is derived from them.

The differences between the paper and the library that this file removes:

* **`K` is a real number.**  The paper lets `K` be any upper bound on the factorization numbers
  `K_{j,ℓ}`, `0 ≤ j ≤ ℓ ≤ n` (Definition 5.1); Algorithm 4 uses the real number
  `min(ω n^ω, (n/ω+1)^(ω-1))`.  The library takes a natural number.  `Indep.FactUpperR` is the
  paper's hypothesis, and `⌊K⌋` is then a factorization bound (`factBound_floor_of_factUpperR`).
* **The parameters are the paper's**: `β ≥ 8(1+ε)Kn/ε²` written with the division,
  `γ ≥ 2 ln(|Q|/δ)/ln(16/7)`, and the ceilings `CountSpec.β`, `CountSpec.γ`, `CountSpec.γ₀`,
  `CountSpec.b`, `CountSpec.κ`.
* **Probabilities are stated as "at least `1 - δ`"** and bounds as `(7/16)^(γ/2)` with a real
  exponent.
* **`O(·)` statements** hold with explicit numerals and with no side condition beyond those of
  the paper (`δ₁ ≤ 1/2` for the cost of the FPRAS; nothing for Corollary A.21): an automaton
  with a transition has `n ≥ 1` and `|Q| ≥ 2`, and without transitions both sides are `0`.
* **Conditioning** is stated with Mathlib's conditional measure, for the state of the counter
  and for the complete history of the earlier rounds.

## Paper items covered

* Definition 5.1, last sentence: `Indep.FactUpperR`, `Indep.FactUpperR.one_le`.
* **Algorithm 3**: lines 6 and 16–17 `count_update_spec` (`g(q)` is the maximum over the
  predecessors; the new weight is `max(g, g · lower median of the batch means)`; lower levels
  are not changed); lines 3 and 15 `consecBatches`, `pi_map_consecBatches`,
  `roundLaw_eq_map_consecBatches` (`α = β γ` independent runs split into `γ` consecutive
  batches of size `β` have the law `roundLaw`).
* **Theorem 7.2** (counter): `count_valid`, `count_accurate_fail_le`, `count_accurate`,
  `count_estimate`, `count_round_queries`, `count_round_queries_cond`, and all clauses at once
  in `count_theorem` (the law `algCounterLaw`) and `count_theorem_fresh` (the counter whose
  generation runs flip fresh coins, `freshCounterLaw`).
* **The intermediate claims of its proof**: `count_mu_ge` (`μ ≥ 1/(1+ε)`), `count_work_spread`,
  `count_mu_a_le` (`μ_a ≤ (1+ε) K μ`), `count_mu_target_eq_one` (`μ_a = 1` on `N_q`),
  `count_Lm_le` (`L_m ≤ (1+ε) K n μ`), `count_mean_eq`, `WTree.integral_count_sq_eq_sum`
  (`E X² = ∑ Pr[x ∈ R] E[X | x ∈ R]`), `WTree.integral_count_sq_le_bstar`,
  `count_second_moment_le` (`E X² ≤ μ B* = μ² + μ L_m`), `count_variance_le`
  (`Var X ≤ (1+ε) K n μ²`), `WTree.batchMean_chebyshev_variance`, `count_batch_chebyshev`
  (`Pr[|Ȳ - μ| ≥ εμ] ≤ Var X / (β ε² μ²) ≤ 1/8`), `count_gamma_rpow_le`
  (`(7/16)^{γ/2} ≤ δ/|Q|`), `count_round_accurate`, `count_first_failure_le`
  (`Pr[E_{i-1} ∩ E_i^c] ≤ |Q^i| δ / |Q|`), `count_sum_first_failures_le`.
* **Lemma A.19** (majority) as stated: `majority_lemma`.  **Lemma A.20** (median) for the
  lower median: `med_mem_of_majority` (for every median: `median_mem_of_majority`).
* **Corollary A.21**: `count_corollary`, `count_cost_bigO`; the steps of its proof
  `E[Z_i 1_{E_{i-1}}] ≤ α |T_{≤i}| / (1-ε)`: `count_round_cost_restricted`, and
  `Z 1_E ≤ ∑_i Z_i 1_{E_{i-1}}` on every history: `histRestrictedCost`,
  `histState_cost_restricted_le`.
* **Section 7.2 and Lemma A.22**: `count_markov`, `count_budget_paragraph`,
  `count_budgeted_run` (the run that stops before a query), `count_fpras_fail_le`,
  `count_fpras`, `count_fpras_medW`, `CountSpec.queries_le`, `count_fpras_closed`,
  `count_fpras_estimate`; `CountSpec.β_half_eq_alg4`, `CountSpec.b_half_eq_alg4` (for `ε = 1/2`
  these are the parameters of Algorithm 4, line 5).
* **Lemma A.23** (monotone weights): `monoW_recursion`, `monoW_unique`,
  `monotone_weights_lemma`.
* **Proposition A.24** (preprocessing): `preprocessing_proposition`,
  `preprocessing_proposition_zero`.
* **Remark 7.1 and Appendix A.20**, the arithmetic: `GapRemark.hoeffding_exponent_eq`,
  `GapRemark.hoeffding_gamma_iff`, `GapRemark.published_gamma_insufficient_hoeffding`,
  `GapRemark.gammaPub_lt_hoeffding_requirement`, `GapRemark.gap_example`.
* **Remark A.25** (randomness and conditioning): `runs_iid`, `roundJointLaw`,
  `roundJointLaw_map_step`, `roundJointLaw_cond`, `histState`, `histLaw`,
  `histLaw_map_histState`, `histLaw_cond`.

## Modelling choices

* The counter is `algCounterLaw` (generation on a random tape) or `freshCounterLaw` (fresh
  coins); the two laws are equal (`freshCounterLaw_eq`), and equal to the model
  `counterLaw (A.Gmodel I)` when all levels are at most `n` (`algCounterLaw_eq`).
* "Always valid" is the type `ValidW A` of the weights of a state of the counter.
* `n` is any bound on the levels (`hn`); the paper takes the maximum depth.  All states are
  reachable (`hreach`), as in Section 2 of the paper.
* In the paper-form statements the hypotheses of the paper that the proof does not use are
  kept with an underscore (`_hδ1 : δ < 1`, `_hβ1 : 1 ≤ β`, `_hγ1 : 1 ≤ γ`).
* The events "some choice of medians gives inaccurate weights" need not be measurable; their
  outer measure is bounded, and the success forms follow by subadditivity.
* The history of the rounds (`histLaw`) records the set sizes of all runs of the earlier
  rounds, which is all that the counter keeps of them; the coins of a round are not points of
  this space (a round is drawn from the size law of its runs).

There is no `sorry` and no axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable section

namespace CountingToSampling

/-! ## Real upper bounds on the factorization numbers -/

namespace Indep

variable {α : Type*}

/-- **Paper, Definition 5.1** (last sentence: "We write `K` to denote any upper bound on the
`K_{j,ℓ}` for `0 ≤ j ≤ ℓ ≤ n`"): the real number `K` is an upper bound on the factorization
numbers up to length `n`. -/
def FactUpperR (I : Indep α) (n : ℕ) (K : ℝ) : Prop :=
  ∀ j ℓ : ℕ, j ≤ ℓ → ℓ ≤ n → (I.factNumber j ℓ : ℝ) ≤ K

variable {I : Indep α}

/-- **Paper, Definition 5.1** ("`K_{0,0} = 1`"): an upper bound on the factorization numbers is
at least `1`. -/
lemma FactUpperR.one_le {n : ℕ} {K : ℝ} (h : I.FactUpperR n K) : 1 ≤ K := by
  have h0 := h 0 0 le_rfl (Nat.zero_le n)
  rw [factNumber_zero_zero] at h0
  exact_mod_cast h0

/-- A larger number is also an upper bound. -/
lemma FactUpperR.mono {n : ℕ} {K K' : ℝ} (h : I.FactUpperR n K) (hK : K ≤ K') :
    I.FactUpperR n K' :=
  fun j ℓ hj hℓ => (h j ℓ hj hℓ).trans hK

/-- For a natural number `K`, the paper's hypothesis is a statement about natural numbers. -/
lemma factUpperR_natCast_iff {n K : ℕ} :
    I.FactUpperR n (K : ℝ) ↔ ∀ j ℓ : ℕ, j ≤ ℓ → ℓ ≤ n → I.factNumber j ℓ ≤ K :=
  forall₄_congr fun _ _ _ _ => Nat.cast_le

end Indep

namespace LNFA

variable {α Q : Type*} [Finite α] [Finite Q] {A : LNFA α Q} {I : Indep α}

omit [Finite α] [Finite Q] in
/-- **The real `K` of the paper gives the natural factorization bound `⌊K⌋` of the library.**
If `K` is an upper bound on the factorization numbers up to length `n` and all levels are at
most `n`, then `⌊K⌋` bounds the number of factorizations of every trace of the automaton. -/
lemma factBound_floor_of_factUpperR {n : ℕ} (hn : ∀ q, A.level q ≤ n) {K : ℝ}
    (hK : I.FactUpperR n K) :
    ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound ⌊K⌋₊ j t := by
  intro q j hj t ht
  refine Indep.factBound_iff.2 (Nat.le_floor ?_)
  exact (Nat.cast_le.2 (Indep.factNum_le_factNumber (length_of_mem_traces ht))).trans
    (hK j _ hj (hn q))

/-- The paper's lower bound on `β`, `β ≥ 8(1+ε)Kn/ε²` for a real `K ≥ 0`, gives the
hypothesis of the library for the natural number `⌊K⌋`. -/
lemma beta_floor_of_le {ε K : ℝ} (hε0 : 0 < ε) (hK0 : 0 ≤ K) {n β : ℕ}
    (hβ : 8 * (1 + ε) * K * n / ε ^ 2 ≤ β) :
    8 * (1 + ε) * (⌊K⌋₊ : ℝ) * n ≤ β * ε ^ 2 := by
  have hε2 : 0 < ε ^ 2 := by positivity
  have h1 : 8 * (1 + ε) * K * n ≤ β * ε ^ 2 := (div_le_iff₀ hε2).1 hβ
  have h2 : (⌊K⌋₊ : ℝ) ≤ K := Nat.floor_le hK0
  have h3 : 8 * (1 + ε) * (⌊K⌋₊ : ℝ) * n ≤ 8 * (1 + ε) * K * n := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hc : (0 : ℝ) ≤ 8 * (1 + ε) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 hc, mul_nonneg hc hn0]
  exact h3.trans h1

/-! ## The parameters of Section 7 -/

namespace CountSpec

/-- **Paper, Section 7.2 and Lemma A.22**: `β = ⌈8(1+ε)Kn/ε²⌉` for a real `K`. -/
def β (ε K : ℝ) (n : ℕ) : ℕ := ⌈8 * (1 + ε) * K * n / ε ^ 2⌉₊

/-- **Paper, Corollary A.21**: `γ = ⌈2 ln(|Q|/δ)/ln(16/7)⌉`, the ceiling of the bound of
Theorem 7.2. -/
def γ (Q : Type*) (δ : ℝ) : ℕ := ⌈2 * Real.log (Nat.card Q / δ) / Real.log (16 / 7)⌉₊

/-- **Paper, Section 7.2 and Lemma A.22**: `γ₀ = ⌈2 ln(8|Q|)/ln(16/7)⌉`. -/
def γ₀ (Q : Type*) : ℕ := ⌈2 * Real.log (8 * Nat.card Q) / Real.log (16 / 7)⌉₊

/-- **Paper, Section 7.2 and Lemma A.22**: the budget `b = 8 β γ₀ n |T| / (1 - ε)`. -/
def b (A : LNFA α Q) (ε K : ℝ) (n : ℕ) : ℝ :=
  8 * (β ε K n : ℝ) * γ₀ Q * n * Fintype.card A.Trans / (1 - ε)

/-- **Paper, Section 7.2**: `κ = ⌈7 ln(1/δ₁)⌉`. -/
def κ (δ₁ : ℝ) : ℕ := ⌈7 * Real.log (1 / δ₁)⌉₊

omit [Finite α] [Finite Q] in
/-- `γ₀` is the parameter `γ` of Theorem 7.2 for `δ = 1/8`. -/
lemma γ₀_eq_γ (Q : Type*) : γ₀ Q = γ Q (1 / 8) := by
  unfold γ₀ γ
  have h : (Nat.card Q : ℝ) / (1 / 8) = 8 * Nat.card Q := by ring
  rw [h]

omit [Finite α] [Finite Q] in
/-- `γ₀` is the parameter `Alg4.γ` of the library. -/
lemma γ₀_eq_alg4 (Q : Type*) : γ₀ Q = Alg4.γ Q := rfl

omit [Finite α] [Finite Q] in
/-- `κ` is the parameter `Fpras.κ` of the library. -/
lemma κ_eq_fpras (δ₁ : ℝ) : κ δ₁ = Fpras.κ δ₁ := rfl

omit [Finite α] [Finite Q] in
/-- For a natural number `K`, `β` is the parameter `Fpras.β` of the library. -/
lemma β_natCast (ε : ℝ) (K n : ℕ) : β ε (K : ℝ) n = Fpras.β ε K n := rfl

omit [Finite α] [Finite Q] in
/-- The ceiling `β` satisfies the hypothesis of Theorem 7.2. -/
lemma le_β (ε K : ℝ) (n : ℕ) : 8 * (1 + ε) * K * n / ε ^ 2 ≤ (β ε K n : ℝ) := Nat.le_ceil _

omit [Finite α] [Finite Q] in
/-- The ceiling `γ` satisfies the hypothesis of Theorem 7.2. -/
lemma le_γ (Q : Type*) (δ : ℝ) :
    2 * Real.log (Nat.card Q / δ) / Real.log (16 / 7) ≤ (γ Q δ : ℝ) := Nat.le_ceil _

end CountSpec

/-! ## Algorithm 3, lines 6 and 16–17 -/

omit [Finite α] in
/-- **Paper, Algorithm 3, lines 6, 16 and 17.**  Round `i ≥ 1` with `γ ≥ 1` batches does not
change the weights below level `i`, and for a state `q` of level `i` (with a predecessor) the
new weight is `max(g(q), g(q) · m)`, where `g(q) = max{h(q') : (q', s, q) ∈ T}` and `m` is the
lower median of the `γ` batch means `(∑_j X^{(b,j)}(q)) / β`. -/
theorem count_update_spec {γ β i : ℕ} (hγ : γ ≠ 0) (hi : 0 < i) (W : ValidW A)
    (runs : Runs Q γ β) :
    (∀ q, A.level q < i → (update i W runs).h q = W.h q)
      ∧ ∀ q, A.level q = i → ∀ hne : (A.preds q).Nonempty,
          (update i W runs).h q
            = max ((A.preds q).sup' hne W.h)
              ((A.preds q).sup' hne W.h
                * lowerMedian fun b => (∑ j, (runs b j q : ℝ)) / β) := by
  refine ⟨fun q hq => update_h_of_lt W runs hq, fun q hq hne => ?_⟩
  rw [update_h_of_eq hi W runs hq, med_eq_lowerMedian hγ, ValidW.g, dite_eq_left hne]

/-! ## Theorem 7.2 (counter) -/

omit [Finite α] [Finite Q] in
/-- **Paper, Theorem 7.2, first clause** ("the weights returned by `Count` are always valid",
Definition 3.2): every weight vector that the counter can hold is positive, equal to `1` at
the initial state and nondecreasing along the transitions.  In the library this is part of the
type `ValidW A` of the weights of a state of the counter. -/
theorem count_valid (s : CState A) :
    (∀ q, 0 < s.weights.h q) ∧ s.weights.h A.init = 1
      ∧ ∀ p a q, A.δ p a q → s.weights.h p ≤ s.weights.h q :=
  ⟨s.weights.pos, s.weights.init, fun _ _ _ hδ => s.weights.mono hδ⟩

/-- **Paper, Theorem 7.2, accuracy, failure form.**  Let `K` be a real upper bound on the
factorization numbers, `0 < ε`, `0 < δ`, `β ≥ 8(1+ε)Kn/ε²` and `γ ≥ 2 ln(|Q|/δ)/ln(16/7)`.
The weights returned by `Count` (consecutive batches, lower median) fail to be `ε`-accurate
with probability at most `δ`.  The hypotheses `ε < 1`, `δ < 1`, `β ≥ 1`, `γ ≥ 1` of the paper
are not needed. -/
theorem count_accurate_fail_le {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {K : ℝ} (hK : I.FactUpperR n K) {ε : ℝ}
    (hε0 : 0 < ε) {δ : ℝ} (hδ0 : 0 < δ) {β γ : ℕ}
    (hβ : 8 * (1 + ε) * K * n / ε ^ 2 ≤ β)
    (hγ : 2 * Real.log (Nat.card Q / δ) / Real.log (16 / 7) ≤ γ) :
    (A.algCounterLaw I n γ β).real {s | ¬ Accurate I ε s.weights} ≤ δ := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK.one_le
  exact (alg_counter_accurate' hn hreach hε0 (factBound_floor_of_factUpperR hn hK)
    (beta_floor_of_le hε0 hK0 hβ) γ).trans (mul_sqrt_pow_le_of_log_le hδ0 hγ)

/-- **Paper, Theorem 7.2, accuracy**: under the hypotheses of `count_accurate_fail_le`, the
weights returned by `Count` are `ε`-accurate with probability at least `1 - δ`. -/
theorem count_accurate {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {K : ℝ} (hK : I.FactUpperR n K) {ε : ℝ}
    (hε0 : 0 < ε) {δ : ℝ} (hδ0 : 0 < δ) {β γ : ℕ}
    (hβ : 8 * (1 + ε) * K * n / ε ^ 2 ≤ β)
    (hγ : 2 * Real.log (Nat.card Q / δ) / Real.log (16 / 7) ≤ γ) :
    1 - δ ≤ (A.algCounterLaw I n γ β).real {s | Accurate I ε s.weights} := by
  have h := count_accurate_fail_le hn hreach hK hε0 hδ0 hβ hγ
  have hcompl : {s : CState A | ¬ Accurate I ε s.weights}
      = {s : CState A | Accurate I ε s.weights}ᶜ := rfl
  rw [hcompl, probReal_compl_eq_one_sub MeasurableSet.of_discrete] at h
  linarith

/-- **Paper, Theorem 7.2, "in particular"**: `h(q_F) ∈ (1 ± ε) C(q_F)` with probability at
least `1 - δ`. -/
theorem count_estimate {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {K : ℝ} (hK : I.FactUpperR n K) {ε : ℝ}
    (hε0 : 0 < ε) {δ : ℝ} (hδ0 : 0 < δ) {β γ : ℕ}
    (hβ : 8 * (1 + ε) * K * n / ε ^ 2 ≤ β)
    (hγ : 2 * Real.log (Nat.card Q / δ) / Real.log (16 / 7) ≤ γ) (qF : Q) :
    1 - δ ≤ (A.algCounterLaw I n γ β).real
      {s | (1 - ε) * (A.C I qF : ℝ) ≤ s.weights.h qF
        ∧ s.weights.h qF ≤ (1 + ε) * (A.C I qF : ℝ)} :=
  (count_accurate hn hreach hK hε0 hδ0 hβ hγ).trans (measureReal_mono fun _ hs => hs qF)

/-- The number of membership queries of a round is integrable with respect to the law of the
round, and its expectation is the `ℝ≥0∞`-valued integral. -/
lemma integral_roundCost_eq (G : ℕ → ValidW A → Measure (Q → ℕ)) (γ β i : ℕ) (W : ValidW A) :
    ∫ runs, (A.roundCost i runs : ℝ) ∂(roundLaw G γ β i W)
      = (∫⁻ runs, (A.roundCost i runs : ℝ≥0∞) ∂(roundLaw G γ β i W)).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => Nat.cast_nonneg _)
    Measurable.of_discrete.aestronglyMeasurable]
  simp_rw [ENNReal.ofReal_natCast]

/-- **Paper, Theorem 7.2, last clause** ("conditioned on the earlier rounds, if the weights
are `ε`-accurate below level `i`, then round `i` makes at most `α |T_{≤i}| / (1 - ε)`
membership queries in expectation", `α = β γ`).  The conditional law of the `α` runs of round
`i` given the earlier rounds is `roundLaw … i W`, where `W` are the weights after round `i - 1`
(`counterLaw_succ`; see `roundJointLaw_cond` below); the statement holds for every such `W`.
Only the lower bounds `(1 - ε) C(p) ≤ h(p)` below level `i` are used. -/
theorem count_round_queries {n : ℕ} (hn : ∀ q, A.level q ≤ n) {ε : ℝ} (hε1 : ε < 1)
    (γ β : ℕ) {i : ℕ} (hi : 1 ≤ i) (W : ValidW A) (hacc : ∀ p, A.level p < i → AccAt I ε W p) :
    ∫ runs, (A.roundCost i runs : ℝ) ∂(roundLaw (A.Galg I n) γ β i W)
      ≤ (β * γ : ℝ) * (A.transUpTo i).card / (1 - ε) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hε : 0 < 1 - ε := by linarith
  have hG : A.Galg I n = A.Gmodel I := funext fun k => funext fun W' => Galg_eq_Gmodel hn k W'
  have h := lintegral_roundCost_le_transUpTo (I := I) hε1 γ β j W
    (fun p hp => (hacc p (Nat.lt_succ_of_le hp)).1)
  rw [integral_roundCost_eq, hG]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (h.trans (le_of_eq ?_))
  congr 1
  ring

/-- **Paper, Theorem 7.2 (counter)**, all clauses, with the hypotheses of the paper.  Let `K`
be an upper bound on the factorization numbers, `0 < ε < 1`, `0 < δ < 1`, and let
`β, γ ∈ ℤ_{≥1}` satisfy `β ≥ 8(1+ε)Kn/ε²` and `γ ≥ 2 ln(|Q|/δ)/ln(16/7)`.  For the counter
with consecutive batches and the lower median (`algCounterLaw`):

1. the weights are always valid;
2. they are `ε`-accurate with probability at least `1 - δ`;
3. in particular `h(q_F) ∈ (1 ± ε) C(q_F)` with probability at least `1 - δ`;
4. for every round `i ≥ 1` and all weights `W` after round `i - 1` that are `ε`-accurate below
   level `i`, the `α = β γ` runs of round `i` make at most `α |T_{≤i}| / (1 - ε)` membership
   queries in expectation.

The hypotheses `δ < 1`, `β ≥ 1`, `γ ≥ 1` are not used. -/
theorem count_theorem {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {K : ℝ} (hK : I.FactUpperR n K) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) {δ : ℝ} (hδ0 : 0 < δ) (_hδ1 : δ < 1) {β γ : ℕ}
    (_hβ1 : 1 ≤ β) (_hγ1 : 1 ≤ γ) (hβ : 8 * (1 + ε) * K * n / ε ^ 2 ≤ β)
    (hγ : 2 * Real.log (Nat.card Q / δ) / Real.log (16 / 7) ≤ γ) (qF : Q) :
    (∀ s : CState A, (∀ q, 0 < s.weights.h q) ∧ s.weights.h A.init = 1
        ∧ ∀ p a q, A.δ p a q → s.weights.h p ≤ s.weights.h q)
      ∧ 1 - δ ≤ (A.algCounterLaw I n γ β).real {s | Accurate I ε s.weights}
      ∧ 1 - δ ≤ (A.algCounterLaw I n γ β).real
          {s | (1 - ε) * (A.C I qF : ℝ) ≤ s.weights.h qF
            ∧ s.weights.h qF ≤ (1 + ε) * (A.C I qF : ℝ)}
      ∧ ∀ i, 1 ≤ i → ∀ W : ValidW A, (∀ p, A.level p < i → AccAt I ε W p) →
          ∫ runs, (A.roundCost i runs : ℝ) ∂(roundLaw (A.Galg I n) γ β i W)
            ≤ (β * γ : ℝ) * (A.transUpTo i).card / (1 - ε) :=
  ⟨count_valid, count_accurate hn hreach hK hε0 hδ0 hβ hγ,
    count_estimate hn hreach hK hε0 hδ0 hβ hγ qF,
    fun _ hi W hacc => count_round_queries hn hε1 γ β hi W hacc⟩

/-- **Paper, Theorem 7.2 (counter), for Algorithm 3 with fresh coins.**  The same four clauses
for `freshCounterLaw`, the counter whose generation runs are runs of Algorithm 1 that flip a
fresh coin at every successful child test (`FreshPipeline.lean`); `pairs i` is the order in
which a run of round `i` processes the pairs of a transition and a word. -/
theorem count_theorem_fresh {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {K : ℝ} (hK : I.FactUpperR n K) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {β γ : ℕ}
    (hβ1 : 1 ≤ β) (hγ1 : 1 ≤ γ) (hβ : 8 * (1 + ε) * K * n / ε ^ 2 ≤ β)
    (hγ : 2 * Real.log (Nat.card Q / δ) / Real.log (16 / 7) ≤ γ) (qF : Q)
    {pairs : ℕ → List (A.Trans × WordsLE α n)} (hp : ∀ i, A.LevelOrderedUpTo i (pairs i)) :
    (∀ s : CState A, (∀ q, 0 < s.weights.h q) ∧ s.weights.h A.init = 1
        ∧ ∀ p a q, A.δ p a q → s.weights.h p ≤ s.weights.h q)
      ∧ 1 - δ ≤ (A.freshCounterLaw I n pairs γ β).real {s | Accurate I ε s.weights}
      ∧ 1 - δ ≤ (A.freshCounterLaw I n pairs γ β).real
          {s | (1 - ε) * (A.C I qF : ℝ) ≤ s.weights.h qF
            ∧ s.weights.h qF ≤ (1 + ε) * (A.C I qF : ℝ)}
      ∧ ∀ i, 1 ≤ i → ∀ W : ValidW A, (∀ p, A.level p < i → AccAt I ε W p) →
          ∫ runs, (A.roundCost i runs : ℝ) ∂(roundLaw (A.Gfresh I n pairs) γ β i W)
            ≤ (β * γ : ℝ) * (A.transUpTo i).card / (1 - ε) := by
  rw [freshCounterLaw_eq hp, Gfresh_eq_Galg' hp]
  exact count_theorem hn hreach hK hε0 hε1 hδ0 hδ1 hβ1 hγ1 hβ hγ qF

/-! ## The intermediate claims of the proof of Theorem 7.2 -/

/-- **Paper, proof of Theorem 7.2** ("`g(q) ≤ (1+ε) max C(q') ≤ (1+ε) C(q)`, hence
`μ = C(q)/g(q) ≥ 1/(1+ε)`"). -/
theorem count_mu_ge (hreach : ∀ q, (A.traces I q).Nonempty) {ε : ℝ} (hε0 : 0 ≤ ε) {i : ℕ}
    (W : ValidW A) (hacc : ∀ p, A.level p < i → W.h p ≤ (1 + ε) * (A.C I p : ℝ)) {q : Q}
    (hq : A.level q = i) :
    W.g q ≤ (1 + ε) * (A.C I q : ℝ) ∧ 1 / (1 + ε) ≤ (A.C I q : ℝ) / W.g q := by
  have hg := g_le_of_acc hreach hε0 W hacc hq
  refine ⟨hg, ?_⟩
  rw [div_le_div_iff₀ (by linarith) (W.g_pos q)]
  linarith

/-- **Paper, proof of Theorem 7.2**: the hypothesis of the moment bounds for the temporary
weights `h'` of round `i` (`work i W`), with a real upper bound `K` on the factorization
numbers: the target set `N_q` has common weight `g(q)`, the spread constant is
`(1+ε) K μ` with `μ = C(q)/g(q)`, and the path loss is at most `i`. -/
theorem count_work_spread {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {K : ℝ} (hK : I.FactUpperR n K) {ε : ℝ}
    (hε0 : 0 ≤ ε) {i : ℕ} (W : ValidW A)
    (hacc : ∀ p, A.level p < i → W.h p ≤ (1 + ε) * (A.C I p : ℝ)) {q : Q}
    (hq : A.level q = i) :
    ((work i W).tree I).Spread (A.nodesAt I q) (W.g q)
      ((1 + ε) * K * ((A.C I q : ℝ) / W.g q)) i := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK.one_le
  have h := work_spread hreach hε0 (factBound_floor_of_factUpperR hn hK) W hacc hq
  have hμ : 0 ≤ (A.C I q : ℝ) / W.g q := div_nonneg (Nat.cast_nonneg _) (W.g_pos q).le
  have hΛ : (1 + ε) * (⌊K⌋₊ : ℝ) * (A.C I q : ℝ) / W.g q
      ≤ (1 + ε) * K * ((A.C I q : ℝ) / W.g q) := by
    have h1 : (1 + ε) * (⌊K⌋₊ : ℝ) ≤ (1 + ε) * K :=
      mul_le_mul_of_nonneg_left (Nat.floor_le hK0) (by linarith)
    calc (1 + ε) * (⌊K⌋₊ : ℝ) * (A.C I q : ℝ) / W.g q
        = (1 + ε) * (⌊K⌋₊ : ℝ) * ((A.C I q : ℝ) / W.g q) := by ring
      _ ≤ (1 + ε) * K * ((A.C I q : ℝ) / W.g q) := mul_le_mul_of_nonneg_right h1 hμ
  exact ⟨h.hq_pos, h.weight,
    fun a => (h.spread a).trans (mul_le_mul_of_nonneg_right hΛ h.hq_pos.le), h.loss⟩

/-- **Paper, proof of Theorem 7.2** ("`μ_a = h(st(a)) D(a) / g(q) ≤ (1+ε) K C(q)/g(q)
= (1+ε) K μ`", for every node `a`; the paper treats the nodes below level `i` and the nodes of
`N_q` separately). -/
theorem count_mu_a_le {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {K : ℝ} (hK : I.FactUpperR n K) {ε : ℝ}
    (hε0 : 0 ≤ ε) {i : ℕ} (W : ValidW A)
    (hacc : ∀ p, A.level p < i → W.h p ≤ (1 + ε) * (A.C I p : ℝ)) {q : Q}
    (hq : A.level q = i) (a : A.Node I) :
    (work i W).h a.state * (((work i W).tree I).desc (A.nodesAt I q) a : ℝ) / W.g q
      ≤ (1 + ε) * K * ((A.C I q : ℝ) / W.g q) :=
  (count_work_spread hn hreach hK hε0 W hacc hq).condMeanM_le a

/-- **Paper, proof of Theorem 7.2** ("for any `a ∈ N_q`, `μ_a = 1`"): a target node has weight
`g(q)` and is its only descendant in `N_q`. -/
theorem count_mu_target_eq_one {i : ℕ} (W : ValidW A) {q : Q} (hq : A.level q = i)
    {a : A.Node I} (ha : a ∈ A.nodesAt I q) :
    (work i W).h a.state * (((work i W).tree I).desc (A.nodesAt I q) a : ℝ) / W.g q = 1 := by
  classical
  have hdesc : ((work i W).tree I).desc (A.nodesAt I q) a = 1 := by
    unfold WTree.desc
    rw [Finset.card_eq_one]
    refine ⟨a, Finset.eq_singleton_iff_unique_mem.2
      ⟨Finset.mem_filter.2 ⟨ha, ((work i W).tree I).anc_refl a⟩, fun y hy => ?_⟩⟩
    obtain ⟨hy1, hy2⟩ := Finset.mem_filter.1 hy
    refine (TreeAux.anc_depth_inj _ hy2 (((work i W).tree I).anc_refl y) ?_).symm
    show A.level a.state = A.level y.state
    rw [mem_nodesAt.1 ha, mem_nodesAt.1 hy1]
  rw [hdesc, mem_nodesAt.1 ha, work_h_of_eq W hq, Nat.cast_one, mul_one,
    div_self (W.g_pos q).ne']

/-- **Paper, proof of Theorem 7.2** ("each node contributes at most `(1+ε) K μ` to the weighted
loss, thus `L_m ≤ (1+ε) K n μ`"): the weighted loss of every root path is at most
`(1+ε) K n μ`, `μ = C(q)/g(q)`. -/
theorem count_Lm_le {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {K : ℝ} (hK : I.FactUpperR n K) {ε : ℝ}
    (hε0 : 0 ≤ ε) {i : ℕ} (W : ValidW A)
    (hacc : ∀ p, A.level p < i → W.h p ≤ (1 + ε) * (A.C I p : ℝ)) {q : Q}
    (hq : A.level q = i) (x : A.Node I) :
    ((work i W).tree I).condMeanLoss (A.nodesAt I q) (W.g q) x
      ≤ (1 + ε) * K * n * ((A.C I q : ℝ) / W.g q) := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK.one_le
  have hsp := count_work_spread hn hreach hK hε0 W hacc hq
  have hμ : 0 ≤ (A.C I q : ℝ) / W.g q := div_nonneg (Nat.cast_nonneg _) (W.g_pos q).le
  have hin : (i : ℝ) ≤ n := by exact_mod_cast hq ▸ hn q
  have hc : 0 ≤ (1 + ε) * K * ((A.C I q : ℝ) / W.g q) := by positivity
  calc ((work i W).tree I).condMeanLoss (A.nodesAt I q) (W.g q) x
      ≤ (1 + ε) * K * ((A.C I q : ℝ) / W.g q) * i := hsp.condMeanLoss_le x
    _ ≤ (1 + ε) * K * ((A.C I q : ℝ) / W.g q) * n := mul_le_mul_of_nonneg_left hin hc
    _ = (1 + ε) * K * n * ((A.C I q : ℝ) / W.g q) := by ring

/-- **Paper, proof of Theorem 7.2**: `X = |S(q)|` under the temporary weights has the mean
`μ = C(q)/g(q)` (Lemma 3.3). -/
theorem count_mean_eq {i : ℕ} (W : ValidW A) {q : Q} (hq : A.level q = i) :
    ∫ ξ, (((work i W).tree I).count (A.nodesAt I q) ξ : ℝ) ∂((work i W).tree I).coins
      = (A.C I q : ℝ) / W.g q := by
  have hw : ∀ x ∈ A.nodesAt I q, ((work i W).tree I).w x = W.g q := fun x hx => by
    show (work i W).h x.state = W.g q
    rw [mem_nodesAt.1 hx, work_h_of_eq W hq]
  have hroot : ((work i W).tree I).w ((work i W).tree I).root = 1 := (work i W).init
  rw [((work i W).tree I).integral_count hw, card_nodesAt, hroot, mul_one]

end LNFA

/-! ### The second moment with the constant `B*` -/

namespace WTree

variable {N : Type*} [Fintype N] (T : WTree N)

/-- **Paper, proof of Theorem 7.2** ("expand one factor of `X²` as the sum of target
indicators"): `E X² = ∑_{x ∈ N_q} Pr[x ∈ R] · E[X | x ∈ R]`. -/
theorem integral_count_sq_eq_sum (S : Finset N) :
    ∫ ω, (T.count S ω : ℝ) ^ 2 ∂T.coins
      = ∑ x ∈ S, T.coins.real {ω | T.Retained ω x} * T.condMean S x := by
  classical
  have h1 : ∀ ω, (T.count S ω : ℝ) ^ 2
      = ∑ x ∈ S, Set.indicator {ω | T.Retained ω x} (fun ω => (T.count S ω : ℝ)) ω := by
    intro ω
    have h2 : (T.count S ω : ℝ) ^ 2
        = (∑ x ∈ S, if T.Retained ω x then (1 : ℝ) else 0) * (T.count S ω : ℝ) := by
      rw [← T.count_eq_sum, sq]
    rw [h2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : T.Retained ω x
    · have hmem : ω ∈ {ω | T.Retained ω x} := hx
      rw [ite_eq_left hx, one_mul, Set.indicator_of_mem hmem]
    · have hmem : ω ∉ {ω | T.Retained ω x} := hx
      rw [ite_eq_right hx, zero_mul, Set.indicator_of_notMem hmem]
  simp_rw [h1]
  rw [integral_finsetSum _ fun x _ => Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_indicator MeasurableSet.of_discrete]
  unfold condMean
  rw [mul_div_cancel₀ _ (T.coins_retained_pos x).ne']

/-- **Paper, proof of Theorem 7.2** ("`E X² ≤ μ B* = μ² + μ L_m`"), with `B* = μ + L_m` and
`L_m` the maximum over the target set of the weighted loss of the root path. -/
theorem integral_count_sq_le_bstar {S : Finset N} {hq : ℝ} (hw : ∀ x ∈ S, T.w x = hq)
    (hS : S.Nonempty) :
    ∫ ω, (T.count S ω : ℝ) ^ 2 ∂T.coins
      ≤ (S.card : ℝ) * T.w T.root / hq
        * ((S.card : ℝ) * T.w T.root / hq + S.sup' hS (T.condMeanLoss S hq)) := by
  obtain ⟨x₀, hx₀⟩ := hS
  have hq0 : 0 < hq := hw x₀ hx₀ ▸ T.w_pos x₀
  rw [T.integral_count_sq_eq_sum S]
  have hterm : ∀ x ∈ S, T.coins.real {ω | T.Retained ω x} * T.condMean S x
      ≤ T.w T.root / hq
        * ((S.card : ℝ) * T.w T.root / hq + S.sup' ⟨x₀, hx₀⟩ (T.condMeanLoss S hq)) := by
    intro x hx
    rw [T.coins_retained, hw x hx, T.condMean_eq hw]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (T.w_pos _).le hq0.le)
    exact add_le_add le_rfl (Finset.le_sup' (T.condMeanLoss S hq) hx)
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

/-- **Chebyshev's inequality for one batch, with the variance of one run**:
`Pr[|Ȳ - μ| ≥ t] ≤ Var X / (β t²)`. -/
theorem batchMean_chebyshev_variance {S : Finset N} {hq : ℝ} (hw : ∀ x ∈ S, T.w x = hq)
    {β : ℕ} (hβ : 1 ≤ β) {t : ℝ} (ht : 0 < t) :
    (Measure.pi fun _ : Fin β => T.coins).real
        {ω₀ | t ≤ |T.batchMean S β ω₀ - (S.card : ℝ) * T.w T.root / hq|}
      ≤ variance (fun ω => (T.count S ω : ℝ)) T.coins / (β * t ^ 2) := by
  have hβ0 : (0 : ℝ) < β := Nat.cast_pos.2 (by omega)
  have hcheb := meas_ge_le_variance_div_sq (μ := Measure.pi fun _ : Fin β => T.coins)
    (X := T.batchMean S β) MemLp.of_discrete ht
  rw [T.integral_batchMean hw hβ, T.variance_batchMean, div_div] at hcheb
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal
    (div_nonneg (variance_nonneg _ _) (by positivity)) hcheb

end WTree

namespace LNFA

variable {α Q : Type*} [Finite α] [Finite Q] {A : LNFA α Q} {I : Indep α}

/-- **Paper, proof of Theorem 7.2** ("`E X² ≤ μ B* = μ² + μ L_m`") for `X = |S(q)|` under the
temporary weights of round `i`, `μ = C(q)/g(q)`. -/
theorem count_second_moment_le {i : ℕ} (W : ValidW A) {q : Q} (hq : A.level q = i)
    (hS : (A.nodesAt I q).Nonempty) :
    ∫ ξ, (((work i W).tree I).count (A.nodesAt I q) ξ : ℝ) ^ 2 ∂((work i W).tree I).coins
      ≤ ((A.C I q : ℝ) / W.g q) ^ 2 + (A.C I q : ℝ) / W.g q
        * (A.nodesAt I q).sup' hS (((work i W).tree I).condMeanLoss (A.nodesAt I q) (W.g q))
      := by
  have hw : ∀ x ∈ A.nodesAt I q, ((work i W).tree I).w x = W.g q := fun x hx => by
    show (work i W).h x.state = W.g q
    rw [mem_nodesAt.1 hx, work_h_of_eq W hq]
  have hroot : ((work i W).tree I).w ((work i W).tree I).root = 1 := (work i W).init
  have h := ((work i W).tree I).integral_count_sq_le_bstar hw hS
  rw [card_nodesAt, hroot, mul_one] at h
  refine h.trans (le_of_eq ?_)
  ring

/-- **Paper, proof of Theorem 7.2** ("by subtracting `μ²` we get `Var X ≤ (1+ε) K n μ²`"),
for `X = |S(q)|` under the temporary weights of round `i`.  Only the upper bounds
`h(p) ≤ (1+ε) C(p)` below level `i` are used; `g(q)` need not be accurate at `q`. -/
theorem count_variance_le {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {K : ℝ} (hK : I.FactUpperR n K) {ε : ℝ}
    (hε0 : 0 ≤ ε) {i : ℕ} (W : ValidW A)
    (hacc : ∀ p, A.level p < i → W.h p ≤ (1 + ε) * (A.C I p : ℝ)) {q : Q}
    (hq : A.level q = i) :
    variance (fun ξ => (((work i W).tree I).count (A.nodesAt I q) ξ : ℝ))
        ((work i W).tree I).coins
      ≤ (1 + ε) * K * n * ((A.C I q : ℝ) / W.g q) ^ 2 := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK.one_le
  have hsp := count_work_spread hn hreach hK hε0 W hacc hq
  have hroot : ((work i W).tree I).w ((work i W).tree I).root = 1 := (work i W).init
  have hμ : 0 ≤ (A.C I q : ℝ) / W.g q := div_nonneg (Nat.cast_nonneg _) (W.g_pos q).le
  have hin : (i : ℝ) ≤ n := by exact_mod_cast hq ▸ hn q
  have h := ((work i W).tree I).variance_count_le hsp
  rw [card_nodesAt, hroot, mul_one] at h
  have hc : 0 ≤ (A.C I q : ℝ) / W.g q * ((1 + ε) * K * ((A.C I q : ℝ) / W.g q)) := by
    positivity
  calc variance (fun ξ => (((work i W).tree I).count (A.nodesAt I q) ξ : ℝ))
        ((work i W).tree I).coins
      ≤ (A.C I q : ℝ) / W.g q * ((1 + ε) * K * ((A.C I q : ℝ) / W.g q) * i) := h
    _ = (A.C I q : ℝ) / W.g q * ((1 + ε) * K * ((A.C I q : ℝ) / W.g q)) * i := by ring
    _ ≤ (A.C I q : ℝ) / W.g q * ((1 + ε) * K * ((A.C I q : ℝ) / W.g q)) * n :=
        mul_le_mul_of_nonneg_left hin hc
    _ = (1 + ε) * K * n * ((A.C I q : ℝ) / W.g q) ^ 2 := by ring

/-- **Paper, proof of Theorem 7.2** (Chebyshev's inequality for a batch mean `Ȳ` of `β`
independent copies of `X`): `Pr[|Ȳ - μ| ≥ ε μ] ≤ Var X / (β ε² μ²) ≤ 1/8`, where
`μ = C(q)/g(q)` and `β ≥ 8(1+ε)Kn/ε²`. -/
theorem count_batch_chebyshev {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {K : ℝ} (hK : I.FactUpperR n K) {ε : ℝ}
    (hε0 : 0 < ε) {β : ℕ} (hβ1 : 1 ≤ β) (hβ : 8 * (1 + ε) * K * n / ε ^ 2 ≤ β) {i : ℕ}
    (W : ValidW A) (hacc : ∀ p, A.level p < i → W.h p ≤ (1 + ε) * (A.C I p : ℝ)) {q : Q}
    (hq : A.level q = i) :
    (Measure.pi fun _ : Fin β => ((work i W).tree I).coins).real
        {ω₀ | ε * ((A.C I q : ℝ) / W.g q)
          ≤ |((work i W).tree I).batchMean (A.nodesAt I q) β ω₀ - (A.C I q : ℝ) / W.g q|}
      ≤ variance (fun ξ => (((work i W).tree I).count (A.nodesAt I q) ξ : ℝ))
          ((work i W).tree I).coins / (β * ε ^ 2 * ((A.C I q : ℝ) / W.g q) ^ 2)
    ∧ variance (fun ξ => (((work i W).tree I).count (A.nodesAt I q) ξ : ℝ))
          ((work i W).tree I).coins / (β * ε ^ 2 * ((A.C I q : ℝ) / W.g q) ^ 2) ≤ 1 / 8 := by
  have hw : ∀ x ∈ A.nodesAt I q, ((work i W).tree I).w x = W.g q := fun x hx => by
    show (work i W).h x.state = W.g q
    rw [mem_nodesAt.1 hx, work_h_of_eq W hq]
  have hroot : ((work i W).tree I).w ((work i W).tree I).root = 1 := (work i W).init
  have hCq : (0 : ℝ) < A.C I q := by exact_mod_cast C_pos_of_nonempty (hreach q)
  have hμ : 0 < (A.C I q : ℝ) / W.g q := div_pos hCq (W.g_pos q)
  have hβ0 : (0 : ℝ) < β := Nat.cast_pos.2 (by omega)
  have hε2 : 0 < ε ^ 2 := by positivity
  constructor
  · have h := ((work i W).tree I).batchMean_chebyshev_variance hw hβ1 (mul_pos hε0 hμ)
    rw [card_nodesAt, hroot, mul_one] at h
    refine h.trans (le_of_eq ?_)
    congr 1
    ring
  · have hV := count_variance_le hn hreach hK hε0.le W hacc hq
    have h8 : 8 * (1 + ε) * K * n ≤ β * ε ^ 2 := (div_le_iff₀ hε2).1 hβ
    rw [div_le_iff₀ (by positivity)]
    have hμ2 : 0 ≤ ((A.C I q : ℝ) / W.g q) ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right h8 hμ2]

omit [Finite α] in
/-- **Paper, proof of Theorem 7.2** ("`(7/16)^{γ/2} ≤ δ/|Q|`"), for
`γ ≥ 2 ln(|Q|/δ)/ln(16/7)`. -/
theorem count_gamma_rpow_le {δ : ℝ} (hδ0 : 0 < δ) {γ : ℕ}
    (hγ : 2 * Real.log (Nat.card Q / δ) / Real.log (16 / 7) ≤ γ) (A : LNFA α Q) :
    (7 / 16 : ℝ) ^ ((γ : ℝ) / 2) ≤ δ / Nat.card Q := by
  have hQpos : (0 : ℝ) < Nat.card Q := by
    have : Nonempty Q := ⟨A.init⟩
    exact_mod_cast Nat.card_pos
  rw [← sqrt_pow_eq_rpow_half (by norm_num), le_div_iff₀ hQpos, mul_comm]
  exact mul_sqrt_pow_le_of_log_le hδ0 hγ

/-- **Paper, proof of Theorem 7.2** ("with probability at most `(7/16)^{γ/2}` the median of
the `γ` batches is outside `[μ - εμ, μ + εμ]`; multiplying by `g(q)` gives an estimate within
`(1 ± ε) C(q)`, and taking its maximum with `g(q)` preserves this accuracy"): one round with
fixed weights that are `ε`-accurate below level `i ≥ 1` makes the weight of a state `q` of
level `i` inaccurate with probability at most `(7/16)^{γ/2}`. -/
theorem count_round_accurate {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {K : ℝ} (hK : I.FactUpperR n K) {ε : ℝ}
    (hε0 : 0 < ε) {β : ℕ} (hβ1 : 1 ≤ β) (hβ : 8 * (1 + ε) * K * n / ε ^ 2 ≤ β) (γ : ℕ)
    {i : ℕ} (hi : 1 ≤ i) (W : ValidW A) (hacc : ∀ p, A.level p < i → AccAt I ε W p) {q : Q}
    (hq : A.level q = i) :
    (roundLaw (A.Gmodel I) γ β i W).real {runs | ¬ AccAt I ε (update i W runs) q}
      ≤ (7 / 16 : ℝ) ^ ((γ : ℝ) / 2) := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK.one_le
  rw [← sqrt_pow_eq_rpow_half (by norm_num)]
  exact round_accurate hn hreach hε0 (factBound_floor_of_factUpperR hn hK) hβ1
    (beta_floor_of_le hε0 hK0 hβ) γ hi W hacc hq

/-- **Paper, proof of Theorem 7.2** ("applying a union bound over `q ∈ Q^i` gives
`Pr[E_{i-1} ∩ E_i^c] ≤ |Q^i| δ / |Q|`"), where `E_i` is the event that the weights are
accurate up to level `i`.  The event is read off the state after round `i + 1`, which has not
changed the levels up to `i`. -/
theorem count_first_failure_le {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {K : ℝ} (hK : I.FactUpperR n K) {ε : ℝ}
    (hε0 : 0 < ε) {δ : ℝ} (hδ0 : 0 < δ) {β γ : ℕ} (hβ1 : 1 ≤ β)
    (hβ : 8 * (1 + ε) * K * n / ε ^ 2 ≤ β)
    (hγ : 2 * Real.log (Nat.card Q / δ) / Real.log (16 / 7) ≤ γ) (i : ℕ) :
    (counterLaw (A.Gmodel I) γ β (i + 1)).real
        {s | AccUpTo I ε i s.weights ∧ ¬ AccUpTo I ε (i + 1) s.weights}
      ≤ ({q : Q | A.level q = i + 1}.ncard : ℝ) * (δ / Nat.card Q) := by
  classical
  have hK0 : 0 ≤ K := zero_le_one.trans hK.one_le
  have hKn := factBound_floor_of_factUpperR hn hK
  have hβ' := beta_floor_of_le hε0 hK0 hβ
  have hQpos : (0 : ℝ) < Nat.card Q := by
    have : Nonempty Q := ⟨A.init⟩
    exact_mod_cast Nat.card_pos
  have hsq : Real.sqrt (7 / 16) ^ γ ≤ δ / Nat.card Q := by
    rw [le_div_iff₀ hQpos, mul_comm]
    exact mul_sqrt_pow_le_of_log_le hδ0 hγ
  have hpt : ∀ s : CState A,
      (roundLaw (A.Gmodel I) γ β (i + 1) s.weights).map (stepState (i + 1) s)
          {s' | AccUpTo I ε i s'.weights ∧ ¬ AccUpTo I ε (i + 1) s'.weights}
        ≤ ({q : Q | A.level q = i + 1}.ncard : ℝ≥0∞)
          * ENNReal.ofReal (Real.sqrt (7 / 16) ^ γ) := by
    intro s
    rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    by_cases hs : AccUpTo I ε i s.weights
    · refine (measure_mono ?_).trans
        (round_bad_le hn hreach hε0 hKn hβ1 hβ' γ i s.weights hs)
      intro runs hruns
      exact hruns.2
    · have hempty : stepState (γ := γ) (β := β) (i + 1) s ⁻¹'
          {s' | AccUpTo I ε i s'.weights ∧ ¬ AccUpTo I ε (i + 1) s'.weights} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun runs hruns => hs fun q hq => ?_
        exact (accAt_update_iff s.weights runs hq).1 (hruns.1 q hq)
      rw [hempty, measure_empty]
      exact zero_le
  have hmeas : counterLaw (A.Gmodel I) γ β (i + 1)
        {s | AccUpTo I ε i s.weights ∧ ¬ AccUpTo I ε (i + 1) s.weights}
      ≤ ({q : Q | A.level q = i + 1}.ncard : ℝ≥0∞)
        * ENNReal.ofReal (Real.sqrt (7 / 16) ^ γ) := by
    rw [counterLaw_succ,
      Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable]
    refine (lintegral_mono hpt).trans (le_of_eq ?_)
    rw [lintegral_const, measure_univ, mul_one]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hmeas.trans ?_)
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hsq)

omit [Finite α] in
/-- The levels `1, …, n` hold at most `|Q|` states. -/
lemma sum_levels_ncard_le (A : LNFA α Q) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, {q : Q | A.level q = i}.ncard ≤ Nat.card Q := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  have hset : ∀ i, {q : Q | A.level q = i}
      = ↑(Finset.univ.filter fun q : Q => A.level q = i) := by
    intro i
    ext q
    simp
  simp_rw [hset, Set.ncard_coe_finset]
  have hfib := Finset.card_eq_sum_card_fiberwise (f := A.level)
    (s := Finset.univ.filter fun q : Q => A.level q ∈ Finset.Icc 1 n) (t := Finset.Icc 1 n)
    (fun q hq => Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hq)).2)
  have hfil : ∀ i ∈ Finset.Icc 1 n,
      ((Finset.univ.filter fun q : Q => A.level q ∈ Finset.Icc 1 n).filter
        fun q => A.level q = i).card = (Finset.univ.filter fun q : Q => A.level q = i).card := by
    intro i hi
    congr 1
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hi, h⟩⟩
  rw [Finset.sum_congr rfl hfil] at hfib
  rw [← hfib, Nat.card_eq_fintype_card, ← Finset.card_univ]
  exact Finset.card_le_card (Finset.filter_subset _ _)

omit [Finite α] in
/-- **Paper, proof of Theorem 7.2** ("summing these first-failure probabilities over the
levels gives at most `δ`"): `∑_{i=1}^{n} |Q^i| δ / |Q| ≤ δ`. -/
theorem count_sum_first_failures_le (A : LNFA α Q) (n : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) :
    ∑ i ∈ Finset.Icc 1 n, ({q : Q | A.level q = i}.ncard : ℝ) * (δ / Nat.card Q) ≤ δ := by
  have hQpos : (0 : ℝ) < Nat.card Q := by
    have : Nonempty Q := ⟨A.init⟩
    exact_mod_cast Nat.card_pos
  have h : (∑ i ∈ Finset.Icc 1 n, ({q : Q | A.level q = i}.ncard : ℝ)) ≤ Nat.card Q := by
    exact_mod_cast sum_levels_ncard_le A n
  rw [← Finset.sum_mul]
  calc (∑ i ∈ Finset.Icc 1 n, ({q : Q | A.level q = i}.ncard : ℝ)) * (δ / Nat.card Q)
      ≤ (Nat.card Q : ℝ) * (δ / Nat.card Q) :=
        mul_le_mul_of_nonneg_right h (div_nonneg hδ0 hQpos.le)
    _ = δ := mul_div_cancel₀ _ hQpos.ne'

end LNFA

/-! ## Lemma A.19 (majority) and Lemma A.20 (median) -/

open Classical Finset in
/-- **Paper, Lemma A.19 (majority)**, as stated: among `κ` independent trials, each successful
with probability at least `1 - p` where `p < 1/2`, at least half fail with probability at most
`(4p(1-p))^{κ/2}`.  The trials live on arbitrary probability spaces `P i` with success events
`Good i`; independence is the product measure.  (`0 ≤ p` is not assumed: it follows from the
hypothesis when `κ ≥ 1`.) -/
theorem majority_lemma {κ : ℕ} {Ω : Fin κ → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)] {Good : ∀ i, Set (Ω i)}
    (hGood : ∀ i, MeasurableSet (Good i)) {p : ℝ} (hp : p < 1 / 2)
    (hsucc : ∀ i, 1 - p ≤ (P i).real (Good i)) :
    (Measure.pi P).real {ω | κ ≤ 2 * #{i | ω i ∉ Good i}}
      ≤ (4 * p * (1 - p)) ^ ((κ : ℝ) / 2) := by
  rcases Nat.eq_zero_or_pos κ with hκ | hκ
  · subst hκ
    rw [Nat.cast_zero, zero_div, Real.rpow_zero]
    exact measureReal_le_one
  · have hp0 : 0 ≤ p := by
      have h1 := hsucc ⟨0, hκ⟩
      have h2 : (P ⟨0, hκ⟩).real (Good ⟨0, hκ⟩) ≤ 1 := measureReal_le_one
      linarith
    have hfail : ∀ i, (P i).real (Good i)ᶜ ≤ p := by
      intro i
      rw [probReal_compl_eq_one_sub (hGood i)]
      linarith [hsucc i]
    exact majority_fail_indep_rpow P hGood hp0 hp.le hfail

open Classical Finset in
/-- **Paper, Lemma A.20 (median)**, for the median that Algorithm 3 uses: if more than half of
the `γ` values lie in `[lo, hi]`, so does the lower median `med`.  (The statement for every
median is `median_mem_of_majority`.) -/
theorem med_mem_of_majority {γ : ℕ} (f : Fin γ → ℝ) {lo hi : ℝ}
    (hmaj : γ < 2 * #{b | lo ≤ f b ∧ f b ≤ hi}) : lo ≤ LNFA.med f ∧ LNFA.med f ≤ hi :=
  median_mem_of_majority (by rwa [Fintype.card_fin]) (LNFA.isMedian_med f)

namespace LNFA

variable {α Q : Type*} [Finite α] [Finite Q] {A : LNFA α Q} {I : Indep α}

/-! ## Corollary A.21 (accuracy and expected cost) -/

omit [Finite α] in
/-- An automaton with a transition has at least two states, and its levels are not all `0`. -/
lemma one_le_of_trans {n : ℕ} (hn : ∀ q, A.level q ≤ n) (τ : A.Trans) :
    1 ≤ n ∧ 2 ≤ Nat.card Q := by
  have hlev := A.level_δ τ.2
  refine ⟨by have := hn τ.1.2.2; omega, ?_⟩
  have hne : τ.1.1 ≠ τ.1.2.2 := by
    intro h
    rw [← h] at hlev
    omega
  have : Nontrivial Q := ⟨⟨_, _, hne⟩⟩
  exact Finite.one_lt_card_iff_nontrivial.2 this

namespace CountSpec

omit [Finite α] [Finite Q] in
/-- `β = ⌈8(1+ε)Kn/ε²⌉ ≤ 17 K n / ε²` for `0 < ε < 1`, a real `K ≥ 1` and `n ≥ 1`. -/
lemma β_le {ε K : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hK : 1 ≤ K) {n : ℕ} (hn : 1 ≤ n) :
    (β ε K n : ℝ) ≤ 17 * (K * n) / ε ^ 2 := by
  have hK0 : 0 < K := by linarith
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
  have e : 17 * (K * n) / ε ^ 2 = 16 * (K * n) / ε ^ 2 + (K * n) / ε ^ 2 := by ring
  unfold β
  linarith

omit [Finite α] [Finite Q] in
/-- `γ = ⌈2 ln(|Q|/δ)/ln(16/7)⌉ ≤ 5 ln(|Q|/δ)` when `|Q|/δ ≥ 2`. -/
lemma γ_le {δ : ℝ} (hQδ : 2 ≤ (Nat.card Q : ℝ) / δ) :
    (γ Q δ : ℝ) ≤ 5 * Real.log (Nat.card Q / δ) := by
  have hl2 := two_thirds_le_log_two
  have hL : Real.log 2 ≤ Real.log ((Nat.card Q : ℝ) / δ) :=
    Real.log_le_log (by norm_num) hQδ
  have h167 : Real.log 2 ≤ Real.log (16 / 7) := Real.log_le_log (by norm_num) (by norm_num)
  have hγ0 : 0 ≤ 2 * Real.log ((Nat.card Q : ℝ) / δ) / Real.log (16 / 7) :=
    div_nonneg (by linarith) (by linarith)
  have hc := (Nat.ceil_lt_add_one hγ0).le
  have h2 : 2 * Real.log ((Nat.card Q : ℝ) / δ) / Real.log (16 / 7)
      ≤ 3 * Real.log ((Nat.card Q : ℝ) / δ) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  unfold γ
  linarith

end CountSpec

open Classical in
/-- **Paper, Corollary A.21 (accuracy and expected cost)**, first two claims.  Under the
hypotheses of Theorem 7.2, `Count` returns `h(q_F) ∈ (1 ± ε) |𝒯(q_F)|` with probability at
least `1 - δ`, and for its number `Z` of membership queries and the event `E` that `h` is
`ε`-accurate, `E[Z 1_E] ≤ α n |T| / (1 - ε)`, `α = β γ`.  The second claim holds for all `β`,
`γ` and needs only `ε < 1`. -/
theorem count_corollary {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {K : ℝ} (hK : I.FactUpperR n K) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) {δ : ℝ} (hδ0 : 0 < δ) (_hδ1 : δ < 1) {β γ : ℕ}
    (_hβ1 : 1 ≤ β) (_hγ1 : 1 ≤ γ) (hβ : 8 * (1 + ε) * K * n / ε ^ 2 ≤ β)
    (hγ : 2 * Real.log (Nat.card Q / δ) / Real.log (16 / 7) ≤ γ) (qF : Q) :
    1 - δ ≤ (A.algCounterLaw I n γ β).real
        {s | (1 - ε) * ((A.traces I qF).ncard : ℝ) ≤ s.weights.h qF
          ∧ s.weights.h qF ≤ (1 + ε) * ((A.traces I qF).ncard : ℝ)}
      ∧ ∫ s, (s.cost : ℝ) * (if Accurate I ε s.weights then 1 else 0)
          ∂(A.algCounterLaw I n γ β)
        ≤ (β * γ : ℝ) * n * Fintype.card A.Trans / (1 - ε) := by
  refine ⟨count_estimate hn hreach hK hε0 hδ0 hβ hγ qF, ?_⟩
  refine (alg_counter_cost (I := I) hn hε1 γ β).trans (le_of_eq ?_)
  congr 1
  ring

open Classical in
/-- **Paper, Corollary A.21**, the `O(·)` claim: when `β` and `γ` are the ceilings of the
bounds in Theorem 7.2,
`E[Z 1_E] ≤ 85 · K n² |T| ln(|Q|/δ) / (ε² (1 - ε))`.
No side condition is needed beyond `0 < ε < 1` and `0 < δ < 1`: an automaton with a
transition has `n ≥ 1` and `|Q| ≥ 2`, and without transitions both sides are `0`. -/
theorem count_cost_bigO {n : ℕ} (hn : ∀ q, A.level q ≤ n) {K : ℝ} (hK : I.FactUpperR n K)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∫ s, (s.cost : ℝ) * (if Accurate I ε s.weights then 1 else 0)
        ∂(A.algCounterLaw I n (CountSpec.γ Q δ) (CountSpec.β ε K n))
      ≤ 85 * K * n ^ 2 * Fintype.card A.Trans * Real.log (Nat.card Q / δ)
        / (ε ^ 2 * (1 - ε)) := by
  have hK1 := hK.one_le
  have hK0 : 0 < K := by linarith
  have h1ε : 0 < 1 - ε := by linarith
  have hε2 : 0 < ε ^ 2 := by positivity
  refine (alg_counter_cost (I := I) hn hε1 (CountSpec.γ Q δ) (CountSpec.β ε K n)).trans ?_
  rcases Nat.eq_zero_or_pos (Fintype.card A.Trans) with hT | hT
  · rw [hT]
    simp
  · obtain ⟨τ⟩ := Fintype.card_pos_iff.1 hT
    obtain ⟨hn1, hQ2⟩ := one_le_of_trans hn τ
    have hQ2' : (2 : ℝ) ≤ Nat.card Q := by exact_mod_cast hQ2
    have hQδ : 2 ≤ (Nat.card Q : ℝ) / δ := by
      rw [le_div_iff₀ hδ0]
      nlinarith
    have hβ := CountSpec.β_le hε0 hε1 hK1 hn1
    have hγ := CountSpec.γ_le hQδ
    have hL0 : 0 ≤ Real.log ((Nat.card Q : ℝ) / δ) := Real.log_nonneg (by linarith)
    have hprod : (CountSpec.γ Q δ : ℝ) * (CountSpec.β ε K n : ℝ)
        ≤ 5 * Real.log (Nat.card Q / δ) * (17 * (K * n) / ε ^ 2) :=
      mul_le_mul hγ hβ (Nat.cast_nonneg _) (by linarith)
    have hc : (0 : ℝ) ≤ n * Fintype.card A.Trans / (1 - ε) :=
      div_nonneg (by positivity) h1ε.le
    calc ((CountSpec.γ Q δ : ℝ) * (CountSpec.β ε K n : ℝ) * n * Fintype.card A.Trans)
          / (1 - ε)
        = (CountSpec.γ Q δ : ℝ) * (CountSpec.β ε K n : ℝ)
            * (n * Fintype.card A.Trans / (1 - ε)) := by ring
      _ ≤ 5 * Real.log (Nat.card Q / δ) * (17 * (K * n) / ε ^ 2)
            * (n * Fintype.card A.Trans / (1 - ε)) := mul_le_mul_of_nonneg_right hprod hc
      _ = 85 * K * n ^ 2 * Fintype.card A.Trans * Real.log (Nat.card Q / δ)
            / (ε ^ 2 * (1 - ε)) := by
          rw [← div_div]
          ring

/-! ## Section 7.2 and Lemma A.22 (budgeted run) -/

namespace CountSpec

omit [Finite α] [Finite Q] in
/-- The ceiling `γ₀` satisfies the hypothesis of Theorem 7.2 for `δ = 1/8`. -/
lemma le_γ₀ (Q : Type*) :
    2 * Real.log (8 * Nat.card Q) / Real.log (16 / 7) ≤ (γ₀ Q : ℝ) := Nat.le_ceil _

/-- The budget is `8` times the bound `β γ₀ n |T| / (1 - ε)` on the restricted expected
number of queries. -/
lemma b_eq (A : LNFA α Q) (ε K : ℝ) (n : ℕ) :
    b A ε K n
      = 8 * (((γ₀ Q : ℝ) * (β ε K n : ℝ) * n * Fintype.card A.Trans) / (1 - ε)) := by
  unfold b
  ring

lemma b_nonneg (A : LNFA α Q) {ε : ℝ} (hε1 : ε < 1) (K : ℝ) (n : ℕ) : 0 ≤ b A ε K n := by
  have h1ε : 0 < 1 - ε := by linarith
  unfold b
  exact div_nonneg (by positivity) h1ε.le

omit [Finite α] [Finite Q] in
/-- **Paper, Algorithm 4, line 5** ("parameters `β`, `γ₀`, `b` of Lemma A.22 with
`ε = 1/2`"): for `ε = 1/2` the parameter `β` of Lemma A.22 is `⌈48 K n⌉`, the parameter
`Alg4.βR` of Algorithm 4. -/
lemma β_half_eq_alg4 (K : ℝ) (n : ℕ) : β (1 / 2) K n = Alg4.βR K n := by
  unfold β Alg4.βR
  congr 1
  ring

/-- **Paper, Algorithm 4, line 5**: for `ε = 1/2` the budget of Lemma A.22 is
`16 β γ₀ n |T|`, the budget `Alg4.bR` of Algorithm 4. -/
lemma b_half_eq_alg4 (A : LNFA α Q) (K : ℝ) (n : ℕ) : b A (1 / 2) K n = Alg4.bR A K n := by
  unfold b Alg4.bR
  rw [β_half_eq_alg4, γ₀_eq_alg4]
  ring

end CountSpec

open Classical in
/-- **Markov's inequality for the restricted cost** (proof of Lemma A.22): if the budget is at
least `8` times the bound `γ β n |T| / (1 - ε)` on `E[Z 1_E]`, then
`Pr[E and Z > b] ≤ 1/8`. -/
theorem count_markov {n : ℕ} (hn : ∀ q, A.level q ≤ n) {ε : ℝ} (hε1 : ε < 1) (γ β : ℕ)
    {b : ℝ} (hb : 8 * ((γ * β * n * Fintype.card A.Trans : ℝ) / (1 - ε)) ≤ b) :
    (A.algCounterLaw I n γ β).real {s | Accurate I ε s.weights ∧ b < (s.cost : ℝ)}
      ≤ 1 / 8 := by
  have hε : 0 < 1 - ε := by linarith
  have hBd0 : 0 ≤ (γ * β * n * Fintype.card A.Trans : ℝ) / (1 - ε) :=
    div_nonneg (by positivity) hε.le
  have hb0 : 0 ≤ b := by linarith
  have hf0 : ∀ s : CState A,
      0 ≤ (s.cost : ℝ) * (if Accurate I ε s.weights then 1 else 0) := by
    intro s
    refine mul_nonneg (Nat.cast_nonneg _) ?_
    split_ifs <;> norm_num
  have hint : Integrable
      (fun s : CState A => (s.cost : ℝ) * (if Accurate I ε s.weights then 1 else 0))
      (A.algCounterLaw I n γ β) := by
    rw [algCounterLaw_eq hn]
    exact counter_cost_integrable hn hε1 γ β
  have hE : ∫ s, (s.cost : ℝ) * (if Accurate I ε s.weights then 1 else 0)
      ∂(A.algCounterLaw I n γ β) ≤ (γ * β * n * Fintype.card A.Trans : ℝ) / (1 - ε) :=
    alg_counter_cost hn hε1 γ β
  have ht : 0 < max b 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hsub : {s : CState A | Accurate I ε s.weights ∧ b < (s.cost : ℝ)}
      ⊆ {s | max b 1 ≤ (s.cost : ℝ) * (if Accurate I ε s.weights then 1 else 0)} := by
    rintro s ⟨hacc, hc⟩
    show max b 1 ≤ (s.cost : ℝ) * (if Accurate I ε s.weights then 1 else 0)
    rw [ite_eq_left hacc, mul_one]
    refine max_le hc.le ?_
    have hpos : (0 : ℝ) < s.cost := lt_of_le_of_lt hb0 hc
    have hpos' : 0 < s.cost := by exact_mod_cast hpos
    exact_mod_cast hpos'
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hf0) hint
    (max b 1)
  have h8 : 8 * ((γ * β * n * Fintype.card A.Trans : ℝ) / (1 - ε)) ≤ max b 1 :=
    hb.trans (le_max_left _ _)
  have hP : (A.algCounterLaw I n γ β).real
      {s | max b 1 ≤ (s.cost : ℝ) * (if Accurate I ε s.weights then 1 else 0)} ≤ 1 / 8 := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith [mul_pos ht (sub_pos.2 hcon)]
  exact (measureReal_mono hsub).trans hP

open Classical in
/-- **Paper, Section 7.2, first paragraph.**  For `β = ⌈8(1+ε)Kn/ε²⌉`,
`γ₀ = ⌈2 ln(8|Q|)/ln(16/7)⌉` and the budget `b = 8 β γ₀ n |T| / (1 - ε)`, with `Z` the number
of queries of the unbudgeted run and `E` the event that its weights are `ε`-accurate:

1. `E[Z 1_E] ≤ β γ₀ n |T| / (1 - ε)` (a restricted expectation);
2. `Pr[E and Z > b] ≤ 1/8` (Markov's inequality);
3. the probability of inaccuracy is at most `1/8`;
4. with probability at least `3/4` the run is accurate and makes at most `b` queries. -/
theorem count_budget_paragraph {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {K : ℝ} (hK : I.FactUpperR n K) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∫ s, (s.cost : ℝ) * (if Accurate I ε s.weights then 1 else 0)
          ∂(A.algCounterLaw I n (CountSpec.γ₀ Q) (CountSpec.β ε K n))
        ≤ (CountSpec.β ε K n : ℝ) * CountSpec.γ₀ Q * n * Fintype.card A.Trans / (1 - ε)
      ∧ (A.algCounterLaw I n (CountSpec.γ₀ Q) (CountSpec.β ε K n)).real
          {s | Accurate I ε s.weights ∧ CountSpec.b A ε K n < (s.cost : ℝ)} ≤ 1 / 8
      ∧ (A.algCounterLaw I n (CountSpec.γ₀ Q) (CountSpec.β ε K n)).real
          {s | ¬ Accurate I ε s.weights} ≤ 1 / 8
      ∧ 3 / 4 ≤ (A.algCounterLaw I n (CountSpec.γ₀ Q) (CountSpec.β ε K n)).real
          {s | Accurate I ε s.weights ∧ (s.cost : ℝ) ≤ CountSpec.b A ε K n} := by
  have h1 : ∫ s, (s.cost : ℝ) * (if Accurate I ε s.weights then 1 else 0)
        ∂(A.algCounterLaw I n (CountSpec.γ₀ Q) (CountSpec.β ε K n))
      ≤ (CountSpec.β ε K n : ℝ) * CountSpec.γ₀ Q * n * Fintype.card A.Trans / (1 - ε) := by
    refine (alg_counter_cost (I := I) hn hε1 (CountSpec.γ₀ Q) (CountSpec.β ε K n)).trans
      (le_of_eq ?_)
    congr 1
    ring
  have h2 := count_markov (I := I) hn hε1 (CountSpec.γ₀ Q) (CountSpec.β ε K n)
    (CountSpec.b_eq A ε K n).ge
  have h3 : (A.algCounterLaw I n (CountSpec.γ₀ Q) (CountSpec.β ε K n)).real
      {s | ¬ Accurate I ε s.weights} ≤ 1 / 8 := by
    refine count_accurate_fail_le hn hreach hK hε0 (by norm_num) (CountSpec.le_β ε K n) ?_
    have h8 : (Nat.card Q : ℝ) / (1 / 8) = 8 * Nat.card Q := by ring
    rw [h8]
    exact CountSpec.le_γ₀ Q
  refine ⟨h1, h2, h3, ?_⟩
  have hcover : (A.algCounterLaw I n (CountSpec.γ₀ Q) (CountSpec.β ε K n)).real Set.univ
      ≤ (A.algCounterLaw I n (CountSpec.γ₀ Q) (CountSpec.β ε K n)).real
          {s | Accurate I ε s.weights ∧ (s.cost : ℝ) ≤ CountSpec.b A ε K n}
        + ((A.algCounterLaw I n (CountSpec.γ₀ Q) (CountSpec.β ε K n)).real
            {s | ¬ Accurate I ε s.weights}
          + (A.algCounterLaw I n (CountSpec.γ₀ Q) (CountSpec.β ε K n)).real
            {s | Accurate I ε s.weights ∧ CountSpec.b A ε K n < (s.cost : ℝ)}) := by
    refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
      (add_le_add le_rfl (measureReal_union_le _ _)))
    intro s _
    by_cases hacc : Accurate I ε s.weights
    · rcases le_or_gt (s.cost : ℝ) (CountSpec.b A ε K n) with hc | hc
      · exact Or.inl ⟨hacc, hc⟩
      · exact Or.inr (Or.inr ⟨hacc, hc⟩)
    · exact Or.inr (Or.inl hacc)
  rw [probReal_univ] at hcover
  linarith

/-- **Paper, Lemma A.22 (budgeted run)**, as stated.  Run `Count` with
`β = ⌈8(1+ε)Kn/ε²⌉` and `γ₀ = ⌈2 ln(8|Q|)/ln(16/7)⌉`, and stop with output `⊥` before any
query that would exceed the budget of `b = 8 β γ₀ n |T| / (1 - ε)` queries
(`queryStoppedCounterLaw`, fresh coins; a pair (output, number of queries asked)).  The run
returns `ε`-accurate weights with probability at least `3/4`, and it asks at most `b` queries
almost surely. -/
theorem count_budgeted_run {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {K : ℝ} (hK : I.FactUpperR n K) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) {pairs : ℕ → List (A.Trans × WordsLE α n)}
    (hp : ∀ i, A.LevelOrderedUpTo i (pairs i)) :
    3 / 4 ≤ (A.queryStoppedCounterLaw I n pairs (CountSpec.γ₀ Q) (CountSpec.β ε K n)
          ⌊CountSpec.b A ε K n⌋₊).real {t | ∃ W, t.1 = some W ∧ Accurate I ε W}
      ∧ ∀ᵐ t ∂(A.queryStoppedCounterLaw I n pairs (CountSpec.γ₀ Q) (CountSpec.β ε K n)
          ⌊CountSpec.b A ε K n⌋₊), (t.2 : ℝ) ≤ CountSpec.b A ε K n := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK.one_le
  exact ⟨queryStopped_counter_accurate hn hreach hε0 hε1 (factBound_floor_of_factUpperR hn hK)
      (beta_floor_of_le hε0 hK0 (CountSpec.le_β ε K n)) (CountSpec.le_γ₀ Q)
      (CountSpec.b_eq A ε K n).ge hp,
    queryStoppedCounterLaw_queries_le hn hp _ _ (CountSpec.b_nonneg A hε1 K n)⟩

/-- **Paper, Section 7.2, second paragraph, failure form.**  Take coordinatewise medians of
`κ = ⌈7 ln(1/δ₁)⌉` independent budgeted runs (a run that was stopped contributes `0`) and apply
the monotonicity correction of Lemma A.23.  Except with probability `δ₁`, **every** choice
`h₀` of the medians gives (valid and) simultaneously `ε`-accurate weights `monoW h₀`, and the
runs have asked at most `κ b` membership queries in total. -/
theorem count_fpras_fail_le {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {K : ℝ} (hK : I.FactUpperR n K) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) {δ₁ : ℝ} (hδ0 : 0 < δ₁)
    {pairs : ℕ → List (A.Trans × WordsLE α n)} (hp : ∀ i, A.LevelOrderedUpTo i (pairs i)) :
    (Measure.pi fun _ : Fin (CountSpec.κ δ₁) =>
        A.queryStoppedCounterLaw I n pairs (CountSpec.γ₀ Q) (CountSpec.β ε K n)
          ⌊CountSpec.b A ε K n⌋₊).real
      {t | ¬ ((∀ h₀ : Q → ℝ,
          (∀ q, IsMedian (fun i => outVal ((t i).1.map ValidW.h) q) (h₀ q)) →
            Accurate I ε (monoW h₀ : ValidW A))
        ∧ ∑ i, ((t i).2 : ℝ) ≤ CountSpec.κ δ₁ * CountSpec.b A ε K n)} ≤ δ₁ := by
  have hb0 := CountSpec.b_nonneg A hε1 K n
  have hacc := (count_budgeted_run hn hreach hK hε0 hε1 hp).1
  have hmeasG : MeasurableSet
      {t : Option (ValidW A) × ℕ | ∃ W, t.1 = some W ∧ Accurate I ε W} :=
    measurable_fst
      (MeasurableSet.of_discrete (s := {o : Option (ValidW A) | ∃ W, o = some W ∧ Accurate I ε W}))
  have hfail : (A.queryStoppedCounterLaw I n pairs (CountSpec.γ₀ Q) (CountSpec.β ε K n)
        ⌊CountSpec.b A ε K n⌋₊).real
      {t | ¬ ∃ N', t.1.map ValidW.h = some N' ∧ A.AccVec I ε N'} ≤ 1 / 4 := by
    have hsub : {t : Option (ValidW A) × ℕ |
          ¬ ∃ N', t.1.map ValidW.h = some N' ∧ A.AccVec I ε N'}
        ⊆ {t | ∃ W, t.1 = some W ∧ Accurate I ε W}ᶜ := by
      rintro t ht ⟨W, hW, hW'⟩
      refine ht ⟨W.h, ?_, hW'⟩
      rw [hW]
      rfl
    have h1 := measureReal_mono (μ := A.queryStoppedCounterLaw I n pairs (CountSpec.γ₀ Q)
      (CountSpec.β ε K n) ⌊CountSpec.b A ε K n⌋₊) hsub
    rw [probReal_compl_eq_one_sub hmeasG] at h1
    linarith
  have h := pre_general_fail_le (A := A) (I := I)
    (A.queryStoppedCounterLaw I n pairs (CountSpec.γ₀ Q) (CountSpec.β ε K n)
      ⌊CountSpec.b A ε K n⌋₊)
    (fun t => t.1.map ValidW.h)
    (fun q => (Measurable.of_discrete
      (f := fun o : Option (ValidW A) => outVal (o.map ValidW.h) q)).comp measurable_fst)
    hreach hε0.le (p := 1 / 4) (by norm_num) (by norm_num) hfail (CountSpec.κ δ₁)
  have h34 : (4 * (1 / 4) * (1 - 1 / 4) : ℝ) = 3 / 4 := by norm_num
  rw [h34] at h
  have h1 := h.trans (sqrt_three_quarters_pow_le hδ0 (Nat.le_ceil _))
  have hae := queryStopped_runs_queries_le_ae (I := I) hn hp (CountSpec.γ₀ Q)
    (CountSpec.β ε K n) hb0 (CountSpec.κ δ₁)
  exact measureReal_not_and_le _ _ _ h1 hae

/-- **Paper, Section 7.2, second paragraph** ("yielding valid, simultaneously `ε`-accurate
weights with probability at least `1 - δ₁`"): the success form of `count_fpras_fail_le`. -/
theorem count_fpras {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {K : ℝ} (hK : I.FactUpperR n K) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) {δ₁ : ℝ} (hδ0 : 0 < δ₁)
    {pairs : ℕ → List (A.Trans × WordsLE α n)} (hp : ∀ i, A.LevelOrderedUpTo i (pairs i)) :
    1 - δ₁ ≤ (Measure.pi fun _ : Fin (CountSpec.κ δ₁) =>
        A.queryStoppedCounterLaw I n pairs (CountSpec.γ₀ Q) (CountSpec.β ε K n)
          ⌊CountSpec.b A ε K n⌋₊).real
      {t | (∀ h₀ : Q → ℝ,
          (∀ q, IsMedian (fun i => outVal ((t i).1.map ValidW.h) q) (h₀ q)) →
            Accurate I ε (monoW h₀ : ValidW A))
        ∧ ∑ i, ((t i).2 : ℝ) ≤ CountSpec.κ δ₁ * CountSpec.b A ε K n} := by
  have hbad := count_fpras_fail_le hn hreach hK hε0 hε1 hδ0 hp
  have hcover : (Measure.pi fun _ : Fin (CountSpec.κ δ₁) =>
        A.queryStoppedCounterLaw I n pairs (CountSpec.γ₀ Q) (CountSpec.β ε K n)
          ⌊CountSpec.b A ε K n⌋₊).real Set.univ
      ≤ (Measure.pi fun _ : Fin (CountSpec.κ δ₁) =>
          A.queryStoppedCounterLaw I n pairs (CountSpec.γ₀ Q) (CountSpec.β ε K n)
            ⌊CountSpec.b A ε K n⌋₊).real
          {t | (∀ h₀ : Q → ℝ,
              (∀ q, IsMedian (fun i => outVal ((t i).1.map ValidW.h) q) (h₀ q)) →
                Accurate I ε (monoW h₀ : ValidW A))
            ∧ ∑ i, ((t i).2 : ℝ) ≤ CountSpec.κ δ₁ * CountSpec.b A ε K n}
        + (Measure.pi fun _ : Fin (CountSpec.κ δ₁) =>
          A.queryStoppedCounterLaw I n pairs (CountSpec.γ₀ Q) (CountSpec.β ε K n)
            ⌊CountSpec.b A ε K n⌋₊).real
          {t | ¬ ((∀ h₀ : Q → ℝ,
              (∀ q, IsMedian (fun i => outVal ((t i).1.map ValidW.h) q) (h₀ q)) →
                Accurate I ε (monoW h₀ : ValidW A))
            ∧ ∑ i, ((t i).2 : ℝ) ≤ CountSpec.κ δ₁ * CountSpec.b A ε K n)} := by
    refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
    intro t _
    exact Classical.em _
  rw [probReal_univ] at hcover
  linarith

/-- **Paper, Section 7.2, second paragraph, for the lower median** (the weights that
Algorithm 4 computes): the weights `medW` of the outputs of `κ = ⌈7 ln(1/δ₁)⌉` independent
budgeted runs fail to be `ε`-accurate with probability at most `δ₁`. -/
theorem count_fpras_medW {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {K : ℝ} (hK : I.FactUpperR n K) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) {δ₁ : ℝ} (hδ0 : 0 < δ₁)
    {pairs : ℕ → List (A.Trans × WordsLE α n)} (hp : ∀ i, A.LevelOrderedUpTo i (pairs i)) :
    (Measure.pi fun _ : Fin (CountSpec.κ δ₁) =>
        A.queryStoppedCounterLaw I n pairs (CountSpec.γ₀ Q) (CountSpec.β ε K n)
          ⌊CountSpec.b A ε K n⌋₊).real
      {t | ¬ Accurate I ε (medW fun i => (t i).1)} ≤ δ₁ := by
  refine (measureReal_mono ?_).trans (count_fpras_fail_le hn hreach hK hε0 hε1 hδ0 hp)
  intro t ht hgood
  refine ht (hgood.1 (medH fun i => (t i).1) fun q => ?_)
  have hfun : (fun i => outVal ((t i).1.map ValidW.h) q) = fun i => runVal (t i).1 q :=
    funext fun i => (runVal_eq_outVal (t i).1 q).symm
  rw [hfun]
  exact isMedian_med _

namespace CountSpec

/-- **Paper, Section 7.2, last sentence** ("for `δ₁ ≤ 1/2`, the query complexity of our FPRAS
is `O(K n² |T| ε⁻² (1-ε)⁻¹ log|Q| log(1/δ₁))`"): the `κ` budgeted runs ask at most
`κ b ≤ 13872 · K n² |T| ln|Q| ln(1/δ₁) / (ε² (1-ε))` queries, for a real `K ≥ 1`.  No lower
bound on `n` or `|Q|` is needed: an automaton with a transition has `n ≥ 1` and `|Q| ≥ 2`, and
without transitions the budget is `0`. -/
theorem queries_le {n : ℕ} (hn : ∀ q, A.level q ≤ n) {ε K : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hK : 1 ≤ K) {δ₁ : ℝ} (hδ0 : 0 < δ₁) (hδ : δ₁ ≤ 1 / 2) :
    (κ δ₁ : ℝ) * b A ε K n
      ≤ 13872 * K * n ^ 2 * Fintype.card A.Trans * Real.log (Nat.card Q) * Real.log (1 / δ₁)
        / (ε ^ 2 * (1 - ε)) := by
  have h1ε : 0 < 1 - ε := by linarith
  have hK0 : 0 < K := by linarith
  rcases Nat.eq_zero_or_pos (Fintype.card A.Trans) with hT | hT
  · unfold b
    rw [hT]
    simp
  · obtain ⟨τ⟩ := Fintype.card_pos_iff.1 hT
    obtain ⟨hn1, hQ2⟩ := one_le_of_trans hn τ
    have hβ := β_le hε0 hε1 hK hn1
    have hγ : (γ₀ Q : ℝ) ≤ 12 * Real.log (Nat.card Q) := Alg4.γ_le (Q := Q) hQ2
    have hκ : (κ δ₁ : ℝ) ≤ 17 / 2 * Real.log (1 / δ₁) := Fpras.κ_le hδ0 hδ
    have hQ' : (2 : ℝ) ≤ Nat.card Q := by exact_mod_cast hQ2
    have hlogQ0 : 0 ≤ Real.log (Nat.card Q : ℝ) := Real.log_nonneg (by linarith)
    have hβb0 : (0 : ℝ) ≤ 17 * (K * n) / ε ^ 2 := by positivity
    have hprod : (β ε K n : ℝ) * (γ₀ Q : ℝ)
        ≤ 17 * (K * n) / ε ^ 2 * (12 * Real.log (Nat.card Q)) :=
      mul_le_mul hβ hγ (Nat.cast_nonneg _) hβb0
    have hc : (0 : ℝ) ≤ 8 * n * Fintype.card A.Trans / (1 - ε) :=
      div_nonneg (by positivity) h1ε.le
    have hb : b A ε K n ≤ 1632 * K * n ^ 2 * Fintype.card A.Trans * Real.log (Nat.card Q)
        / (ε ^ 2 * (1 - ε)) := by
      unfold b
      calc 8 * (β ε K n : ℝ) * γ₀ Q * n * Fintype.card A.Trans / (1 - ε)
          = (β ε K n : ℝ) * (γ₀ Q : ℝ) * (8 * n * Fintype.card A.Trans / (1 - ε)) := by
            ring
        _ ≤ 17 * (K * n) / ε ^ 2 * (12 * Real.log (Nat.card Q))
              * (8 * n * Fintype.card A.Trans / (1 - ε)) :=
            mul_le_mul_of_nonneg_right hprod hc
        _ = 1632 * K * n ^ 2 * Fintype.card A.Trans * Real.log (Nat.card Q)
              / (ε ^ 2 * (1 - ε)) := by
            rw [← div_div]
            ring
    have hb0 := b_nonneg A hε1 K n
    have hL := two_thirds_le_log_inv hδ0 hδ
    have hκ0 : (0 : ℝ) ≤ 17 / 2 * Real.log (1 / δ₁) := by linarith
    calc (κ δ₁ : ℝ) * b A ε K n
        ≤ 17 / 2 * Real.log (1 / δ₁)
            * (1632 * K * n ^ 2 * Fintype.card A.Trans * Real.log (Nat.card Q)
              / (ε ^ 2 * (1 - ε))) := mul_le_mul hκ hb hb0 hκ0
      _ = 13872 * K * n ^ 2 * Fintype.card A.Trans * Real.log (Nat.card Q)
            * Real.log (1 / δ₁) / (ε ^ 2 * (1 - ε)) := by ring

end CountSpec

/-- **Paper, Section 7.2, second paragraph and last sentence, in one statement.**  For
`δ₁ ≤ 1/2`: with probability at least `1 - δ₁`, every choice of coordinatewise medians of the
`κ = ⌈7 ln(1/δ₁)⌉` budgeted runs gives `ε`-accurate weights, and the runs have asked at most
`13872 · K n² |T| ln|Q| ln(1/δ₁) / (ε² (1-ε))` membership queries. -/
theorem count_fpras_closed {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {K : ℝ} (hK : I.FactUpperR n K) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) {δ₁ : ℝ} (hδ0 : 0 < δ₁) (hδ : δ₁ ≤ 1 / 2)
    {pairs : ℕ → List (A.Trans × WordsLE α n)} (hp : ∀ i, A.LevelOrderedUpTo i (pairs i)) :
    1 - δ₁ ≤ (Measure.pi fun _ : Fin (CountSpec.κ δ₁) =>
        A.queryStoppedCounterLaw I n pairs (CountSpec.γ₀ Q) (CountSpec.β ε K n)
          ⌊CountSpec.b A ε K n⌋₊).real
      {t | (∀ h₀ : Q → ℝ,
          (∀ q, IsMedian (fun i => outVal ((t i).1.map ValidW.h) q) (h₀ q)) →
            Accurate I ε (monoW h₀ : ValidW A))
        ∧ ∑ i, ((t i).2 : ℝ)
          ≤ 13872 * K * n ^ 2 * Fintype.card A.Trans * Real.log (Nat.card Q)
            * Real.log (1 / δ₁) / (ε ^ 2 * (1 - ε))} := by
  have hcost := CountSpec.queries_le (A := A) hn hε0 hε1 hK.one_le hδ0 hδ
  refine (count_fpras hn hreach hK hε0 hε1 hδ0 hp).trans (measureReal_mono ?_)
  intro t ht
  exact ⟨ht.1, ht.2.trans hcost⟩

/-! ## Lemma A.23 (monotone weights) -/

omit [Finite α] in
/-- **Paper, Lemma A.23, the recursion** ("define `h(q_I) = 1` and
`h(q) = max(h₀(q), max_{(q',s,q) ∈ T} h(q'))` in level order"): the weights `monoW h₀` of the
library, defined in closed form, satisfy it. -/
theorem monoW_recursion (h₀ : Q → ℝ) :
    (monoW h₀ : ValidW A).h A.init = 1
      ∧ ∀ q, q ≠ A.init → ∀ hne : (A.preds q).Nonempty,
          (monoW h₀ : ValidW A).h q
            = max (h₀ q) ((A.preds q).sup' hne (monoW h₀ : ValidW A).h) := by
  refine ⟨(monoW h₀ : ValidW A).init, fun q hq hne => ?_⟩
  rw [monoW_h_eq_max h₀ hq, ValidW.g, dite_eq_left hne]

omit [Finite α] in
/-- **Paper, Lemma A.23, the recursion defines `h`**: if every state is reachable, a function
that satisfies the recursion of the paper is `monoW h₀`.  (Every state other than the initial
one then has a predecessor, so the recursion determines all values, level by level.) -/
theorem monoW_unique (hreach : ∀ q, (A.traces I q).Nonempty) (h₀ h : Q → ℝ)
    (hinit : h A.init = 1)
    (hrec : ∀ q, q ≠ A.init → ∀ hne : (A.preds q).Nonempty,
      h q = max (h₀ q) ((A.preds q).sup' hne h)) :
    h = (monoW h₀ : ValidW A).h := by
  have key : ∀ k, ∀ q, A.level q = k → h q = (monoW h₀ : ValidW A).h q := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro q hq
      by_cases hqi : q = A.init
      · rw [hqi, hinit, (monoW h₀ : ValidW A).init]
      · obtain ⟨p, a, -, hδ⟩ :=
          Basics.exists_pred ((Basics.traces_nonempty_iff (I := I) q).1 (hreach q)) hqi
        have hne : (A.preds q).Nonempty := ⟨p, mem_preds.2 ⟨a, hδ⟩⟩
        rw [hrec q hqi hne, (monoW_recursion (A := A) h₀).2 q hqi hne]
        congr 1
        refine Finset.sup'_congr hne rfl fun p' hp' => ?_
        obtain ⟨a', hδ'⟩ := mem_preds.1 hp'
        have hlev := A.level_δ hδ'
        exact ih (A.level p') (by omega) p' rfl
  funext q
  exact key _ q rfl

/-- **Paper, Lemma A.23 (monotone weights)**, as stated.  Let every state be reachable.  For
every `h₀ : Q → ℝ` (also with negative values) the recursion `h(q_I) = 1`,
`h(q) = max(h₀(q), max_{(q',s,q) ∈ T} h(q'))` has exactly one solution, the weights `monoW h₀`;
they are valid (`monoW h₀ : ValidW A`), and if `(1-ε) C(q) ≤ h₀(q) ≤ (1+ε) C(q)` for all `q`
they are `ε`-accurate. -/
theorem monotone_weights_lemma (hreach : ∀ q, (A.traces I q).Nonempty) {ε : ℝ} (hε0 : 0 ≤ ε)
    (h₀ : Q → ℝ) :
    (∀ h : Q → ℝ, (h A.init = 1 ∧ ∀ q, q ≠ A.init → ∀ hne : (A.preds q).Nonempty,
        h q = max (h₀ q) ((A.preds q).sup' hne h)) ↔ h = (monoW h₀ : ValidW A).h)
      ∧ ((∀ q, 0 < (monoW h₀ : ValidW A).h q) ∧ (monoW h₀ : ValidW A).h A.init = 1
        ∧ ∀ p a q, A.δ p a q → (monoW h₀ : ValidW A).h p ≤ (monoW h₀ : ValidW A).h q)
      ∧ ((∀ q, (1 - ε) * (A.C I q : ℝ) ≤ h₀ q ∧ h₀ q ≤ (1 + ε) * (A.C I q : ℝ)) →
          Accurate I ε (monoW h₀ : ValidW A)) := by
  refine ⟨fun h => ⟨fun hh => monoW_unique hreach h₀ h hh.1 hh.2, fun hh => ?_⟩,
    ⟨(monoW h₀ : ValidW A).pos, (monoW h₀ : ValidW A).init,
      fun _ _ _ hδ => (monoW h₀ : ValidW A).mono hδ⟩,
    fun hacc => monoW_accurate hreach hε0 hacc⟩
  rw [hh]
  exact monoW_recursion h₀

/-! ## Proposition A.24 (preprocessing) -/

/-- **Paper, Proposition A.24 (preprocessing)**, as stated, for a procedure given by its
output law `μ` on vectors `(N(q))_q` or `⊥`.  Let the procedure return an `ε`-accurate vector
with probability at least `1 - p`, `0 < p < 1/2`, and run it
`κ ≥ 2 ln(1/δ₁) / ln(1/(4p(1-p)))` times independently.  There is an event of probability at
least `1 - δ₁` on which, for **every** vector `h₀` of medians of the `κ` values of `N(q)` (a
run that returned `⊥` contributes `0`), the weights `h = monoW h₀` of Lemma A.23 are
`ε`-accurate.  They are always valid (`monoW h₀ : ValidW A`). -/
theorem preprocessing_proposition (μ : Measure (Option (Q → ℝ))) [IsProbabilityMeasure μ]
    (hreach : ∀ q, (A.traces I q).Nonempty) {ε : ℝ} (hε0 : 0 ≤ ε) {p : ℝ} (hp0 : 0 < p)
    (hp : p < 1 / 2)
    (hsucc : 1 - p ≤ μ.real {o | ∃ N', o = some N' ∧ A.AccVec I ε N'}) {δ₁ : ℝ}
    (hδ : 0 < δ₁) {κ : ℕ}
    (hκ : 2 * Real.log (1 / δ₁) / Real.log (1 / (4 * p * (1 - p))) ≤ κ) :
    ∃ E : Set (Fin κ → Option (Q → ℝ)), MeasurableSet E ∧
      1 - δ₁ ≤ (Measure.pi fun _ : Fin κ => μ).real E ∧
      ∀ out ∈ E, ∀ h₀ : Q → ℝ, (∀ q, IsMedian (fun i => outVal (out i) q) (h₀ q)) →
        Accurate I ε (monoW h₀ : ValidW A) := by
  have hfail : μ.real {o | ¬ ∃ N', o = some N' ∧ A.AccVec I ε N'} ≤ p := by
    have hcompl : {o : Option (Q → ℝ) | ¬ ∃ N', o = some N' ∧ A.AccVec I ε N'}
        = {o | ∃ N', o = some N' ∧ A.AccVec I ε N'}ᶜ := rfl
    rw [hcompl, probReal_compl_eq_one_sub MeasurableSpace.measurableSet_top]
    linarith
  obtain ⟨E, hE, hprob, hmed⟩ := pre_general_event (A := A) (I := I) μ (fun o => o)
    (fun _ => measurable_from_top) hreach hε0 hp0.le hp.le hfail κ
  refine ⟨E, hE, ?_, hmed⟩
  have h := sqrt_pow_le_of_log_inv_le (four_mul_mem_Ioo hp0 hp).1 (four_mul_mem_Ioo hp0 hp).2
    hδ hκ
  linarith

/-- **Paper, Proposition A.24, the parenthesis** ("the case `p = 0` is trivial with
`κ = 1`"): if the procedure returns an `ε`-accurate vector almost surely, one run suffices. -/
theorem preprocessing_proposition_zero (μ : Measure (Option (Q → ℝ))) [IsProbabilityMeasure μ]
    (hreach : ∀ q, (A.traces I q).Nonempty) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hsucc : 1 ≤ μ.real {o | ∃ N', o = some N' ∧ A.AccVec I ε N'}) :
    (Measure.pi fun _ : Fin 1 => μ).real
        {out | ¬ ∀ h₀ : Q → ℝ, (∀ q, IsMedian (fun i => outVal (out i) q) (h₀ q)) →
          Accurate I ε (monoW h₀ : ValidW A)}
      = 0 := by
  have hfail : μ.real {o | ¬ ∃ N', o = some N' ∧ A.AccVec I ε N'} ≤ 0 := by
    have hcompl : {o : Option (Q → ℝ) | ¬ ∃ N', o = some N' ∧ A.AccVec I ε N'}
        = {o | ∃ N', o = some N' ∧ A.AccVec I ε N'}ᶜ := rfl
    rw [hcompl, probReal_compl_eq_one_sub MeasurableSpace.measurableSet_top]
    linarith
  exact pre_general_fail_zero (A := A) (I := I) μ (fun o => o) (fun _ => measurable_from_top)
    hreach hε0 hfail le_rfl

end LNFA

/-! ## Remark 7.1 and Appendix A.20: the arithmetic -/

namespace GapRemark

open Comparison (gammaPub)

/-- **Paper, Appendix A.20** ("its proof applies Hoeffding's inequality with deviation
`γ(1/2 - p)`, which gives `e^{-γ(1-2p)²/2}`"): Hoeffding's bound for a deviation `t` of a sum
of `γ` variables with values in `[0, 1]` is `exp(-2t²/γ)`, and for `t = γ(1/2 - p)` the
exponent is `γ(1-2p)²/2`. -/
theorem hoeffding_exponent_eq {γ : ℝ} (hγ : γ ≠ 0) (p : ℝ) :
    2 * (γ * (1 / 2 - p)) ^ 2 / γ = γ * (1 - 2 * p) ^ 2 / 2 := by
  field_simp

/-- **Paper, Remark 7.1 and Appendix A.20** ("with both corrections the Hoeffding-rate
argument needs ..."), for an arbitrary bound `p ≠ 1/2` on the failure probability of one
batch: the Hoeffding rate `e^{-γ(1-2p)²/2}` is at most the bound `1/(16|Q| 2^{(n+2)|Q|})`
required for each history if and only if
`γ ≥ 2 (ln(16|Q|) + (n+2)|Q| ln 2) / (1-2p)²`.  For `p = 1/4` this is the number
`8 (ln(16|Q|) + (n+2)|Q| ln 2)` of the paper (`corrected_bound_iff`). -/
theorem hoeffding_gamma_iff {γ p : ℝ} (hp : p ≠ 1 / 2) {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    Real.exp (-γ * (1 - 2 * p) ^ 2 / 2) ≤ 1 / (16 * q * 2 ^ ((n + 2) * q))
      ↔ 2 * (Real.log (16 * q) + ((n : ℝ) + 2) * q * Real.log 2) / (1 - 2 * p) ^ 2 ≤ γ := by
  have h12 : 1 - 2 * p ≠ 0 := fun h => hp (by linarith)
  have hc : 0 < (1 - 2 * p) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h12))
  rw [one_div, ← exp_corrected hq n, ← Real.exp_neg, Real.exp_le_exp, div_le_iff₀ hc]
  constructor <;> intro h <;> linarith

/-- **Paper, Remark 7.1** ("... which is larger than `⌈2 ln(16|Q|)⌉`"), for every bound
`0 ≤ p < 1/2` on the failure probability of one batch: with the published
`γ = ⌈2 ln(16|Q|)⌉` the Hoeffding rate `e^{-γ(1-2p)²/2}` exceeds the bound
`1/(16|Q| 2^{(n+2)|Q|})` required for each history. -/
theorem published_gamma_insufficient_hoeffding {p : ℝ} (hp0 : 0 ≤ p) (hp : p < 1 / 2) {q : ℕ}
    (hq : 1 ≤ q) (n : ℕ) :
    1 / (16 * (q : ℝ) * 2 ^ ((n + 2) * q))
      < Real.exp (-gammaPub q * (1 - 2 * p) ^ 2 / 2) := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hpos := gammaPub_pos hq'
  have hc : (1 - 2 * p) ^ 2 ≤ 1 := by nlinarith
  refine (published_gamma_insufficient_printed hq n).trans_le (Real.exp_le_exp.2 ?_)
  nlinarith [mul_le_mul_of_nonneg_left hc hpos.le]

/-- **Paper, Remark 7.1**: the number of batches that the Hoeffding-rate argument needs is
larger than the published `⌈2 ln(16|Q|)⌉`, for every bound `0 ≤ p < 1/2` on the failure
probability of one batch (for `p = 1/4`: `gammaPub_lt_corrected`). -/
theorem gammaPub_lt_hoeffding_requirement {p : ℝ} (hp0 : 0 ≤ p) (hp : p < 1 / 2) {q : ℕ}
    (hq : 1 ≤ q) (n : ℕ) :
    gammaPub q
      < 2 * (Real.log (16 * q) + ((n : ℝ) + 2) * q * Real.log 2) / (1 - 2 * p) ^ 2 := by
  by_contra hcon
  rw [not_lt] at hcon
  exact absurd ((hoeffding_gamma_iff (γ := gammaPub q) hp.ne hq n).2 hcon)
    (not_le.2 (published_gamma_insufficient_hoeffding hp0 hp hq n))

/-- **Paper, Appendix A.20, the example**, in one statement.  For `β = 1`, `γ = 21` and a
variable equal to `μ + a` with probability `0.2` and to `μ - a/4` otherwise, with
`ϵ = 0.9 a`: `p = σ²/(ϵ²β) = 0.25/0.81 ≈ 0.31`; the printed bound `e^{-γ(1-2p)}` is between
`3.2 · 10⁻⁴` and `3.3 · 10⁻⁴`; the median of the `21` values deviates from `μ` by at least
`ϵ` with probability `Pr[Bin(21, 0.2) ≥ 11]`, which is between `9.6 · 10⁻⁴` and
`9.8 · 10⁻⁴`. -/
theorem gap_example (μ : ℝ) {a : ℝ} (ha : 0 < a) :
    variance (gapVal μ a) gapLaw / ((0.9 * a) ^ 2 * 1) = 0.25 / 0.81
      ∧ |(0.25 / 0.81 : ℝ) - 0.31| < 0.002
      ∧ (3.2e-4 < Real.exp (-(21 : ℝ) * (1 - 2 * (0.25 / 0.81)))
        ∧ Real.exp (-(21 : ℝ) * (1 - 2 * (0.25 / 0.81))) < 3.3e-4)
      ∧ (Measure.pi fun _ : Fin 21 => gapLaw).real
          {ω | ∃ M, IsMedian (fun i => gapVal μ a (ω i)) M ∧ 0.9 * a ≤ |M - μ|}
        = binTail 21 11 0.2
      ∧ (9.6e-4 < binTail 21 11 0.2 ∧ binTail 21 11 0.2 < 9.8e-4) := by
  refine ⟨gap_p_eq μ ha.ne', ?_, printed_bound_bounds, median_fail_prob μ ha,
    binTail_21_11_bounds⟩
  rw [abs_lt]
  constructor <;> norm_num

end GapRemark

/-! ## Algorithm 3, lines 3 and 15: `α = β γ` runs, split into consecutive batches -/

/-- **Paper, Algorithm 3, line 15** ("split `X¹(q), …, X^α(q)` into `γ` consecutive batches of
size `β`"): batch `b` consists of the runs with the indices `bβ, …, bβ + β - 1`. -/
def consecBatches {X : Type*} (γ β : ℕ) (x : Fin (γ * β) → X) : Fin γ → Fin β → X :=
  fun b j => x (finProdFinEquiv (b, j))

/-- The run `j` of batch `b` is the run number `j + β b` of the round. -/
lemma consecBatches_apply {X : Type*} (γ β : ℕ) (x : Fin (γ * β) → X) (b : Fin γ)
    (j : Fin β) :
    consecBatches γ β x b j = x ⟨j + β * b, (finProdFinEquiv (b, j)).isLt⟩ := rfl

/-- **`α = γ β` independent runs, split into `γ` consecutive batches of size `β`, are `γ`
independent batches of `β` independent runs**: the image of the product of `γ β` copies of a
law `ν` under `consecBatches` is the iterated product measure that `roundLaw` uses. -/
theorem pi_map_consecBatches {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    [Countable X] (ν : Measure X) [SigmaFinite ν] (γ β : ℕ) :
    (Measure.pi fun _ : Fin (γ * β) => ν).map (consecBatches γ β)
      = Measure.pi fun _ : Fin γ => Measure.pi fun _ : Fin β => ν := by
  refine Measure.ext_of_singleton fun y => ?_
  rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton y)]
  have hpre : consecBatches γ β ⁻¹' {y}
      = {fun r : Fin (γ * β) => y (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2} := by
    ext x
    rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_singleton_iff]
    constructor
    · intro h
      funext r
      have h1 := congrFun (congrFun h (finProdFinEquiv.symm r).1) (finProdFinEquiv.symm r).2
      rw [← h1]
      show x r = x (finProdFinEquiv ((finProdFinEquiv.symm r).1, (finProdFinEquiv.symm r).2))
      rw [Prod.mk.eta, Equiv.apply_symm_apply]
    · intro h
      funext b j
      rw [h]
      show y (finProdFinEquiv.symm (finProdFinEquiv (b, j))).1
        (finProdFinEquiv.symm (finProdFinEquiv (b, j))).2 = y b j
      rw [Equiv.symm_apply_apply]
  rw [hpre, Measure.pi_singleton, Measure.pi_singleton]
  simp_rw [Measure.pi_singleton]
  rw [← Fintype.prod_prod_type (f := fun p : Fin γ × Fin β => ν {y p.1 p.2})]
  exact Equiv.prod_comp finProdFinEquiv.symm fun p : Fin γ × Fin β => ν {y p.1 p.2}

namespace LNFA

variable {α Q : Type*} [Finite α] [Finite Q] {A : LNFA α Q} {I : Indep α}

omit [Finite α] in
/-- **Paper, Algorithm 3, lines 3 and 15.**  Drawing `α = γ β` independent runs of round `i`
(each with the size law `G i` of the temporary weights) and splitting them into `γ`
consecutive batches of size `β` gives the law `roundLaw` of the randomness of a round. -/
theorem roundLaw_eq_map_consecBatches (G : ℕ → ValidW A → Measure (Q → ℕ))
    [∀ i W, IsProbabilityMeasure (G i W)] (γ β i : ℕ) (W : ValidW A) :
    roundLaw G γ β i W
      = (Measure.pi fun _ : Fin (γ * β) => G i (work i W)).map (consecBatches γ β) :=
  (pi_map_consecBatches (G i (work i W)) γ β).symm

/-! ## Remark A.25 (randomness and conditioning in `Count`) -/

omit [Finite α] in
/-- **Paper, Remark A.25, third bullet** ("the numbers `X¹(q), …, X^α(q)` for fixed `q` are
independent and identically distributed given `F_{i-1}`"): given the weights `W` after round
`i - 1`, the `α = γ β` numbers `x r q` are independent, and each has the law of `v ↦ v q`
under the size law `G i (work i W)` of one run. -/
theorem runs_iid (G : ℕ → ValidW A → Measure (Q → ℕ)) [∀ i W, IsProbabilityMeasure (G i W)]
    (γ β i : ℕ) (W : ValidW A) (q : Q) :
    iIndepFun (fun (r : Fin (γ * β)) (x : Fin (γ * β) → (Q → ℕ)) => x r q)
        (Measure.pi fun _ : Fin (γ * β) => G i (work i W))
      ∧ ∀ r : Fin (γ * β),
          (Measure.pi fun _ : Fin (γ * β) => G i (work i W)).map (fun x => x r q)
            = (G i (work i W)).map fun v => v q := by
  refine ⟨iIndepFun_pi (X := fun (_ : Fin (γ * β)) (v : Q → ℕ) => v q)
    fun _ => Measurable.of_discrete.aemeasurable, fun r => ?_⟩
  have h := (measurePreserving_eval (fun _ : Fin (γ * β) => G i (work i W)) r).map_eq
  conv_rhs => rw [← h]
  exact (Measure.map_map (g := fun v : Q → ℕ => v q) Measurable.of_discrete
    (measurable_pi_apply r)).symm

omit [Finite α] in
/-- Every function on the product of the states of the counter and the outcomes of a round is
measurable (the second factor is countable and discrete). -/
lemma measurable_cstate_runs {Y : Type*} [MeasurableSpace Y] {γ β : ℕ}
    (f : CState A × Runs Q γ β → Y) : Measurable f :=
  measurable_from_prod_countable_left fun _ => Measurable.of_discrete

/-- **Paper, Remark A.25** ("the probability space for `Count` is constructed sequentially"):
the joint law of the state after `i` rounds (the weights and the number of queries so far)
and of the `γ β` runs of round `i + 1`. -/
def roundJointLaw (G : ℕ → ValidW A → Measure (Q → ℕ)) (γ β i : ℕ) :
    Measure (CState A × Runs Q γ β) :=
  (counterLaw G γ β i).bind fun s => (roundLaw G γ β (i + 1) s.weights).map (Prod.mk s)

/-- The state after round `i + 1` is the step applied to the state after round `i` and the
runs of round `i + 1`: `roundJointLaw` is the joint law of these two in the run of the
counter. -/
theorem roundJointLaw_map_step (G : ℕ → ValidW A → Measure (Q → ℕ)) (γ β i : ℕ) :
    (roundJointLaw G γ β i).map (fun p => stepState (i + 1) p.1 p.2)
      = counterLaw G γ β (i + 1) := by
  unfold roundJointLaw
  rw [counterLaw_succ, Measure.map_bind Measurable.of_discrete.aemeasurable
    (measurable_cstate_runs _).aemeasurable]
  congr 1
  funext s
  exact Measure.map_map (measurable_cstate_runs _) measurable_prodMk_left

/-- The probability of an event of the state and the runs, as an average over the state. -/
theorem roundJointLaw_apply (G : ℕ → ValidW A → Measure (Q → ℕ)) (γ β i : ℕ)
    {B : Set (CState A × Runs Q γ β)} (hB : MeasurableSet B) :
    roundJointLaw G γ β i B
      = ∫⁻ s, roundLaw G γ β (i + 1) s.weights {runs | (s, runs) ∈ B}
          ∂(counterLaw G γ β i) := by
  unfold roundJointLaw
  rw [Measure.bind_apply hB Measurable.of_discrete.aemeasurable]
  refine lintegral_congr fun s => ?_
  rw [Measure.map_apply measurable_prodMk_left hB]
  rfl

/-- **Paper, Remark A.25** ("given `F_{i-1}`, round `i` draws `α` runs with new coins, so its
conditional law is the product distribution of `α` runs"): conditioned on the state `s₀` of
the counter after round `i` (an atom of positive probability), the runs of round `i + 1` have
the law `roundLaw … (i + 1) s₀.weights`, the product of `γ β` copies of the size law of one
run with the temporary weights computed from `s₀`.  It depends on `s₀` only through its
weights; no earlier coin enters. -/
theorem roundJointLaw_cond (G : ℕ → ValidW A → Measure (Q → ℕ))
    [∀ i W, IsProbabilityMeasure (G i W)] (γ β i : ℕ) (s₀ : CState A)
    (h0 : counterLaw G γ β i {s₀} ≠ 0) :
    (roundJointLaw G γ β i)[|Prod.fst ⁻¹' {s₀}]
      = (roundLaw G γ β (i + 1) s₀.weights).map (Prod.mk s₀) := by
  have hfst : MeasurableSet
      (Prod.fst ⁻¹' ({s₀} : Set (CState A)) : Set (CState A × Runs Q γ β)) :=
    measurable_fst MeasurableSet.of_discrete
  have key : ∀ B : Set (CState A × Runs Q γ β), MeasurableSet B →
      roundJointLaw G γ β i (Prod.fst ⁻¹' {s₀} ∩ B)
        = counterLaw G γ β i {s₀}
          * (roundLaw G γ β (i + 1) s₀.weights).map (Prod.mk s₀) B := by
    intro B hB
    rw [roundJointLaw_apply G γ β i (hfst.inter hB)]
    have hpt : ∀ s : CState A,
        roundLaw G γ β (i + 1) s.weights {runs | (s, runs) ∈ Prod.fst ⁻¹' {s₀} ∩ B}
          = Set.indicator {s₀}
            (fun _ => (roundLaw G γ β (i + 1) s₀.weights).map (Prod.mk s₀) B) s := by
      intro s
      by_cases hs : s = s₀
      · rw [hs, Set.indicator_of_mem (Set.mem_singleton s₀),
          Measure.map_apply measurable_prodMk_left hB]
        congr 1
        ext runs
        simp
      · have hmem : s ∉ ({s₀} : Set (CState A)) := hs
        have hempty : {runs : Runs Q γ β | (s, runs) ∈ Prod.fst ⁻¹' {s₀} ∩ B} = ∅ := by
          refine Set.eq_empty_of_forall_notMem fun runs hruns => hs ?_
          exact hruns.1
        rw [Set.indicator_of_notMem hmem, hempty, measure_empty]
    simp_rw [hpt]
    rw [lintegral_indicator_const MeasurableSet.of_discrete, mul_comm]
  have hJ : roundJointLaw G γ β i (Prod.fst ⁻¹' {s₀}) = counterLaw G γ β i {s₀} := by
    have h := key Set.univ MeasurableSet.univ
    rwa [Set.inter_univ, measure_univ, mul_one] at h
  ext B hB
  rw [cond_apply hfst, key B hB, hJ, ← mul_assoc,
    ENNReal.inv_mul_cancel h0 (measure_ne_top _ _), one_mul]

private lemma ofReal_natCast_mul_ite_aux (c : ℕ) (P : Prop) [Decidable P] :
    ENNReal.ofReal ((c : ℝ) * (if P then 1 else 0)) = (c : ℝ≥0∞) * (if P then 1 else 0) := by
  split_ifs
  · rw [mul_one, mul_one, ENNReal.ofReal_natCast]
  · rw [mul_zero, mul_zero, ENNReal.ofReal_zero]

open Classical in
/-- **Paper, proof of Corollary A.21** ("`E[Z_i 1_{E_{i-1}}] ≤ α |T_{≤i}| / (1 - ε)`"), on the
joint law of the state after round `i` and the runs of round `i + 1`: the expected number of
queries of round `i + 1`, restricted to the event that the weights are `ε`-accurate up to
level `i`, is at most `α |T_{≤ i+1}| / (1 - ε)`. -/
theorem count_round_cost_restricted {n : ℕ} (hn : ∀ q, A.level q ≤ n) {ε : ℝ} (hε1 : ε < 1)
    (γ β i : ℕ) :
    ∫ p, (A.roundCost (i + 1) p.2 : ℝ) * (if AccUpTo I ε i p.1.weights then 1 else 0)
        ∂(roundJointLaw (A.Galg I n) γ β i)
      ≤ (β * γ : ℝ) * (A.transUpTo (i + 1)).card / (1 - ε) := by
  have hε : 0 < 1 - ε := by linarith
  have hG : A.Galg I n = A.Gmodel I := funext fun k => funext fun W' => Galg_eq_Gmodel hn k W'
  have hc0 : 0 ≤ (β * γ : ℝ) * (A.transUpTo (i + 1)).card / (1 - ε) :=
    div_nonneg (by positivity) hε.le
  have hnn : ∀ p : CState A × Runs Q γ β,
      0 ≤ (A.roundCost (i + 1) p.2 : ℝ) * (if AccUpTo I ε i p.1.weights then 1 else 0) := by
    intro p
    refine mul_nonneg (Nat.cast_nonneg _) ?_
    split_ifs <;> norm_num
  rw [hG, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn)
    (measurable_cstate_runs _).aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal hc0 ?_
  simp_rw [ofReal_natCast_mul_ite_aux]
  unfold roundJointLaw
  rw [Measure.lintegral_bind Measurable.of_discrete.aemeasurable
    (measurable_cstate_runs _).aemeasurable]
  have hpt : ∀ s : CState A,
      ∫⁻ p, (A.roundCost (i + 1) p.2 : ℝ≥0∞) * (if AccUpTo I ε i p.1.weights then 1 else 0)
          ∂((roundLaw (A.Gmodel I) γ β (i + 1) s.weights).map (Prod.mk s))
        ≤ ENNReal.ofReal ((β * γ : ℝ) * (A.transUpTo (i + 1)).card / (1 - ε)) := by
    intro s
    rw [lintegral_map (measurable_cstate_runs _) measurable_prodMk_left]
    by_cases hs : AccUpTo I ε i s.weights
    · have hfun : ∀ runs : Runs Q γ β,
          (A.roundCost (i + 1) (s, runs).2 : ℝ≥0∞)
              * (if AccUpTo I ε i (s, runs).1.weights then 1 else 0)
            = (A.roundCost (i + 1) runs : ℝ≥0∞) := by
        intro runs
        show (A.roundCost (i + 1) runs : ℝ≥0∞) * (if AccUpTo I ε i s.weights then 1 else 0) = _
        rw [ite_eq_left hs, mul_one]
      simp_rw [hfun]
      refine (lintegral_roundCost_le_transUpTo (I := I) hε1 γ β i s.weights
        (fun p hp => (hs p hp).1)).trans (le_of_eq ?_)
      congr 2
      ring
    · have hfun : ∀ runs : Runs Q γ β,
          (A.roundCost (i + 1) (s, runs).2 : ℝ≥0∞)
              * (if AccUpTo I ε i (s, runs).1.weights then 1 else 0) = 0 := by
        intro runs
        show (A.roundCost (i + 1) runs : ℝ≥0∞) * (if AccUpTo I ε i s.weights then 1 else 0) = 0
        rw [ite_eq_right hs, mul_zero]
      simp_rw [hfun]
      rw [lintegral_zero]
      exact zero_le
  refine (lintegral_mono hpt).trans (le_of_eq ?_)
  rw [lintegral_const, measure_univ, mul_one]

/-- **Paper, Theorem 7.2, last clause, as a conditional expectation**: conditioned on the
state `s₀` of the counter after round `i` (an atom of positive probability) whose weights are
`ε`-accurate up to level `i`, round `i + 1` makes at most `α |T_{≤ i+1}| / (1 - ε)` membership
queries in expectation. -/
theorem count_round_queries_cond {n : ℕ} (hn : ∀ q, A.level q ≤ n) {ε : ℝ} (hε1 : ε < 1)
    (γ β i : ℕ) (s₀ : CState A) (h0 : counterLaw (A.Galg I n) γ β i {s₀} ≠ 0)
    (hacc : AccUpTo I ε i s₀.weights) :
    ∫ p, (A.roundCost (i + 1) p.2 : ℝ)
        ∂((roundJointLaw (A.Galg I n) γ β i)[|Prod.fst ⁻¹' {s₀}])
      ≤ (β * γ : ℝ) * (A.transUpTo (i + 1)).card / (1 - ε) := by
  rw [roundJointLaw_cond (A.Galg I n) γ β i s₀ h0,
    integral_map measurable_prodMk_left.aemeasurable
      (measurable_cstate_runs _).aestronglyMeasurable]
  exact count_round_queries hn hε1 γ β (Nat.succ_le_succ (Nat.zero_le i)) s₀.weights
    fun p hp => hacc p (Nat.lt_succ_iff.1 hp)

/-! ### The history of the rounds -/

section History

variable {γ β : ℕ}

/-- The history `ρ` of `i` rounds, extended by the outcome `x` of one more round. -/
def histSnoc {X : Type*} {i : ℕ} (ρ : Fin i → X) (x : X) : Fin (i + 1) → X :=
  Fin.snoc (α := fun _ => X) ρ x

omit [Finite α] [Finite Q] in
lemma init_histSnoc {X : Type*} {i : ℕ} (ρ : Fin i → X) (x : X) :
    Fin.init (histSnoc ρ x) = ρ := Fin.init_snoc _ _

omit [Finite α] [Finite Q] in
lemma histSnoc_last {X : Type*} {i : ℕ} (ρ : Fin i → X) (x : X) :
    histSnoc ρ x (Fin.last i) = x := Fin.snoc_last _ _

/-- **Paper, Remark A.25** ("all weights at levels below `i`, as well as `g(q)` for `q ∈ Q^i`
and the coin biases of round `i`, are determined by `F_{i-1}`"): the state of the counter
(weights and number of queries) after `i` rounds, as a function of the history `ρ` of the
outcomes of these rounds (`ρ j` are the set sizes of the runs of round `j + 1`). -/
def histState : (i : ℕ) → (Fin i → Runs Q γ β) → CState A
  | 0, _ => ⟨ValidW.ones, 0⟩
  | i + 1, ρ => stepState (i + 1) (histState i (Fin.init ρ)) (ρ (Fin.last i))

lemma histState_snoc (i : ℕ) (ρ : Fin i → Runs Q γ β) (runs : Runs Q γ β) :
    (histState (i + 1) (histSnoc ρ runs) : CState A)
      = stepState (i + 1) (histState i ρ) runs := by
  show stepState (i + 1) (histState i (Fin.init (histSnoc ρ runs)))
    (histSnoc ρ runs (Fin.last i)) = _
  rw [init_histSnoc, histSnoc_last]

/-- **Paper, Remark A.25** ("the probability space for `Count` is constructed sequentially;
let `F_{i-1}` be the information of the first `i - 1` rounds"): the law of the history of the
first `i` rounds.  Round `i + 1` draws its `γ β` runs from the product law `roundLaw` of the
weights computed from the history so far. -/
def histLaw (G : ℕ → ValidW A → Measure (Q → ℕ)) (γ β : ℕ) :
    (i : ℕ) → Measure (Fin i → Runs Q γ β)
  | 0 => Measure.dirac fun j => j.elim0
  | i + 1 => (histLaw G γ β i).bind fun ρ =>
      (roundLaw G γ β (i + 1) (histState i ρ : CState A).weights).map (histSnoc ρ)

lemma histLaw_succ (G : ℕ → ValidW A → Measure (Q → ℕ)) (γ β i : ℕ) :
    histLaw G γ β (i + 1) = (histLaw G γ β i).bind fun ρ =>
      (roundLaw G γ β (i + 1) (histState i ρ : CState A).weights).map (histSnoc ρ) := rfl

instance histLaw_prob (G : ℕ → ValidW A → Measure (Q → ℕ))
    [∀ i W, IsProbabilityMeasure (G i W)] (γ β i : ℕ) :
    IsProbabilityMeasure (histLaw G γ β i) := by
  induction i with
  | zero =>
    show IsProbabilityMeasure (Measure.dirac _)
    infer_instance
  | succ i ih =>
    rw [histLaw_succ]
    exact isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
      (ae_of_all _ fun ρ => inferInstance)

/-- **The state of the counter is the state computed from the history**: the image of the law
of the history of `i` rounds under `histState` is `counterLaw … i`. -/
theorem histLaw_map_histState (G : ℕ → ValidW A → Measure (Q → ℕ)) (γ β i : ℕ) :
    (histLaw G γ β i).map (histState i) = counterLaw G γ β i := by
  induction i with
  | zero =>
    show (Measure.dirac _).map _ = Measure.dirac _
    rw [Measure.map_dirac' Measurable.of_discrete]
    rfl
  | succ i ih =>
    rw [histLaw_succ, Measure.map_bind Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable, counterLaw_succ, ← ih,
      Measure.bind_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
    congr 1
    funext ρ
    rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    congr 1
    funext runs
    exact histState_snoc i ρ runs

/-- **Paper, Remark A.25** ("given `F_{i-1}`, round `i` draws `α` runs with new coins, so its
conditional law is the product distribution of `α` runs; this is a property of the algorithm,
not an assumption: no coin of an earlier round is read again").  Conditioned on the complete
history `ρ₀` of the first `i` rounds (an atom of positive probability), the outcome of round
`i + 1` has the law `roundLaw … (i + 1) W`, the product of `γ β` copies of the size law of one
generation run, where `W` are the weights computed from `ρ₀`. -/
theorem histLaw_cond (G : ℕ → ValidW A → Measure (Q → ℕ))
    [∀ i W, IsProbabilityMeasure (G i W)] (γ β i : ℕ) (ρ₀ : Fin i → Runs Q γ β)
    (h0 : histLaw G γ β i {ρ₀} ≠ 0) :
    ((histLaw G γ β (i + 1))[|{ρ | Fin.init ρ = ρ₀}]).map (fun ρ => ρ (Fin.last i))
      = roundLaw G γ β (i + 1) (histState i ρ₀ : CState A).weights := by
  have key : ∀ B : Set (Runs Q γ β),
      histLaw G γ β (i + 1) ({ρ | Fin.init ρ = ρ₀} ∩ (fun ρ => ρ (Fin.last i)) ⁻¹' B)
        = histLaw G γ β i {ρ₀}
          * roundLaw G γ β (i + 1) (histState i ρ₀ : CState A).weights B := by
    intro B
    rw [histLaw_succ,
      Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable]
    have hpt : ∀ ρ : Fin i → Runs Q γ β,
        (roundLaw G γ β (i + 1) (histState i ρ : CState A).weights).map (histSnoc ρ)
            ({ρ | Fin.init ρ = ρ₀} ∩ (fun ρ => ρ (Fin.last i)) ⁻¹' B)
          = Set.indicator {ρ₀}
            (fun _ => roundLaw G γ β (i + 1) (histState i ρ₀ : CState A).weights B) ρ := by
      intro ρ
      rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
      by_cases hρ : ρ = ρ₀
      · rw [hρ, Set.indicator_of_mem (Set.mem_singleton ρ₀)]
        congr 1
        ext runs
        show (Fin.init (histSnoc ρ₀ runs) = ρ₀ ∧ histSnoc ρ₀ runs (Fin.last i) ∈ B) ↔ runs ∈ B
        rw [init_histSnoc, histSnoc_last]
        exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
      · have hmem : ρ ∉ ({ρ₀} : Set (Fin i → Runs Q γ β)) := hρ
        have hempty : histSnoc ρ ⁻¹'
            ({ρ | Fin.init ρ = ρ₀} ∩ (fun ρ => ρ (Fin.last i)) ⁻¹' B) = ∅ := by
          refine Set.eq_empty_of_forall_notMem fun runs hruns => hρ ?_
          have h1 : Fin.init (histSnoc ρ runs) = ρ₀ := hruns.1
          rwa [init_histSnoc] at h1
        rw [Set.indicator_of_notMem hmem, hempty, measure_empty]
    simp_rw [hpt]
    rw [lintegral_indicator_const MeasurableSet.of_discrete, mul_comm]
  have hJ : histLaw G γ β (i + 1) {ρ | Fin.init ρ = ρ₀} = histLaw G γ β i {ρ₀} := by
    have h := key Set.univ
    rwa [Set.preimage_univ, Set.inter_univ, measure_univ, mul_one] at h
  ext B hB
  rw [Measure.map_apply Measurable.of_discrete hB, cond_apply MeasurableSet.of_discrete,
    key B, hJ, ← mul_assoc, ENNReal.inv_mul_cancel h0 (measure_ne_top _ _), one_mul]

open Classical in
/-- **Paper, proof of Corollary A.21**: the sum `∑_{j ≤ i} Z_j 1_{E_{j-1}}` as a function of
the history of `i` rounds, where `Z_j` is the number of queries of round `j` and `E_{j-1}` the
event that the weights after round `j - 1` are `ε`-accurate up to level `j - 1`. -/
def histRestrictedCost (A : LNFA α Q) (I : Indep α) (ε : ℝ) :
    (i : ℕ) → (Fin i → Runs Q γ β) → ℝ
  | 0, _ => 0
  | i + 1, ρ => histRestrictedCost A I ε i (Fin.init ρ)
      + (A.roundCost (i + 1) (ρ (Fin.last i)) : ℝ)
        * (if AccUpTo I ε i (histState i (Fin.init ρ) : CState A).weights then 1 else 0)

open Classical in
/-- **Paper, proof of Corollary A.21** ("`Z 1_E ≤ ∑_i Z_i 1_{E_{i-1}}`"), on every history:
the number of queries of the first `i` rounds, on the event that the weights are accurate up
to level `i`, is at most the sum of the numbers of queries `Z_j` of the rounds `j ≤ i`, each
on the event `E_{j-1}`.  (The queries add up over the rounds, and accuracy up to level `j`
after round `j` implies accuracy up to level `j - 1` after round `j - 1`.) -/
theorem histState_cost_restricted_le (I : Indep α) (ε : ℝ) (i : ℕ) (ρ : Fin i → Runs Q γ β) :
    ((histState i ρ : CState A).cost : ℝ)
        * (if AccUpTo I ε i (histState i ρ : CState A).weights then 1 else 0)
      ≤ histRestrictedCost A I ε i ρ := by
  induction i with
  | zero =>
    show (((0 : ℕ) : ℝ)) * _ ≤ (0 : ℝ)
    rw [Nat.cast_zero, zero_mul]
  | succ i ih =>
    have h := ih (Fin.init ρ)
    have hnn : (0 : ℝ) ≤ ((histState i (Fin.init ρ) : CState A).cost : ℝ)
        * (if AccUpTo I ε i (histState i (Fin.init ρ) : CState A).weights then 1 else 0) := by
      refine mul_nonneg (Nat.cast_nonneg _) ?_
      split_ifs <;> norm_num
    show (((histState i (Fin.init ρ) : CState A).cost
          + A.roundCost (i + 1) (ρ (Fin.last i)) : ℕ) : ℝ)
        * (if AccUpTo I ε (i + 1)
            (update (i + 1) (histState i (Fin.init ρ) : CState A).weights (ρ (Fin.last i)))
          then 1 else 0)
      ≤ histRestrictedCost A I ε i (Fin.init ρ)
        + (A.roundCost (i + 1) (ρ (Fin.last i)) : ℝ)
          * (if AccUpTo I ε i (histState i (Fin.init ρ) : CState A).weights then 1 else 0)
    by_cases h1 : AccUpTo I ε (i + 1)
        (update (i + 1) (histState i (Fin.init ρ) : CState A).weights (ρ (Fin.last i)))
    · have h2 : AccUpTo I ε i (histState i (Fin.init ρ) : CState A).weights :=
        AccUpTo.of_update h1
      rw [ite_eq_left h1, ite_eq_left h2, mul_one, mul_one, Nat.cast_add]
      rw [ite_eq_left h2, mul_one] at h
      linarith
    · rw [ite_eq_right h1, mul_zero]
      have h3 : (0 : ℝ) ≤ (A.roundCost (i + 1) (ρ (Fin.last i)) : ℝ)
          * (if AccUpTo I ε i (histState i (Fin.init ρ) : CState A).weights
            then 1 else 0) := by
        refine mul_nonneg (Nat.cast_nonneg _) ?_
        split_ifs <;> norm_num
      linarith

end History

/-! ## The FPRAS -/

/-- **Paper, Section 7.2 (the FPRAS)**: for `δ₁ ≤ 1/2`, with probability at least `1 - δ₁`
the estimate `h(q_F)` computed from `κ = ⌈7 ln(1/δ₁)⌉` budgeted runs of `Count` (lower
medians, monotone weights) is within `(1 ± ε) C(q_F)`, and the runs have asked at most
`13872 · K n² |T| ln|Q| ln(1/δ₁) / (ε² (1-ε))` membership queries. -/
theorem count_fpras_estimate {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {K : ℝ} (hK : I.FactUpperR n K) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) {δ₁ : ℝ} (hδ0 : 0 < δ₁) (hδ : δ₁ ≤ 1 / 2)
    {pairs : ℕ → List (A.Trans × WordsLE α n)} (hp : ∀ i, A.LevelOrderedUpTo i (pairs i))
    (qF : Q) :
    1 - δ₁ ≤ (Measure.pi fun _ : Fin (CountSpec.κ δ₁) =>
        A.queryStoppedCounterLaw I n pairs (CountSpec.γ₀ Q) (CountSpec.β ε K n)
          ⌊CountSpec.b A ε K n⌋₊).real
      {t | ((1 - ε) * (A.C I qF : ℝ) ≤ (medW fun i => (t i).1).h qF
          ∧ (medW fun i => (t i).1).h qF ≤ (1 + ε) * (A.C I qF : ℝ))
        ∧ ∑ i, ((t i).2 : ℝ)
          ≤ 13872 * K * n ^ 2 * Fintype.card A.Trans * Real.log (Nat.card Q)
            * Real.log (1 / δ₁) / (ε ^ 2 * (1 - ε))} := by
  refine (count_fpras_closed hn hreach hK hε0 hε1 hδ0 hδ hp).trans (measureReal_mono ?_)
  intro t ht
  refine ⟨?_, ht.2⟩
  have hacc : Accurate I ε (medW fun i => (t i).1) := by
    refine ht.1 (medH fun i => (t i).1) fun q => ?_
    have hfun : (fun i => outVal ((t i).1.map ValidW.h) q) = fun i => runVal (t i).1 q :=
      funext fun i => (runVal_eq_outVal (t i).1 q).symm
    rw [hfun]
    exact isMedian_med _
  exact hacc qF

end LNFA

end CountingToSampling

/-! ## Axiom audit -/

section AxiomAudit

open CountingToSampling

#print axioms Indep.FactUpperR.one_le
#print axioms LNFA.factBound_floor_of_factUpperR
#print axioms LNFA.count_update_spec
#print axioms LNFA.count_valid
#print axioms LNFA.count_accurate_fail_le
#print axioms LNFA.count_accurate
#print axioms LNFA.count_estimate
#print axioms LNFA.count_round_queries
#print axioms LNFA.count_theorem
#print axioms LNFA.count_theorem_fresh
#print axioms LNFA.count_mu_ge
#print axioms LNFA.count_work_spread
#print axioms LNFA.count_mu_a_le
#print axioms LNFA.count_mu_target_eq_one
#print axioms LNFA.count_Lm_le
#print axioms LNFA.count_mean_eq
#print axioms WTree.integral_count_sq_eq_sum
#print axioms WTree.integral_count_sq_le_bstar
#print axioms WTree.batchMean_chebyshev_variance
#print axioms LNFA.count_second_moment_le
#print axioms LNFA.count_variance_le
#print axioms LNFA.count_batch_chebyshev
#print axioms LNFA.count_gamma_rpow_le
#print axioms LNFA.count_round_accurate
#print axioms LNFA.count_first_failure_le
#print axioms LNFA.count_sum_first_failures_le
#print axioms majority_lemma
#print axioms med_mem_of_majority
#print axioms LNFA.count_corollary
#print axioms LNFA.count_cost_bigO
#print axioms LNFA.count_markov
#print axioms LNFA.count_budget_paragraph
#print axioms LNFA.count_budgeted_run
#print axioms LNFA.count_fpras_fail_le
#print axioms LNFA.count_fpras
#print axioms LNFA.count_fpras_medW
#print axioms LNFA.CountSpec.queries_le
#print axioms LNFA.CountSpec.β_half_eq_alg4
#print axioms LNFA.CountSpec.b_half_eq_alg4
#print axioms LNFA.count_fpras_closed
#print axioms LNFA.count_fpras_estimate
#print axioms LNFA.monoW_recursion
#print axioms LNFA.monoW_unique
#print axioms LNFA.monotone_weights_lemma
#print axioms LNFA.preprocessing_proposition
#print axioms LNFA.preprocessing_proposition_zero
#print axioms GapRemark.hoeffding_exponent_eq
#print axioms GapRemark.hoeffding_gamma_iff
#print axioms GapRemark.published_gamma_insufficient_hoeffding
#print axioms GapRemark.gammaPub_lt_hoeffding_requirement
#print axioms GapRemark.gap_example
#print axioms pi_map_consecBatches
#print axioms LNFA.roundLaw_eq_map_consecBatches
#print axioms LNFA.runs_iid
#print axioms LNFA.roundJointLaw_map_step
#print axioms LNFA.roundJointLaw_cond
#print axioms LNFA.count_round_cost_restricted
#print axioms LNFA.count_round_queries_cond
#print axioms LNFA.histLaw_map_histState
#print axioms LNFA.histLaw_cond
#print axioms LNFA.histState_cost_restricted_le

end AxiomAudit
