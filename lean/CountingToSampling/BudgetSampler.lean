import CountingToSampling.BudgetCounter

/-!
# The sampling phase with a total query budget

This file formalizes Theorem 8.2 (iii) of the paper (the expected number of membership queries
of one attempt) and step 4 of Algorithm 4: the attempts of the sampler are run until the first
success, and the phase stops with output `none` before the first query that would bring the
total number of queries of the attempts above a budget.

## Setting

The sampling phase with weights `W`, cap `M` and `R` attempts is run on `R` independent pairs
(tape, index), the space of `algSampleLaw_eq_map_pi`:
`sampleSpace n W M R = Measure.pi fun _ : Fin R => (tapeMeasure W).prod (uniformFin M)`.

## Definitions

* `budgetedFirst B o c`: the output of a sequence of attempts with outputs `o k` and costs
  `c k` under the budget `B`: the output of the first successful attempt `k₀`, provided
  `∑ k ≤ k₀, c k ≤ B`, and `none` otherwise (`budgetedFirst_eq_some_iff`).
* `ranAttempts o`, `budgetedQueries B o c`: the attempts that are run (those before which no
  attempt succeeded) and the number of queries of the budgeted sequence: the costs of the
  attempts that are run, truncated at the budget.
* `attemptOuts I n qF M x`: the outputs of the `R` attempts on the pairs `x`.
* `A.attemptCost I n M ω = min (genQueries ω) (|δ| · M)`: the number of queries of one attempt
  (Algorithm 2 stops when more than `|δ| · M` queries would be needed).
* `budgetSampleOut I n qF M B x`, `A.budgetSampleQueries I n qF M B x`: the output and the
  number of queries of the budgeted sampling phase on the pairs `x`.
* `budgetSampleLaw I n W qF M R B`: the output law of the budgeted sampling phase.

## Results

* **(a) Chernoff** `chernoff_pi`: for independent `Y k ∈ [0, 1]` with `E (Y k) ≤ m` under a
  product measure, `P[∑ k < R, Y k ≥ 2 R m] ≤ exp (-R m / 3)`.
* **Theorem 8.2 (iii)** `integral_genQueries_le`: for valid weights with
  `(1 - ε) C(q) ≤ h(q)` at every state, one run of the generation procedure makes at most
  `|δ| / (1 - ε)` membership queries in expectation.
* **(b)** `budget_sample_differ_le`: for a budget `B ≥ 2 R |δ| / (1 - ε)`, the budgeted and the
  unbudgeted outputs differ with probability at most `exp (-R / (3 (1 - ε) M))`;
  `budget_sample_differ_le_half`: for `ε = 1/2` and `B = 4 R |δ|` this is
  `exp (-2R / (3M))`.
* **(c)** `coupling_tv_le`: if two `Option T`-valued maps on one probability space agree
  outside an event of probability at most `p` and the second only changes outputs to `none`,
  the total-variation quantity of the second is at most that of the first plus `p`.
  `budget_sample_tv_le`: the consequence for the budgeted sampling phase.
* **(d)** `budgetedQueries_le`, `budgetSampleQueries_le`: the budgeted sampling phase never
  makes more than `B` queries.  `budgetedQueries_of_some`: when it returns an output, no
  truncation occurred.

There is no `sorry` and no axiom beyond `propext`, `Classical.choice`, `Quot.sound`.

## Deviations from the paper

* `integral_genQueries_le` and `budget_sample_differ_le` only use the lower bound
  `(1 - ε) C(q) ≤ h(q)` of accuracy, and are stated for every `ε < 1`.
* The Chernoff bound is proved directly (with `λ = ln 2`) rather than cited.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable section

namespace CountingToSampling

/-! ## (a) A Chernoff bound for independent variables in `[0, 1]` -/

section Chernoff

/-- `2 ^ y ≤ 1 + y` on `[0, 1]`, by convexity of the exponential. -/
lemma exp_mul_log_two_le {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    Real.exp (y * Real.log 2) ≤ 1 + y := by
  have h := convexOn_exp.2 (Set.mem_univ (Real.log 2)) (Set.mem_univ (0 : ℝ)) h0
    (sub_nonneg.2 h1) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at h
  rw [Real.exp_log (by norm_num)] at h
  linarith

lemma two_thirds_le_log_two : 2 / 3 ≤ Real.log 2 := by
  have h := Real.log_two_gt_d9
  norm_num at h
  linarith

/-- **Chernoff bound.**  Let `Y k`, `k < R`, be independent random variables with values in
`[0, 1]` and expectations at most `m` (coordinate `k` of a product measure has law `P k`, and
`Y k` is a function of coordinate `k`).  Then
`P[∑ k < R, Y k ≥ 2 R m] ≤ exp (-R m / 3)`.

Proof: `E 2^(Y k) ≤ 1 + E (Y k) ≤ exp m`, the expectation of the product is the product of the
expectations, and Markov's inequality gives `exp (R m - 2 R m ln 2)`, where
`2 ln 2 - 1 ≥ 1/3`. -/
theorem chernoff_pi {Ω : Type*} [MeasurableSpace Ω] {R : ℕ} (P : Fin R → Measure Ω)
    [∀ k, IsProbabilityMeasure (P k)] (Y : Fin R → Ω → ℝ) (hY : ∀ k, Measurable (Y k))
    (h0 : ∀ k ω, 0 ≤ Y k ω) (h1 : ∀ k ω, Y k ω ≤ 1) {m : ℝ}
    (hm : ∀ k, ∫ ω, Y k ω ∂(P k) ≤ m) :
    (Measure.pi P).real {x | 2 * R * m ≤ ∑ k, Y k (x k)} ≤ Real.exp (-(R * m) / 3) := by
  classical
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2' := two_thirds_le_log_two
  have hRm : 0 ≤ (R : ℝ) * m := by
    rcases Nat.eq_zero_or_pos R with hR | hR
    · rw [hR, Nat.cast_zero, zero_mul]
    · have h := hm ⟨0, hR⟩
      have h' : 0 ≤ ∫ ω, Y ⟨0, hR⟩ ω ∂(P ⟨0, hR⟩) := integral_nonneg fun ω => h0 _ ω
      exact mul_nonneg (Nat.cast_nonneg _) (h'.trans h)
  have hgle : ∀ k ω, Real.exp (Y k ω * Real.log 2) ≤ 1 + Y k ω := fun k ω =>
    exp_mul_log_two_le (h0 k ω) (h1 k ω)
  have hgmeas : ∀ k, Measurable fun ω => Real.exp (Y k ω * Real.log 2) := fun k =>
    Real.measurable_exp.comp ((hY k).mul_const _)
  have hYint : ∀ k, Integrable (Y k) (P k) := fun k =>
    Integrable.of_bound (hY k).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 k ω)]
      exact h1 k ω)
  have hgint : ∀ k, Integrable (fun ω => Real.exp (Y k ω * Real.log 2)) (P k) := fun k =>
    Integrable.of_bound (hgmeas k).aestronglyMeasurable 2 (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      linarith [hgle k ω, h1 k ω])
  have hgE : ∀ k, ∫ ω, Real.exp (Y k ω * Real.log 2) ∂(P k) ≤ Real.exp m := by
    intro k
    calc ∫ ω, Real.exp (Y k ω * Real.log 2) ∂(P k)
        ≤ ∫ ω, (1 + Y k ω) ∂(P k) :=
          integral_mono (hgint k) ((integrable_const 1).add (hYint k)) (hgle k)
      _ = 1 + ∫ ω, Y k ω ∂(P k) := by
          rw [integral_add (integrable_const 1) (hYint k), integral_const, probReal_univ,
            one_smul]
      _ ≤ 1 + m := by linarith [hm k]
      _ ≤ Real.exp m := by linarith [Real.add_one_le_exp m]
  have hFint : Integrable (fun x : Fin R → Ω => ∏ k, Real.exp (Y k (x k) * Real.log 2))
      (Measure.pi P) :=
    Integrable.fintype_prod (f := fun k ω => Real.exp (Y k ω * Real.log 2)) hgint
  have hFE : ∫ x, ∏ k, Real.exp (Y k (x k) * Real.log 2) ∂(Measure.pi P)
      ≤ Real.exp (R * m) := by
    rw [integral_fintype_prod_eq_prod (f := fun k ω => Real.exp (Y k ω * Real.log 2))]
    calc ∏ k, ∫ ω, Real.exp (Y k ω * Real.log 2) ∂(P k)
        ≤ ∏ _k : Fin R, Real.exp m :=
          Finset.prod_le_prod₀ (fun k _ => integral_nonneg fun ω => (Real.exp_pos _).le)
            fun k _ => hgE k
      _ = Real.exp (R * m) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_natCast_mul]
  have hsub : {x : Fin R → Ω | 2 * R * m ≤ ∑ k, Y k (x k)}
      ⊆ {x | Real.exp (2 * R * m * Real.log 2)
          ≤ ∏ k, Real.exp (Y k (x k) * Real.log 2)} := by
    intro x hx
    show Real.exp (2 * R * m * Real.log 2) ≤ ∏ k, Real.exp (Y k (x k) * Real.log 2)
    rw [← Real.exp_sum, ← Finset.sum_mul]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hx hlog2.le)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun x : Fin R → Ω => Finset.prod_nonneg fun k _ => (Real.exp_pos _).le)
    hFint (Real.exp (2 * R * m * Real.log 2))
  have hc : 0 < Real.exp (2 * R * m * Real.log 2) := Real.exp_pos _
  have h3 : Real.exp (R * m)
      ≤ Real.exp (2 * R * m * Real.log 2) * Real.exp (-(R * m) / 3) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith [mul_nonneg hRm (sub_nonneg.2 hlog2')]
  exact (measureReal_mono hsub).trans
    (le_of_mul_le_mul_left ((hmarkov.trans hFE).trans h3) hc)

end Chernoff

/-! ## The first success under a budget -/

section BudgetedFirst

variable {T : Type*} {R : ℕ}

/-- **The output of a budgeted sequence of attempts.**  Attempt `k` has output `o k` and makes
`c k` queries.  The output is the output of the first successful attempt `k₀`, provided the
attempts up to `k₀` make at most `B` queries in total, and `none` otherwise
(`budgetedFirst_eq_some_iff`). -/
def budgetedFirst (B : ℕ) (o : Fin R → Option T) (c : Fin R → ℕ) : Option T :=
  firstSome fun k => if ∑ j ∈ Finset.Iic k, c j ≤ B then o k else none

lemma cum_le_of_le (c : Fin R → ℕ) {j k : Fin R} (h : j ≤ k) :
    ∑ i ∈ Finset.Iic j, c i ≤ ∑ i ∈ Finset.Iic k, c i :=
  Finset.sum_le_sum_of_subset (Finset.Iic_subset_Iic.2 h)

lemma cum_le_total (c : Fin R → ℕ) (k : Fin R) : ∑ i ∈ Finset.Iic k, c i ≤ ∑ i, c i :=
  Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- The budgeted sequence outputs `t` iff the first successful attempt `k` outputs `t` and the
attempts up to `k` make at most `B` queries. -/
theorem budgetedFirst_eq_some_iff (B : ℕ) (o : Fin R → Option T) (c : Fin R → ℕ) (t : T) :
    budgetedFirst B o c = some t ↔
      ∃ k, o k = some t ∧ (∀ j, j < k → o j = none) ∧ ∑ j ∈ Finset.Iic k, c j ≤ B := by
  unfold budgetedFirst
  rw [firstSome_eq_some_iff]
  constructor
  · rintro ⟨k, hk, hmin⟩
    have hk' : (if ∑ j ∈ Finset.Iic k, c j ≤ B then o k else none) = some t := hk
    by_cases hc : ∑ j ∈ Finset.Iic k, c j ≤ B
    · rw [ite_eq_left hc] at hk'
      refine ⟨k, hk', fun j hj => ?_, hc⟩
      have hj' : (if ∑ i ∈ Finset.Iic j, c i ≤ B then o j else none) = none := hmin j hj
      have hcj : ∑ i ∈ Finset.Iic j, c i ≤ B := (cum_le_of_le c hj.le).trans hc
      rwa [ite_eq_left hcj] at hj'
    · rw [ite_eq_right hc] at hk'
      exact absurd hk' (Option.some_ne_none t).symm
  · rintro ⟨k, hk, hmin, hc⟩
    refine ⟨k, ?_, fun j hj => ?_⟩
    · show (if ∑ j ∈ Finset.Iic k, c j ≤ B then o k else none) = some t
      rw [ite_eq_left hc]
      exact hk
    · have hcj : ∑ i ∈ Finset.Iic j, c i ≤ B := (cum_le_of_le c hj.le).trans hc
      show (if ∑ i ∈ Finset.Iic j, c i ≤ B then o j else none) = none
      rw [ite_eq_left hcj]
      exact hmin j hj

/-- The budget only changes outputs to `none`. -/
theorem budgetedFirst_eq_or_none (B : ℕ) (o : Fin R → Option T) (c : Fin R → ℕ) :
    budgetedFirst B o c = firstSome o ∨ budgetedFirst B o c = none := by
  cases h : budgetedFirst B o c with
  | none => exact Or.inr rfl
  | some t =>
    obtain ⟨k, hk, hmin, -⟩ := (budgetedFirst_eq_some_iff B o c t).1 h
    exact Or.inl ((firstSome_eq_some_iff o t).2 ⟨k, hk, hmin⟩).symm

/-- If all attempts together make at most `B` queries, the budget changes nothing. -/
theorem budgetedFirst_eq_of_total_le (B : ℕ) (o : Fin R → Option T) (c : Fin R → ℕ)
    (h : ∑ k, c k ≤ B) : budgetedFirst B o c = firstSome o := by
  have hfun : (fun k => if ∑ j ∈ Finset.Iic k, c j ≤ B then o k else none) = o :=
    funext fun k => ite_eq_left ((cum_le_total c k).trans h)
  unfold budgetedFirst
  rw [hfun]

open Classical in
/-- The attempts that are run: those before which no attempt succeeded. -/
def ranAttempts (o : Fin R → Option T) : Finset (Fin R) :=
  Finset.univ.filter fun k => ∀ j, j < k → o j = none

/-- **The number of queries of a budgeted sequence of attempts**: the costs of the attempts
that are run, truncated at the budget (the sequence stops before the query that would exceed
it). -/
def budgetedQueries (B : ℕ) (o : Fin R → Option T) (c : Fin R → ℕ) : ℕ :=
  min (∑ k ∈ ranAttempts o, c k) B

/-- **(d)** A budgeted sequence of attempts never makes more than `B` queries. -/
theorem budgetedQueries_le (B : ℕ) (o : Fin R → Option T) (c : Fin R → ℕ) :
    budgetedQueries B o c ≤ B := min_le_right _ _

/-- When the budgeted sequence returns an output, no truncation occurred: the number of queries
is the total cost of the attempts up to the first success. -/
theorem budgetedQueries_of_some {B : ℕ} {o : Fin R → Option T} {c : Fin R → ℕ} {t : T}
    (h : budgetedFirst B o c = some t) :
    ∃ k, o k = some t ∧ budgetedQueries B o c = ∑ j ∈ Finset.Iic k, c j := by
  classical
  obtain ⟨k, hk, hmin, hc⟩ := (budgetedFirst_eq_some_iff B o c t).1 h
  refine ⟨k, hk, ?_⟩
  have hran : ranAttempts o = Finset.Iic k := by
    ext j
    rw [ranAttempts, Finset.mem_filter, Finset.mem_Iic]
    constructor
    · rintro ⟨-, hj⟩
      by_contra hjk
      have hnone := hj k (not_le.1 hjk)
      rw [hk] at hnone
      exact Option.some_ne_none t hnone
    · intro hjk
      exact ⟨Finset.mem_univ _, fun i hi => hmin i (lt_of_lt_of_le hi hjk)⟩
  unfold budgetedQueries
  rw [hran, min_eq_left hc]

end BudgetedFirst

/-! ## (c) The coupling lemma -/

section Coupling

variable {Ω : Type*} [MeasurableSpace Ω] {T : Type*} [Fintype T]

/-- **(c) Coupling lemma.**  Let `f`, `g` be `Option T`-valued maps on one probability space.
If `g` agrees with `f` outside an event `E` of probability at most `p`, and `g` only changes
outputs of `f` to `none`, then the total-variation quantity
`(1/2) (ν {none} + ∑ u, |ν {some u} - c|)` of the law of `g` is at most that of the law of `f`
plus `p`. -/
theorem coupling_tv_le (P : Measure Ω) [IsProbabilityMeasure P] {f g : Ω → Option T}
    (hf : Measurable f) (hg : Measurable g) (hnone : ∀ ω, g ω = f ω ∨ g ω = none)
    {E : Set Ω} (hE : ∀ ω, g ω ≠ f ω → ω ∈ E) {p : ℝ} (hp : P.real E ≤ p) (c : ℝ) :
    (1 / 2) * ((P.map g).real {none} + ∑ u, |(P.map g).real {some u} - c|)
      ≤ (1 / 2) * ((P.map f).real {none} + ∑ u, |(P.map f).real {some u} - c|) + p := by
  classical
  have hmapf : ∀ y : Option T, (P.map f).real {y} = P.real (f ⁻¹' {y}) := fun y =>
    map_measureReal_apply hf MeasurableSet.of_discrete
  have hmapg : ∀ y : Option T, (P.map g).real {y} = P.real (g ⁻¹' {y}) := fun y =>
    map_measureReal_apply hg MeasurableSet.of_discrete
  have htot : ∀ (ν : Measure (Option T)) [IsProbabilityMeasure ν],
      ν.real {none} + ∑ u, ν.real {some u} = 1 := by
    intro ν _
    have h := sum_measureReal_singleton (μ := ν) (Finset.univ : Finset (Option T))
    rw [Fintype.sum_option, Finset.coe_univ, probReal_univ] at h
    exact h
  have hmf : ∀ y : Option T, MeasurableSet (f ⁻¹' {y}) := fun y => hf MeasurableSet.of_discrete
  have hmg : ∀ y : Option T, MeasurableSet (g ⁻¹' {y}) := fun y => hg MeasurableSet.of_discrete
  -- `g = some u` implies `f = some u`
  have hsubset : ∀ u : T, g ⁻¹' {some u} ⊆ f ⁻¹' {some u} := by
    intro u ω hω
    have hgω : g ω = some u := hω
    rcases hnone ω with h | h
    · show f ω = some u
      rw [← h]
      exact hgω
    · rw [h] at hgω
      exact absurd hgω (Option.some_ne_none u).symm
  have hd0 : ∀ u : T, 0 ≤ P.real (f ⁻¹' {some u} \ g ⁻¹' {some u}) := fun u =>
    measureReal_nonneg
  have hgu : ∀ u : T, (P.map g).real {some u}
      = (P.map f).real {some u} - P.real (f ⁻¹' {some u} \ g ⁻¹' {some u}) := by
    intro u
    rw [hmapf, hmapg, measureReal_sdiff (hsubset u) (hmg _)]
    ring
  -- the total mass moved to `none` is at most `P E`
  have hdsum : ∑ u : T, P.real (f ⁻¹' {some u} \ g ⁻¹' {some u}) ≤ p := by
    have hdisj : Pairwise
        (Function.onFun Disjoint fun u : T => f ⁻¹' {some u} \ g ⁻¹' {some u}) := by
      intro u v huv
      show Disjoint (f ⁻¹' {some u} \ g ⁻¹' {some u}) (f ⁻¹' {some v} \ g ⁻¹' {some v})
      rw [Set.disjoint_left]
      rintro ω ⟨hu, -⟩ ⟨hv, -⟩
      have hu' : f ω = some u := hu
      have hv' : f ω = some v := hv
      exact huv (Option.some.inj (hu'.symm.trans hv'))
    rw [← measureReal_iUnion_fintype hdisj fun u => (hmf _).diff (hmg _)]
    refine (measureReal_mono ?_).trans hp
    intro ω hω
    obtain ⟨u, hu, hgu'⟩ := Set.mem_iUnion.1 hω
    have hu' : f ω = some u := hu
    refine hE ω fun h => hgu' ?_
    show g ω = some u
    rw [h]
    exact hu'
  have hgnone : (P.map g).real {none} = (P.map f).real {none}
      + ∑ u : T, P.real (f ⁻¹' {some u} \ g ⁻¹' {some u}) := by
    have h1 := htot (P.map f)
    have h2 := htot (P.map g)
    simp_rw [hgu] at h2
    rw [Finset.sum_sub_distrib] at h2
    linarith
  have habs : ∀ u : T, |(P.map g).real {some u} - c|
      ≤ |(P.map f).real {some u} - c| + P.real (f ⁻¹' {some u} \ g ⁻¹' {some u}) := by
    intro u
    have hsplit : (P.map g).real {some u} - c = ((P.map f).real {some u} - c)
        - P.real (f ⁻¹' {some u} \ g ⁻¹' {some u}) := by
      rw [hgu u]
      ring
    rw [hsplit]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (hd0 u)]
  have hsum := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => habs u
  rw [Finset.sum_add_distrib] at hsum
  rw [hgnone]
  linarith

end Coupling

namespace LNFA

variable {α Q : Type*} [Finite α] [Finite Q] {A : LNFA α Q} {I : Indep α}

/-! ## Theorem 8.2 (iii): the expected number of queries of one attempt -/

/-- **Theorem 8.2 (iii).**  For valid weights `W` with `(1 - ε) C(q) ≤ h(q)` at every state
(`ε < 1`), one run of the generation procedure on a random tape makes at most `|δ| / (1 - ε)`
membership queries in expectation: the number of queries is the sum over the transitions `τ`
of the size of the set of the source of `τ`, whose mean is `C(src τ) / h(src τ)`. -/
theorem integral_genQueries_le {n : ℕ} (hn : ∀ q, A.level q ≤ n) (W : ValidW A) {ε : ℝ}
    (hε1 : ε < 1) (hW : ∀ q, (1 - ε) * (A.C I q : ℝ) ≤ W.h q) :
    ∫ ω, (A.genQueries I ω n : ℝ) ∂(A.tapeMeasure W.h W.pos W.mono n)
      ≤ (Fintype.card A.Trans : ℝ) / (1 - ε) := by
  have hε : 0 < 1 - ε := by linarith
  have h1 : ∫ ω, (A.genQueries I ω n : ℝ) ∂(A.tapeMeasure W.h W.pos W.mono n)
      = ∫ ξ, A.queries I W.h W.pos W.mono ξ ∂(A.canonTree I W.h W.pos W.mono).coins := by
    rw [← map_coinsOfTape hn, integral_map (measurable_of_finite _).aemeasurable
      (measurable_of_finite _).aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun ω => genQueries_eq_queries hn ω)
  have hterm : ∀ τ : A.Trans,
      ∫ ξ, ((A.canonTree I W.h W.pos W.mono).count (A.nodesAt I τ.1.1) ξ : ℝ)
        ∂(A.canonTree I W.h W.pos W.mono).coins ≤ 1 / (1 - ε) := by
    intro τ
    rw [(A.canonTree I W.h W.pos W.mono).integral_count (hq := W.h τ.1.1)
      (fun x hx => by show W.h x.state = W.h τ.1.1; rw [mem_nodesAt.1 hx]), card_nodesAt]
    show (A.C I τ.1.1 : ℝ) * W.h A.init / W.h τ.1.1 ≤ 1 / (1 - ε)
    rw [W.init, mul_one, div_le_div_iff₀ (W.pos _) hε, one_mul, mul_comm]
    exact hW _
  rw [h1]
  unfold queries
  rw [integral_finsetSum _ fun τ _ => Integrable.of_finite]
  calc ∑ τ : A.Trans, ∫ ξ, ((A.canonTree I W.h W.pos W.mono).count (A.nodesAt I τ.1.1) ξ : ℝ)
        ∂(A.canonTree I W.h W.pos W.mono).coins
      ≤ ∑ _τ : A.Trans, 1 / (1 - ε) := Finset.sum_le_sum fun τ _ => hterm τ
    _ = (Fintype.card A.Trans : ℝ) / (1 - ε) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-! ## The budgeted sampling phase -/

/-- The sample space of the sampling phase: `R` independent pairs (tape, index). -/
def sampleSpace (n : ℕ) (W : ValidW A) (M R : ℕ) :
    Measure (Fin R → A.Tape n × Fin M) :=
  Measure.pi fun _ : Fin R => (A.tapeMeasure W.h W.pos W.mono n).prod (uniformFin M)

lemma sampleSpace_prob (n : ℕ) (W : ValidW A) {M : ℕ} (hM0 : 0 < M) (R : ℕ) :
    IsProbabilityMeasure (sampleSpace n W M R) := by
  have hne : Nonempty (Fin M) := ⟨⟨0, hM0⟩⟩
  unfold sampleSpace
  infer_instance

/-- The outputs of the `R` attempts run on the `R` pairs (tape, index). -/
def attemptOuts (I : Indep α) (n : ℕ) (qF : Q) (M : ℕ) {R : ℕ} (x : Fin R → A.Tape n × Fin M) :
    Fin R → Option (CanWord A I qF) :=
  fun k => attemptOut (A.algTermSet I qF) (A.algOk I n qF M) (x k).1 (x k).2

/-- The number of membership queries of one attempt on the tape `ω`: the attempt stops when
more than `|δ| · M` queries would be needed. -/
def attemptCost (A : LNFA α Q) (I : Indep α) (n M : ℕ) (ω : A.Tape n) : ℕ :=
  min (A.genQueries I ω n) (Fintype.card A.Trans * M)

lemma attemptCost_le_genQueries (I : Indep α) (n M : ℕ) (ω : A.Tape n) :
    A.attemptCost I n M ω ≤ A.genQueries I ω n := min_le_left _ _

lemma attemptCost_le (I : Indep α) (n M : ℕ) (ω : A.Tape n) :
    A.attemptCost I n M ω ≤ Fintype.card A.Trans * M := min_le_right _ _

/-- **The output of the budgeted sampling phase** on the `R` pairs `x`: the output of the first
successful attempt `k₀`, provided the attempts up to `k₀` make at most `B` queries in total,
and `none` otherwise. -/
def budgetSampleOut (I : Indep α) (n : ℕ) (qF : Q) (M B : ℕ) {R : ℕ}
    (x : Fin R → A.Tape n × Fin M) : Option (CanWord A I qF) :=
  budgetedFirst B (attemptOuts I n qF M x) fun k => A.attemptCost I n M (x k).1

/-- **The number of queries of the budgeted sampling phase** on the `R` pairs `x`. -/
def budgetSampleQueries (A : LNFA α Q) (I : Indep α) (n : ℕ) (qF : Q) (M B : ℕ) {R : ℕ}
    (x : Fin R → A.Tape n × Fin M) : ℕ :=
  budgetedQueries B (attemptOuts I n qF M x) fun k => A.attemptCost I n M (x k).1

/-- **The output law of the budgeted sampling phase** with weights `W`, cap `M`, `R` attempts
and a total budget of `B` queries. -/
def budgetSampleLaw (I : Indep α) (n : ℕ) (W : ValidW A) (qF : Q) (M R B : ℕ) :
    Measure (Option (CanWord A I qF)) :=
  (sampleSpace n W M R).map (budgetSampleOut I n qF M B)

lemma budgetSampleLaw_prob (I : Indep α) (n : ℕ) (W : ValidW A) (qF : Q) {M : ℕ} (hM0 : 0 < M)
    (R B : ℕ) : IsProbabilityMeasure (budgetSampleLaw I n W qF M R B) := by
  have := sampleSpace_prob n W hM0 R
  unfold budgetSampleLaw
  infer_instance

/-- The unbudgeted sampling phase is the first success among the same `R` attempts. -/
theorem algSampleLaw_eq_map_sampleSpace (I : Indep α) (n : ℕ) (W : ValidW A) (qF : Q) {M : ℕ}
    (hM0 : 0 < M) (R : ℕ) :
    algSampleLaw I n W qF M R
      = (sampleSpace n W M R).map fun x => firstSome (attemptOuts I n qF M x) :=
  algSampleLaw_eq_map_pi I n W qF hM0 R

/-- **(d)** The budgeted sampling phase never makes more than `B` membership queries. -/
theorem budgetSampleQueries_le (I : Indep α) (n : ℕ) (qF : Q) (M B : ℕ) {R : ℕ}
    (x : Fin R → A.Tape n × Fin M) : A.budgetSampleQueries I n qF M B x ≤ B :=
  budgetedQueries_le _ _ _

/-- The budget of the sampling phase only changes outputs to `none`. -/
theorem budgetSampleOut_eq_or_none (I : Indep α) (n : ℕ) (qF : Q) (M B : ℕ) {R : ℕ}
    (x : Fin R → A.Tape n × Fin M) :
    budgetSampleOut I n qF M B x = firstSome (attemptOuts I n qF M x)
      ∨ budgetSampleOut I n qF M B x = none :=
  budgetedFirst_eq_or_none _ _ _

/-- The expected number of queries of one attempt is at most `|δ| / (1 - ε)`. -/
lemma integral_attemptCost_le {n : ℕ} (hn : ∀ q, A.level q ≤ n) (W : ValidW A) {ε : ℝ}
    (hε1 : ε < 1) (hW : ∀ q, (1 - ε) * (A.C I q : ℝ) ≤ W.h q) (M : ℕ) :
    ∫ ω, (A.attemptCost I n M ω : ℝ) ∂(A.tapeMeasure W.h W.pos W.mono n)
      ≤ (Fintype.card A.Trans : ℝ) / (1 - ε) := by
  refine le_trans (integral_mono Integrable.of_finite Integrable.of_finite fun ω => ?_)
    (integral_genQueries_le hn W hε1 hW)
  exact_mod_cast attemptCost_le_genQueries I n M ω

/-- **(b) The budget rarely changes the output.**  Let `W` be valid weights with
`(1 - ε) C(q) ≤ h(q)` at every state (`ε < 1`), `0 < M`, and `B ≥ 2 R |δ| / (1 - ε)`.  The
budgeted and the unbudgeted sampling phases have different outputs with probability at most
`exp (-R / (3 (1 - ε) M))`: the costs of the attempts divided by `|δ| M` are independent
variables in `[0, 1]` with mean at most `1 / ((1 - ε) M)`, and the outputs can only differ when
the total cost exceeds the budget (Chernoff bound). -/
theorem budget_sample_differ_le {n : ℕ} (hn : ∀ q, A.level q ≤ n) (W : ValidW A) {ε : ℝ}
    (hε1 : ε < 1) (hW : ∀ q, (1 - ε) * (A.C I q : ℝ) ≤ W.h q) (qF : Q) {M : ℕ} (hM0 : 0 < M)
    (R : ℕ) {B : ℕ} (hB : 2 * R * (Fintype.card A.Trans : ℝ) / (1 - ε) ≤ B) :
    (sampleSpace n W M R).real
        {x | budgetSampleOut I n qF M B x ≠ firstSome (attemptOuts I n qF M x)}
      ≤ Real.exp (-(R : ℝ) / (3 * (1 - ε) * M)) := by
  classical
  have hprob := sampleSpace_prob n W hM0 R
  have hne : Nonempty (Fin M) := ⟨⟨0, hM0⟩⟩
  have hε : 0 < 1 - ε := by linarith
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM0
  rcases Nat.eq_zero_or_pos (Fintype.card A.Trans) with hT | hT
  · -- no transition: no query is ever made
    have hempty : {x : Fin R → A.Tape n × Fin M |
        budgetSampleOut I n qF M B x ≠ firstSome (attemptOuts I n qF M x)} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun x hx => hx ?_
      refine budgetedFirst_eq_of_total_le _ _ _ ?_
      have hzero : ∀ k, A.attemptCost I n M (x k).1 = 0 := fun k =>
        Nat.le_zero.1 ((attemptCost_le I n M (x k).1).trans (by rw [hT, zero_mul]))
      rw [Finset.sum_eq_zero fun k _ => hzero k]
      exact Nat.zero_le _
    rw [hempty, measureReal_empty]
    exact (Real.exp_pos _).le
  · have hTpos : (0 : ℝ) < Fintype.card A.Trans := by exact_mod_cast hT
    have hTM : (0 : ℝ) < (Fintype.card A.Trans : ℝ) * M := mul_pos hTpos hMpos
    have hY0 : ∀ p : A.Tape n × Fin M,
        0 ≤ (A.attemptCost I n M p.1 : ℝ) / ((Fintype.card A.Trans : ℝ) * M) := fun p =>
      div_nonneg (Nat.cast_nonneg _) hTM.le
    have hY1 : ∀ p : A.Tape n × Fin M,
        (A.attemptCost I n M p.1 : ℝ) / ((Fintype.card A.Trans : ℝ) * M) ≤ 1 := by
      intro p
      rw [div_le_one hTM]
      exact_mod_cast attemptCost_le I n M p.1
    have hYE : ∫ p : A.Tape n × Fin M,
        (A.attemptCost I n M p.1 : ℝ) / ((Fintype.card A.Trans : ℝ) * M)
          ∂((A.tapeMeasure W.h W.pos W.mono n).prod (uniformFin M))
        ≤ 1 / ((1 - ε) * M) := by
      have h1 := integral_fun_fst (μ := A.tapeMeasure W.h W.pos W.mono n) (ν := uniformFin M)
        fun ω => (A.attemptCost I n M ω : ℝ) / ((Fintype.card A.Trans : ℝ) * M)
      rw [h1, probReal_univ, one_smul, integral_div,
        div_le_div_iff₀ hTM (mul_pos hε hMpos), one_mul]
      have h2 := integral_attemptCost_le (I := I) hn W hε1 hW M
      rw [le_div_iff₀ hε] at h2
      nlinarith
    have hch := chernoff_pi
      (fun _ : Fin R => (A.tapeMeasure W.h W.pos W.mono n).prod (uniformFin M))
      (fun _ p => (A.attemptCost I n M p.1 : ℝ) / ((Fintype.card A.Trans : ℝ) * M))
      (fun _ => Measurable.of_discrete) (fun _ => hY0) (fun _ => hY1) (fun _ => hYE)
    have hsub : {x : Fin R → A.Tape n × Fin M |
          budgetSampleOut I n qF M B x ≠ firstSome (attemptOuts I n qF M x)}
        ⊆ {x | 2 * (R : ℝ) * (1 / ((1 - ε) * M))
          ≤ ∑ k, (A.attemptCost I n M (x k).1 : ℝ) / ((Fintype.card A.Trans : ℝ) * M)} := by
      intro x hx
      by_contra hcon
      refine hx (budgetedFirst_eq_of_total_le _ _ _ ?_)
      have hlt : ∑ k, (A.attemptCost I n M (x k).1 : ℝ) / ((Fintype.card A.Trans : ℝ) * M)
          < 2 * (R : ℝ) * (1 / ((1 - ε) * M)) := not_le.1 hcon
      rw [← Finset.sum_div, div_lt_iff₀ hTM] at hlt
      have hB' : 2 * (R : ℝ) * (1 / ((1 - ε) * M)) * ((Fintype.card A.Trans : ℝ) * M)
          = 2 * R * (Fintype.card A.Trans : ℝ) / (1 - ε) := by
        field_simp
      rw [hB'] at hlt
      have hle : ((∑ k, A.attemptCost I n M (x k).1 : ℕ) : ℝ) ≤ (B : ℝ) := by
        rw [Nat.cast_sum]
        exact (hlt.trans_le hB).le
      exact_mod_cast hle
    refine (measureReal_mono hsub).trans (hch.trans (le_of_eq ?_))
    congr 1
    field_simp

/-- **(b) with the parameters of Algorithm 4.**  For weights with `C(q) / 2 ≤ h(q)` at every
state and the budget `4 R |δ|`, the budgeted and the unbudgeted sampling phases have different
outputs with probability at most `exp (-2R / (3M))`. -/
theorem budget_sample_differ_le_half {n : ℕ} (hn : ∀ q, A.level q ≤ n) (W : ValidW A)
    (hW : ∀ q, (1 - 1 / 2) * (A.C I q : ℝ) ≤ W.h q) (qF : Q) {M : ℕ} (hM0 : 0 < M) (R : ℕ) :
    (sampleSpace n W M R).real
        {x | budgetSampleOut I n qF M (4 * R * Fintype.card A.Trans) x
          ≠ firstSome (attemptOuts I n qF M x)}
      ≤ Real.exp (-(2 * R : ℝ) / (3 * M)) := by
  have hB : 2 * R * (Fintype.card A.Trans : ℝ) / (1 - 1 / 2)
      ≤ ((4 * R * Fintype.card A.Trans : ℕ) : ℝ) := by
    push_cast
    apply le_of_eq
    ring
  have h := budget_sample_differ_le (I := I) hn W (ε := 1 / 2) (by norm_num) hW qF hM0 R hB
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM0
  have hexp : -(R : ℝ) / (3 * (1 - 1 / 2) * M) = -(2 * R : ℝ) / (3 * M) := by
    field_simp
    ring
  rw [hexp] at h
  exact h

/-- **(c) for the sampling phase.**  Under the hypotheses of `budget_sample_differ_le`, the
total-variation quantity of the budgeted sampling phase is at most that of the unbudgeted
sampling phase plus `exp (-R / (3 (1 - ε) M))`. -/
theorem budget_sample_tv_le {n : ℕ} (hn : ∀ q, A.level q ≤ n) (W : ValidW A) {ε : ℝ}
    (hε1 : ε < 1) (hW : ∀ q, (1 - ε) * (A.C I q : ℝ) ≤ W.h q) (qF : Q) {M : ℕ} (hM0 : 0 < M)
    (R : ℕ) {B : ℕ} (hB : 2 * R * (Fintype.card A.Trans : ℝ) / (1 - ε) ≤ B) (c : ℝ) :
    (1 / 2) * ((budgetSampleLaw I n W qF M R B).real {none}
        + ∑ u : CanWord A I qF, |(budgetSampleLaw I n W qF M R B).real {some u} - c|)
      ≤ (1 / 2) * ((algSampleLaw I n W qF M R).real {none}
        + ∑ u : CanWord A I qF, |(algSampleLaw I n W qF M R).real {some u} - c|)
        + Real.exp (-(R : ℝ) / (3 * (1 - ε) * M)) := by
  have hprob := sampleSpace_prob n W hM0 R
  rw [algSampleLaw_eq_map_sampleSpace I n W qF hM0 R]
  exact coupling_tv_le (sampleSpace n W M R) Measurable.of_discrete Measurable.of_discrete
    (fun x => budgetSampleOut_eq_or_none I n qF M B x) (fun x hx => hx)
    (budget_sample_differ_le hn W hε1 hW qF hM0 R hB) c

/-- **(c) with the parameters of Algorithm 4.**  For weights with `C(q) / 2 ≤ h(q)` at every
state and the budget `4 R |δ|`, the total-variation quantity of the budgeted sampling phase is
at most that of the unbudgeted sampling phase plus `exp (-2R / (3M))`. -/
theorem budget_sample_tv_le_half {n : ℕ} (hn : ∀ q, A.level q ≤ n) (W : ValidW A)
    (hW : ∀ q, (1 - 1 / 2) * (A.C I q : ℝ) ≤ W.h q) (qF : Q) {M : ℕ} (hM0 : 0 < M) (R : ℕ)
    (c : ℝ) :
    (1 / 2) * ((budgetSampleLaw I n W qF M R (4 * R * Fintype.card A.Trans)).real {none}
        + ∑ u : CanWord A I qF,
            |(budgetSampleLaw I n W qF M R (4 * R * Fintype.card A.Trans)).real {some u} - c|)
      ≤ (1 / 2) * ((algSampleLaw I n W qF M R).real {none}
        + ∑ u : CanWord A I qF, |(algSampleLaw I n W qF M R).real {some u} - c|)
        + Real.exp (-(2 * R : ℝ) / (3 * M)) := by
  have hB : 2 * R * (Fintype.card A.Trans : ℝ) / (1 - 1 / 2)
      ≤ ((4 * R * Fintype.card A.Trans : ℕ) : ℝ) := by
    push_cast
    apply le_of_eq
    ring
  have h := budget_sample_tv_le (I := I) hn W (ε := 1 / 2) (by norm_num) hW qF hM0 R hB c
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM0
  have hexp : -(R : ℝ) / (3 * (1 - 1 / 2) * M) = -(2 * R : ℝ) / (3 * M) := by
    field_simp
    ring
  rw [hexp] at h
  exact h

end LNFA

end CountingToSampling

/-! ## Axiom audit -/

#print axioms CountingToSampling.chernoff_pi
#print axioms CountingToSampling.budgetedFirst_eq_some_iff
#print axioms CountingToSampling.budgetedFirst_eq_or_none
#print axioms CountingToSampling.budgetedFirst_eq_of_total_le
#print axioms CountingToSampling.budgetedQueries_le
#print axioms CountingToSampling.budgetedQueries_of_some
#print axioms CountingToSampling.coupling_tv_le
#print axioms CountingToSampling.LNFA.integral_genQueries_le
#print axioms CountingToSampling.LNFA.algSampleLaw_eq_map_sampleSpace
#print axioms CountingToSampling.LNFA.budgetSampleQueries_le
#print axioms CountingToSampling.LNFA.budget_sample_differ_le
#print axioms CountingToSampling.LNFA.budget_sample_differ_le_half
#print axioms CountingToSampling.LNFA.budget_sample_tv_le
#print axioms CountingToSampling.LNFA.budget_sample_tv_le_half
