import CountingToSampling.EndToEnd

/-!
# The budgeted counter, monotone weights and medians over independent runs

This file formalizes Section 9.3 of the paper ("A query budget and amplification"):
Lemma 9.7 (`lem:budget`), Lemma 9.8 (`lem:monoh`) and Proposition 9.9 (`prop:pre`).

## Definitions

* `Accurate I ε W`: the weights `W : ValidW A` are `ε`-accurate at every state.
* `budgetOut b s`: the output of a budgeted run whose unbudgeted run ends in the state `s`:
  `some s.weights` if the run made at most `b` queries, `none` otherwise.  (A run that stops
  before the first query that would exceed the budget has exactly this output.)
  `budgetCost b s = min s.cost b`: its number of queries.
* `A.budgetedCounterLaw I n γ β b`: the output law of one budgeted run of the counter.
* `A.monoH h₀`, `monoW h₀ : ValidW A`: the monotone weights of Lemma 9.8, in closed form:
  `h q = max 1 (sup of h₀ p over the states p ≠ init with a path to q)`.
* `runVal`, `medH`, `medW out`: the weights computed from `κ` runs: coordinatewise medians
  (`med`; a run that returned `none` contributes `0`) followed by `monoW`.
* `CountableSupport μ`: the measure `μ` is carried by a countable set.

## Results

* `alg_counter_accurate'`: `alg_counter_accurate` without the hypothesis `1 ≤ β` (it follows
  from the lower bound on `β` when `n ≥ 1`; for `n = 0` every valid weight vector is accurate).
* **Lemma 9.7** `budgeted_counter_fail_le`, `budgeted_counter_accurate`: with
  `γ ≥ 2 ln(8|Q|) / ln(16/7)` and `b ≥ 8 γ β n |δ| / (1 - ε)`, a budgeted run returns
  `ε`-accurate weights with probability at least `3/4`.
* **Lemma 9.8** `monoW` (validity is the structure), `monoW_h_eq_max` (the recursion
  `h q = max (h₀ q) (max of h over the predecessors)` for `q ≠ init`, the maximum over no
  predecessor being `1`, as in `ValidW.g`), `monoW_accurate`.
* **Proposition 9.9** `medW_fail_le`: if one run is accurate except with probability `p ≤ 1/2`,
  the weights `medW` of `κ` independent runs are accurate except with probability
  `(√(4p(1-p)))^κ = (4p(1-p))^(κ/2)`.  `sqrt_three_quarters_pow_le`: for `p = 1/4` this is at
  most `δ₁` when `κ ≥ 7 ln(1/δ₁)`.  `preprocess_fail_le`: Lemma 9.7 and Proposition 9.9
  combined.
* `counterLaw_countableSupport`, `budgetedCounterLaw_countableSupport`,
  `aemeasurable_pi_of_countableSupport`: the law of the counter is carried by a countable set,
  so every function of `κ` independent runs is a.e. measurable.  This is what makes the law of
  `medW` (a pushforward by a function defined with a choice of medians) well defined.

There is no `sorry` and no axiom beyond `propext`, `Classical.choice`, `Quot.sound`.

## Deviations from the paper

* Lemma 9.7 is stated for every `β` with `8 (1 + ε) K n ≤ β ε²`, every
  `γ ≥ 2 ln(8|Q|) / ln(16/7)` and every `b ≥ 8 γ β n |δ| / (1 - ε)` (the paper takes the
  ceilings).  The hypothesis `1 ≤ β` of `alg_counter_accurate` is not needed.
* Proposition 9.9 is stated for `p ≤ 1/2` (the paper has `p < 1/2`; for `p = 1/2` the bound is
  `1`), and for one fixed choice of medians `med`.
* `monoW h₀` is valid for every `h₀ : Q → ℝ`, also with negative values.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable section

namespace CountingToSampling

/-! ## Measures carried by a countable set -/

section Countable

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The measure `μ` is carried by a countable set. -/
def CountableSupport (μ : Measure X) : Prop := ∃ S : Set X, S.Countable ∧ μ Sᶜ = 0

/-- The pushforward of a measure carried by a countable set is carried by a countable set. -/
lemma CountableSupport.map [MeasurableSingletonClass Y] {μ : Measure X}
    (hμ : CountableSupport μ) {f : X → Y} (hf : Measurable f) : CountableSupport (μ.map f) := by
  obtain ⟨S, hS, hS0⟩ := hμ
  refine ⟨f '' S, hS.image f, ?_⟩
  rw [Measure.map_apply hf (hS.image f).measurableSet.compl]
  refine measure_mono_null ?_ hS0
  intro x hx hxS
  exact hx ⟨x, hxS, rfl⟩

/-- **Every function of finitely many independent draws from a measure carried by a countable
set is a.e. measurable** for the product measure. -/
theorem aemeasurable_pi_of_countableSupport [MeasurableSingletonClass X] [Nonempty Y]
    {μ : Measure X} [SigmaFinite μ] (hμ : CountableSupport μ) {κ : ℕ} (f : (Fin κ → X) → Y) :
    AEMeasurable f (Measure.pi fun _ : Fin κ => μ) := by
  classical
  obtain ⟨S, hS, hS0⟩ := hμ
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  have hcount : (Set.univ.pi fun _ : Fin κ => S).Countable := Set.countable_univ_pi fun _ => hS
  have hnull : (Measure.pi fun _ : Fin κ => μ) (Set.univ.pi fun _ : Fin κ => S)ᶜ = 0 := by
    have hsub : (Set.univ.pi fun _ : Fin κ => S)ᶜ ⊆ ⋃ i : Fin κ, Function.eval i ⁻¹' Sᶜ := by
      intro x hx
      by_contra hcon
      refine hx fun i _ => ?_
      by_contra hi
      exact hcon (Set.mem_iUnion.2 ⟨i, hi⟩)
    refine measure_mono_null hsub ((measure_iUnion_null_iff).2 fun i => ?_)
    exact Measure.pi_eval_preimage_null _ hS0
  refine ⟨fun x => if x ∈ Set.univ.pi fun _ : Fin κ => S then f x else y₀, ?_, ?_⟩
  · refine (measurable_const (a := y₀)).measurable_of_countable_ne (hcount.mono ?_)
    intro x hx
    by_contra hxS
    exact hx (ite_eq_right hxS).symm
  · refine Filter.eventuallyEq_of_mem (mem_ae_iff.2 hnull) fun x hx => ?_
    exact (ite_eq_left hx).symm

end Countable

namespace LNFA

variable {α Q : Type*} [Finite α] [Finite Q] {A : LNFA α Q} {I : Indep α}

/-- The weights `W` are `ε`-accurate at every state. -/
def Accurate (I : Indep α) (ε : ℝ) (W : ValidW A) : Prop :=
  ∀ q, (1 - ε) * (A.C I q : ℝ) ≤ W.h q ∧ W.h q ≤ (1 + ε) * (A.C I q : ℝ)

/-! ## Lemma 9.7: one budgeted run of the counter -/

/-- The output of a budgeted run of the counter whose unbudgeted run ends in the state `s`:
the weights if at most `b` queries were made, `none` otherwise. -/
def budgetOut (b : ℝ) (s : CState A) : Option (ValidW A) :=
  if (s.cost : ℝ) ≤ b then some s.weights else none

/-- The number of queries of a budgeted run: the run stops before the query that would exceed
the budget. -/
def budgetCost (b : ℝ) (s : CState A) : ℝ := min (s.cost : ℝ) b

omit [Finite α] [Finite Q] in
lemma budgetCost_le (b : ℝ) (s : CState A) : budgetCost b s ≤ b := min_le_right _ _

/-- **The output law of one budgeted run of the counter** (Lemma 9.7): the counter with the
imperative generation procedure, stopped with output `none` before the first query that would
exceed the budget `b`. -/
def budgetedCounterLaw (A : LNFA α Q) (I : Indep α) (n γ β : ℕ) (b : ℝ) :
    Measure (Option (ValidW A)) :=
  (A.algCounterLaw I n γ β).map (budgetOut b)

instance budgetedCounterLaw_prob (I : Indep α) (n γ β : ℕ) (b : ℝ) :
    IsProbabilityMeasure (A.budgetedCounterLaw I n γ β b) := by
  unfold budgetedCounterLaw
  infer_instance

/-- The probability of an event of the output of a budgeted run. -/
lemma budgetedCounterLaw_real (I : Indep α) (n γ β : ℕ) (b : ℝ) (F : Set (Option (ValidW A))) :
    (A.budgetedCounterLaw I n γ β b).real F
      = (A.algCounterLaw I n γ β).real {s | budgetOut b s ∈ F} := by
  unfold budgetedCounterLaw
  rw [map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete]
  rfl

/-- **Accuracy of the algorithmic counter without the hypothesis `1 ≤ β`.**  For `n ≥ 1` it
follows from `8 (1 + ε) K n ≤ β ε²`; for `n = 0` every valid weight vector is accurate. -/
theorem alg_counter_accurate' {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {ε : ℝ} (hε0 : 0 < ε) {K : ℕ}
    (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t) {β : ℕ}
    (hβ : 8 * (1 + ε) * K * n ≤ β * ε ^ 2) (γ : ℕ) :
    (A.algCounterLaw I n γ β).real {s | ¬ Accurate I ε s.weights}
      ≤ (Nat.card Q : ℝ) * Real.sqrt (7 / 16) ^ γ := by
  rcases Nat.eq_zero_or_pos n with hn0 | hn0
  · have hempty : {s : CState A | ¬ Accurate I ε s.weights} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun s hs => hs fun q => ?_
      exact accUpTo_zero hreach hε0.le s.weights q (hn0 ▸ hn q)
    rw [hempty, measureReal_empty]
    positivity
  · have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast one_le_factBound hreach hK
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
    have hβ1 : 1 ≤ β := by
      by_contra hcon
      have hβ0 : β = 0 := by omega
      rw [hβ0, Nat.cast_zero, zero_mul] at hβ
      have hpos : 0 < 8 * (1 + ε) * (K : ℝ) * n := by positivity
      linarith
    exact alg_counter_accurate hn hreach hε0 hK hβ1 hβ γ

/-- **Lemma 9.7, failure form.**  Let `β ≥ 8 (1 + ε) K n / ε²`, `γ ≥ 2 ln(8|Q|) / ln(16/7)` and
`b ≥ 8 γ β n |δ| / (1 - ε)`.  A budgeted run of the counter fails to return `ε`-accurate
weights with probability at most `1/4`: the unbudgeted run is inaccurate with probability at
most `1/8`, and it is accurate but over budget with probability at most `1/8` by Markov's
inequality. -/
theorem budgeted_counter_fail_le {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {K : ℕ}
    (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t) {β : ℕ}
    (hβ : 8 * (1 + ε) * K * n ≤ β * ε ^ 2) {γ : ℕ}
    (hγ : 2 * Real.log (8 * Nat.card Q) / Real.log (16 / 7) ≤ γ) {b : ℝ}
    (hb : 8 * ((γ * β * n * Fintype.card A.Trans : ℝ) / (1 - ε)) ≤ b) :
    (A.budgetedCounterLaw I n γ β b).real {o | ¬ ∃ W, o = some W ∧ Accurate I ε W}
      ≤ 1 / 4 := by
  classical
  have hε : 0 < 1 - ε := by linarith
  have hBd0 : 0 ≤ (γ * β * n * Fintype.card A.Trans : ℝ) / (1 - ε) := by positivity
  have hb0 : 0 ≤ b := by linarith
  -- the failure event, in terms of the state of the unbudgeted run
  have hset : {s : CState A | budgetOut b s ∈ {o | ¬ ∃ W, o = some W ∧ Accurate I ε W}}
      = {s | ¬ (Accurate I ε s.weights ∧ (s.cost : ℝ) ≤ b)} := by
    ext s
    show (¬ ∃ W, budgetOut b s = some W ∧ Accurate I ε W)
      ↔ ¬ (Accurate I ε s.weights ∧ (s.cost : ℝ) ≤ b)
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨W, hW, hacc⟩
      by_cases hc : (s.cost : ℝ) ≤ b
      · have hW' : some s.weights = some W := by
          rw [← hW, budgetOut, ite_eq_left hc]
        rw [Option.some.inj hW']
        exact ⟨hacc, hc⟩
      · have hW' : (none : Option (ValidW A)) = some W := by
          rw [← hW, budgetOut, ite_eq_right hc]
        exact absurd hW' (Option.some_ne_none W).symm
    · rintro ⟨hacc, hc⟩
      exact ⟨s.weights, by rw [budgetOut, ite_eq_left hc], hacc⟩
  rw [budgetedCounterLaw_real, hset]
  have hsub : {s : CState A | ¬ (Accurate I ε s.weights ∧ (s.cost : ℝ) ≤ b)}
      ⊆ {s | ¬ Accurate I ε s.weights} ∪ {s | Accurate I ε s.weights ∧ b < (s.cost : ℝ)} := by
    intro s hs
    by_cases hacc : Accurate I ε s.weights
    · exact Or.inr ⟨hacc, not_le.1 fun hc => hs ⟨hacc, hc⟩⟩
    · exact Or.inl hacc
  -- the unbudgeted run is inaccurate with probability at most `1/8`
  have h1 : (A.algCounterLaw I n γ β).real {s | ¬ Accurate I ε s.weights} ≤ 1 / 8 := by
    refine (alg_counter_accurate' hn hreach hε0 hK hβ γ).trans ?_
    refine mul_sqrt_pow_le_of_log_le (by norm_num) ?_
    have h8 : (Nat.card Q : ℝ) / (1 / 8) = 8 * Nat.card Q := by ring
    rw [h8]
    exact hγ
  -- Markov's inequality for the cost on the event of accuracy
  have h2 : (A.algCounterLaw I n γ β).real {s | Accurate I ε s.weights ∧ b < (s.cost : ℝ)}
      ≤ 1 / 8 := by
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
    have hsub2 : {s : CState A | Accurate I ε s.weights ∧ b < (s.cost : ℝ)}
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
    exact (measureReal_mono hsub2).trans hP
  calc (A.algCounterLaw I n γ β).real {s | ¬ (Accurate I ε s.weights ∧ (s.cost : ℝ) ≤ b)}
      ≤ (A.algCounterLaw I n γ β).real ({s | ¬ Accurate I ε s.weights}
          ∪ {s | Accurate I ε s.weights ∧ b < (s.cost : ℝ)}) := measureReal_mono hsub
    _ ≤ (A.algCounterLaw I n γ β).real {s | ¬ Accurate I ε s.weights}
          + (A.algCounterLaw I n γ β).real {s | Accurate I ε s.weights ∧ b < (s.cost : ℝ)} :=
        measureReal_union_le _ _
    _ ≤ 1 / 8 + 1 / 8 := add_le_add h1 h2
    _ = 1 / 4 := by norm_num

/-- **Lemma 9.7 (budgeted run).**  Under the hypotheses of `budgeted_counter_fail_le`, a
budgeted run of the counter returns `ε`-accurate weights with probability at least `3/4`. -/
theorem budgeted_counter_accurate {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {K : ℕ}
    (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t) {β : ℕ}
    (hβ : 8 * (1 + ε) * K * n ≤ β * ε ^ 2) {γ : ℕ}
    (hγ : 2 * Real.log (8 * Nat.card Q) / Real.log (16 / 7) ≤ γ) {b : ℝ}
    (hb : 8 * ((γ * β * n * Fintype.card A.Trans : ℝ) / (1 - ε)) ≤ b) :
    3 / 4 ≤ (A.budgetedCounterLaw I n γ β b).real {o | ∃ W, o = some W ∧ Accurate I ε W} := by
  have h := budgeted_counter_fail_le hn hreach hε0 hε1 hK hβ hγ hb
  have hcompl : {o : Option (ValidW A) | ¬ ∃ W, o = some W ∧ Accurate I ε W}
      = {o | ∃ W, o = some W ∧ Accurate I ε W}ᶜ := rfl
  rw [hcompl, probReal_compl_eq_one_sub MeasurableSet.of_discrete] at h
  linarith

/-! ## The law of the counter is carried by a countable set -/

/-- The law of the state of the counter is carried by a countable set: every round draws from a
countable set of run sizes. -/
theorem counterLaw_countableSupport (G : ℕ → ValidW A → Measure (Q → ℕ)) (γ β i : ℕ) :
    CountableSupport (counterLaw G γ β i) := by
  induction i with
  | zero =>
    have hmem : (⟨ValidW.ones, 0⟩ : CState A) ∉ ({⟨ValidW.ones, 0⟩} : Set (CState A))ᶜ :=
      fun h => h (Set.mem_singleton _)
    refine ⟨{⟨ValidW.ones, 0⟩}, Set.countable_singleton _, ?_⟩
    rw [counterLaw_zero, Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Set.indicator_of_notMem hmem]
  | succ i ih =>
    obtain ⟨S, hS, hS0⟩ := ih
    refine ⟨⋃ s ∈ S, Set.range (stepState (γ := γ) (β := β) (i + 1) s),
      hS.biUnion fun s _ => Set.countable_range _, ?_⟩
    rw [counterLaw_succ,
      Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
      lintegral_eq_zero_iff Measurable.of_discrete]
    refine Filter.eventuallyEq_of_mem (mem_ae_iff.2 hS0) fun s hs => ?_
    show (roundLaw G γ β (i + 1) s.weights).map (stepState (i + 1) s)
      (⋃ s ∈ S, Set.range (stepState (γ := γ) (β := β) (i + 1) s))ᶜ = 0
    rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    have hempty : stepState (γ := γ) (β := β) (i + 1) s ⁻¹'
        (⋃ s ∈ S, Set.range (stepState (γ := γ) (β := β) (i + 1) s))ᶜ = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun runs hruns => hruns ?_
      exact Set.mem_biUnion hs ⟨runs, rfl⟩
    rw [hempty, measure_empty]

/-- The output law of a budgeted run of the counter is carried by a countable set. -/
theorem budgetedCounterLaw_countableSupport (I : Indep α) (n γ β : ℕ) (b : ℝ) :
    CountableSupport (A.budgetedCounterLaw I n γ β b) :=
  (counterLaw_countableSupport (A.Galg I n) γ β n).map Measurable.of_discrete

/-! ## Lemma 9.8: monotone weights -/

section Mono

omit [Finite α] [Finite Q] in
/-- A path into the initial state is empty. -/
lemma Path.eq_init {p : Q} {v : List α} (hv : A.Path p v A.init) : p = A.init := by
  rcases hv with _ | ⟨_, hδ⟩
  · rfl
  · have h := A.level_δ hδ
    rw [A.level_init] at h
    exact absurd h (Nat.succ_ne_zero _).symm

omit [Finite Q] in
/-- The counts are nondecreasing along paths. -/
lemma C_le_of_path {p q : Q} {v : List α} (hv : A.Path p v q) : A.C I p ≤ A.C I q := by
  induction hv with
  | nil => exact le_rfl
  | snoc _ hδ ih => exact ih.trans (C_mono hδ)

/-- **The monotone weights of Lemma 9.8, in closed form**: `1` or the largest value of `h₀` at
a state other than the initial state with a path to `q` (the state `q` included). -/
def monoH (A : LNFA α Q) (h₀ : Q → ℝ) (q : Q) : ℝ :=
  sSup (insert 1 (h₀ '' {p | p ≠ A.init ∧ ∃ v, A.Path p v q}))

variable (h₀ : Q → ℝ)

omit [Finite α] in
lemma monoH_bddAbove (q : Q) :
    BddAbove (insert (1 : ℝ) (h₀ '' {p | p ≠ A.init ∧ ∃ v, A.Path p v q})) :=
  (((Set.toFinite _).image h₀).insert 1).bddAbove

omit [Finite α] in
lemma one_le_monoH (q : Q) : 1 ≤ A.monoH h₀ q :=
  le_csSup (monoH_bddAbove h₀ q) (Set.mem_insert _ _)

omit [Finite α] in
lemma le_monoH {p q : Q} (hp : p ≠ A.init) {v : List α} (hv : A.Path p v q) :
    h₀ p ≤ A.monoH h₀ q :=
  le_csSup (monoH_bddAbove h₀ q) (Set.mem_insert_of_mem _ ⟨p, ⟨hp, v, hv⟩, rfl⟩)

omit [Finite α] [Finite Q] in
lemma monoH_le {q : Q} {c : ℝ} (h1 : 1 ≤ c)
    (hc : ∀ p, p ≠ A.init → ∀ v, A.Path p v q → h₀ p ≤ c) : A.monoH h₀ q ≤ c := by
  refine csSup_le (Set.insert_nonempty _ _) ?_
  rintro x (rfl | ⟨p, ⟨hp, v, hv⟩, rfl⟩)
  · exact h1
  · exact hc p hp v hv

omit [Finite α] in
lemma monoH_mono {p q : Q} {a : α} (hδ : A.δ p a q) : A.monoH h₀ p ≤ A.monoH h₀ q :=
  monoH_le h₀ (one_le_monoH h₀ q) fun _ hr _ hv => le_monoH h₀ hr (hv.snoc hδ)

omit [Finite α] in
lemma monoH_init : A.monoH h₀ A.init = 1 :=
  le_antisymm (monoH_le h₀ le_rfl fun _ hp _ hv => absurd (Path.eq_init hv) hp)
    (one_le_monoH h₀ A.init)

/-- **Lemma 9.8, validity.**  The monotone weights built from an arbitrary `h₀ : Q → ℝ` are
valid: positive, `1` at the initial state and nondecreasing along transitions. -/
def monoW : ValidW A where
  h := A.monoH h₀
  pos q := one_pos.trans_le (one_le_monoH h₀ q)
  mono hδ := monoH_mono h₀ hδ
  init := monoH_init h₀

omit [Finite α] in
@[simp] lemma monoW_h (q : Q) : (monoW h₀ : ValidW A).h q = A.monoH h₀ q := rfl

omit [Finite α] in
/-- **Lemma 9.8, the recursion of the paper.**  For `q ≠ init`,
`h q = max (h₀ q) (max of h p over the transitions (p, a, q))`, where the maximum over the
predecessors is `ValidW.g` (it is `1` if `q` has no predecessor). -/
theorem monoW_h_eq_max {q : Q} (hq : q ≠ A.init) :
    (monoW h₀ : ValidW A).h q = max (h₀ q) ((monoW h₀ : ValidW A).g q) := by
  classical
  have hg1 : 1 ≤ (monoW h₀ : ValidW A).g q := by
    unfold ValidW.g
    split_ifs with hne
    · obtain ⟨p, hp⟩ := hne
      exact (one_le_monoH h₀ p).trans (Finset.le_sup' (monoW h₀ : ValidW A).h hp)
    · exact le_rfl
  refine le_antisymm (monoH_le h₀ (le_max_of_le_right hg1) fun p hp v hv => ?_) ?_
  · rcases hv with _ | ⟨hv', hδ⟩
    · exact le_max_left _ _
    · exact le_max_of_le_right ((le_monoH h₀ hp hv').trans ((monoW h₀ : ValidW A).le_g hδ))
  · exact max_le (le_monoH h₀ hq (Path.nil q))
      ((monoW h₀ : ValidW A).g_le (one_le_monoH h₀ q) fun p a hδ => monoH_mono h₀ hδ)

variable {h₀}

/-- **Lemma 9.8, accuracy.**  If every state is reachable and `h₀` is within `(1 ± ε) C` at
every state, then the monotone weights are `ε`-accurate: the lower bound holds because
`h ≥ h₀` away from the initial state, the upper bound because the counts are nondecreasing
along paths. -/
theorem monoW_accurate (hreach : ∀ q, (A.traces I q).Nonempty) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hacc : ∀ q, (1 - ε) * (A.C I q : ℝ) ≤ h₀ q ∧ h₀ q ≤ (1 + ε) * (A.C I q : ℝ)) :
    Accurate I ε (monoW h₀ : ValidW A) := by
  intro q
  have hCq : (1 : ℝ) ≤ A.C I q := by exact_mod_cast C_pos_of_nonempty (hreach q)
  constructor
  · by_cases hq : q = A.init
    · show (1 - ε) * (A.C I q : ℝ) ≤ A.monoH h₀ q
      rw [hq, monoH_init, C_init, Nat.cast_one, mul_one]
      linarith
    · exact (hacc q).1.trans (le_monoH h₀ hq (Path.nil q))
  · refine monoH_le h₀ (by nlinarith) fun p _ v hv => ?_
    have hC : (A.C I p : ℝ) ≤ A.C I q := by exact_mod_cast C_le_of_path hv
    exact (hacc p).2.trans (mul_le_mul_of_nonneg_left hC (by linarith))

end Mono

/-! ## Proposition 9.9: medians over independent runs -/

section Medians

/-- The value contributed by a run at the state `q`: its weight, or `0` if the run returned
`none`. -/
def runVal (o : Option (ValidW A)) (q : Q) : ℝ :=
  match o with
  | some W => W.h q
  | none => 0

/-- The coordinatewise medians of `κ` runs. -/
def medH {κ : ℕ} (out : Fin κ → Option (ValidW A)) (q : Q) : ℝ :=
  med fun i => runVal (out i) q

/-- **The weights of Proposition 9.9**: coordinatewise medians of the `κ` runs, made monotone
by Lemma 9.8.  They are always valid. -/
def medW {κ : ℕ} (out : Fin κ → Option (ValidW A)) : ValidW A := monoW (medH out)

/-- **Proposition 9.9 (preprocessing).**  Consider a randomized procedure with output law `μ`
on `Option (ValidW A)` that returns `ε`-accurate weights except with probability `p ≤ 1/2`.
The weights `medW` computed from `κ` independent runs are `ε`-accurate except with probability
`(√(4p(1-p)))^κ`.  No union bound over the states is taken. -/
theorem medW_fail_le (μ : Measure (Option (ValidW A))) [IsProbabilityMeasure μ]
    (hreach : ∀ q, (A.traces I q).Nonempty) {ε : ℝ} (hε0 : 0 ≤ ε) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ 1 / 2) (hμ : μ.real {o | ¬ ∃ W, o = some W ∧ Accurate I ε W} ≤ p) (κ : ℕ) :
    (Measure.pi fun _ : Fin κ => μ).real {out | ¬ Accurate I ε (medW out)}
      ≤ Real.sqrt (4 * p * (1 - p)) ^ κ := by
  have hQ : Countable Q := Finite.to_countable
  have hfail : μ.real {o | ∀ q, (1 - ε) * (A.C I q : ℝ) ≤ runVal o q
      ∧ runVal o q ≤ (1 + ε) * (A.C I q : ℝ)}ᶜ ≤ p := by
    refine (measureReal_mono ?_).trans hμ
    rintro o ho ⟨W, rfl, hacc⟩
    exact ho hacc
  refine (measureReal_mono ?_).trans
    (coordinatewise_median_fail μ runVal (fun _ => Measurable.of_discrete)
      (fun q => (1 - ε) * (A.C I q : ℝ)) (fun q => (1 + ε) * (A.C I q : ℝ)) hp0 hp hfail κ)
  intro out hout hall
  exact hout (monoW_accurate hreach hε0 fun q => hall q _ (isMedian_med _))

omit [Finite α] [Finite Q] in
lemma two_sevenths_le_log : 2 / 7 ≤ Real.log (4 / 3) := by
  have h := Real.le_log_one_add_of_nonneg (x := 1 / 3) (by norm_num)
  norm_num at h
  linarith

omit [Finite α] [Finite Q] in
/-- The choice of `κ` for runs that fail with probability `1/4`:
`(√(3/4))^κ ≤ δ₁` as soon as `κ ≥ 7 ln(1/δ₁)`. -/
lemma sqrt_three_quarters_pow_le {δ₁ : ℝ} (hδ : 0 < δ₁) {κ : ℕ}
    (hκ : 7 * Real.log (1 / δ₁) ≤ κ) : Real.sqrt (3 / 4) ^ κ ≤ δ₁ := by
  have hs : 0 < Real.sqrt (3 / 4) := Real.sqrt_pos.2 (by norm_num)
  have hlog : Real.log (Real.sqrt (3 / 4)) = -(Real.log (4 / 3) / 2) := by
    rw [Real.log_sqrt (by norm_num), show (3 / 4 : ℝ) = (4 / 3)⁻¹ by norm_num, Real.log_inv]
    ring
  have h1 : Real.log (1 / δ₁) = -Real.log δ₁ := by rw [one_div, Real.log_inv]
  rw [h1] at hκ
  rw [← Real.log_le_log_iff (pow_pos hs κ) hδ, Real.log_pow, hlog]
  have hL := two_sevenths_le_log
  have hκ0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  nlinarith [mul_nonneg hκ0 (sub_nonneg.2 hL)]

/-- **Proposition 9.9 for runs that fail with probability at most `1/4`.**  With
`κ ≥ 7 ln(1/δ₁)` independent runs, the weights `medW` are `ε`-accurate except with probability
`δ₁`. -/
theorem medW_fail_le_delta (μ : Measure (Option (ValidW A))) [IsProbabilityMeasure μ]
    (hreach : ∀ q, (A.traces I q).Nonempty) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hμ : μ.real {o | ¬ ∃ W, o = some W ∧ Accurate I ε W} ≤ 1 / 4) {δ₁ : ℝ} (hδ : 0 < δ₁)
    {κ : ℕ} (hκ : 7 * Real.log (1 / δ₁) ≤ κ) :
    (Measure.pi fun _ : Fin κ => μ).real {out | ¬ Accurate I ε (medW out)} ≤ δ₁ := by
  have h := medW_fail_le μ hreach hε0 (p := 1 / 4) (by norm_num) (by norm_num) hμ κ
  have h34 : (4 * (1 / 4) * (1 - 1 / 4) : ℝ) = 3 / 4 := by norm_num
  rw [h34] at h
  exact h.trans (sqrt_three_quarters_pow_le hδ hκ)

/-- **Lemma 9.7 and Proposition 9.9 combined: the preprocessing phase.**  The weights computed
from `κ ≥ 7 ln(1/δ₁)` independent budgeted runs of the counter are `ε`-accurate except with
probability `δ₁`. -/
theorem preprocess_fail_le {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {K : ℕ}
    (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t) {β : ℕ}
    (hβ : 8 * (1 + ε) * K * n ≤ β * ε ^ 2) {γ : ℕ}
    (hγ : 2 * Real.log (8 * Nat.card Q) / Real.log (16 / 7) ≤ γ) {b : ℝ}
    (hb : 8 * ((γ * β * n * Fintype.card A.Trans : ℝ) / (1 - ε)) ≤ b) {δ₁ : ℝ} (hδ : 0 < δ₁)
    {κ : ℕ} (hκ : 7 * Real.log (1 / δ₁) ≤ κ) :
    (Measure.pi fun _ : Fin κ => A.budgetedCounterLaw I n γ β b).real
        {out | ¬ Accurate I ε (medW out)} ≤ δ₁ :=
  medW_fail_le_delta _ hreach hε0.le (budgeted_counter_fail_le hn hreach hε0 hε1 hK hβ hγ hb)
    hδ hκ

/-- Every function of the outputs of `κ` independent budgeted runs is a.e. measurable. -/
theorem aemeasurable_budgetedRuns {Y : Type*} [MeasurableSpace Y] [Nonempty Y] (I : Indep α)
    (n γ β : ℕ) (b : ℝ) {κ : ℕ} (f : (Fin κ → Option (ValidW A)) → Y) :
    AEMeasurable f (Measure.pi fun _ : Fin κ => A.budgetedCounterLaw I n γ β b) :=
  aemeasurable_pi_of_countableSupport (budgetedCounterLaw_countableSupport I n γ β b) f

end Medians

end LNFA

end CountingToSampling

/-! ## Axiom audit -/

#print axioms CountingToSampling.aemeasurable_pi_of_countableSupport
#print axioms CountingToSampling.LNFA.alg_counter_accurate'
#print axioms CountingToSampling.LNFA.budgeted_counter_fail_le
#print axioms CountingToSampling.LNFA.budgeted_counter_accurate
#print axioms CountingToSampling.LNFA.counterLaw_countableSupport
#print axioms CountingToSampling.LNFA.budgetedCounterLaw_countableSupport
#print axioms CountingToSampling.LNFA.monoW
#print axioms CountingToSampling.LNFA.monoW_h_eq_max
#print axioms CountingToSampling.LNFA.monoW_accurate
#print axioms CountingToSampling.LNFA.medW_fail_le
#print axioms CountingToSampling.LNFA.sqrt_three_quarters_pow_le
#print axioms CountingToSampling.LNFA.medW_fail_le_delta
#print axioms CountingToSampling.LNFA.preprocess_fail_le
#print axioms CountingToSampling.LNFA.aemeasurable_budgetedRuns
