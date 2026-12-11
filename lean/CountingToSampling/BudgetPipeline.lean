import CountingToSampling.BudgetSampler

/-!
# The budgeted pipeline: Algorithm 4 and Theorem 10.1

This file composes `BudgetCounter` and `BudgetSampler` into the law of Algorithm 4
(`SAMPLE`), steps 2–4, and proves Theorem 10.1 (`thm:e2e`) of the paper for the non-adaptive
constant `B̄ = Bbar (1/2) K n = 2 + 3 K n`.

## The algorithm

2. *Preprocessing.*  Make `κ` independent budgeted runs of the counter (`budgetedCounterLaw`,
   budget `b`, `γ` batches of `β` runs per level).  The weights are `medW` of the `κ` outputs:
   coordinatewise medians (a run that returned `none` contributes `0`), made monotone by
   Lemma 9.8.  `A.preWeightLaw I n γ β b κ` is their law.
3. The cap `M W` and the number of attempts `R W` may depend on the weights `W`.
4. *Sampling.*  Run the budgeted sampling phase (`budgetSampleLaw`) with the weights `W`, cap
   `M W`, `R W` attempts and a total budget of `4 · R W · |δ|` membership queries.

`A.budgetPipelineLaw I n γ β b κ qF M R` is the output law, a measure on
`Option (CanWord A I qF)` built with `Measure.bind`.

## Results

* `budgetPipelineLaw_eq_bind_pi`: the output law is the mixture, over the outputs of the `κ`
  independent budgeted runs, of the budgeted sampling phase with the weights `medW`;
  `budgetedRuns_eq_map_pi`: the `κ` outputs are functions of `κ` independent unbudgeted runs.
* `budget_pipeline_tv_le`: the assembly step (`δ/4` for inaccurate weights, `δ/2` for the
  unbudgeted sampler, `δ/4` for the budget of the sampling phase), for arbitrary
  weight-dependent `M`, `R`.
* **Theorem 10.1** `budget_pipeline_uniform`: with `ε = 1/2`, `η = δ/4`, `β ≥ 48 K n`,
  `γ ≥ 2 ln(8|Q|) / ln(16/7)`, `b ≥ 16 β γ n |δ|`, `κ ≥ 7 ln(4/δ)`, `4 exp(-M / (2 B̄)) ≤ η`
  and `R ≥ 3M / (2 (1 - η)) · ln(4/δ)`, the output law `Π` satisfies
  `(1/2) (Π {none} + ∑ u, |Π {some u} - 1 / C(qF)|) ≤ δ`.
* `budget_pipeline_uniform_explicit`: the same with the explicit ceilings of Algorithm 4
  (`Alg4.β`, `Alg4.γ`, `Alg4.b`, `Alg4.κ`, `Alg4.M`, `Alg4.R`).
* **Query bound** `budget_pipeline_queries_le`: on every sample point (the states `s i` of the
  `κ` unbudgeted counter runs and the `R` pairs (tape, index) of the sampling phase) the
  algorithm makes at most `κ b + 4 R |δ|` membership queries, where a budgeted counter run
  makes `min cost b` queries (`preQueries`) and the sampling phase `budgetSampleQueries`.

There is no `sorry` and no axiom beyond `propext`, `Classical.choice`, `Quot.sound`.

## Deviations from the paper

* `B̄ = 2 + 3 K n` instead of `2 + 3 K min(n, ln h(qF))`, so that `M` and `R` are fixed
  numbers (`Bbar_half`).  The adaptive constant is in `AdaptivePipeline.lean`.
* Step 1 of Algorithm 4 (unrolling, end marker, removal of the states that do not reach `qF`)
  is not part of this file: the automaton is layered, every state is reachable and `K` is a
  factorization bound.  Step 1 is in `Unroll.lean`, `EndMarker.lean`, `FinalPrune.lean` and
  is composed with the pipeline in `FinalTheorem.lean`.
* The hypothesis `1 ≤ β` of the unbudgeted theorem is not needed (`alg_counter_accurate'`).
* The query bound is a statement about every sample point, not about a joint law of output and
  number of queries.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable section

namespace CountingToSampling

/-! ## Arithmetic of the parameters -/

section Arithmetic

/-- The cap is positive as soon as the abort bound is below `1`. -/
lemma cap_pos_of_exp_le {M : ℕ} {B η : ℝ} (hM : 4 * Real.exp (-(M : ℝ) / (2 * B)) ≤ η)
    (hη1 : η < 1) : 0 < M := by
  by_contra h
  have hM0 : M = 0 := by omega
  rw [hM0, Nat.cast_zero, neg_zero, zero_div, Real.exp_zero] at hM
  linarith

/-- The choice of the cap: `M ≥ 2 B ln(4/η)` gives `4 exp(-M / (2B)) ≤ η`. -/
lemma cap_exp_le {B η : ℝ} (hB : 0 < B) (hη : 0 < η) {M : ℕ}
    (hM : 2 * B * Real.log (4 / η) ≤ M) : 4 * Real.exp (-(M : ℝ) / (2 * B)) ≤ η := by
  have h1 : -(M : ℝ) / (2 * B) ≤ -Real.log (4 / η) := by
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    linarith
  have h2 : Real.exp (-(M : ℝ) / (2 * B)) ≤ η / 4 := by
    calc Real.exp (-(M : ℝ) / (2 * B)) ≤ Real.exp (-Real.log (4 / η)) := Real.exp_le_exp.2 h1
      _ = η / 4 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  linarith

/-- The choice of the number of attempts: if one attempt fails with probability
`f ≤ 1 - (1 - η) / ((1 + 1/2) M)` and `R ≥ 3M / (2 (1 - η)) · ln(4/δ)`, then `f ^ R ≤ δ/4`. -/
lemma fail_pow_le {f η δ : ℝ} {M R : ℕ} (hM0 : 0 < M) (hη1 : η < 1) (hδ0 : 0 < δ)
    (hf0 : 0 ≤ f) (hf : f ≤ 1 - (1 - η) / ((1 + 1 / 2) * M))
    (hR : 3 * (M : ℝ) / (2 * (1 - η)) * Real.log (4 / δ) ≤ R) : f ^ R ≤ δ / 4 := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM0
  have hη : 0 < 1 - η := by linarith
  have hσpos : 0 < (1 - η) / ((1 + 1 / 2) * (M : ℝ)) := div_pos hη (by positivity)
  have h1 : f ≤ Real.exp (-((1 - η) / ((1 + 1 / 2) * (M : ℝ)))) :=
    hf.trans (by linarith [Real.add_one_le_exp (-((1 - η) / ((1 + 1 / 2) * (M : ℝ))))])
  have h2 : f ^ R ≤ Real.exp (-((1 - η) / ((1 + 1 / 2) * (M : ℝ)))) ^ R :=
    pow_le_pow_left₀ hf0 h1 R
  rw [← Real.exp_natCast_mul] at h2
  refine h2.trans ?_
  have hlog : Real.log (δ / 4) = -Real.log (4 / δ) := by rw [← Real.log_inv, inv_div]
  rw [← Real.log_le_log_iff (Real.exp_pos _) (by positivity), Real.log_exp, hlog]
  have hkey : Real.log (4 / δ) ≤ R * ((1 - η) / ((1 + 1 / 2) * (M : ℝ))) := by
    have h3 := mul_le_mul_of_nonneg_right hR hσpos.le
    have heq : 3 * (M : ℝ) / (2 * (1 - η)) * Real.log (4 / δ)
        * ((1 - η) / ((1 + 1 / 2) * (M : ℝ))) = Real.log (4 / δ) := by
      field_simp
      ring
    linarith
  linarith

/-- The choice of the number of attempts, for the budget of the sampling phase:
`R ≥ 3M / (2 (1 - η)) · ln(4/δ)` gives `exp(-2R / (3M)) ≤ δ/4`. -/
lemma budget_exp_le {η δ : ℝ} {M R : ℕ} (hM0 : 0 < M) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hδ0 : 0 < δ) (hδ4 : δ ≤ 4) (hR : 3 * (M : ℝ) / (2 * (1 - η)) * Real.log (4 / δ) ≤ R) :
    Real.exp (-(2 * R : ℝ) / (3 * M)) ≤ δ / 4 := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM0
  have hη : 0 < 1 - η := by linarith
  have hL : 0 ≤ Real.log (4 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  have hlog : Real.log (δ / 4) = -Real.log (4 / δ) := by rw [← Real.log_inv, inv_div]
  have h1 : 3 * (M : ℝ) / 2 * Real.log (4 / δ)
      ≤ 3 * (M : ℝ) / (2 * (1 - η)) * Real.log (4 / δ) := by
    refine mul_le_mul_of_nonneg_right ?_ hL
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have h2 : 3 * (M : ℝ) / 2 * Real.log (4 / δ) ≤ R := h1.trans hR
  rw [← Real.log_le_log_iff (Real.exp_pos _) (by positivity), Real.log_exp, hlog, neg_div,
    neg_le_neg_iff, le_div_iff₀ (by positivity)]
  linarith

/-- The constant of Algorithm 4 for `ε = 1/2`: `B̄ = 2 + 3 K n`. -/
lemma Bbar_half (K n : ℕ) : Bbar (1 / 2) K n = 2 + 3 * K * n := by
  have h : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [Bbar, h]
  ring

end Arithmetic

namespace LNFA

variable {α Q : Type*} [Finite α] [Finite Q] {A : LNFA α Q} {I : Indep α}

instance : Nonempty (ValidW A) := ⟨ValidW.ones⟩

/-! ## The law of Algorithm 4 -/

/-- **The law of the weights computed by the preprocessing phase** (step 2 of Algorithm 4):
`κ` independent budgeted runs of the counter, coordinatewise medians, monotone weights. -/
def preWeightLaw (A : LNFA α Q) (I : Indep α) (n γ β : ℕ) (b : ℝ) (κ : ℕ) :
    Measure (ValidW A) :=
  (Measure.pi fun _ : Fin κ => A.budgetedCounterLaw I n γ β b).map medW

instance preWeightLaw_prob (I : Indep α) (n γ β : ℕ) (b : ℝ) (κ : ℕ) :
    IsProbabilityMeasure (A.preWeightLaw I n γ β b κ) := by
  unfold preWeightLaw
  infer_instance

/-- The probability of an event of the weights is the probability of the corresponding event
of the `κ` independent budgeted runs.  (The map `medW` is a.e. measurable because the law of
the counter is carried by a countable set.) -/
theorem preWeightLaw_real (I : Indep α) (n γ β : ℕ) (b : ℝ) (κ : ℕ) (F : Set (ValidW A)) :
    (A.preWeightLaw I n γ β b κ).real F
      = (Measure.pi fun _ : Fin κ => A.budgetedCounterLaw I n γ β b).real
          {out | medW out ∈ F} := by
  unfold preWeightLaw
  rw [measureReal_def, Measure.map_apply_of_aemeasurable
    (aemeasurable_budgetedRuns I n γ β b medW) MeasurableSet.of_discrete]
  rfl

/-- **The output law of Algorithm 4, steps 2–4**: the preprocessing phase computes the weights
`W`; then the budgeted sampling phase is run with the weights `W`, the cap `M W`, `R W`
attempts and a total budget of `4 · R W · |δ|` membership queries. -/
def budgetPipelineLaw (A : LNFA α Q) (I : Indep α) (n γ β : ℕ) (b : ℝ) (κ : ℕ) (qF : Q)
    (M R : ValidW A → ℕ) : Measure (Option (CanWord A I qF)) :=
  (A.preWeightLaw I n γ β b κ).bind fun W =>
    budgetSampleLaw I n W qF (M W) (R W) (4 * R W * Fintype.card A.Trans)

/-- The output law of Algorithm 4 as a mixture over the outputs of the `κ` independent
budgeted runs of the counter. -/
theorem budgetPipelineLaw_eq_bind_pi (I : Indep α) (n γ β : ℕ) (b : ℝ) (κ : ℕ) (qF : Q)
    (M R : ValidW A → ℕ) :
    A.budgetPipelineLaw I n γ β b κ qF M R
      = (Measure.pi fun _ : Fin κ => A.budgetedCounterLaw I n γ β b).bind fun out =>
          budgetSampleLaw I n (medW out) qF (M (medW out)) (R (medW out))
            (4 * R (medW out) * Fintype.card A.Trans) := by
  unfold budgetPipelineLaw preWeightLaw Measure.bind
  rw [AEMeasurable.map_map_of_aemeasurable Measurable.of_discrete.aemeasurable
    (aemeasurable_budgetedRuns I n γ β b medW)]
  rfl

/-- The outputs of `κ` independent budgeted runs are the budgeted outputs of `κ` independent
unbudgeted runs of the counter. -/
theorem budgetedRuns_eq_map_pi (I : Indep α) (n γ β : ℕ) (b : ℝ) (κ : ℕ) :
    (Measure.pi fun _ : Fin κ => A.budgetedCounterLaw I n γ β b)
      = (Measure.pi fun _ : Fin κ => A.algCounterLaw I n γ β).map
          fun s i => budgetOut b (s i) :=
  (Measure.pi_map_pi (μ := fun _ : Fin κ => A.algCounterLaw I n γ β)
    (f := fun _ => budgetOut b) fun _ => Measurable.of_discrete.aemeasurable).symm

/-- The output of Algorithm 4 has a probability law, when the caps are positive. -/
lemma budgetPipelineLaw_prob (I : Indep α) (n γ β : ℕ) (b : ℝ) (κ : ℕ) (qF : Q)
    {M : ValidW A → ℕ} (hM0 : ∀ W, 0 < M W) (R : ValidW A → ℕ) :
    IsProbabilityMeasure (A.budgetPipelineLaw I n γ β b κ qF M R) :=
  isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
    (ae_of_all _ fun W => budgetSampleLaw_prob I n W qF (hM0 W) _ _)

/-! ## The number of membership queries -/

/-- The number of membership queries of the preprocessing phase, on the final states `s i` of
the `κ` unbudgeted runs of the counter: a budgeted run makes `min cost b` queries. -/
def preQueries (b : ℝ) {κ : ℕ} (s : Fin κ → CState A) : ℝ := ∑ i, budgetCost b (s i)

omit [Finite α] [Finite Q] in
/-- The preprocessing phase makes at most `κ b` membership queries. -/
theorem preQueries_le (b : ℝ) {κ : ℕ} (s : Fin κ → CState A) : preQueries b s ≤ κ * b := by
  unfold preQueries
  calc ∑ i, budgetCost b (s i) ≤ ∑ _i : Fin κ, b :=
        Finset.sum_le_sum fun i _ => budgetCost_le b (s i)
    _ = κ * b := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Theorem 10.1, query bound.**  On every sample point (the final states `s i` of the `κ`
unbudgeted counter runs and the `R` pairs (tape, index) `x` of the sampling phase), Algorithm 4
makes at most `κ b + 4 R |δ|` membership queries. -/
theorem budget_pipeline_queries_le (b : ℝ) {κ : ℕ} (s : Fin κ → CState A) (I : Indep α)
    (n : ℕ) (qF : Q) (M : ℕ) {R : ℕ} (x : Fin R → A.Tape n × Fin M) :
    preQueries b s + (A.budgetSampleQueries I n qF M (4 * R * Fintype.card A.Trans) x : ℝ)
      ≤ κ * b + 4 * R * Fintype.card A.Trans := by
  have h1 := preQueries_le b s
  have h2 : (A.budgetSampleQueries I n qF M (4 * R * Fintype.card A.Trans) x : ℝ)
      ≤ ((4 * R * Fintype.card A.Trans : ℕ) : ℝ) := by
    exact_mod_cast budgetSampleQueries_le I n qF M _ x
  push_cast at h2
  linarith

/-! ## Theorem 10.1 -/

/-- **Theorem 8.2 and Lemma 8.3 with the parameters of Algorithm 4.**  For `1/2`-accurate
weights, `η = δ/4`, `4 exp(-M / (2 B̄)) ≤ η` and `R ≥ 3M / (2 (1 - η)) · ln(4/δ)`, the
unbudgeted sampling phase is within `δ/2` of the uniform law. -/
theorem alg_sampler_half {n : ℕ} (hn : ∀ q, A.level q ≤ n) (W : ValidW A)
    (hacc : Accurate I (1 / 2) W) {K : ℕ}
    (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t) (qF : Q) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) {M : ℕ}
    (hM : 4 * Real.exp (-(M : ℝ) / (2 * Bbar (1 / 2) K n)) ≤ δ / 4) {R : ℕ}
    (hR : 3 * (M : ℝ) / (2 * (1 - δ / 4)) * Real.log (4 / δ) ≤ R) :
    (1 / 2) * ((algSampleLaw I n W qF M R).real {none}
        + ∑ u : CanWord A I qF,
            |(algSampleLaw I n W qF M R).real {some u} - 1 / (A.C I qF : ℝ)|) ≤ δ / 2 := by
  have hη1 : δ / 4 < 1 := by linarith
  have hM0 : 0 < M := cap_pos_of_exp_le hM hη1
  obtain ⟨h1, h2⟩ := alg_sampler_uniform hn W (ε := 1 / 2) (by norm_num) (by norm_num) hacc hK
    qF hM0 hM hη1 R
  have hpow : (algAttemptLaw I n W qF M).real {none} ^ R ≤ δ / 4 :=
    fail_pow_le hM0 hη1 hδ0 measureReal_nonneg h2 hR
  linarith

/-- **The assembly step of Theorem 10.1**, for weight-dependent caps `M W > 0` and numbers of
attempts `R W`.  If the weights of the preprocessing phase are `1/2`-accurate except with
probability `δ/4`, and for `1/2`-accurate weights `W` the unbudgeted sampling phase is within
`δ/2` of uniform and `exp(-2 R W / (3 M W)) ≤ δ/4`, then the output of Algorithm 4 is within
`δ` of the uniform law: total variation is convex, and the budget of the sampling phase changes
the output with probability at most `δ/4`. -/
theorem budget_pipeline_tv_le {n : ℕ} (hn : ∀ q, A.level q ≤ n) (γ β : ℕ) (b : ℝ) (κ : ℕ)
    {qF : Q} (hCF : 0 < A.C I qF) (M R : ValidW A → ℕ) (hM0 : ∀ W, 0 < M W) {δ : ℝ}
    (hδ0 : 0 ≤ δ)
    (hpre : (A.preWeightLaw I n γ β b κ).real {W | ¬ Accurate I (1 / 2) W} ≤ δ / 4)
    (hsamp : ∀ W, Accurate I (1 / 2) W →
      (1 / 2) * ((algSampleLaw I n W qF (M W) (R W)).real {none}
        + ∑ u : CanWord A I qF,
            |(algSampleLaw I n W qF (M W) (R W)).real {some u} - 1 / (A.C I qF : ℝ)|)
        ≤ δ / 2)
    (hbud : ∀ W, Accurate I (1 / 2) W → Real.exp (-(2 * R W : ℝ) / (3 * M W)) ≤ δ / 4) :
    (1 / 2) * ((A.budgetPipelineLaw I n γ β b κ qF M R).real {none}
        + ∑ u : CanWord A I qF,
            |(A.budgetPipelineLaw I n γ β b κ qF M R).real {some u} - 1 / (A.C I qF : ℝ)|)
      ≤ δ := by
  have hCpos : (0 : ℝ) < A.C I qF := by exact_mod_cast hCF
  have hprob : ∀ W : ValidW A, IsProbabilityMeasure
      (budgetSampleLaw I n W qF (M W) (R W) (4 * R W * Fintype.card A.Trans)) :=
    fun W => budgetSampleLaw_prob I n W qF (hM0 W) _ _
  have hc : (Fintype.card (CanWord A I qF) : ℝ) * (1 / (A.C I qF : ℝ)) = 1 := by
    rw [card_CanWord, mul_one_div, div_self hCpos.ne']
  have key := mixture_tv_le (A.preWeightLaw I n γ β b κ)
    (fun W => budgetSampleLaw I n W qF (M W) (R W) (4 * R W * Fintype.card A.Trans)) hc
    (a := δ / 2 + δ / 4) (by linarith) {W | Accurate I (1 / 2) W}
    (fun W hW => by
      have h1 := budget_sample_tv_le_half (I := I) hn W (fun q => (hW q).1) qF (hM0 W) (R W)
        (1 / (A.C I qF : ℝ))
      have h2 := hsamp W hW
      have h3 := hbud W hW
      linarith)
    hpre
  have hdef : A.budgetPipelineLaw I n γ β b κ qF M R
      = (A.preWeightLaw I n γ β b κ).bind fun W =>
          budgetSampleLaw I n W qF (M W) (R W) (4 * R W * Fintype.card A.Trans) := rfl
  rw [hdef]
  linarith

/-- **Theorem 10.1 (almost-uniform sampler), with `B̄ = 2 + 3 K n`.**

Let `A` be a layered automaton all of whose states are reachable and have level at most `n`,
`K` a factorization bound and `0 < δ < 1`.  Run Algorithm 4 with `ε = 1/2`, `η = δ/4` and

* `β ≥ 48 K n` runs per batch and `γ ≥ 2 ln(8|Q|) / ln(16/7)` batches per level,
* a budget of `b ≥ 16 β γ n |δ|` queries for each of the `κ ≥ 7 ln(4/δ)` runs of the counter,
* a cap `M` with `4 exp(-M / (2 B̄)) ≤ η` (that is `M ≥ 2 B̄ ln(4/η)`, see `cap_exp_le`),
* `R ≥ 3M / (2 (1 - η)) · ln(4/δ)` attempts with a total budget of `4 R |δ|` queries.

Then the output law `Π` on the canonical words of `𝒯(qF)` and `none` satisfies
`(1/2) (Π {none} + ∑ u, |Π {some u} - 1 / C(qF)|) ≤ δ`. -/
theorem budget_pipeline_uniform {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {K : ℕ}
    (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) {β : ℕ} (hβ : 48 * (K : ℝ) * n ≤ β) {γ : ℕ}
    (hγ : 2 * Real.log (8 * Nat.card Q) / Real.log (16 / 7) ≤ γ) {b : ℝ}
    (hb : 16 * (β : ℝ) * γ * n * Fintype.card A.Trans ≤ b) {κ : ℕ}
    (hκ : 7 * Real.log (4 / δ) ≤ κ) (qF : Q) {M : ℕ}
    (hM : 4 * Real.exp (-(M : ℝ) / (2 * Bbar (1 / 2) K n)) ≤ δ / 4) {R : ℕ}
    (hR : 3 * (M : ℝ) / (2 * (1 - δ / 4)) * Real.log (4 / δ) ≤ R) :
    (1 / 2) * ((A.budgetPipelineLaw I n γ β b κ qF (fun _ => M) (fun _ => R)).real {none}
        + ∑ u : CanWord A I qF,
            |(A.budgetPipelineLaw I n γ β b κ qF (fun _ => M) (fun _ => R)).real {some u}
              - 1 / (A.C I qF : ℝ)|)
      ≤ δ := by
  have hM0 : 0 < M := cap_pos_of_exp_le hM (by linarith)
  refine budget_pipeline_tv_le hn γ β b κ (C_pos_of_nonempty (hreach qF)) (fun _ => M)
    (fun _ => R) (fun _ => hM0) hδ0.le ?_ (fun W hW => ?_) (fun W _ => ?_)
  · -- the weights are `1/2`-accurate except with probability `δ/4`
    rw [preWeightLaw_real]
    have hβ' : 8 * (1 + 1 / 2) * (K : ℝ) * n ≤ β * (1 / 2) ^ 2 := by linarith
    have hb' : 8 * ((γ * β * n * Fintype.card A.Trans : ℝ) / (1 - 1 / 2)) ≤ b := by
      have heq : 8 * ((γ * β * n * Fintype.card A.Trans : ℝ) / (1 - 1 / 2))
          = 16 * (β : ℝ) * γ * n * Fintype.card A.Trans := by ring
      rw [heq]
      exact hb
    have hκ' : 7 * Real.log (1 / (δ / 4)) ≤ κ := by
      have heq : (1 : ℝ) / (δ / 4) = 4 / δ := by field_simp
      rw [heq]
      exact hκ
    exact preprocess_fail_le hn hreach (ε := 1 / 2) (by norm_num) (by norm_num) hK hβ' hγ hb'
      (δ₁ := δ / 4) (by positivity) hκ'
  · exact alg_sampler_half hn W hW hK qF hδ0 hδ1 hM hR
  · exact budget_exp_le hM0 (by positivity) (by linarith) hδ0 (by linarith) hR

/-! ## The explicit parameters of Algorithm 4 -/

namespace Alg4

/-- `β = ⌈48 K n⌉ = 48 K n`: the number of runs per batch. -/
def β (K n : ℕ) : ℕ := 48 * K * n

/-- `γ₀ = ⌈2 ln(8|Q|) / ln(16/7)⌉`: the number of batches per level. -/
def γ (Q : Type*) : ℕ := ⌈2 * Real.log (8 * Nat.card Q) / Real.log (16 / 7)⌉₊

/-- `b = 16 β γ₀ n |δ|`: the query budget of one run of the counter. -/
def b (A : LNFA α Q) (K n : ℕ) : ℝ := 16 * (β K n : ℝ) * γ Q * n * Fintype.card A.Trans

/-- `κ = ⌈7 ln(4/δ)⌉`: the number of runs of the counter. -/
def κ (δ : ℝ) : ℕ := ⌈7 * Real.log (4 / δ)⌉₊

/-- `M = ⌈2 B̄ ln(4/η)⌉` with `η = δ/4` and `B̄ = 2 + 3 K n`: the cap of the sampler. -/
def M (K n : ℕ) (δ : ℝ) : ℕ := ⌈2 * Bbar (1 / 2) K n * Real.log (4 / (δ / 4))⌉₊

/-- `r = ⌈3M / (2 (1 - η)) · ln(4/δ)⌉` with `η = δ/4`: the number of attempts. -/
def R (K n : ℕ) (δ : ℝ) : ℕ := ⌈3 * (M K n δ : ℝ) / (2 * (1 - δ / 4)) * Real.log (4 / δ)⌉₊

end Alg4

/-- **Theorem 10.1 with the explicit parameters of Algorithm 4** (`B̄ = 2 + 3 K n`):
`β = 48 K n`, `γ₀ = ⌈2 ln(8|Q|) / ln(16/7)⌉`, `b = 16 β γ₀ n |δ|`, `κ = ⌈7 ln(4/δ)⌉`,
`η = δ/4`, `M = ⌈2 B̄ ln(4/η)⌉`, `r = ⌈3M / (2 (1 - η)) · ln(4/δ)⌉` and a budget of `4 r |δ|`
queries for the sampling phase.  The output is within `δ` of the uniform law on the canonical
words of `𝒯(qF)`. -/
theorem budget_pipeline_uniform_explicit {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {K : ℕ}
    (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (qF : Q) :
    (1 / 2) * ((A.budgetPipelineLaw I n (Alg4.γ Q) (Alg4.β K n) (Alg4.b A K n) (Alg4.κ δ) qF
          (fun _ => Alg4.M K n δ) (fun _ => Alg4.R K n δ)).real {none}
        + ∑ u : CanWord A I qF,
            |(A.budgetPipelineLaw I n (Alg4.γ Q) (Alg4.β K n) (Alg4.b A K n) (Alg4.κ δ) qF
                (fun _ => Alg4.M K n δ) (fun _ => Alg4.R K n δ)).real {some u}
              - 1 / (A.C I qF : ℝ)|)
      ≤ δ := by
  have hβ : 48 * (K : ℝ) * n ≤ (Alg4.β K n : ℕ) := by
    unfold Alg4.β
    push_cast
    exact le_rfl
  have hM : 4 * Real.exp (-(Alg4.M K n δ : ℝ) / (2 * Bbar (1 / 2) K n)) ≤ δ / 4 :=
    cap_exp_le (Bbar_pos (by norm_num) (by norm_num) K n) (by positivity) (Nat.le_ceil _)
  exact budget_pipeline_uniform hn hreach hK hδ0 hδ1 hβ (Nat.le_ceil _) le_rfl (Nat.le_ceil _)
    qF hM (Nat.le_ceil _)

/-- **Theorem 10.1, query bound with the explicit parameters**: Algorithm 4 makes at most
`κ b + 4 r |δ|` membership queries on every sample point. -/
theorem budget_pipeline_queries_le_explicit (K n : ℕ) (δ : ℝ)
    (s : Fin (Alg4.κ δ) → CState A) (I : Indep α) (qF : Q)
    (x : Fin (Alg4.R K n δ) → A.Tape n × Fin (Alg4.M K n δ)) :
    preQueries (Alg4.b A K n) s
        + (A.budgetSampleQueries I n qF (Alg4.M K n δ)
            (4 * Alg4.R K n δ * Fintype.card A.Trans) x : ℝ)
      ≤ Alg4.κ δ * Alg4.b A K n + 4 * Alg4.R K n δ * Fintype.card A.Trans :=
  budget_pipeline_queries_le _ s I n qF _ x

end LNFA

end CountingToSampling

/-! ## Axiom audit -/

#print axioms CountingToSampling.LNFA.preWeightLaw_real
#print axioms CountingToSampling.LNFA.budgetPipelineLaw_eq_bind_pi
#print axioms CountingToSampling.LNFA.budgetedRuns_eq_map_pi
#print axioms CountingToSampling.LNFA.budgetPipelineLaw_prob
#print axioms CountingToSampling.LNFA.preQueries_le
#print axioms CountingToSampling.LNFA.budget_pipeline_queries_le
#print axioms CountingToSampling.LNFA.alg_sampler_half
#print axioms CountingToSampling.LNFA.budget_pipeline_tv_le
#print axioms CountingToSampling.LNFA.budget_pipeline_uniform
#print axioms CountingToSampling.LNFA.budget_pipeline_uniform_explicit
#print axioms CountingToSampling.LNFA.budget_pipeline_queries_le_explicit
