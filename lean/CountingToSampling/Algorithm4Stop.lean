import CountingToSampling.BudgetStopFine
import CountingToSampling.SamplerStop

/-!
# Algorithm 4 as written: every budget stops the run before a query

`SamplerStop.lean` models the sampling phase of Algorithm 4 as a process that stops before the
first query that would exceed its budget, and composes it with counter runs that stop before a
round (`BudgetStop.lean`).  `BudgetStopFine.lean` models the counter run that stops before a
single query.  This file composes the two: in the process defined here no query is asked and no
coin is flipped once a budget is reached, in the preprocessing phase and in the sampling phase.

* `queryStoppedPipelineLaw`: `κ` independent counter runs, each stopped before the first query
  that would exceed `b` (`queryStoppedCounterLaw`); the weights `medW` of their outputs; then
  the stopped sampling phase (`stoppedSampleLaw`) with the cap `M W`, `R W` attempts and the
  global budget `4 · R W · |T|`.  The value is the outcome: the weights, the output word or
  `⊥`, and the total number of queries asked.
* **`queryStoppedPipelineLaw_map_out`**: its output law is `budgetPipelineLaw`, the law that
  the correctness theorems are about (canonical words read as words).
* **`queryStoppedPipelineLaw_queries_le`**, `_of_le`, `_explicit`, `_bigO`: almost surely it
  asks at most `κ b + 4 R(W) |T|` queries; with the parameters of Algorithm 4 at most
  `κ b + 4 r |T|`, and at most `207360 · K n² |T| ln|Q| ln(1/δ) + 1072 · K n |T| ln²(1/δ)` for
  `δ ≤ 1/2`.
* **`query_stopped_pipeline_uniform_explicit`**: Theorem `thm:e2e` for this process, for an
  automaton in the form of step 1.
* `queryStoppedFinalLaw`, **`queryStoppedFinalLaw_map_out`**,
  **`queryStoppedFinalLaw_queries_le`**, `_bigO`, **`query_stopped_final_uniform_tv`**: the same
  for the algorithm on a language slice, with the end marker, pruning and `K` from the width;
  its decoded output law is `finalLaw`.

## Modelling choices

* The orders in which the pairs (transition, word) are processed are parameters: `cpairs i` for
  a generation run of `i` levels in round `i` of the counter, `spairs` for an attempt.  They
  must be compatible with the levels (`LevelOrderedUpTo`, `LevelOrdered`); such orders exist
  for every automaton.
* The `κ` counter runs are independent (a product measure); within a run the rounds, the
  generation runs and the queries are sequential, as in `BudgetStopFine.lean`.
* The budget `b` of a counter run is a real number; the run stops before query `⌊b⌋ + 1`.

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable section

namespace CountingToSampling

namespace LNFA

variable {α Q : Type*} [Finite α] [Finite Q] {A : LNFA α Q} {I : Indep α} {n : ℕ}
  {cpairs : ℕ → List (A.Trans × WordsLE α n)} {spairs : List (A.Trans × WordsLE α n)}

attribute [local instance] discreteMeasurableSpace_prod_nat

/-- The law of the query-stopped counter is carried by a countable set. -/
theorem queryStoppedCounterLaw_countableSupport (hn : ∀ q, A.level q ≤ n)
    (hc : ∀ i, A.LevelOrderedUpTo i (cpairs i)) (γ β B : ℕ) :
    CountableSupport (A.queryStoppedCounterLaw I n cpairs γ β B) := by
  rw [queryStoppedCounterLaw_eq hn hc γ β B]
  exact (counterLaw_countableSupport (A.Galg I n) γ β n).map Measurable.of_discrete

/-- **Algorithm 4 after step 1, with every budget stopping the run before a query.**  `κ`
independent runs of the counter that stop before the first query that would exceed `b`; the
weights `W = medW` of their outputs; then the stopped sampling phase with the cap `M W`, `R W`
attempts and the global budget `4 · R W · |T|`.  The value is the outcome: the weights, the
output and the total number of queries asked by the two phases. -/
def queryStoppedPipelineLaw (A : LNFA α Q) (I : Indep α) (n : ℕ)
    (cpairs : ℕ → List (A.Trans × WordsLE α n)) (spairs : List (A.Trans × WordsLE α n))
    (γ β : ℕ) (b : ℝ) (κ : ℕ) (qF : Q) (M R : ValidW A → ℕ) : Measure (StopOutcome A) :=
  (Measure.pi fun _ : Fin κ => A.queryStoppedCounterLaw I n cpairs γ β ⌊b⌋₊).bind fun t =>
    stoppedSampleOutcome I spairs qF M R (medW fun i => (t i).1) (∑ i, (t i).2)

/-- Every function of the `κ` query-stopped counter runs is a.e. measurable. -/
lemma aemeasurable_queryStoppedRuns {Y : Type*} [MeasurableSpace Y] [Nonempty Y]
    (hn : ∀ q, A.level q ≤ n) (hc : ∀ i, A.LevelOrderedUpTo i (cpairs i)) (γ β B κ : ℕ)
    (f : (Fin κ → Option (ValidW A) × ℕ) → Y) :
    AEMeasurable f (Measure.pi fun _ : Fin κ => A.queryStoppedCounterLaw I n cpairs γ β B) :=
  aemeasurable_pi_of_countableSupport (queryStoppedCounterLaw_countableSupport hn hc γ β B) f

/-- **The output law is `budgetPipelineLaw`**, the canonical words being read as words. -/
theorem queryStoppedPipelineLaw_map_out (hn : ∀ q, A.level q ≤ n)
    (hc : ∀ i, A.LevelOrderedUpTo i (cpairs i)) (hs : A.LevelOrdered spairs)
    (γ β : ℕ) {b : ℝ} (hb : 0 ≤ b) (κ : ℕ) (qF : Q) {M : ValidW A → ℕ}
    (hM0 : ∀ W, 0 < M W) (R : ValidW A → ℕ) :
    (A.queryStoppedPipelineLaw I n cpairs spairs γ β b κ qF M R).map StopOutcome.out
      = (A.budgetPipelineLaw I n γ β b κ qF M R).map (Option.map CanWord.word) := by
  have hK : AEMeasurable (fun t : Fin κ → Option (ValidW A) × ℕ =>
        stoppedSampleOutcome I spairs qF M R (medW fun i => (t i).1) (∑ i, (t i).2))
      (Measure.pi fun _ : Fin κ => A.queryStoppedCounterLaw I n cpairs γ β ⌊b⌋₊) :=
    aemeasurable_queryStoppedRuns hn hc γ β ⌊b⌋₊ κ _
  have hmed : AEMeasurable (fun t : Fin κ → Option (ValidW A) × ℕ => medW fun i => (t i).1)
      (Measure.pi fun _ : Fin κ => A.queryStoppedCounterLaw I n cpairs γ β ⌊b⌋₊) :=
    aemeasurable_queryStoppedRuns hn hc γ β ⌊b⌋₊ κ _
  set κ' : ValidW A → Measure (Option (List α)) := fun W =>
    (budgetSampleLaw I n W qF (M W) (R W) (4 * R W * Fintype.card A.Trans)).map
      (Option.map CanWord.word) with hκ'
  calc (A.queryStoppedPipelineLaw I n cpairs spairs γ β b κ qF M R).map StopOutcome.out
      = (Measure.pi fun _ : Fin κ => A.queryStoppedCounterLaw I n cpairs γ β ⌊b⌋₊).bind
          (fun t => κ' (medW fun i => (t i).1)) := by
        unfold queryStoppedPipelineLaw
        rw [Measure.map_bind hK Measurable.of_discrete.aemeasurable]
        exact congrArg (Measure.bind _)
          (funext fun t => stoppedSampleOutcome_map_out hn hs qF hM0 R _ _)
    _ = ((Measure.pi fun _ : Fin κ => A.queryStoppedCounterLaw I n cpairs γ β ⌊b⌋₊).map
          fun t => medW fun i => (t i).1).bind κ' :=
        (Measure.bind_map hmed Measurable.of_discrete.aemeasurable).symm
    _ = (A.preWeightLaw I n γ β b κ).bind κ' := by
        rw [← preWeightLaw_eq_queryStopped hn hc γ β hb κ]
    _ = (A.budgetPipelineLaw I n γ β b κ qF M R).map (Option.map CanWord.word) := by
        unfold budgetPipelineLaw
        rw [Measure.map_bind Measurable.of_discrete.aemeasurable
          Measurable.of_discrete.aemeasurable]

/-- **The number of queries.**  Almost surely the total number of membership queries is at most
`κ b + 4 R(W) |T|`, where `W` are the weights computed in that run. -/
theorem queryStoppedPipelineLaw_queries_le (hn : ∀ q, A.level q ≤ n)
    (hc : ∀ i, A.LevelOrderedUpTo i (cpairs i)) (hs : A.LevelOrdered spairs)
    (γ β : ℕ) {b : ℝ} (hb : 0 ≤ b) (κ : ℕ) (qF : Q) {M : ValidW A → ℕ}
    (hM0 : ∀ W, 0 < M W) (R : ValidW A → ℕ) :
    ∀ᵐ z ∂(A.queryStoppedPipelineLaw I n cpairs spairs γ β b κ qF M R),
      (z.queries : ℝ) ≤ κ * b + 4 * R z.weights * Fintype.card A.Trans := by
  have hK : AEMeasurable (fun t : Fin κ → Option (ValidW A) × ℕ =>
        stoppedSampleOutcome I spairs qF M R (medW fun i => (t i).1) (∑ i, (t i).2))
      (Measure.pi fun _ : Fin κ => A.queryStoppedCounterLaw I n cpairs γ β ⌊b⌋₊) :=
    aemeasurable_queryStoppedRuns hn hc γ β ⌊b⌋₊ κ _
  have hbad : MeasurableSet {z : StopOutcome A |
      ¬ (z.queries : ℝ) ≤ κ * b + 4 * R z.weights * Fintype.card A.Trans} :=
    MeasurableSet.of_discrete
  have hpre := queryStopped_runs_queries_le_ae (A := A) (I := I) hn hc γ β hb κ
  have hzero : (fun t : Fin κ → Option (ValidW A) × ℕ =>
        stoppedSampleOutcome I spairs qF M R (medW fun i => (t i).1) (∑ i, (t i).2)
          {z | ¬ (z.queries : ℝ) ≤ κ * b + 4 * R z.weights * Fintype.card A.Trans})
      =ᵐ[Measure.pi fun _ : Fin κ => A.queryStoppedCounterLaw I n cpairs γ β ⌊b⌋₊]
        fun _ => 0 := by
    filter_upwards [hpre] with t ht
    have hsq := stoppedSampleLaw_queries_le (I := I) hn (medW fun i => (t i).1) qF
      (hM0 (medW fun i => (t i).1)) hs
      (4 * R (medW fun i => (t i).1) * Fintype.card A.Trans)
      (R (medW fun i => (t i).1))
    unfold stoppedSampleOutcome
    rw [Measure.map_apply Measurable.of_discrete hbad]
    refine measure_mono_null ?_ (ae_iff.1 hsq)
    intro z hz hle
    refine hz ?_
    have h2 : (z.2 : ℝ)
        ≤ ((4 * R (medW fun i => (t i).1) * Fintype.card A.Trans : ℕ) : ℝ) := by
      exact_mod_cast hle
    show (((∑ i, (t i).2) + z.2 : ℕ) : ℝ)
      ≤ κ * b + 4 * R (medW fun i => (t i).1) * Fintype.card A.Trans
    push_cast at h2 ⊢
    linarith
  rw [ae_iff]
  unfold queryStoppedPipelineLaw
  rw [Measure.bind_apply hbad hK, lintegral_congr_ae hzero, lintegral_zero]

/-- **The number of queries, uniform form.**  If `R W ≤ r` for all weights `W`, the process
asks at most `κ b + 4 r |T|` membership queries, almost surely. -/
theorem queryStoppedPipelineLaw_queries_le_of_le (hn : ∀ q, A.level q ≤ n)
    (hc : ∀ i, A.LevelOrderedUpTo i (cpairs i)) (hs : A.LevelOrdered spairs)
    (γ β : ℕ) {b : ℝ} (hb : 0 ≤ b) (κ : ℕ) (qF : Q)
    {M : ValidW A → ℕ} (hM0 : ∀ W, 0 < M W) {R : ValidW A → ℕ} {r : ℕ} (hr : ∀ W, R W ≤ r) :
    ∀ᵐ z ∂(A.queryStoppedPipelineLaw I n cpairs spairs γ β b κ qF M R),
      (z.queries : ℝ) ≤ κ * b + 4 * r * Fintype.card A.Trans := by
  filter_upwards [queryStoppedPipelineLaw_queries_le hn hc hs γ β hb κ qF hM0 R] with z hz
  have h1 : (R z.weights : ℝ) ≤ r := by exact_mod_cast hr z.weights
  have h2 : (0 : ℝ) ≤ Fintype.card A.Trans := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right h1 h2]

/-- **The number of queries with the parameters of Algorithm 4**: almost surely at most
`κ b + 4 r |T|` membership queries, with `r = Alg4.R K n δ`. -/
theorem queryStoppedPipelineLaw_queries_le_explicit (hn : ∀ q, A.level q ≤ n)
    (hc : ∀ i, A.LevelOrderedUpTo i (cpairs i)) (hs : A.LevelOrdered spairs) (K : ℕ) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) {qF : Q} (hco : ∀ q, ∃ v, A.Path q v qF) :
    ∀ᵐ z ∂(A.queryStoppedPipelineLaw I n cpairs spairs (Alg4.γ Q) (Alg4.β K n) (Alg4.b A K n)
        (Alg4.κ δ) qF (Alg4.Mhat K n δ qF) (Alg4.Rhat K n δ qF)),
      (z.queries : ℝ)
        ≤ Alg4.κ δ * Alg4.b A K n + 4 * Alg4.R K n δ * Fintype.card A.Trans :=
  queryStoppedPipelineLaw_queries_le_of_le hn hc hs _ _ (Alg4.b_nonneg A K n) _ qF
    (Alg4.Mhat_pos_of_co K n hδ0 hδ1 hco) fun W => Alg4.Rhat_le K n hδ0 hδ1 qF W

/-- **The number of queries in closed form.**  For `0 < δ ≤ 1/2`, `K ≥ 1`, `n ≥ 1` and
`|Q| ≥ 2`, the process asks almost surely at most
`207360 · K n² |T| ln|Q| ln(1/δ) + 1072 · K n |T| ln²(1/δ)` membership queries. -/
theorem queryStoppedPipelineLaw_queries_le_bigO (hn : ∀ q, A.level q ≤ n)
    (hc : ∀ i, A.LevelOrderedUpTo i (cpairs i)) (hs : A.LevelOrdered spairs) {K : ℕ}
    (hK1 : 1 ≤ K) (hn1 : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
    (hQ : 2 ≤ Nat.card Q) {qF : Q} (hco : ∀ q, ∃ v, A.Path q v qF) :
    ∀ᵐ z ∂(A.queryStoppedPipelineLaw I n cpairs spairs (Alg4.γ Q) (Alg4.β K n) (Alg4.b A K n)
        (Alg4.κ δ) qF (Alg4.Mhat K n δ qF) (Alg4.Rhat K n δ qF)),
      (z.queries : ℝ)
        ≤ 207360 * K * n ^ 2 * Fintype.card A.Trans * Real.log (Nat.card Q)
            * Real.log (1 / δ)
          + 1072 * K * n * Fintype.card A.Trans * Real.log (1 / δ) ^ 2 := by
  filter_upwards [queryStoppedPipelineLaw_queries_le_explicit (I := I) hn hc hs K hδ0
    (by linarith) hco] with z hz
  have h2 := Alg4.preprocessing_queries_le A K n hδ0 hδ hQ
  have h3 := Alg4.sampling_queries_le A hK1 hn1 hδ0 hδ
  linarith

/-- **Theorem `thm:e2e` for Algorithm 4 with every budget stopping the run before a query**,
for an automaton in the form of step 1 and the explicit adaptive parameters: the output law is
within `δ` of the uniform law on the canonical words of `𝒯(qF)`. -/
theorem query_stopped_pipeline_uniform_explicit (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {K : ℕ}
    (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) {qF : Q} (hco : ∀ q, ∃ v, A.Path q v qF)
    (hc : ∀ i, A.LevelOrderedUpTo i (cpairs i)) (hs : A.LevelOrdered spairs) :
    (1 / 2) * (((A.queryStoppedPipelineLaw I n cpairs spairs (Alg4.γ Q) (Alg4.β K n)
          (Alg4.b A K n) (Alg4.κ δ) qF (Alg4.Mhat K n δ qF) (Alg4.Rhat K n δ qF)).map
            StopOutcome.out).real {none}
        + ∑ u : CanWord A I qF,
            |((A.queryStoppedPipelineLaw I n cpairs spairs (Alg4.γ Q) (Alg4.β K n)
                (Alg4.b A K n) (Alg4.κ δ) qF (Alg4.Mhat K n δ qF) (Alg4.Rhat K n δ qF)).map
                  StopOutcome.out).real {some u.word}
              - 1 / (A.C I qF : ℝ)|)
      ≤ δ := by
  rw [queryStoppedPipelineLaw_map_out hn hc hs _ _ (Alg4.b_nonneg A K n) _ qF
    (Alg4.Mhat_pos_of_co K n hδ0 hδ1 hco)]
  simp only [map_word_real_some, map_word_real_none]
  exact adaptive_pipeline_uniform_explicit hn hreach hK hδ0 hδ1 hco

/-! ## The algorithm on a language slice -/

section Final

variable {F : Set Q} {n₀ : ℕ}

/-- **Algorithm 4 for the language, with every budget stopping the run before a query**:
`queryStoppedPipelineLaw` on the automaton `finalAut` of step 1 (end marker, restriction to the
states that reach the final state), with `n = n₀ + 1`, `K = Alg4.Kw ω n` and the explicit
adaptive parameters of Algorithm 4. -/
def queryStoppedFinalLaw (A : LNFA α Q) (I : Indep α) (F : Set Q) (n₀ ω : ℕ) (δ : ℝ)
    (hne : (A.langTraces I F n₀).Nonempty)
    (cp : ℕ → List ((A.finalAut F n₀ hne).Trans × WordsLE (Option α) (n₀ + 1)))
    (sp : List ((A.finalAut F n₀ hne).Trans × WordsLE (Option α) (n₀ + 1))) :
    Measure (StopOutcome (A.finalAut F n₀ hne)) :=
  (A.finalAut F n₀ hne).queryStoppedPipelineLaw I.withMarker (n₀ + 1) cp sp
    (Alg4.γ ((A.withMarker F n₀).CoState none)) (Alg4.β (Alg4.Kw ω (n₀ + 1)) (n₀ + 1))
    (Alg4.b (A.finalAut F n₀ hne) (Alg4.Kw ω (n₀ + 1)) (n₀ + 1)) (Alg4.κ δ)
    (finalState A F n₀)
    (Alg4.Mhat (Alg4.Kw ω (n₀ + 1)) (n₀ + 1) δ (finalState A F n₀))
    (Alg4.Rhat (Alg4.Kw ω (n₀ + 1)) (n₀ + 1) δ (finalState A F n₀))

/-- **The decoded output law is `finalLaw`.** -/
theorem queryStoppedFinalLaw_map_out (hn : ∀ q, A.level q ≤ n₀)
    (hne : (A.langTraces I F n₀).Nonempty) (ω : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {cp : ℕ → List ((A.finalAut F n₀ hne).Trans × WordsLE (Option α) (n₀ + 1))}
    {sp : List ((A.finalAut F n₀ hne).Trans × WordsLE (Option α) (n₀ + 1))}
    (hc : ∀ i, (A.finalAut F n₀ hne).LevelOrderedUpTo i (cp i))
    (hs : (A.finalAut F n₀ hne).LevelOrdered sp) :
    (A.queryStoppedFinalLaw I F n₀ ω δ hne cp sp).map (fun z => finalDecodeWord hne z.out)
      = A.finalLaw I F n₀ ω δ hne := by
  have h := queryStoppedPipelineLaw_map_out (I := I.withMarker) (finalAut_level_le hn hne) hc hs
    (Alg4.γ ((A.withMarker F n₀).CoState none)) (Alg4.β (Alg4.Kw ω (n₀ + 1)) (n₀ + 1))
    (Alg4.b_nonneg (A.finalAut F n₀ hne) (Alg4.Kw ω (n₀ + 1)) (n₀ + 1)) (Alg4.κ δ)
    (finalState A F n₀) (finalAut_Mhat_pos hne ω hδ0 hδ1)
    (Alg4.Rhat (Alg4.Kw ω (n₀ + 1)) (n₀ + 1) δ (finalState A F n₀))
  have h1 : (A.queryStoppedFinalLaw I F n₀ ω δ hne cp sp).map
        (fun z => finalDecodeWord hne z.out)
      = ((A.queryStoppedFinalLaw I F n₀ ω δ hne cp sp).map StopOutcome.out).map
          (finalDecodeWord hne) := by
    rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    rfl
  rw [h1]
  unfold queryStoppedFinalLaw
  rw [h, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  unfold finalLaw
  exact congrArg (fun f => Measure.map f _) (funext fun y => finalDecodeWord_map_word hne y)

/-- **The number of queries of the final algorithm**: almost surely at most `κ b + 4 r |T|`
membership queries, the bound of `final_queries_le`. -/
theorem queryStoppedFinalLaw_queries_le (hn : ∀ q, A.level q ≤ n₀)
    (hne : (A.langTraces I F n₀).Nonempty) (ω : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {cp : ℕ → List ((A.finalAut F n₀ hne).Trans × WordsLE (Option α) (n₀ + 1))}
    {sp : List ((A.finalAut F n₀ hne).Trans × WordsLE (Option α) (n₀ + 1))}
    (hc : ∀ i, (A.finalAut F n₀ hne).LevelOrderedUpTo i (cp i))
    (hs : (A.finalAut F n₀ hne).LevelOrdered sp) :
    ∀ᵐ z ∂(A.queryStoppedFinalLaw I F n₀ ω δ hne cp sp),
      (z.queries : ℝ)
        ≤ Alg4.κ δ * Alg4.b (A.finalAut F n₀ hne) (Alg4.Kw ω (n₀ + 1)) (n₀ + 1)
          + 4 * Alg4.R (Alg4.Kw ω (n₀ + 1)) (n₀ + 1) δ
            * Fintype.card (A.finalAut F n₀ hne).Trans :=
  queryStoppedPipelineLaw_queries_le_of_le (I := I.withMarker) (finalAut_level_le hn hne) hc hs
    (Alg4.γ ((A.withMarker F n₀).CoState none)) (Alg4.β (Alg4.Kw ω (n₀ + 1)) (n₀ + 1))
    (Alg4.b_nonneg (A.finalAut F n₀ hne) (Alg4.Kw ω (n₀ + 1)) (n₀ + 1)) (Alg4.κ δ)
    (finalState A F n₀) (finalAut_Mhat_pos hne ω hδ0 hδ1)
    fun W => Alg4.Rhat_le (Alg4.Kw ω (n₀ + 1)) (n₀ + 1) hδ0 hδ1 (finalState A F n₀) W

/-- **The number of queries of the final algorithm in closed form**, for `0 < δ ≤ 1/2` and
`ω ≥ 1`: almost surely at most
`207360 · K n² |T| ln|Q| ln(1/δ) + 1072 · K n |T| ln²(1/δ)`, where `n = n₀ + 1`,
`K = Alg4.Kw ω n`, and `|Q|`, `|T|` are the numbers of states and transitions of `finalAut`. -/
theorem queryStoppedFinalLaw_queries_le_bigO (hn : ∀ q, A.level q ≤ n₀)
    (hne : (A.langTraces I F n₀).Nonempty) {ω : ℕ} (hω : 1 ≤ ω) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 / 2)
    {cp : ℕ → List ((A.finalAut F n₀ hne).Trans × WordsLE (Option α) (n₀ + 1))}
    {sp : List ((A.finalAut F n₀ hne).Trans × WordsLE (Option α) (n₀ + 1))}
    (hc : ∀ i, (A.finalAut F n₀ hne).LevelOrderedUpTo i (cp i))
    (hs : (A.finalAut F n₀ hne).LevelOrdered sp) :
    ∀ᵐ z ∂(A.queryStoppedFinalLaw I F n₀ ω δ hne cp sp),
      (z.queries : ℝ)
        ≤ 207360 * (Alg4.Kw ω (n₀ + 1) : ℕ) * ((n₀ + 1 : ℕ) : ℝ) ^ 2
            * Fintype.card (A.finalAut F n₀ hne).Trans
            * Real.log (Nat.card ((A.withMarker F n₀).CoState none)) * Real.log (1 / δ)
          + 1072 * (Alg4.Kw ω (n₀ + 1) : ℕ) * ((n₀ + 1 : ℕ) : ℝ)
            * Fintype.card (A.finalAut F n₀ hne).Trans * Real.log (1 / δ) ^ 2 := by
  filter_upwards [queryStoppedFinalLaw_queries_le (I := I) hn hne ω hδ0 (by linarith) hc hs]
    with z hz
  have h2 := Alg4.preprocessing_queries_le (A.finalAut F n₀ hne) (Alg4.Kw ω (n₀ + 1)) (n₀ + 1)
    hδ0 hδ (finalAut_two_le_card_states hne)
  have h3 := Alg4.sampling_queries_le (A.finalAut F n₀ hne)
    (Alg4.one_le_Kw hω (Nat.succ_pos n₀)) (Nat.succ_pos n₀) hδ0 hδ
  linarith

/-- **Theorem 10.1 for the language, for Algorithm 4 with every budget stopping the run before
a query**: the decoded output law is within total variation distance `δ` of the uniform law on
the traces of the language slice. -/
theorem query_stopped_final_uniform_tv (hn : ∀ q, A.level q ≤ n₀)
    (hreach : ∀ q, ∃ w, A.Reach q w) {ω : ℕ} (hω : 1 ≤ ω) (hI : I.WidthLE ω)
    (hne : (A.langTraces I F n₀).Nonempty) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {cp : ℕ → List ((A.finalAut F n₀ hne).Trans × WordsLE (Option α) (n₀ + 1))}
    {sp : List ((A.finalAut F n₀ hne).Trans × WordsLE (Option α) (n₀ + 1))}
    (hc : ∀ i, (A.finalAut F n₀ hne).LevelOrderedUpTo i (cp i))
    (hs : (A.finalAut F n₀ hne).LevelOrdered sp) :
    tvDist ((A.queryStoppedFinalLaw I F n₀ ω δ hne cp sp).map
        fun z => finalDecodeWord hne z.out) (uniformSome (A.langTraces I F n₀)) ≤ δ := by
  rw [queryStoppedFinalLaw_map_out hn hne ω hδ0 hδ1 hc hs]
  exact final_uniform_tv hn hreach hω hI hne hδ0 hδ1

end Final

end LNFA

end CountingToSampling

#print axioms CountingToSampling.LNFA.queryStoppedCounterLaw_countableSupport
#print axioms CountingToSampling.LNFA.queryStoppedPipelineLaw_map_out
#print axioms CountingToSampling.LNFA.queryStoppedPipelineLaw_queries_le
#print axioms CountingToSampling.LNFA.queryStoppedPipelineLaw_queries_le_explicit
#print axioms CountingToSampling.LNFA.queryStoppedPipelineLaw_queries_le_bigO
#print axioms CountingToSampling.LNFA.query_stopped_pipeline_uniform_explicit
#print axioms CountingToSampling.LNFA.queryStoppedFinalLaw_map_out
#print axioms CountingToSampling.LNFA.queryStoppedFinalLaw_queries_le
#print axioms CountingToSampling.LNFA.queryStoppedFinalLaw_queries_le_bigO
#print axioms CountingToSampling.LNFA.query_stopped_final_uniform_tv
