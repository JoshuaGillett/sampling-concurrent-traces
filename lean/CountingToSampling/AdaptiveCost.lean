import CountingToSampling.AdaptivePipeline
import CountingToSampling.RepeatCost

/-!
# The cost of the sampling phase and the explicit cost bounds of Theorem 10.1

## Expected number of queries (Lemma 8.3 `lem:rep`, second statement; "Cost" paragraph)

The attempts of the sampling phase are run in order on `R` independent pairs (tape, index)
until the first success (`sampleSpace n W M R`, `repeatCost` of `RepeatCost.lean`).

* `algAttemptLaw_compl_none`: the success probability `σ` of one attempt,
  `(algAttemptLaw …) {none}ᶜ`, is `1 - f` for the failure probability `f`.
* `alg_expected_queries_le_geom`, **`alg_expected_queries_le`**: for valid weights with
  `(1 - ε) C(q) ≤ h(q)` at every state and `σ > 0`, the expected total number of membership
  queries (`genQueries`) of the attempts that are run is at most
  `|δ| / (1 - ε) · ∑_{i<R} (1 - σ)^i ≤ |δ| / ((1 - ε) σ)`.
* `repeatCost_eq_sum_ranAttempts`, `budgetSampleQueries_le_repeatCost`,
  `integral_budgetSampleQueries_le`: the number of queries `budgetSampleQueries` of the budgeted
  sampling phase of Algorithm 4 is at most that total, so its expectation is at most
  `|δ| / ((1 - ε) σ)` as well.
* `alg_success_ge_of_abort`, `alg_expected_queries_le_of_abort`: for `(1 ± ε)`-accurate weights
  and a cap whose conditional abort probability is at most `η < 1`,
  `σ ≥ (1 - η) / ((1 + ε) M)` and the expected number of queries is at most
  `(1 + ε) M |δ| / ((1 - ε) (1 - η))`.
* `adaptive_expected_queries_le`, `adaptive_expected_queries_le_sharp`: for `1/2`-accurate
  weights `W` and the cap `Alg4.Mhat` (resp. the halved cap `Alg4.Msharp`) of Algorithm 4, the
  expected number of queries of the sampling phase is at most `4 M(W) |δ|`.

## Explicit cost bounds (Theorem 10.1, second display)

For the explicit parameters `Alg4.*`, `0 < δ ≤ 1/2`, `K ≥ 1`, `n ≥ 1`, `|Q| ≥ 2`:

* `Alg4.κ_le`: `κ ≤ (45/2) ln(1/δ)`; `Alg4.γ_le`: `γ₀ ≤ 12 ln|Q|`;
  `Alg4.M_le`: `M ≤ (103/2) K n ln(1/δ)`; `Alg4.R_le`: `r ≤ 268 K n ln²(1/δ)`.
* **`Alg4.preprocessing_queries_le`**: `κ b ≤ 207360 · K n² |δ| ln|Q| ln(1/δ)`.
* **`Alg4.sampling_queries_le`**: `4 r |δ| ≤ 1072 · K n |δ| ln²(1/δ)`.
* `Alg4.expected_sampling_queries_le`: `4 M |δ| ≤ 206 · K n |δ| ln(1/δ)` (the expected cost of
  the sampling phase for accurate weights).
* `adaptive_pipeline_queries_le_bigO`: on every sample point, Algorithm 4 with the adaptive
  parameters makes at most
  `207360 · K n² |δ| ln|Q| ln(1/δ) + 1072 · K n |δ| ln²(1/δ)` membership queries.

There is no `sorry` and no axiom beyond `propext`, `Classical.choice`, `Quot.sound`.

## Deviations from the paper

* The expected cost charges every attempt that is run with the queries of a whole run of the
  generation procedure (`genQueries`); an attempt that stops at its budget of `|δ| M` queries
  makes fewer.  `integral_budgetSampleQueries_le` transfers the bound to the actual number of
  queries of the budgeted sampling phase.
* The `O(·)` statements are inequalities with explicit numerals (not optimized).  The bound on
  `κ b` does not need `K ≥ 1`, `n ≥ 1`; the bound on `4 r |δ|` does not need `|Q| ≥ 2`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable section

namespace CountingToSampling

/-! ## The total cost as a sum over the attempts that are run -/

/-- The total cost of attempts run until the first success is the sum of the costs of the
attempts that are run. -/
lemma repeatCost_eq_sum_ranAttempts {Ω T : Type*} {R : ℕ} (out : Ω → Option T) (cost : Ω → ℝ)
    (x : Fin R → Ω) :
    repeatCost out cost x = ∑ k ∈ ranAttempts (fun k => out (x k)), cost (x k) := by
  classical
  unfold repeatCost ranAttempts
  rw [Finset.sum_filter]

namespace LNFA

variable {α Q : Type*} [Finite α] [Finite Q] {A : LNFA α Q} {I : Indep α}

/-! ## Lemma 8.3, second statement: the expected number of queries -/

/-- The success probability of one attempt is `1 - f`, where `f` is its failure
probability. -/
lemma algAttemptLaw_compl_none (I : Indep α) (n : ℕ) (W : ValidW A) (qF : Q) {M : ℕ}
    (hM0 : 0 < M) :
    (algAttemptLaw I n W qF M).real {none}ᶜ = 1 - (algAttemptLaw I n W qF M).real {none} := by
  have := algAttemptLaw_prob I n W qF hM0
  exact probReal_compl_eq_one_sub MeasurableSet.of_discrete

/-- **Lemma 8.3, second statement, with the truncated geometric sum.**  Let `W` be valid
weights with `(1 - ε) C(q) ≤ h(q)` at every state, `ε < 1`.  Run `R` attempts in order on
independent pairs (tape, index) until the first success.  The expected total number of
membership queries of the attempts that are run is at most
`|δ| / (1 - ε) · ∑_{i<R} (1 - σ)^i`, where `σ` is the success probability of one attempt. -/
theorem alg_expected_queries_le_geom {n : ℕ} (hn : ∀ q, A.level q ≤ n) (W : ValidW A) {ε : ℝ}
    (hε1 : ε < 1) (hW : ∀ q, (1 - ε) * (A.C I q : ℝ) ≤ W.h q) (qF : Q) {M : ℕ} (hM0 : 0 < M)
    (R : ℕ) :
    ∫ x, repeatCost
          (fun p : A.Tape n × Fin M =>
            attemptOut (A.algTermSet I qF) (A.algOk I n qF M) p.1 p.2)
          (fun p => (A.genQueries I p.1 n : ℝ)) x ∂(sampleSpace n W M R)
      ≤ (Fintype.card A.Trans : ℝ) / (1 - ε)
        * ∑ i ∈ Finset.range R, (1 - (algAttemptLaw I n W qF M).real {none}ᶜ) ^ i := by
  rw [algAttemptLaw_compl_none I n W qF hM0, sub_sub_cancel]
  exact alg_repeat_cost n W qF hM0 (fun ω => (A.genQueries I ω n : ℝ))
    (integral_genQueries_le hn W hε1 hW) R

/-- **Lemma 8.3, second statement (expected sampling cost).**  Let `W` be valid weights with
`(1 - ε) C(q) ≤ h(q)` at every state, `ε < 1`, and let `σ > 0` be the success probability of
one attempt.  Run `R` attempts in order on independent pairs (tape, index) until the first
success.  The expected total number of membership queries of the attempts that are run is at
most `|δ| / ((1 - ε) σ)`, for every `R`. -/
theorem alg_expected_queries_le {n : ℕ} (hn : ∀ q, A.level q ≤ n) (W : ValidW A) {ε : ℝ}
    (hε1 : ε < 1) (hW : ∀ q, (1 - ε) * (A.C I q : ℝ) ≤ W.h q) (qF : Q) {M : ℕ} (hM0 : 0 < M)
    (hσ : 0 < (algAttemptLaw I n W qF M).real {none}ᶜ) (R : ℕ) :
    ∫ x, repeatCost
          (fun p : A.Tape n × Fin M =>
            attemptOut (A.algTermSet I qF) (A.algOk I n qF M) p.1 p.2)
          (fun p => (A.genQueries I p.1 n : ℝ)) x ∂(sampleSpace n W M R)
      ≤ (Fintype.card A.Trans : ℝ) / ((1 - ε) * (algAttemptLaw I n W qF M).real {none}ᶜ) := by
  rw [algAttemptLaw_compl_none I n W qF hM0] at hσ ⊢
  have hf : (algAttemptLaw I n W qF M).real {none} < 1 := by linarith
  obtain ⟨h1, h2⟩ := alg_repeat_queries n W qF hM0 (integral_genQueries_le hn W hε1 hW) hf R
  refine (h1.trans h2).trans (le_of_eq ?_)
  rw [div_div]

/-- The number of queries of the budgeted sampling phase is at most the total number of
queries of the runs of the generation procedure of the attempts that are run: an attempt makes
at most `genQueries` queries, and the budget only truncates. -/
theorem budgetSampleQueries_le_repeatCost (I : Indep α) (n : ℕ) (qF : Q) (M B : ℕ) {R : ℕ}
    (x : Fin R → A.Tape n × Fin M) :
    (A.budgetSampleQueries I n qF M B x : ℝ)
      ≤ repeatCost
          (fun p : A.Tape n × Fin M =>
            attemptOut (A.algTermSet I qF) (A.algOk I n qF M) p.1 p.2)
          (fun p => (A.genQueries I p.1 n : ℝ)) x := by
  rw [repeatCost_eq_sum_ranAttempts]
  have h1 : (A.budgetSampleQueries I n qF M B x : ℝ)
      ≤ ((∑ k ∈ ranAttempts (attemptOuts I n qF M x), A.attemptCost I n M (x k).1 : ℕ) : ℝ) := by
    exact_mod_cast min_le_left _ _
  refine h1.trans ?_
  rw [Nat.cast_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  exact_mod_cast attemptCost_le_genQueries I n M (x k).1

/-- **The expected number of queries of the budgeted sampling phase** (step 4 of Algorithm 4)
is at most `|δ| / ((1 - ε) σ)`, for every budget `B` and every number `R` of attempts. -/
theorem integral_budgetSampleQueries_le {n : ℕ} (hn : ∀ q, A.level q ≤ n) (W : ValidW A)
    {ε : ℝ} (hε1 : ε < 1) (hW : ∀ q, (1 - ε) * (A.C I q : ℝ) ≤ W.h q) (qF : Q) {M : ℕ}
    (hM0 : 0 < M) (hσ : 0 < (algAttemptLaw I n W qF M).real {none}ᶜ) (R B : ℕ) :
    ∫ x, (A.budgetSampleQueries I n qF M B x : ℝ) ∂(sampleSpace n W M R)
      ≤ (Fintype.card A.Trans : ℝ) / ((1 - ε) * (algAttemptLaw I n W qF M).real {none}ᶜ) := by
  have hprob := sampleSpace_prob n W hM0 R
  refine le_trans (integral_mono Integrable.of_finite Integrable.of_finite fun x => ?_)
    (alg_expected_queries_le hn W hε1 hW qF hM0 hσ R)
  exact budgetSampleQueries_le_repeatCost I n qF M B x

/-- **Theorem 8.2 (i) from an abort bound**: the success probability of one attempt is at
least `(1 - η) / ((1 + ε) M)`. -/
theorem alg_success_ge_of_abort {n : ℕ} (hn : ∀ q, A.level q ≤ n) (W : ValidW A) {ε : ℝ}
    (hε0 : 0 ≤ ε) (qF : Q) (hC : 0 < A.C I qF) (hF : W.h qF ≤ (1 + ε) * (A.C I qF : ℝ))
    {M : ℕ} (hM0 : 0 < M) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1)
    (habort : ∀ u : CanWord A I qF, (A.tapeMeasure W.h W.pos W.mono n).real
        ({ω | u ∈ A.algTermSet I qF ω} \ A.algOk I n qF M) ≤ η * (1 / W.h qF)) :
    (1 - η) / ((1 + ε) * M) ≤ (algAttemptLaw I n W qF M).real {none}ᶜ := by
  rw [algAttemptLaw_compl_none I n W qF hM0]
  have h := (alg_sampler_uniform_of_abort hn W hε0 qF hC hF hM0 hη0 hη1 habort 0).2
  linarith

/-- **The expected sampling cost for accurate weights.**  Let `W` be valid
`(1 ± ε)`-accurate weights and `M > 0` a cap whose conditional abort probability is at most
`η < 1`.  The expected total number of membership queries of the attempts, run until the first
success, is at most `(1 + ε) M |δ| / ((1 - ε) (1 - η))`, for every number `R` of attempts. -/
theorem alg_expected_queries_le_of_abort {n : ℕ} (hn : ∀ q, A.level q ≤ n) (W : ValidW A)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hh : ∀ q', (1 - ε) * (A.C I q' : ℝ) ≤ W.h q' ∧ W.h q' ≤ (1 + ε) * (A.C I q' : ℝ))
    (qF : Q) {M : ℕ} (hM0 : 0 < M) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1)
    (habort : ∀ u : CanWord A I qF, (A.tapeMeasure W.h W.pos W.mono n).real
        ({ω | u ∈ A.algTermSet I qF ω} \ A.algOk I n qF M) ≤ η * (1 / W.h qF)) (R : ℕ) :
    ∫ x, repeatCost
          (fun p : A.Tape n × Fin M =>
            attemptOut (A.algTermSet I qF) (A.algOk I n qF M) p.1 p.2)
          (fun p => (A.genQueries I p.1 n : ℝ)) x ∂(sampleSpace n W M R)
      ≤ (1 + ε) * M * Fintype.card A.Trans / ((1 - ε) * (1 - η)) := by
  have hε : 0 < 1 - ε := by linarith
  have hη : 0 < 1 - η := by linarith
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM0
  have hT : (0 : ℝ) ≤ Fintype.card A.Trans := Nat.cast_nonneg _
  have hC : 0 < A.C I qF := C_pos_of_nonempty (nonempty_of_accurate W.pos hh qF)
  have hσ := alg_success_ge_of_abort hn W hε0 qF hC (hh qF).2 hM0 hη0 hη1 habort
  have hσ0 : 0 < (1 - η) / ((1 + ε) * M) := by positivity
  refine (alg_expected_queries_le hn W hε1 (fun q => (hh q).1) qF hM0 (hσ0.trans_le hσ) R).trans
    ?_
  calc (Fintype.card A.Trans : ℝ) / ((1 - ε) * (algAttemptLaw I n W qF M).real {none}ᶜ)
      ≤ (Fintype.card A.Trans : ℝ) / ((1 - ε) * ((1 - η) / ((1 + ε) * M))) :=
        div_le_div_of_nonneg_left hT (mul_pos hε hσ0) (mul_le_mul_of_nonneg_left hσ hε.le)
    _ = (1 + ε) * M * Fintype.card A.Trans / ((1 - ε) * (1 - η)) := by
        field_simp

/-- **Expected cost of the sampling phase of Algorithm 4** ("Cost" paragraph).  For
`1/2`-accurate weights `W` and the adaptive cap `M = Alg4.Mhat K n δ qF W`, the expected total
number of membership queries of the attempts, run until the first success, is at most
`4 M |δ|`, for every number `R` of attempts. -/
theorem adaptive_expected_queries_le {n : ℕ} (hn : ∀ q, A.level q ≤ n) {K : ℕ}
    (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) {qF : Q} (hco : ∀ q, ∃ v, A.Path q v qF) (W : ValidW A)
    (hacc : Accurate I (1 / 2) W) (R : ℕ) :
    ∫ x, repeatCost
          (fun p : A.Tape n × Fin (Alg4.Mhat K n δ qF W) =>
            attemptOut (A.algTermSet I qF) (A.algOk I n qF (Alg4.Mhat K n δ qF W)) p.1 p.2)
          (fun p => (A.genQueries I p.1 n : ℝ)) x
        ∂(sampleSpace n W (Alg4.Mhat K n δ qF W) R)
      ≤ 4 * Alg4.Mhat K n δ qF W * Fintype.card A.Trans := by
  obtain ⟨v, hv⟩ := hco A.init
  have hM : 4 * Real.exp (-(Alg4.Mhat K n δ qF W : ℝ) / (2 * Bhat (1 / 2) K n (W.h qF)))
      ≤ δ / 4 :=
    cap_exp_le (Bhat_pos (by norm_num) (by norm_num) K n (W.one_le_of_path hv)) (by positivity)
      (Nat.le_ceil _)
  have hM0 : 0 < Alg4.Mhat K n δ qF W := cap_pos_of_exp_le hM (by linarith)
  have h := alg_expected_queries_le_of_abort hn W (ε := 1 / 2) (by norm_num) (by norm_num) hacc
    qF hM0 (η := δ / 4) (by positivity) (by linarith)
    (fun u => (alg_abort_hat hn W (ε := 1 / 2) (by norm_num) (by norm_num) hacc hK hco _
      u).trans (mul_le_mul_of_nonneg_right hM (one_div_pos.2 (W.pos qF)).le)) R
  refine h.trans ?_
  have hMT : (0 : ℝ) ≤ Alg4.Mhat K n δ qF W * Fintype.card A.Trans := by positivity
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith

/-- **Expected cost of the sampling phase with the halved cap**: for `1/2`-accurate weights
`W` and `M = Alg4.Msharp K n δ qF W`, at most `4 M |δ|` membership queries in expectation. -/
theorem adaptive_expected_queries_le_sharp {n : ℕ} (hn : ∀ q, A.level q ≤ n) {K : ℕ}
    (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) {qF : Q} (hco : ∀ q, ∃ v, A.Path q v qF) (W : ValidW A)
    (hacc : Accurate I (1 / 2) W) (R : ℕ) :
    ∫ x, repeatCost
          (fun p : A.Tape n × Fin (Alg4.Msharp K n δ qF W) =>
            attemptOut (A.algTermSet I qF) (A.algOk I n qF (Alg4.Msharp K n δ qF W)) p.1 p.2)
          (fun p => (A.genQueries I p.1 n : ℝ)) x
        ∂(sampleSpace n W (Alg4.Msharp K n δ qF W) R)
      ≤ 4 * Alg4.Msharp K n δ qF W * Fintype.card A.Trans := by
  obtain ⟨v, hv⟩ := hco A.init
  have hM : 8 * Real.exp (-(Alg4.Msharp K n δ qF W : ℝ) / Bhat (1 / 2) K n (W.h qF))
      ≤ δ / 4 :=
    cap_exp_le_sharp (Bhat_pos (by norm_num) (by norm_num) K n (W.one_le_of_path hv))
      (by positivity) (Nat.le_ceil _)
  have hM0 : 0 < Alg4.Msharp K n δ qF W := cap_pos_of_exp_le_sharp hM (by linarith)
  have h := alg_expected_queries_le_of_abort hn W (ε := 1 / 2) (by norm_num) (by norm_num) hacc
    qF hM0 (η := δ / 4) (by positivity) (by linarith)
    (fun u => (alg_abort_sharp hn W (ε := 1 / 2) (by norm_num) (by norm_num) hacc hK hco _
      u).trans (mul_le_mul_of_nonneg_right hM (one_div_pos.2 (W.pos qF)).le)) R
  refine h.trans ?_
  have hMT : (0 : ℝ) ≤ Alg4.Msharp K n δ qF W * Fintype.card A.Trans := by positivity
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith

/-! ## Explicit cost bounds -/

section Explicit

omit [Finite α] [Finite Q] in
lemma two_thirds_le_log_inv {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    2 / 3 ≤ Real.log (1 / δ) := by
  have h2 : (2 : ℝ) ≤ 1 / δ := by
    rw [le_div_iff₀ hδ0]
    linarith
  exact two_thirds_le_log_two.trans (Real.log_le_log (by norm_num) h2)

omit [Finite α] [Finite Q] in
/-- `ln(4/δ) ≤ 3 ln(1/δ)` for `δ ≤ 1/2`. -/
lemma log_four_div_le {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    Real.log (4 / δ) ≤ 3 * Real.log (1 / δ) := by
  have h2 : Real.log 2 ≤ Real.log (1 / δ) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ0]; linarith)
  have e : (4 : ℝ) / δ = 2 * (2 * (1 / δ)) := by ring
  rw [e, Real.log_mul (by norm_num) (by positivity), Real.log_mul (by norm_num) (by positivity)]
  linarith

omit [Finite α] [Finite Q] in
/-- `ln(16/δ) ≤ 5 ln(1/δ)` for `δ ≤ 1/2`. -/
lemma log_sixteen_div_le {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    Real.log (4 / (δ / 4)) ≤ 5 * Real.log (1 / δ) := by
  have h2 : Real.log 2 ≤ Real.log (1 / δ) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ0]; linarith)
  have e : (4 : ℝ) / (δ / 4) = 2 * (2 * (2 * (2 * (1 / δ)))) := by
    field_simp
    norm_num
  rw [e, Real.log_mul (by norm_num) (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_mul (by norm_num) (by positivity), Real.log_mul (by norm_num) (by positivity)]
  linarith

namespace Alg4

omit [Finite α] [Finite Q] in
/-- `κ = ⌈7 ln(4/δ)⌉ ≤ (45/2) ln(1/δ)` for `δ ≤ 1/2`. -/
lemma κ_le {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    (κ δ : ℝ) ≤ 45 / 2 * Real.log (1 / δ) := by
  have hL := two_thirds_le_log_inv hδ0 hδ
  have h4 := log_four_div_le hδ0 hδ
  have h0 : 0 ≤ 7 * Real.log (4 / δ) := by
    have : 0 ≤ Real.log (4 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
    linarith
  have hc := (Nat.ceil_lt_add_one h0).le
  unfold κ
  linarith

omit [Finite α] [Finite Q] in
/-- `γ₀ = ⌈2 ln(8|Q|) / ln(16/7)⌉ ≤ 12 ln|Q|` for `|Q| ≥ 2`. -/
lemma γ_le (hQ : 2 ≤ Nat.card Q) : (γ Q : ℝ) ≤ 12 * Real.log (Nat.card Q) := by
  have hQ' : (2 : ℝ) ≤ Nat.card Q := by exact_mod_cast hQ
  have hQpos : (0 : ℝ) < Nat.card Q := by linarith
  have hLQ : Real.log 2 ≤ Real.log (Nat.card Q) := Real.log_le_log (by norm_num) hQ'
  have hl2 := two_thirds_le_log_two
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
      ≤ 92 / 9 * Real.log (Nat.card Q) := by
    rw [div_le_iff₀ (by linarith), h8]
    nlinarith [mul_le_mul_of_nonneg_left h167
      (show (0 : ℝ) ≤ Real.log (Nat.card Q) by linarith)]
  have h0 : 0 ≤ 2 * Real.log (8 * Nat.card Q) / Real.log (16 / 7) := by
    refine div_nonneg ?_ (by linarith)
    rw [h8]
    linarith
  have hc := (Nat.ceil_lt_add_one h0).le
  unfold γ
  linarith

omit [Finite α] [Finite Q] in
/-- `M = ⌈2 B̄ ln(4/η)⌉ ≤ (103/2) K n ln(1/δ)` for `δ ≤ 1/2`, `K ≥ 1`, `n ≥ 1`. -/
lemma M_le {K n : ℕ} (hK : 1 ≤ K) (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    (M K n δ : ℝ) ≤ 103 / 2 * K * n * Real.log (1 / δ) := by
  have hL := two_thirds_le_log_inv hδ0 hδ
  have h16 := log_sixteen_div_le hδ0 hδ
  have hℓ0 : 0 ≤ Real.log (4 / (δ / 4)) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith)
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hP : (1 : ℝ) ≤ (K : ℝ) * n := by nlinarith
  have hB : (0 : ℝ) ≤ 2 * (2 + 3 * (K : ℝ) * n) := by nlinarith
  have h0 : 0 ≤ 2 * Bbar (1 / 2) K n * Real.log (4 / (δ / 4)) := by
    rw [Bbar_half]
    exact mul_nonneg hB hℓ0
  have hc := (Nat.ceil_lt_add_one h0).le
  rw [Bbar_half] at hc
  have hA := mul_le_mul_of_nonneg_left h16 hB
  have hPL : 1 * Real.log (1 / δ) ≤ (K : ℝ) * n * Real.log (1 / δ) :=
    mul_le_mul_of_nonneg_right hP (by linarith)
  unfold M
  rw [Bbar_half]
  nlinarith

omit [Finite α] [Finite Q] in
/-- `r = ⌈3M / (2 (1 - η)) · ln(4/δ)⌉ ≤ 268 K n ln²(1/δ)` for `δ ≤ 1/2`, `K ≥ 1`, `n ≥ 1`. -/
lemma R_le {K n : ℕ} (hK : 1 ≤ K) (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    (R K n δ : ℝ) ≤ 268 * K * n * Real.log (1 / δ) ^ 2 := by
  have hL := two_thirds_le_log_inv hδ0 hδ
  have hL0 : 0 ≤ Real.log (1 / δ) := by linarith
  have h4 := log_four_div_le hδ0 hδ
  have hℓ0 : 0 ≤ Real.log (4 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hP : (1 : ℝ) ≤ (K : ℝ) * n := by nlinarith
  have hM := M_le hK hn hδ0 hδ
  have hM0 : (0 : ℝ) ≤ M K n δ := Nat.cast_nonneg _
  have hden : 0 < 2 * (1 - δ / 4) := by linarith
  -- `3M / (2 (1 - δ/4)) ≤ (12/7) M`
  have h1 : 3 * (M K n δ : ℝ) / (2 * (1 - δ / 4)) ≤ 12 / 7 * M K n δ := by
    rw [div_le_iff₀ hden]
    nlinarith [mul_le_mul_of_nonneg_left (show (7 : ℝ) / 8 ≤ 1 - δ / 4 by linarith) hM0]
  have h10 : 0 ≤ 3 * (M K n δ : ℝ) / (2 * (1 - δ / 4)) := by positivity
  have h2 : 3 * (M K n δ : ℝ) / (2 * (1 - δ / 4)) * Real.log (4 / δ)
      ≤ 12 / 7 * M K n δ * (3 * Real.log (1 / δ)) :=
    mul_le_mul h1 h4 hℓ0 (by positivity)
  have h3 : (M K n δ : ℝ) * Real.log (1 / δ)
      ≤ 103 / 2 * K * n * Real.log (1 / δ) * Real.log (1 / δ) :=
    mul_le_mul_of_nonneg_right hM hL0
  have h5 : (2 / 3 : ℝ) * (2 / 3) ≤ Real.log (1 / δ) * Real.log (1 / δ) :=
    mul_le_mul hL hL (by norm_num) hL0
  have h6 : 1 * (Real.log (1 / δ) * Real.log (1 / δ))
      ≤ (K : ℝ) * n * (Real.log (1 / δ) * Real.log (1 / δ)) :=
    mul_le_mul_of_nonneg_right hP (mul_nonneg hL0 hL0)
  have hc := (Nat.ceil_lt_add_one (mul_nonneg h10 hℓ0)).le
  unfold R
  nlinarith

/-- **Theorem 10.1, preprocessing cost**: `κ b = O(K n² |δ| log|Q| log(1/δ))`, explicitly
`κ b ≤ 207360 · K n² |δ| ln|Q| ln(1/δ)` for `0 < δ ≤ 1/2` and `|Q| ≥ 2`. -/
theorem preprocessing_queries_le (A : LNFA α Q) (K n : ℕ) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 / 2) (hQ : 2 ≤ Nat.card Q) :
    (κ δ : ℝ) * b A K n
      ≤ 207360 * K * n ^ 2 * Fintype.card A.Trans * Real.log (Nat.card Q)
        * Real.log (1 / δ) := by
  have hκ := κ_le hδ0 hδ
  have hγ := γ_le (Q := Q) hQ
  have hL := two_thirds_le_log_inv hδ0 hδ
  have hc0 : (0 : ℝ) ≤ 768 * K * n ^ 2 * Fintype.card A.Trans := by positivity
  have hb : b A K n = 768 * K * n ^ 2 * Fintype.card A.Trans * (γ Q : ℝ) := by
    unfold b β
    push_cast
    ring
  have hb' : b A K n
      ≤ 768 * K * n ^ 2 * Fintype.card A.Trans * (12 * Real.log (Nat.card Q)) := by
    rw [hb]
    exact mul_le_mul_of_nonneg_left hγ hc0
  have hb0 : 0 ≤ b A K n := by
    rw [hb]
    positivity
  calc (κ δ : ℝ) * b A K n
      ≤ 45 / 2 * Real.log (1 / δ)
          * (768 * K * n ^ 2 * Fintype.card A.Trans * (12 * Real.log (Nat.card Q))) :=
        mul_le_mul hκ hb' hb0 (by linarith)
    _ = 207360 * K * n ^ 2 * Fintype.card A.Trans * Real.log (Nat.card Q)
          * Real.log (1 / δ) := by ring

/-- **Theorem 10.1, sampling cost**: `4 r |δ| = O(n K |δ| log²(1/δ))`, explicitly
`4 r |δ| ≤ 1072 · K n |δ| ln²(1/δ)` for `0 < δ ≤ 1/2`, `K ≥ 1` and `n ≥ 1`. -/
theorem sampling_queries_le (A : LNFA α Q) {K n : ℕ} (hK : 1 ≤ K) (hn : 1 ≤ n) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    4 * (R K n δ : ℝ) * Fintype.card A.Trans
      ≤ 1072 * K * n * Fintype.card A.Trans * Real.log (1 / δ) ^ 2 := by
  have hR := R_le hK hn hδ0 hδ
  have hT : (0 : ℝ) ≤ Fintype.card A.Trans := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right hR hT]

/-- **Expected sampling cost** ("Cost" paragraph): `4 M |δ| ≤ 206 · K n |δ| ln(1/δ)` for
`0 < δ ≤ 1/2`, `K ≥ 1` and `n ≥ 1`.  By `adaptive_expected_queries_le` and `Alg4.Mhat_le` this
bounds the expected number of queries of the sampling phase when the weights are accurate. -/
theorem expected_sampling_queries_le (A : LNFA α Q) {K n : ℕ} (hK : 1 ≤ K) (hn : 1 ≤ n)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    4 * (M K n δ : ℝ) * Fintype.card A.Trans
      ≤ 206 * K * n * Fintype.card A.Trans * Real.log (1 / δ) := by
  have hM := M_le hK hn hδ0 hδ
  have hT : (0 : ℝ) ≤ Fintype.card A.Trans := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right hM hT]

end Alg4

/-- **Theorem 10.1, the number of queries in closed form.**  For `0 < δ ≤ 1/2`, `K ≥ 1`,
`n ≥ 1` and `|Q| ≥ 2`, Algorithm 4 with the explicit adaptive parameters makes, on every
sample point, at most `207360 · K n² |δ| ln|Q| ln(1/δ) + 1072 · K n |δ| ln²(1/δ)` membership
queries. -/
theorem adaptive_pipeline_queries_le_bigO {K n : ℕ} (hK : 1 ≤ K) (hn : 1 ≤ n) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (hQ : 2 ≤ Nat.card Q)
    (s : Fin (Alg4.κ δ) → CState A) (I : Indep α) (qF : Q)
    (x : Fin (Alg4.Rhat K n δ qF (medW fun i => budgetOut (Alg4.b A K n) (s i)))
      → A.Tape n × Fin (Alg4.Mhat K n δ qF (medW fun i => budgetOut (Alg4.b A K n) (s i)))) :
    preQueries (Alg4.b A K n) s
        + (A.budgetSampleQueries I n qF
            (Alg4.Mhat K n δ qF (medW fun i => budgetOut (Alg4.b A K n) (s i)))
            (4 * Alg4.Rhat K n δ qF (medW fun i => budgetOut (Alg4.b A K n) (s i))
              * Fintype.card A.Trans) x : ℝ)
      ≤ 207360 * K * n ^ 2 * Fintype.card A.Trans * Real.log (Nat.card Q) * Real.log (1 / δ)
        + 1072 * K * n * Fintype.card A.Trans * Real.log (1 / δ) ^ 2 := by
  have h1 := adaptive_pipeline_queries_le_explicit K n hδ0 (by linarith) s I qF x
  have h2 := Alg4.preprocessing_queries_le A K n hδ0 hδ hQ
  have h3 := Alg4.sampling_queries_le A hK hn hδ0 hδ
  linarith

end Explicit

end LNFA

end CountingToSampling

/-! ## Axiom audit -/

#print axioms CountingToSampling.repeatCost_eq_sum_ranAttempts
#print axioms CountingToSampling.LNFA.alg_expected_queries_le_geom
#print axioms CountingToSampling.LNFA.alg_expected_queries_le
#print axioms CountingToSampling.LNFA.budgetSampleQueries_le_repeatCost
#print axioms CountingToSampling.LNFA.integral_budgetSampleQueries_le
#print axioms CountingToSampling.LNFA.alg_success_ge_of_abort
#print axioms CountingToSampling.LNFA.alg_expected_queries_le_of_abort
#print axioms CountingToSampling.LNFA.adaptive_expected_queries_le
#print axioms CountingToSampling.LNFA.adaptive_expected_queries_le_sharp
#print axioms CountingToSampling.LNFA.Alg4.κ_le
#print axioms CountingToSampling.LNFA.Alg4.γ_le
#print axioms CountingToSampling.LNFA.Alg4.M_le
#print axioms CountingToSampling.LNFA.Alg4.R_le
#print axioms CountingToSampling.LNFA.Alg4.preprocessing_queries_le
#print axioms CountingToSampling.LNFA.Alg4.sampling_queries_le
#print axioms CountingToSampling.LNFA.Alg4.expected_sampling_queries_le
#print axioms CountingToSampling.LNFA.adaptive_pipeline_queries_le_bigO
