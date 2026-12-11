import CountingToSampling.AdaptiveBound
import CountingToSampling.BudgetPipeline

/-!
# Theorem 10.1 with the adaptive parameters of Algorithm 4, and the halved cap

`BudgetPipeline.lean` proves Theorem 10.1 (`thm:e2e`) for the non-adaptive constant
`B̄ = 2 + 3 K n`.  This file proves it for the parameters of Algorithm 4 as stated in the
paper, where the cap and the number of attempts depend on the weights `W` computed by the
preprocessing phase:

* `B̂(W) = 2 + 3 K min(n, ln h(qF))` (`Bhat (1/2) K n (W.h qF)`, see `Bhat_half`),
* `M(W) = ⌈2 B̂(W) ln(4/η)⌉`, `η = δ/4` (`Alg4.Mhat`),
* `r(W) = ⌈3 M(W) / (2 (1 - η)) · ln(4/δ)⌉` (`Alg4.Rhat`),

and for the halved cap `M(W) = ⌈B̂(W) ln(8/η)⌉` (`Alg4.Msharp`, `Alg4.Rsharp`) of the sentence
after the proof of Theorem 10.1, which uses the sharp tails of Corollary 5.12.

## Results

* `preWeightLaw_fail_le`: the weights of the preprocessing phase are `1/2`-accurate except
  with probability `δ/4` (Lemma 9.7 and Proposition 9.9 with the parameters of Algorithm 4).
* `alg_sampler_half_of_abort`, `budget_sample_tv_le_of_abort`: for `1/2`-accurate weights, a
  cap with conditional abort probability at most `η = δ/4` and
  `R ≥ 3M / (2 (1 - η)) · ln(4/δ)`, the unbudgeted sampling phase is within `δ/2` of uniform
  and the budgeted one within `3δ/4`.
* `adaptive_pipeline_of_abort`: the assembly of Theorem 10.1 from an abstract per-weights
  abort bound, for weight-dependent `M`, `R`.
* **Theorem 10.1 (adaptive)** `adaptive_pipeline_uniform`: for weight-dependent `M`, `R` with
  `4 exp(-M(W) / (2 B̂(W))) ≤ η` and `R(W) ≥ 3 M(W) / (2 (1 - η)) · ln(4/δ)`, the output law
  `Π` satisfies `(1/2) (Π {none} + ∑ u, |Π {some u} - 1 / C(qF)|) ≤ δ`.
  `adaptive_pipeline_uniform_explicit`: the same with all the ceilings of Algorithm 4.
* **Theorem 10.1 with the halved cap** `adaptive_pipeline_uniform_sharp` (hypothesis
  `8 exp(-M(W) / B̂(W)) ≤ η`) and `adaptive_pipeline_uniform_sharp_explicit`
  (`M(W) = ⌈B̂(W) ln(8/η)⌉`): the same guarantee `≤ δ`.
* **Query bound** `adaptive_pipeline_queries_le`: on every sample point (the states `s i` of
  the `κ` unbudgeted counter runs, which determine the weights
  `W = medW (fun i => budgetOut b (s i))`, and the `R(W)` pairs (tape, index) of the sampling
  phase) the algorithm makes at most `κ b + 4 R(W) |δ|` membership queries.
* `Alg4.Mhat_le`, `Alg4.Rhat_le`, `Alg4.Msharp_le`, `Alg4.Rsharp_le`: the adaptive parameters
  are at most the non-adaptive `Alg4.M`, `Alg4.R`; hence
  `adaptive_pipeline_queries_le_explicit`, `adaptive_pipeline_queries_le_sharp_explicit`: at
  most `κ b + 4 r |δ|` queries with the non-adaptive `r = Alg4.R K n δ`.

There is no `sorry` and no axiom beyond `propext`, `Classical.choice`, `Quot.sound`.

## Deviations from the paper and added hypotheses

* The automaton is the one produced by step 1 of Algorithm 4: layered, every state reachable
  (`hreach`) and every state with a path to `qF` (`hco : ∀ q, ∃ v, A.Path q v qF`); `K` is a
  factorization bound.  Step 1 itself is not part of these theorems; it is added in
  `EndMarker.lean`, `FinalPrune.lean`, `FinalTheorem.lean` and `Unroll.lean`.
* The query bound is a statement about every sample point, not about a joint law of output
  and number of queries (as in `BudgetPipeline.lean`).
* With the halved cap the number of attempts is computed from the halved cap by the same
  formula, `r = ⌈3M / (2 (1 - η)) · ln(4/δ)⌉`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable section

namespace CountingToSampling

/-! ## Arithmetic of the halved cap -/

section Arithmetic

/-- The cap is positive as soon as the sharp abort bound is below `1`. -/
lemma cap_pos_of_exp_le_sharp {M : ℕ} {B η : ℝ} (hM : 8 * Real.exp (-(M : ℝ) / B) ≤ η)
    (hη1 : η < 1) : 0 < M := by
  by_contra h
  have hM0 : M = 0 := by omega
  rw [hM0, Nat.cast_zero, neg_zero, zero_div, Real.exp_zero] at hM
  linarith

/-- The choice of the halved cap: `M ≥ B ln(8/η)` gives `8 exp(-M / B) ≤ η`. -/
lemma cap_exp_le_sharp {B η : ℝ} (hB : 0 < B) (hη : 0 < η) {M : ℕ}
    (hM : B * Real.log (8 / η) ≤ M) : 8 * Real.exp (-(M : ℝ) / B) ≤ η := by
  have h1 : -(M : ℝ) / B ≤ -Real.log (8 / η) := by
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ hB]
    linarith
  have h2 : Real.exp (-(M : ℝ) / B) ≤ η / 8 := by
    calc Real.exp (-(M : ℝ) / B) ≤ Real.exp (-Real.log (8 / η)) := Real.exp_le_exp.2 h1
      _ = η / 8 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  linarith

end Arithmetic

namespace LNFA

variable {α Q : Type*} [Finite α] [Finite Q] {A : LNFA α Q} {I : Indep α}

/-! ## The preprocessing phase -/

/-- **The preprocessing phase of Algorithm 4** (Lemma 9.7 and Proposition 9.9): with
`β ≥ 48 K n`, `γ ≥ 2 ln(8|Q|) / ln(16/7)`, `b ≥ 16 β γ n |δ|` and `κ ≥ 7 ln(4/δ)`, the weights
are `1/2`-accurate except with probability `δ/4`. -/
theorem preWeightLaw_fail_le {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {K : ℕ}
    (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t) {δ : ℝ} (hδ0 : 0 < δ)
    {β : ℕ} (hβ : 48 * (K : ℝ) * n ≤ β) {γ : ℕ}
    (hγ : 2 * Real.log (8 * Nat.card Q) / Real.log (16 / 7) ≤ γ) {b : ℝ}
    (hb : 16 * (β : ℝ) * γ * n * Fintype.card A.Trans ≤ b) {κ : ℕ}
    (hκ : 7 * Real.log (4 / δ) ≤ κ) :
    (A.preWeightLaw I n γ β b κ).real {W | ¬ Accurate I (1 / 2) W} ≤ δ / 4 := by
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

/-! ## The sampling phase for accurate weights -/

/-- **Theorem 8.2 and Lemma 8.3 with the parameters of Algorithm 4, from an abort bound.**
For `1/2`-accurate weights, a cap `M > 0` whose conditional abort probability is at most
`η = δ/4`, and `R ≥ 3M / (2 (1 - η)) · ln(4/δ)`, the unbudgeted sampling phase is within `δ/2`
of the uniform law. -/
theorem alg_sampler_half_of_abort {n : ℕ} (hn : ∀ q, A.level q ≤ n) (W : ValidW A)
    (hacc : Accurate I (1 / 2) W) (qF : Q) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {M : ℕ}
    (hM0 : 0 < M)
    (habort : ∀ u : CanWord A I qF, (A.tapeMeasure W.h W.pos W.mono n).real
        ({ω | u ∈ A.algTermSet I qF ω} \ A.algOk I n qF M) ≤ δ / 4 * (1 / W.h qF))
    {R : ℕ} (hR : 3 * (M : ℝ) / (2 * (1 - δ / 4)) * Real.log (4 / δ) ≤ R) :
    (1 / 2) * ((algSampleLaw I n W qF M R).real {none}
        + ∑ u : CanWord A I qF,
            |(algSampleLaw I n W qF M R).real {some u} - 1 / (A.C I qF : ℝ)|) ≤ δ / 2 := by
  have hη1 : δ / 4 < 1 := by linarith
  have hC : 0 < A.C I qF := C_pos_of_nonempty (nonempty_of_accurate W.pos hacc qF)
  obtain ⟨h1, h2⟩ := alg_sampler_uniform_of_abort hn W (ε := 1 / 2) (by norm_num) qF hC
    (hacc qF).2 hM0 (by positivity) hη1 habort R
  have hpow : (algAttemptLaw I n W qF M).real {none} ^ R ≤ δ / 4 :=
    fail_pow_le hM0 hη1 hδ0 measureReal_nonneg h2 hR
  linarith

/-- **The budgeted sampling phase for accurate weights.**  Under the hypotheses of
`alg_sampler_half_of_abort`, the sampling phase with the total budget of `4 R |δ|` queries is
within `δ/2 + δ/4` of the uniform law. -/
theorem budget_sample_tv_le_of_abort {n : ℕ} (hn : ∀ q, A.level q ≤ n) (W : ValidW A)
    (hacc : Accurate I (1 / 2) W) (qF : Q) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {M : ℕ}
    (hM0 : 0 < M)
    (habort : ∀ u : CanWord A I qF, (A.tapeMeasure W.h W.pos W.mono n).real
        ({ω | u ∈ A.algTermSet I qF ω} \ A.algOk I n qF M) ≤ δ / 4 * (1 / W.h qF))
    {R : ℕ} (hR : 3 * (M : ℝ) / (2 * (1 - δ / 4)) * Real.log (4 / δ) ≤ R) :
    (1 / 2) * ((budgetSampleLaw I n W qF M R (4 * R * Fintype.card A.Trans)).real {none}
        + ∑ u : CanWord A I qF,
            |(budgetSampleLaw I n W qF M R (4 * R * Fintype.card A.Trans)).real {some u}
              - 1 / (A.C I qF : ℝ)|) ≤ 3 * δ / 4 := by
  have h1 := budget_sample_tv_le_half (I := I) hn W (fun q => (hacc q).1) qF hM0 R
    (1 / (A.C I qF : ℝ))
  have h2 := alg_sampler_half_of_abort hn W hacc qF hδ0 hδ1 hM0 habort hR
  have h3 : Real.exp (-(2 * R : ℝ) / (3 * M)) ≤ δ / 4 :=
    budget_exp_le hM0 (by positivity) (by linarith) hδ0 (by linarith) hR
  linarith

/-! ## The assembly of Theorem 10.1 from a per-weights abort bound -/

/-- **Theorem 10.1 from a per-weights abort bound.**  Let the cap `M W > 0` and the number of
attempts `R W` depend on the weights.  If for `1/2`-accurate weights `W` the conditional abort
probability of an attempt with the cap `M W` is at most `η = δ/4` and
`R W ≥ 3 M W / (2 (1 - η)) · ln(4/δ)`, then the output of Algorithm 4 is within `δ` of the
uniform law on the canonical words of `𝒯(qF)`. -/
theorem adaptive_pipeline_of_abort {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {K : ℕ}
    (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) {β : ℕ} (hβ : 48 * (K : ℝ) * n ≤ β) {γ : ℕ}
    (hγ : 2 * Real.log (8 * Nat.card Q) / Real.log (16 / 7) ≤ γ) {b : ℝ}
    (hb : 16 * (β : ℝ) * γ * n * Fintype.card A.Trans ≤ b) {κ : ℕ}
    (hκ : 7 * Real.log (4 / δ) ≤ κ) (qF : Q) (M R : ValidW A → ℕ) (hM0 : ∀ W, 0 < M W)
    (habort : ∀ W, Accurate I (1 / 2) W → ∀ u : CanWord A I qF,
      (A.tapeMeasure W.h W.pos W.mono n).real
        ({ω | u ∈ A.algTermSet I qF ω} \ A.algOk I n qF (M W)) ≤ δ / 4 * (1 / W.h qF))
    (hR : ∀ W, Accurate I (1 / 2) W →
      3 * (M W : ℝ) / (2 * (1 - δ / 4)) * Real.log (4 / δ) ≤ R W) :
    (1 / 2) * ((A.budgetPipelineLaw I n γ β b κ qF M R).real {none}
        + ∑ u : CanWord A I qF,
            |(A.budgetPipelineLaw I n γ β b κ qF M R).real {some u} - 1 / (A.C I qF : ℝ)|)
      ≤ δ := by
  refine budget_pipeline_tv_le hn γ β b κ (C_pos_of_nonempty (hreach qF)) M R hM0 hδ0.le
    (preWeightLaw_fail_le hn hreach hK hδ0 hβ hγ hb hκ) (fun W hW => ?_) (fun W hW => ?_)
  · exact alg_sampler_half_of_abort hn W hW qF hδ0 hδ1 (hM0 W) (habort W hW) (hR W hW)
  · exact budget_exp_le (hM0 W) (by positivity) (by linarith) hδ0 (by linarith) (hR W hW)

/-! ## Theorem 10.1 with the adaptive parameters -/

/-- **Theorem 10.1 (almost-uniform sampler) with the weight-dependent constant
`B̂(W) = 2 + 3 K min(n, ln h(qF))`.**

Let `A` be a layered automaton all of whose states are reachable, have level at most `n` and
have a path to `qF`; let `K` be a factorization bound and `0 < δ < 1`.  Run Algorithm 4 with
`ε = 1/2`, `η = δ/4` and

* `β ≥ 48 K n` runs per batch and `γ ≥ 2 ln(8|Q|) / ln(16/7)` batches per level,
* a budget of `b ≥ 16 β γ n |δ|` queries for each of the `κ ≥ 7 ln(4/δ)` runs of the counter,
* for the weights `W` of the preprocessing phase, a cap `M W` with
  `4 exp(-M W / (2 B̂(W))) ≤ η` (that is `M W ≥ 2 B̂(W) ln(4/η)`, see `cap_exp_le`),
* `R W ≥ 3 M W / (2 (1 - η)) · ln(4/δ)` attempts with a total budget of `4 R W |δ|` queries.

Then the output law `Π` on the canonical words of `𝒯(qF)` and `none` satisfies
`(1/2) (Π {none} + ∑ u, |Π {some u} - 1 / C(qF)|) ≤ δ`. -/
theorem adaptive_pipeline_uniform {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {K : ℕ}
    (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) {β : ℕ} (hβ : 48 * (K : ℝ) * n ≤ β) {γ : ℕ}
    (hγ : 2 * Real.log (8 * Nat.card Q) / Real.log (16 / 7) ≤ γ) {b : ℝ}
    (hb : 16 * (β : ℝ) * γ * n * Fintype.card A.Trans ≤ b) {κ : ℕ}
    (hκ : 7 * Real.log (4 / δ) ≤ κ) {qF : Q} (hco : ∀ q, ∃ v, A.Path q v qF)
    {M R : ValidW A → ℕ}
    (hM : ∀ W, 4 * Real.exp (-(M W : ℝ) / (2 * Bhat (1 / 2) K n (W.h qF))) ≤ δ / 4)
    (hR : ∀ W, 3 * (M W : ℝ) / (2 * (1 - δ / 4)) * Real.log (4 / δ) ≤ R W) :
    (1 / 2) * ((A.budgetPipelineLaw I n γ β b κ qF M R).real {none}
        + ∑ u : CanWord A I qF,
            |(A.budgetPipelineLaw I n γ β b κ qF M R).real {some u} - 1 / (A.C I qF : ℝ)|)
      ≤ δ :=
  adaptive_pipeline_of_abort hn hreach hK hδ0 hδ1 hβ hγ hb hκ qF M R
    (fun W => cap_pos_of_exp_le (hM W) (by linarith))
    (fun W hW u => (alg_abort_hat hn W (ε := 1 / 2) (by norm_num) (by norm_num) hW hK hco
      (M W) u).trans (mul_le_mul_of_nonneg_right (hM W) (one_div_pos.2 (W.pos qF)).le))
    (fun W _ => hR W)

/-- **Theorem 10.1 with the halved cap** (the sentence after the proof of Theorem 10.1,
Corollary 5.12).  The statement of `adaptive_pipeline_uniform` with the hypothesis
`8 exp(-M W / B̂(W)) ≤ η` on the cap (that is `M W ≥ B̂(W) ln(8/η)`, see `cap_exp_le_sharp`):
the same guarantee `≤ δ`. -/
theorem adaptive_pipeline_uniform_sharp {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {K : ℕ}
    (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) {β : ℕ} (hβ : 48 * (K : ℝ) * n ≤ β) {γ : ℕ}
    (hγ : 2 * Real.log (8 * Nat.card Q) / Real.log (16 / 7) ≤ γ) {b : ℝ}
    (hb : 16 * (β : ℝ) * γ * n * Fintype.card A.Trans ≤ b) {κ : ℕ}
    (hκ : 7 * Real.log (4 / δ) ≤ κ) {qF : Q} (hco : ∀ q, ∃ v, A.Path q v qF)
    {M R : ValidW A → ℕ}
    (hM : ∀ W, 8 * Real.exp (-(M W : ℝ) / Bhat (1 / 2) K n (W.h qF)) ≤ δ / 4)
    (hR : ∀ W, 3 * (M W : ℝ) / (2 * (1 - δ / 4)) * Real.log (4 / δ) ≤ R W) :
    (1 / 2) * ((A.budgetPipelineLaw I n γ β b κ qF M R).real {none}
        + ∑ u : CanWord A I qF,
            |(A.budgetPipelineLaw I n γ β b κ qF M R).real {some u} - 1 / (A.C I qF : ℝ)|)
      ≤ δ :=
  adaptive_pipeline_of_abort hn hreach hK hδ0 hδ1 hβ hγ hb hκ qF M R
    (fun W => cap_pos_of_exp_le_sharp (hM W) (by linarith))
    (fun W hW u => (alg_abort_sharp hn W (ε := 1 / 2) (by norm_num) (by norm_num) hW hK hco
      (M W) u).trans (mul_le_mul_of_nonneg_right (hM W) (one_div_pos.2 (W.pos qF)).le))
    (fun W _ => hR W)

/-! ## The explicit adaptive parameters of Algorithm 4 -/

namespace Alg4

/-- `M(W) = ⌈2 B̂(W) ln(4/η)⌉` with `η = δ/4` and `B̂(W) = 2 + 3 K min(n, ln h(qF))`: the cap
of the sampler of Algorithm 4, computed from the weights `W`. -/
def Mhat (K n : ℕ) (δ : ℝ) (qF : Q) (W : ValidW A) : ℕ :=
  ⌈2 * Bhat (1 / 2) K n (W.h qF) * Real.log (4 / (δ / 4))⌉₊

/-- `r(W) = ⌈3 M(W) / (2 (1 - η)) · ln(4/δ)⌉` with `η = δ/4`: the number of attempts of
Algorithm 4. -/
def Rhat (K n : ℕ) (δ : ℝ) (qF : Q) (W : ValidW A) : ℕ :=
  ⌈3 * (Mhat K n δ qF W : ℝ) / (2 * (1 - δ / 4)) * Real.log (4 / δ)⌉₊

/-- `M(W) = ⌈B̂(W) ln(8/η)⌉` with `η = δ/4`: the halved cap. -/
def Msharp (K n : ℕ) (δ : ℝ) (qF : Q) (W : ValidW A) : ℕ :=
  ⌈Bhat (1 / 2) K n (W.h qF) * Real.log (8 / (δ / 4))⌉₊

/-- `r(W) = ⌈3 M(W) / (2 (1 - η)) · ln(4/δ)⌉` for the halved cap. -/
def Rsharp (K n : ℕ) (δ : ℝ) (qF : Q) (W : ValidW A) : ℕ :=
  ⌈3 * (Msharp K n δ qF W : ℝ) / (2 * (1 - δ / 4)) * Real.log (4 / δ)⌉₊

omit [Finite α] [Finite Q] in
/-- The adaptive cap is at most the non-adaptive cap `Alg4.M`. -/
lemma Mhat_le (K n : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (qF : Q) (W : ValidW A) :
    Mhat K n δ qF W ≤ M K n δ := by
  have hL : 0 ≤ Real.log (4 / (δ / 4)) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith)
  unfold Mhat M
  refine Nat.ceil_le_ceil (mul_le_mul_of_nonneg_right ?_ hL)
  linarith [Bhat_le_Bbar (ε := 1 / 2) (by norm_num) (by norm_num) K n (W.h qF)]

omit [Finite α] [Finite Q] in
/-- The adaptive number of attempts is at most the non-adaptive `Alg4.R`. -/
lemma Rhat_le (K n : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (qF : Q) (W : ValidW A) :
    Rhat K n δ qF W ≤ R K n δ := by
  have hL : 0 ≤ Real.log (4 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  have hden : 0 < 2 * (1 - δ / 4) := by linarith
  have hM : (Mhat K n δ qF W : ℝ) ≤ M K n δ := by exact_mod_cast Mhat_le K n hδ0 hδ1 qF W
  unfold Rhat R
  refine Nat.ceil_le_ceil (mul_le_mul_of_nonneg_right ?_ hL)
  exact div_le_div_of_nonneg_right (by linarith) hden.le

omit [Finite α] [Finite Q] in
/-- The halved cap is at most the non-adaptive cap `Alg4.M`. -/
lemma Msharp_le (K n : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (qF : Q) (W : ValidW A)
    (hF : 1 ≤ W.h qF) : Msharp K n δ qF W ≤ M K n δ := by
  have h16 : (4 : ℝ) / (δ / 4) = 16 / δ := by field_simp; norm_num
  have h32 : (8 : ℝ) / (δ / 4) = 2 * (16 / δ) := by field_simp; norm_num
  have h16pos : (0 : ℝ) < 16 / δ := by positivity
  have hlog2 : Real.log 2 ≤ Real.log (16 / δ) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ0]; linarith)
  have hL : 0 ≤ Real.log (16 / δ) := (Real.log_nonneg (by norm_num)).trans hlog2
  have hB0 : 0 < Bhat (1 / 2) K n (W.h qF) := Bhat_pos (by norm_num) (by norm_num) K n hF
  have hB := Bhat_le_Bbar (ε := 1 / 2) (by norm_num) (by norm_num) K n (W.h qF)
  unfold Msharp M
  rw [h16, h32, Real.log_mul (by norm_num) h16pos.ne']
  refine Nat.ceil_le_ceil ?_
  calc Bhat (1 / 2) K n (W.h qF) * (Real.log 2 + Real.log (16 / δ))
      ≤ Bhat (1 / 2) K n (W.h qF) * (2 * Real.log (16 / δ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hB0.le
    _ ≤ Bbar (1 / 2) K n * (2 * Real.log (16 / δ)) :=
        mul_le_mul_of_nonneg_right hB (by linarith)
    _ = 2 * Bbar (1 / 2) K n * Real.log (16 / δ) := by ring

omit [Finite α] [Finite Q] in
/-- The number of attempts for the halved cap is at most the non-adaptive `Alg4.R`. -/
lemma Rsharp_le (K n : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (qF : Q) (W : ValidW A)
    (hF : 1 ≤ W.h qF) : Rsharp K n δ qF W ≤ R K n δ := by
  have hL : 0 ≤ Real.log (4 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  have hden : 0 < 2 * (1 - δ / 4) := by linarith
  have hM : (Msharp K n δ qF W : ℝ) ≤ M K n δ := by
    exact_mod_cast Msharp_le K n hδ0 hδ1 qF W hF
  unfold Rsharp R
  refine Nat.ceil_le_ceil (mul_le_mul_of_nonneg_right ?_ hL)
  exact div_le_div_of_nonneg_right (by linarith) hden.le

end Alg4

/-- **Theorem 10.1 with the explicit adaptive parameters of Algorithm 4**:
`β = 48 K n`, `γ₀ = ⌈2 ln(8|Q|) / ln(16/7)⌉`, `b = 16 β γ₀ n |δ|`, `κ = ⌈7 ln(4/δ)⌉`,
`η = δ/4`, and, for the weights `W` of the preprocessing phase,
`B̂ = 2 + 3 K min(n, ln h(qF))`, `M = ⌈2 B̂ ln(4/η)⌉`, `r = ⌈3M / (2 (1 - η)) · ln(4/δ)⌉` and a
budget of `4 r |δ|` queries for the sampling phase.  The output is within `δ` of the uniform
law on the canonical words of `𝒯(qF)`. -/
theorem adaptive_pipeline_uniform_explicit {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {K : ℕ}
    (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) {qF : Q} (hco : ∀ q, ∃ v, A.Path q v qF) :
    (1 / 2) * ((A.budgetPipelineLaw I n (Alg4.γ Q) (Alg4.β K n) (Alg4.b A K n) (Alg4.κ δ) qF
          (Alg4.Mhat K n δ qF) (Alg4.Rhat K n δ qF)).real {none}
        + ∑ u : CanWord A I qF,
            |(A.budgetPipelineLaw I n (Alg4.γ Q) (Alg4.β K n) (Alg4.b A K n) (Alg4.κ δ) qF
                (Alg4.Mhat K n δ qF) (Alg4.Rhat K n δ qF)).real {some u}
              - 1 / (A.C I qF : ℝ)|)
      ≤ δ := by
  have hβ : 48 * (K : ℝ) * n ≤ (Alg4.β K n : ℕ) := by
    unfold Alg4.β
    push_cast
    exact le_rfl
  obtain ⟨v, hv⟩ := hco A.init
  have hM : ∀ W : ValidW A, 4 * Real.exp (-(Alg4.Mhat K n δ qF W : ℝ)
      / (2 * Bhat (1 / 2) K n (W.h qF))) ≤ δ / 4 := fun W =>
    cap_exp_le (Bhat_pos (by norm_num) (by norm_num) K n (W.one_le_of_path hv)) (by positivity)
      (Nat.le_ceil _)
  exact adaptive_pipeline_uniform hn hreach hK hδ0 hδ1 hβ (Nat.le_ceil _) le_rfl
    (Nat.le_ceil _) hco hM (fun W => Nat.le_ceil _)

/-- **Theorem 10.1 with the explicit halved cap**: the parameters of
`adaptive_pipeline_uniform_explicit` with `M = ⌈B̂ ln(8/η)⌉` (`Alg4.Msharp`) and
`r = ⌈3M / (2 (1 - η)) · ln(4/δ)⌉` (`Alg4.Rsharp`).  The output is within `δ` of the uniform
law on the canonical words of `𝒯(qF)`. -/
theorem adaptive_pipeline_uniform_sharp_explicit {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {K : ℕ}
    (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) {qF : Q} (hco : ∀ q, ∃ v, A.Path q v qF) :
    (1 / 2) * ((A.budgetPipelineLaw I n (Alg4.γ Q) (Alg4.β K n) (Alg4.b A K n) (Alg4.κ δ) qF
          (Alg4.Msharp K n δ qF) (Alg4.Rsharp K n δ qF)).real {none}
        + ∑ u : CanWord A I qF,
            |(A.budgetPipelineLaw I n (Alg4.γ Q) (Alg4.β K n) (Alg4.b A K n) (Alg4.κ δ) qF
                (Alg4.Msharp K n δ qF) (Alg4.Rsharp K n δ qF)).real {some u}
              - 1 / (A.C I qF : ℝ)|)
      ≤ δ := by
  have hβ : 48 * (K : ℝ) * n ≤ (Alg4.β K n : ℕ) := by
    unfold Alg4.β
    push_cast
    exact le_rfl
  obtain ⟨v, hv⟩ := hco A.init
  have hM : ∀ W : ValidW A, 8 * Real.exp (-(Alg4.Msharp K n δ qF W : ℝ)
      / Bhat (1 / 2) K n (W.h qF)) ≤ δ / 4 := fun W =>
    cap_exp_le_sharp (Bhat_pos (by norm_num) (by norm_num) K n (W.one_le_of_path hv))
      (by positivity) (Nat.le_ceil _)
  exact adaptive_pipeline_uniform_sharp hn hreach hK hδ0 hδ1 hβ (Nat.le_ceil _) le_rfl
    (Nat.le_ceil _) hco hM (fun W => Nat.le_ceil _)

/-! ## The number of membership queries -/

/-- **Theorem 10.1, query bound for weight-dependent parameters.**  A sample point of
Algorithm 4 consists of the final states `s i` of the `κ` unbudgeted counter runs, which
determine the weights `W = medW (fun i => budgetOut b (s i))`, and of the `R W` pairs
(tape, index) `x` of the sampling phase.  On every sample point the algorithm makes at most
`κ b + 4 R(W) |δ|` membership queries. -/
theorem adaptive_pipeline_queries_le (b : ℝ) {κ : ℕ} (s : Fin κ → CState A) (I : Indep α)
    (n : ℕ) (qF : Q) (M R : ValidW A → ℕ)
    (x : Fin (R (medW fun i => budgetOut b (s i)))
      → A.Tape n × Fin (M (medW fun i => budgetOut b (s i)))) :
    preQueries b s
        + (A.budgetSampleQueries I n qF (M (medW fun i => budgetOut b (s i)))
            (4 * R (medW fun i => budgetOut b (s i)) * Fintype.card A.Trans) x : ℝ)
      ≤ κ * b + 4 * R (medW fun i => budgetOut b (s i)) * Fintype.card A.Trans :=
  budget_pipeline_queries_le b s I n qF _ x

/-- **Theorem 10.1, query bound with the explicit adaptive parameters**: on every sample point
Algorithm 4 makes at most `κ b + 4 r |δ|` membership queries, where `r = Alg4.R K n δ` is the
number of attempts for the non-adaptive constant `B̄ = 2 + 3 K n`, an upper bound for the
number `Alg4.Rhat` of attempts that are made. -/
theorem adaptive_pipeline_queries_le_explicit (K n : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (s : Fin (Alg4.κ δ) → CState A) (I : Indep α) (qF : Q)
    (x : Fin (Alg4.Rhat K n δ qF (medW fun i => budgetOut (Alg4.b A K n) (s i)))
      → A.Tape n × Fin (Alg4.Mhat K n δ qF (medW fun i => budgetOut (Alg4.b A K n) (s i)))) :
    preQueries (Alg4.b A K n) s
        + (A.budgetSampleQueries I n qF
            (Alg4.Mhat K n δ qF (medW fun i => budgetOut (Alg4.b A K n) (s i)))
            (4 * Alg4.Rhat K n δ qF (medW fun i => budgetOut (Alg4.b A K n) (s i))
              * Fintype.card A.Trans) x : ℝ)
      ≤ Alg4.κ δ * Alg4.b A K n + 4 * Alg4.R K n δ * Fintype.card A.Trans := by
  have h1 := adaptive_pipeline_queries_le (Alg4.b A K n) s I n qF (Alg4.Mhat K n δ qF)
    (Alg4.Rhat K n δ qF) x
  have h2 : (Alg4.Rhat K n δ qF (medW fun i => budgetOut (Alg4.b A K n) (s i)) : ℝ)
      ≤ Alg4.R K n δ := by
    exact_mod_cast Alg4.Rhat_le K n hδ0 hδ1 qF _
  have h3 : (0 : ℝ) ≤ Fintype.card A.Trans := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right h2 h3]

/-- **Query bound with the explicit halved cap**: at most `κ b + 4 r |δ|` membership queries
on every sample point, with `r = Alg4.R K n δ`, when `qF` is reachable from the initial
state. -/
theorem adaptive_pipeline_queries_le_sharp_explicit (K n : ℕ) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (s : Fin (Alg4.κ δ) → CState A) (I : Indep α) {qF : Q} {v : List α}
    (hv : A.Path A.init v qF)
    (x : Fin (Alg4.Rsharp K n δ qF (medW fun i => budgetOut (Alg4.b A K n) (s i)))
      → A.Tape n × Fin (Alg4.Msharp K n δ qF (medW fun i => budgetOut (Alg4.b A K n) (s i)))) :
    preQueries (Alg4.b A K n) s
        + (A.budgetSampleQueries I n qF
            (Alg4.Msharp K n δ qF (medW fun i => budgetOut (Alg4.b A K n) (s i)))
            (4 * Alg4.Rsharp K n δ qF (medW fun i => budgetOut (Alg4.b A K n) (s i))
              * Fintype.card A.Trans) x : ℝ)
      ≤ Alg4.κ δ * Alg4.b A K n + 4 * Alg4.R K n δ * Fintype.card A.Trans := by
  have h1 := adaptive_pipeline_queries_le (Alg4.b A K n) s I n qF (Alg4.Msharp K n δ qF)
    (Alg4.Rsharp K n δ qF) x
  have h2 : (Alg4.Rsharp K n δ qF (medW fun i => budgetOut (Alg4.b A K n) (s i)) : ℝ)
      ≤ Alg4.R K n δ := by
    exact_mod_cast Alg4.Rsharp_le K n hδ0 hδ1 qF _ (ValidW.one_le_of_path _ hv)
  have h3 : (0 : ℝ) ≤ Fintype.card A.Trans := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right h2 h3]

end LNFA

end CountingToSampling

/-! ## Axiom audit -/

#print axioms CountingToSampling.cap_exp_le_sharp
#print axioms CountingToSampling.LNFA.preWeightLaw_fail_le
#print axioms CountingToSampling.LNFA.alg_sampler_half_of_abort
#print axioms CountingToSampling.LNFA.budget_sample_tv_le_of_abort
#print axioms CountingToSampling.LNFA.adaptive_pipeline_of_abort
#print axioms CountingToSampling.LNFA.adaptive_pipeline_uniform
#print axioms CountingToSampling.LNFA.adaptive_pipeline_uniform_sharp
#print axioms CountingToSampling.LNFA.Alg4.Mhat_le
#print axioms CountingToSampling.LNFA.Alg4.Rhat_le
#print axioms CountingToSampling.LNFA.Alg4.Msharp_le
#print axioms CountingToSampling.LNFA.Alg4.Rsharp_le
#print axioms CountingToSampling.LNFA.adaptive_pipeline_uniform_explicit
#print axioms CountingToSampling.LNFA.adaptive_pipeline_uniform_sharp_explicit
#print axioms CountingToSampling.LNFA.adaptive_pipeline_queries_le
#print axioms CountingToSampling.LNFA.adaptive_pipeline_queries_le_explicit
#print axioms CountingToSampling.LNFA.adaptive_pipeline_queries_le_sharp_explicit
