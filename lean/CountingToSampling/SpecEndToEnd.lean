import CountingToSampling.Algorithm4Stop
import CountingToSampling.Alg4RealKMore
import CountingToSampling.FinalCost
import CountingToSampling.CostFurther

/-!
# The end-to-end sampler in the form of the paper (Section 8, Appendix A.27, Remark B.1)

This file restates the claims of Section 8 of the paper for the objects of the paper: an NFA
and a length `n₀`, the real constant `K = min(ω n^ω, (n/ω + 1)^(ω-1))` (`Alg4.Kreal`), and the
process that stops at its budgets.  Everything is derived from the existing development.

## Paper items covered

* **Algorithm 4, lines 3–8** (the parameters): `Alg4.βR_eq_lemma_half`, `Alg4.bR_eq_lemma_half`,
  `Alg4.κ_eq_lemma_quarter` (the parameters of Lemma A.22 and of Section 7.2 at `ε = 1/2`,
  `δ₁ = δ/4`), `finalAut_level_final` (`n = n₀ + 1` is the maximum depth).
* **Theorem 8.1 for the process that stops, with the real `K`**: `queryStoppedFinalLawR`
  (Algorithm 4 on a language slice, every budget stopping the run before a query),
  `queryStoppedFinalLawR_map_out` (its decoded output law is `finalLawR`),
  `query_stopped_finalR_uniform_tv` (distance at most `δ`), `queryStoppedFinalLawR_out_mem`
  (the output is `⊥` or a word `w#` of the language, decoded to `[w]`),
  `queryStoppedFinalLawR_queries_le` (at most `κ b + 4 r |T|` queries),
  `queryStoppedFinalLawR_queries_le_bigO` (the two `O(·)` forms for `δ ≤ 1/2`, separately
  `finalAut_preprocessing_queries_le`, `finalAut_sampling_queries_le`), `finalAut_uniform_realK`
  (the displayed formula with `𝒯(qF)` and `C(qF)` of the automaton with the end marker).
  For an NFA and a length: `nfaSampleProcess`, **`nfa_sample_process_spec`**,
  `nfa_sample_process_queries_le_bigO`, `nfa_sample_uniform_display` (the displayed formula of
  Theorem 8.1 for the traces of the accepted words).
* **The remark after Theorem 8.1** (`M = ⌈B̄ ln(8/η)⌉`): `Alg4.MsharpR`, `Alg4.RsharpR`,
  `adaptive_pipeline_uniform_sharp_realK`, `finalLawSharpR`, `final_uniform_sharp_realK`,
  `final_uniform_tv_sharp_realK`, `nfaSampleLawSharp`, **`nfa_sample_sharp_uniform_tv`**,
  `nfa_sample_sharp_empty`, `queryStoppedFinalLawSharpR` with `_map_out`, `_queries_le`,
  `_queries_le_hat`.
* **Cost paragraph, `k` samples**: `finalReuseLawR`, **`final_reuse_uniform_realK`**,
  **`nfa_reuse_uniform_realK`**, `finalReuseLawR_map_eval`, `reuseLaw_real_pi` ("given the
  weights, sampling runs are independent").
* **Cost paragraph, expected sampling queries**: `adaptive_expected_queries_le_realK`,
  **`expected_sampling_queries_le_realK`**, `expected_sampling_queries_le_sizes_realK`,
  `stoppedSampleLaw_expected_queries_le_realK`, `nfa_expected_sampling_queries_le`.
* **Appendix A.27, step by step**: `preWeightLaw_fail_le_realK` (`δ/4` for preprocessing),
  `canonTree_bound_le_BhatR` (`B(q) ≤ B̄`), `alg_abort_le_eta_realK` (`a_x ≤ η`),
  `attempt_success_ge_realK` (`σ ≥ 2(1-η)/(3M)`), `sampling_tv_le_exp_realK`
  (`η + e^{-rσ} ≤ δ/2`), `attempt_cost_unit_interval`, `attempt_cost_mean_le`,
  `attempt_costs_chernoff`, `chernoff_exponent_le` (the Chernoff step),
  `budget_changes_output_le_realK`.

## Conventions

As in `Alg4RealK.lean`: `ω` is any number with `1 ≤ ω` and `I.WidthLE ω`; the automaton on
which the algorithm runs is `finalAut` (end marker, restriction to the states that reach the
final state), `n = n₀ + 1`; `|Q|` and `|T|` are the numbers of states and transitions of
`finalAut`; `O(·)` statements are inequalities with explicit constants.  A natural number `K₀`
that is a factorization bound with `K₀ ≤ K` stands for "the real `K` bounds the factorization
numbers" (`K₀ = ⌊K⌋`, see `adaptive_pipeline_uniform_factBoundR`).

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable section

namespace CountingToSampling

namespace LNFA

/-! ## The parameters of Algorithm 4 -/

namespace Alg4

section NoFinite

variable {α Q : Type*} {A : LNFA α Q}

/-- **Paper, Algorithm 4 line 5, Lemma A.22 and Appendix A.27**: the batch size
`β = ⌈8 (1+ε) K n / ε²⌉` of Lemma A.22 is `⌈48 K n⌉` for `ε = 1/2`. -/
theorem βR_eq_lemma_half (K : ℝ) (n : ℕ) :
    βR K n = ⌈8 * (1 + 1 / 2) * K * n / (1 / 2) ^ 2⌉₊ := by
  unfold βR
  congr 1
  ring

/-- **Paper, Algorithm 4 line 4 and Section 7.2**: `κ = ⌈7 ln(4/δ)⌉` is the number
`⌈7 ln(1/δ₁)⌉` of runs of Section 7.2 for `δ₁ = δ/4`. -/
theorem κ_eq_lemma_quarter (δ : ℝ) : κ δ = ⌈7 * Real.log (1 / (δ / 4))⌉₊ := by
  unfold κ
  rw [one_div_div]

/-- `M = ⌈B̄ ln(8/η)⌉` with `η = δ/4` and `B̄ = 2 + 3 K min(n, ln h(qF))`: **the cap of the remark
after Theorem 8.1**, for a real `K`.  It differs from `MhatR` (`⌈2 B̄ ln(4/η)⌉`) only in the
formula of the cap, and from `Msharp` only in that `K` is a real number. -/
def MsharpR (K : ℝ) (n : ℕ) (δ : ℝ) (qF : Q) (W : ValidW A) : ℕ :=
  ⌈BhatR K n (W.h qF) * Real.log (8 / (δ / 4))⌉₊

/-- `r = ⌈3M / (2 (1 - η)) · ln(4/δ)⌉` for the cap `M = MsharpR`, `η = δ/4`: the formula of
`RhatR` applied to the cap of the remark after Theorem 8.1. -/
def RsharpR (K : ℝ) (n : ℕ) (δ : ℝ) (qF : Q) (W : ValidW A) : ℕ :=
  ⌈3 * (MsharpR K n δ qF W : ℝ) / (2 * (1 - δ / 4)) * Real.log (4 / δ)⌉₊

/-- For a natural number `K`, `MsharpR` is the cap `Alg4.Msharp` of `AdaptivePipeline.lean`. -/
lemma MsharpR_natCast (K n : ℕ) (δ : ℝ) (qF : Q) (W : ValidW A) :
    MsharpR (K : ℝ) n δ qF W = Msharp K n δ qF W := by
  unfold MsharpR Msharp
  rw [BhatR_natCast]

/-- For a natural number `K`, `RsharpR` is `Alg4.Rsharp` of `AdaptivePipeline.lean`. -/
lemma RsharpR_natCast (K n : ℕ) (δ : ℝ) (qF : Q) (W : ValidW A) :
    RsharpR (K : ℝ) n δ qF W = Rsharp K n δ qF W := by
  unfold RsharpR Rsharp
  rw [MsharpR_natCast]

/-- `B̄ ≥ 2` for `K ≥ 0` and `h(qF) ≥ 1`. -/
lemma two_le_BhatR {K : ℝ} (hK : 0 ≤ K) (n : ℕ) {hF : ℝ} (h1 : 1 ≤ hF) : 2 ≤ BhatR K n hF := by
  have hmin : 0 ≤ min (n : ℝ) (Real.log hF) := le_min (Nat.cast_nonneg n) (Real.log_nonneg h1)
  unfold BhatR
  nlinarith [mul_nonneg hK hmin]

/-- The constant `B̂` of a natural factorization bound `K₀ ≤ K` is at most the constant `B̄` of
Algorithm 4 computed from the real `K`. -/
lemma Bhat_le_BhatR {K₀ : ℕ} {K : ℝ} (hK : (K₀ : ℝ) ≤ K) (n : ℕ) {hF : ℝ} (h1 : 1 ≤ hF) :
    Bhat (1 / 2) K₀ n hF ≤ BhatR K n hF := by
  have hmin : 0 ≤ min (n : ℝ) (Real.log hF) := le_min (Nat.cast_nonneg n) (Real.log_nonneg h1)
  rw [Bhat_half]
  unfold BhatR
  nlinarith [mul_le_mul_of_nonneg_right hK hmin]

/-- `48 K₀ n ≤ β` for the batch size `β = ⌈48 K n⌉` of a real `K ≥ K₀`. -/
lemma le_βR_of_le {K₀ : ℕ} {K : ℝ} (hK : (K₀ : ℝ) ≤ K) (n : ℕ) :
    48 * (K₀ : ℝ) * n ≤ (βR K n : ℕ) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : 48 * (K₀ : ℝ) * n ≤ 48 * K * n := by nlinarith
  exact h1.trans (Nat.le_ceil _)

/-- The cap `M = ⌈2 B̄ ln(4/η)⌉` of Algorithm 4 (real `K`) satisfies the hypothesis
`4 exp(-M / (2 B̂)) ≤ η` of the abort bound for every natural factorization bound `K₀ ≤ K`. -/
lemma MhatR_cap_exp {K₀ : ℕ} {K : ℝ} (hK : (K₀ : ℝ) ≤ K) (n : ℕ) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) {qF : Q} {W : ValidW A} (hF : 1 ≤ W.h qF) :
    4 * Real.exp (-(MhatR K n δ qF W : ℝ) / (2 * Bhat (1 / 2) K₀ n (W.h qF))) ≤ δ / 4 := by
  have hL : 0 ≤ Real.log (4 / (δ / 4)) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith)
  have hB := Bhat_le_BhatR hK n hF
  refine cap_exp_le (Bhat_pos (by norm_num) (by norm_num) K₀ n hF) (by positivity) ?_
  calc 2 * Bhat (1 / 2) K₀ n (W.h qF) * Real.log (4 / (δ / 4))
      ≤ 2 * BhatR K n (W.h qF) * Real.log (4 / (δ / 4)) :=
        mul_le_mul_of_nonneg_right (by linarith) hL
    _ ≤ (MhatR K n δ qF W : ℕ) := Nat.le_ceil _

/-- The cap `M = ⌈B̄ ln(8/η)⌉` (real `K`) satisfies the hypothesis `8 exp(-M / B̂) ≤ η` of the
sharp abort bound for every natural factorization bound `K₀ ≤ K`. -/
lemma MsharpR_cap_exp {K₀ : ℕ} {K : ℝ} (hK : (K₀ : ℝ) ≤ K) (n : ℕ) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) {qF : Q} {W : ValidW A} (hF : 1 ≤ W.h qF) :
    8 * Real.exp (-(MsharpR K n δ qF W : ℝ) / Bhat (1 / 2) K₀ n (W.h qF)) ≤ δ / 4 := by
  have hL : 0 ≤ Real.log (8 / (δ / 4)) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith)
  have hB := Bhat_le_BhatR hK n hF
  refine cap_exp_le_sharp (Bhat_pos (by norm_num) (by norm_num) K₀ n hF) (by positivity) ?_
  calc Bhat (1 / 2) K₀ n (W.h qF) * Real.log (8 / (δ / 4))
      ≤ BhatR K n (W.h qF) * Real.log (8 / (δ / 4)) := mul_le_mul_of_nonneg_right hB hL
    _ ≤ (MsharpR K n δ qF W : ℕ) := Nat.le_ceil _

/-- The cap of the remark after Theorem 8.1 is positive. -/
lemma MsharpR_pos {K : ℝ} (hK : 0 ≤ K) (n : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {qF : Q}
    {W : ValidW A} (hF : 1 ≤ W.h qF) : 0 < MsharpR K n δ qF W := by
  unfold MsharpR
  rw [Nat.ceil_pos]
  have hB := two_le_BhatR hK n hF
  have hL : 0 < Real.log (8 / (δ / 4)) :=
    Real.log_pos (by rw [lt_div_iff₀ (by positivity)]; linarith)
  exact mul_pos (by linarith) hL

/-- **Paper, remark after Theorem 8.1**: the cap `⌈B̄ ln(8/η)⌉` is at most the cap
`⌈2 B̄ ln(4/η)⌉` of Algorithm 4 (`η = δ/4`). -/
lemma MsharpR_le_MhatR {K : ℝ} (hK : 0 ≤ K) (n : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {qF : Q} {W : ValidW A} (hF : 1 ≤ W.h qF) : MsharpR K n δ qF W ≤ MhatR K n δ qF W := by
  have h16 : (4 : ℝ) / (δ / 4) = 16 / δ := by field_simp; norm_num
  have h32 : (8 : ℝ) / (δ / 4) = 2 * (16 / δ) := by field_simp; norm_num
  have h16pos : (0 : ℝ) < 16 / δ := by positivity
  have hlog2 : Real.log 2 ≤ Real.log (16 / δ) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ0]; linarith)
  have hB := two_le_BhatR hK n hF
  unfold MsharpR MhatR
  rw [h16, h32, Real.log_mul (by norm_num) h16pos.ne']
  refine Nat.ceil_le_ceil ?_
  nlinarith [mul_le_mul_of_nonneg_left hlog2 (by linarith : (0 : ℝ) ≤ BhatR K n (W.h qF))]

/-- The number of attempts for the cap of the remark is at most the number of attempts of
Algorithm 4. -/
lemma RsharpR_le_RhatR {K : ℝ} (hK : 0 ≤ K) (n : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {qF : Q} {W : ValidW A} (hF : 1 ≤ W.h qF) : RsharpR K n δ qF W ≤ RhatR K n δ qF W := by
  have hL : 0 ≤ Real.log (4 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  have hden : 0 < 2 * (1 - δ / 4) := by linarith
  have hM : (MsharpR K n δ qF W : ℝ) ≤ MhatR K n δ qF W := by
    exact_mod_cast MsharpR_le_MhatR hK n hδ0 hδ1 hF
  unfold RsharpR RhatR
  refine Nat.ceil_le_ceil (mul_le_mul_of_nonneg_right ?_ hL)
  exact div_le_div_of_nonneg_right (by linarith) hden.le

end NoFinite

section WithFinite

variable {α Q : Type*} [Finite α] [Finite Q]

/-- **Paper, Algorithm 4 line 5, Lemma A.22 and Appendix A.27**: the budget
`b = 8 β γ₀ n |T| / (1-ε)` of Lemma A.22 is `16 β γ₀ n |T|` for `ε = 1/2`. -/
theorem bR_eq_lemma_half (A : LNFA α Q) (K : ℝ) (n : ℕ) :
    bR A K n = 8 * (βR K n : ℝ) * γ Q * n * Fintype.card A.Trans / (1 - 1 / 2) := by
  unfold bR
  ring

/-- The budget of one run of the counter is nonnegative. -/
lemma bR_nonneg (A : LNFA α Q) (K : ℝ) (n : ℕ) : 0 ≤ bR A K n := by
  unfold bR
  positivity

end WithFinite

end Alg4

variable {α Q : Type*} [Finite α] [Finite Q] {A : LNFA α Q} {I : Indep α}

/-! ## An automaton in the form produced by lines 1–2 of Algorithm 4

`A` is layered, all levels are at most `n`, every state is reachable (`hreach`) and has a path
to `qF` (`hco`); the natural number `K₀` is a factorization bound and `K ≥ K₀` is the real
constant from which the parameters are computed. -/

/-! ### The remark after Theorem 8.1: the cap `M = ⌈B̄ ln(8/η)⌉` -/

/-- **Paper, remark after Theorem 8.1** ("the sharper tail of Corollary A.13 allows
`M = ⌈B̄ ln(8/η)⌉` instead, with the same guarantee"), for an automaton in the form of lines
1–2 and a real `K`: Algorithm 4 with `M = ⌈B̄ ln(8/η)⌉`, `r = ⌈3M / (2(1-η)) ln(4/δ)⌉` and all
other parameters unchanged has an output law within `δ` of uniform. -/
theorem adaptive_pipeline_uniform_sharp_realK {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {K₀ : ℕ}
    (hK₀ : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K₀ j t) {K : ℝ}
    (hK : (K₀ : ℝ) ≤ K) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {qF : Q}
    (hco : ∀ q, ∃ v, A.Path q v qF) :
    (1 / 2) * ((A.budgetPipelineLaw I n (Alg4.γ Q) (Alg4.βR K n) (Alg4.bR A K n) (Alg4.κ δ) qF
          (Alg4.MsharpR K n δ qF) (Alg4.RsharpR K n δ qF)).real {none}
        + ∑ u : CanWord A I qF,
            |(A.budgetPipelineLaw I n (Alg4.γ Q) (Alg4.βR K n) (Alg4.bR A K n) (Alg4.κ δ) qF
                (Alg4.MsharpR K n δ qF) (Alg4.RsharpR K n δ qF)).real {some u}
              - 1 / (A.C I qF : ℝ)|)
      ≤ δ := by
  obtain ⟨v, hv⟩ := hco A.init
  exact adaptive_pipeline_uniform_sharp hn hreach hK₀ hδ0 hδ1 (Alg4.le_βR_of_le hK n)
    (Nat.le_ceil _) le_rfl (Nat.le_ceil _) hco
    (fun W => Alg4.MsharpR_cap_exp hK n hδ0 hδ1 (W.one_le_of_path hv)) (fun W => Nat.le_ceil _)

/-- **Paper, Cost paragraph, `k` samples, with the cap of the remark after Theorem 8.1** and a
real `K`: the joint law of `k` outputs from one preprocessing is within `δ/4 + k · 3δ/4` of `k`
independent uniform samples. -/
theorem adaptive_reuse_uniform_sharp_realK {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {K₀ : ℕ}
    (hK₀ : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K₀ j t) {K : ℝ}
    (hK : (K₀ : ℝ) ≤ K) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {qF : Q}
    (hco : ∀ q, ∃ v, A.Path q v qF) (k : ℕ) :
    CountingToSampling.tvDist
        (A.reuseLaw I n (Alg4.γ Q) (Alg4.βR K n) (Alg4.bR A K n) (Alg4.κ δ) qF
          (Alg4.MsharpR K n δ qF) (Alg4.RsharpR K n δ qF) k)
        (Measure.pi fun _ : Fin k => uniformSome (CanWord A I qF))
      ≤ δ / 4 + k * (3 * δ / 4) := by
  obtain ⟨v, hv⟩ := hco A.init
  exact adaptive_reuse_uniform_sharp hn hreach hK₀ hδ0 hδ1 (Alg4.le_βR_of_le hK n)
    (Nat.le_ceil _) le_rfl (Nat.le_ceil _) hco
    (fun W => Alg4.MsharpR_cap_exp hK n hδ0 hδ1 (W.one_le_of_path hv)) (fun W => Nat.le_ceil _)
    k

/-! ### Appendix A.27, step by step -/

/-- **Paper, Appendix A.27, first sentence** ("with probability at least `1 - δ/4` the weights
are `1/2`-accurate (Lemma A.22 and Proposition A.24), and they are always valid"), for the
parameters `β = ⌈48 K n⌉`, `γ₀`, `b = 16 β γ₀ n |T|`, `κ = ⌈7 ln(4/δ)⌉` computed from the real
`K`.  Validity is the type `ValidW A` of the weights. -/
theorem preWeightLaw_fail_le_realK {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {K₀ : ℕ}
    (hK₀ : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K₀ j t) {K : ℝ}
    (hK : (K₀ : ℝ) ≤ K) {δ : ℝ} (hδ0 : 0 < δ) :
    (A.preWeightLaw I n (Alg4.γ Q) (Alg4.βR K n) (Alg4.bR A K n) (Alg4.κ δ)).real
        {W | ¬ Accurate I (1 / 2) W} ≤ δ / 4 :=
  preWeightLaw_fail_le hn hreach hK₀ hδ0 (Alg4.le_βR_of_le hK n) (Nat.le_ceil _) le_rfl
    (Nat.le_ceil _)

/-- **Paper, Appendix A.27** ("`B(q) ≤ B̄` for every remaining state `q` by Corollary A.14,
since these states reach `qF` and so `h(q) ≤ h(qF)`"), for a real `K`: for `1/2`-accurate
weights and a reachable state `q` with a path to `qF`, the spread `Λ = 3K` and the path loss
`L = min(level q, ln h(q))` are admissible, and `B(q) = μ + Λ L ≤ B̄ = 2 + 3 K min(n, ln h(qF))`. -/
theorem canonTree_bound_le_BhatR {n : ℕ} (hn : ∀ q, A.level q ≤ n) (W : ValidW A)
    (hacc : Accurate I (1 / 2) W) {K₀ : ℕ}
    (hK₀ : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K₀ j t) {K : ℝ}
    (hK : (K₀ : ℝ) ≤ K) {q qF : Q} {v : List α} (hq : (A.traces I q).Nonempty)
    (hv : A.Path q v qF) :
    (A.canonTree I W.h W.pos W.mono).Spread (A.nodesAt I q) (W.h q) (3 * K)
        (min (A.level q : ℝ) (Real.log (W.h q)))
      ∧ (A.canonTree I W.h W.pos W.mono).bound (A.nodesAt I q) (W.h q) (3 * K)
          (min (A.level q : ℝ) (Real.log (W.h q))) ≤ Alg4.BhatR K n (W.h qF) := by
  have hs := canonTree_spread_log (I := I) W.h W.pos W.mono W.init K₀ (1 / 2) (by norm_num)
    (by norm_num) q hq (fun q' _ => hacc q') (hK₀ q)
  have hΛ : (K₀ : ℝ) * (1 + 1 / 2) / (1 - 1 / 2) ≤ 3 * K := by
    have e : (K₀ : ℝ) * (1 + 1 / 2) / (1 - 1 / 2) = 3 * K₀ := by ring
    rw [e]
    linarith
  refine ⟨hs.mono_spread hΛ, ?_⟩
  rw [canonTree_bound, W.init, mul_one]
  have h1 : 1 ≤ W.h q := one_le_h_of_nonempty W.init W.mono hq
  have hμ : (A.C I q : ℝ) / W.h q ≤ 1 / (1 - 1 / 2) :=
    C_div_le (by norm_num) (W.pos q) (fun q' _ => hacc q')
  have hlev : (A.level q : ℝ) ≤ n := by exact_mod_cast hn q
  have hlog : Real.log (W.h q) ≤ Real.log (W.h qF) :=
    Real.log_le_log (W.pos q) (h_le_of_path W.mono hv)
  have hLle : min (A.level q : ℝ) (Real.log (W.h q)) ≤ min (n : ℝ) (Real.log (W.h qF)) :=
    min_le_min hlev hlog
  have hK0 : 0 ≤ K := (Nat.cast_nonneg K₀).trans hK
  have h3 : 3 * K * min (A.level q : ℝ) (Real.log (W.h q))
      ≤ 3 * K * min (n : ℝ) (Real.log (W.h qF)) :=
    mul_le_mul_of_nonneg_left hLle (by linarith)
  have hμ' : (A.C I q : ℝ) / W.h q ≤ 2 := by
    refine hμ.trans (le_of_eq ?_)
    norm_num
  unfold Alg4.BhatR
  linarith

/-- **Paper, Theorem 6.2 as used in Appendix A.27** (`a_x ≤ η` for every `x`): for
`1/2`-accurate weights and the cap `M = ⌈2 B̄ ln(4/η)⌉` of Algorithm 4 (real `K`), given that the
word `u` is in the sample set, an attempt is truncated with probability at most `η = δ/4`. -/
theorem alg_abort_le_eta_realK {n : ℕ} (hn : ∀ q, A.level q ≤ n) {K₀ : ℕ}
    (hK₀ : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K₀ j t) {K : ℝ}
    (hK : (K₀ : ℝ) ≤ K) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {qF : Q}
    (hco : ∀ q, ∃ v, A.Path q v qF) (W : ValidW A) (hacc : Accurate I (1 / 2) W)
    (u : CanWord A I qF) :
    (A.tapeMeasure W.h W.pos W.mono n).real
        ({ω | u ∈ A.algTermSet I qF ω} \ A.algOk I n qF (Alg4.MhatR K n δ qF W))
      ≤ δ / 4 * (1 / W.h qF) := by
  obtain ⟨v, hv⟩ := hco A.init
  exact (alg_abort_hat hn W (ε := 1 / 2) (by norm_num) (by norm_num) hacc hK₀ hco _ u).trans
    (mul_le_mul_of_nonneg_right (Alg4.MhatR_cap_exp hK n hδ0 hδ1 (W.one_le_of_path hv))
      (one_div_pos.2 (W.pos qF)).le)

/-- **Paper, Appendix A.27** ("`σ ≥ 2(1-η)/(3M)`", Theorem 6.2 (i) with `ε = 1/2`): for
`1/2`-accurate weights and the cap `M` of Algorithm 4 (real `K`), one attempt succeeds with
probability at least `2 (1 - η) / (3 M)`, `η = δ/4`. -/
theorem attempt_success_ge_realK {n : ℕ} (hn : ∀ q, A.level q ≤ n) {K₀ : ℕ}
    (hK₀ : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K₀ j t) {K : ℝ}
    (hK : (K₀ : ℝ) ≤ K) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {qF : Q}
    (hco : ∀ q, ∃ v, A.Path q v qF) (W : ValidW A) (hacc : Accurate I (1 / 2) W) :
    2 * (1 - δ / 4) / (3 * (Alg4.MhatR K n δ qF W : ℝ))
      ≤ (algAttemptLaw I n W qF (Alg4.MhatR K n δ qF W)).real {none}ᶜ := by
  obtain ⟨v, hv⟩ := hco A.init
  have hM0 : 0 < Alg4.MhatR K n δ qF W :=
    Alg4.MhatR_pos ((Nat.cast_nonneg K₀).trans hK) n hδ0 hδ1 (W.one_le_of_path hv)
  have hC : 0 < A.C I qF := C_pos_of_nonempty (nonempty_of_accurate W.pos hacc qF)
  have h := alg_success_ge_of_abort hn W (ε := 1 / 2) (by norm_num) qF hC (hacc qF).2 hM0
    (η := δ / 4) (by positivity) (by linarith)
    (alg_abort_le_eta_realK hn hK₀ hK hδ0 hδ1 hco W hacc)
  have hMpos : (0 : ℝ) < Alg4.MhatR K n δ qF W := by exact_mod_cast hM0
  have e : 2 * (1 - δ / 4) / (3 * (Alg4.MhatR K n δ qF W : ℝ))
      = (1 - δ / 4) / ((1 + 1 / 2) * Alg4.MhatR K n δ qF W) := by
    field_simp
    ring
  rw [e]
  exact h

/-- **Paper, Appendix A.27** ("by Theorem 6.2 and Lemma A.18 with `σ ≥ 2(1-η)/(3M)`, the
distance is at most `η + e^{-rσ} ≤ δ/2`"): for `1/2`-accurate weights and the parameters `M`,
`r` of Algorithm 4 (real `K`), without the query budget of line 10, the output of at most `r`
attempts is within `η + e^{-rσ}` of uniform, and `η + e^{-rσ} ≤ δ/2`; here `η = δ/4` and `σ` is
the success probability of one attempt. -/
theorem sampling_tv_le_exp_realK {n : ℕ} (hn : ∀ q, A.level q ≤ n) {K₀ : ℕ}
    (hK₀ : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K₀ j t) {K : ℝ}
    (hK : (K₀ : ℝ) ≤ K) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {qF : Q}
    (hco : ∀ q, ∃ v, A.Path q v qF) (W : ValidW A) (hacc : Accurate I (1 / 2) W) :
    (1 / 2) * ((algSampleLaw I n W qF (Alg4.MhatR K n δ qF W) (Alg4.RhatR K n δ qF W)).real
            {none}
        + ∑ u : CanWord A I qF,
            |(algSampleLaw I n W qF (Alg4.MhatR K n δ qF W) (Alg4.RhatR K n δ qF W)).real
                {some u} - 1 / (A.C I qF : ℝ)|)
      ≤ δ / 4 + Real.exp (-((Alg4.RhatR K n δ qF W : ℝ)
          * (algAttemptLaw I n W qF (Alg4.MhatR K n δ qF W)).real {none}ᶜ))
    ∧ δ / 4 + Real.exp (-((Alg4.RhatR K n δ qF W : ℝ)
          * (algAttemptLaw I n W qF (Alg4.MhatR K n δ qF W)).real {none}ᶜ)) ≤ δ / 2 := by
  obtain ⟨v, hv⟩ := hco A.init
  have hM0 : 0 < Alg4.MhatR K n δ qF W :=
    Alg4.MhatR_pos ((Nat.cast_nonneg K₀).trans hK) n hδ0 hδ1 (W.one_le_of_path hv)
  have hMpos : (0 : ℝ) < Alg4.MhatR K n δ qF W := by exact_mod_cast hM0
  have hC : 0 < A.C I qF := C_pos_of_nonempty (nonempty_of_accurate W.pos hacc qF)
  have hσge := attempt_success_ge_realK hn hK₀ hK hδ0 hδ1 hco W hacc
  obtain ⟨h1, -⟩ := alg_sampler_uniform_of_abort hn W (ε := 1 / 2) (by norm_num) qF hC
    (hacc qF).2 hM0 (η := δ / 4) (by positivity) (by linarith)
    (alg_abort_le_eta_realK hn hK₀ hK hδ0 hδ1 hco W hacc) (Alg4.RhatR K n δ qF W)
  have hσ := algAttemptLaw_compl_none I n W qF hM0
  set σ := (algAttemptLaw I n W qF (Alg4.MhatR K n δ qF W)).real {none}ᶜ with hσdef
  set f := (algAttemptLaw I n W qF (Alg4.MhatR K n δ qF W)).real {none} with hfdef
  have hf0 : 0 ≤ f := measureReal_nonneg
  have hfle : f ≤ Real.exp (-σ) := by
    have h := Real.add_one_le_exp (-σ)
    linarith
  have hpow : f ^ Alg4.RhatR K n δ qF W ≤ Real.exp (-((Alg4.RhatR K n δ qF W : ℝ) * σ)) := by
    calc f ^ Alg4.RhatR K n δ qF W ≤ Real.exp (-σ) ^ Alg4.RhatR K n δ qF W :=
          pow_le_pow_left₀ hf0 hfle _
      _ = Real.exp (-((Alg4.RhatR K n δ qF W : ℝ) * σ)) := by
          rw [← Real.exp_natCast_mul]
          congr 1
          ring
  refine ⟨by linarith, ?_⟩
  have hη : (0 : ℝ) < 1 - δ / 4 := by linarith
  have hR : 3 * (Alg4.MhatR K n δ qF W : ℝ) / (2 * (1 - δ / 4)) * Real.log (4 / δ)
      ≤ (Alg4.RhatR K n δ qF W : ℕ) := Nat.le_ceil _
  have hpos : 0 < 2 * (1 - δ / 4) / (3 * (Alg4.MhatR K n δ qF W : ℝ)) := by positivity
  have hkey : Real.log (4 / δ) ≤ (Alg4.RhatR K n δ qF W : ℝ) * σ := by
    have h3 := mul_le_mul_of_nonneg_right hR hpos.le
    have ha : 3 * (Alg4.MhatR K n δ qF W : ℝ) ≠ 0 := by positivity
    have hb : 2 * (1 - δ / 4) ≠ 0 := by positivity
    have hone : 3 * (Alg4.MhatR K n δ qF W : ℝ) / (2 * (1 - δ / 4))
        * (2 * (1 - δ / 4) / (3 * (Alg4.MhatR K n δ qF W : ℝ))) = 1 := by
      rw [div_mul_div_comm, mul_comm (2 * (1 - δ / 4)), div_self (mul_ne_zero ha hb)]
    have heq : 3 * (Alg4.MhatR K n δ qF W : ℝ) / (2 * (1 - δ / 4)) * Real.log (4 / δ)
        * (2 * (1 - δ / 4) / (3 * (Alg4.MhatR K n δ qF W : ℝ))) = Real.log (4 / δ) := by
      calc 3 * (Alg4.MhatR K n δ qF W : ℝ) / (2 * (1 - δ / 4)) * Real.log (4 / δ)
            * (2 * (1 - δ / 4) / (3 * (Alg4.MhatR K n δ qF W : ℝ)))
          = Real.log (4 / δ) * (3 * (Alg4.MhatR K n δ qF W : ℝ) / (2 * (1 - δ / 4))
            * (2 * (1 - δ / 4) / (3 * (Alg4.MhatR K n δ qF W : ℝ)))) := by ring
        _ = Real.log (4 / δ) := by rw [hone, mul_one]
    have h4 : (Alg4.RhatR K n δ qF W : ℝ) * (2 * (1 - δ / 4)
        / (3 * (Alg4.MhatR K n δ qF W : ℝ))) ≤ (Alg4.RhatR K n δ qF W : ℝ) * σ :=
      mul_le_mul_of_nonneg_left hσge (Nat.cast_nonneg _)
    linarith
  have hexp : Real.exp (-((Alg4.RhatR K n δ qF W : ℝ) * σ)) ≤ δ / 4 := by
    have hlog : Real.log (δ / 4) = -Real.log (4 / δ) := by rw [← Real.log_inv, inv_div]
    rw [← Real.log_le_log_iff (Real.exp_pos _) (by positivity), Real.log_exp, hlog]
    linarith
  linarith

/-- **Paper, Appendix A.27** ("let `Y_i ∈ [0,1]` be the number of queries of the `i`-th attempt
divided by `|T| M`"): the number of queries of one attempt, divided by `|T| M`, lies in
`[0, 1]`. -/
theorem attempt_cost_unit_interval (I : Indep α) (n M : ℕ) (ω : A.Tape n) :
    0 ≤ (A.attemptCost I n M ω : ℝ) / ((Fintype.card A.Trans : ℝ) * M)
      ∧ (A.attemptCost I n M ω : ℝ) / ((Fintype.card A.Trans : ℝ) * M) ≤ 1 := by
  refine ⟨div_nonneg (Nat.cast_nonneg _) (by positivity),
    div_le_one_of_le₀ ?_ (by positivity)⟩
  exact_mod_cast attemptCost_le I n M ω

/-- **Paper, Appendix A.27** ("`E Y_i ≤ 2/M` by Theorem 6.2 (iii)"): for valid weights with
`C(q)/2 ≤ h(q)` at every state, the expected number of queries of one attempt, divided by
`|T| M`, is at most `2/M`. -/
theorem attempt_cost_mean_le {n : ℕ} (hn : ∀ q, A.level q ≤ n) (W : ValidW A)
    (hW : ∀ q, (1 - 1 / 2) * (A.C I q : ℝ) ≤ W.h q) {M : ℕ} (hM0 : 0 < M) :
    ∫ p : A.Tape n × Fin M, (A.attemptCost I n M p.1 : ℝ) / ((Fintype.card A.Trans : ℝ) * M)
        ∂((A.tapeMeasure W.h W.pos W.mono n).prod (uniformFin M)) ≤ 2 / M := by
  have hne : Nonempty (Fin M) := ⟨⟨0, hM0⟩⟩
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM0
  have h1 := integral_fun_fst (μ := A.tapeMeasure W.h W.pos W.mono n) (ν := uniformFin M)
    fun ω => (A.attemptCost I n M ω : ℝ) / ((Fintype.card A.Trans : ℝ) * M)
  rw [h1, probReal_univ, one_smul, integral_div]
  have h2 : ∫ ω, (A.attemptCost I n M ω : ℝ) ∂(A.tapeMeasure W.h W.pos W.mono n)
      ≤ 2 * Fintype.card A.Trans := by
    have h := integral_attemptCost_le (I := I) hn W (ε := 1 / 2) (by norm_num) hW M
    rw [le_div_iff₀ (by norm_num)] at h
    linarith
  rcases Nat.eq_zero_or_pos (Fintype.card A.Trans) with hT | hT
  · rw [hT, Nat.cast_zero, zero_mul, div_zero]
    positivity
  · have hTpos : (0 : ℝ) < Fintype.card A.Trans := by exact_mod_cast hT
    rw [div_le_div_iff₀ (mul_pos hTpos hMpos) hMpos]
    nlinarith [mul_le_mul_of_nonneg_right h2 hMpos.le]

/-- **Paper, Appendix A.27, the Chernoff step** ("the `Y_i` are independent with `E Y_i ≤ 2/M`;
with `ν = 2r/M`, `Pr[∑_{i ≤ r} Y_i ≥ 2ν] ≤ e^{-ν/3}`"): the `Y_i` are functions of the `r`
independent pairs (tape, index) of the sampling phase, defined for all `r` attempts whether or
not they are run. -/
theorem attempt_costs_chernoff {n : ℕ} (hn : ∀ q, A.level q ≤ n) (W : ValidW A)
    (hW : ∀ q, (1 - 1 / 2) * (A.C I q : ℝ) ≤ W.h q) {M : ℕ} (hM0 : 0 < M) (R : ℕ) :
    (sampleSpace n W M R).real
        {x | 2 * (2 * (R : ℝ) / M)
          ≤ ∑ k, (A.attemptCost I n M (x k).1 : ℝ) / ((Fintype.card A.Trans : ℝ) * M)}
      ≤ Real.exp (-(2 * (R : ℝ) / M) / 3) := by
  have hne : Nonempty (Fin M) := ⟨⟨0, hM0⟩⟩
  have hch := chernoff_pi
    (fun _ : Fin R => (A.tapeMeasure W.h W.pos W.mono n).prod (uniformFin M))
    (fun _ p => (A.attemptCost I n M p.1 : ℝ) / ((Fintype.card A.Trans : ℝ) * M))
    (fun _ => Measurable.of_discrete) (fun _ p => (attempt_cost_unit_interval I n M p.1).1)
    (fun _ p => (attempt_cost_unit_interval I n M p.1).2)
    (fun _ => attempt_cost_mean_le (I := I) hn W hW hM0)
  have e1 : 2 * (2 * (R : ℝ) / M) = 2 * R * (2 / M) := by ring
  have e2 : -(2 * (R : ℝ) / M) / 3 = -(R * (2 / M)) / 3 := by ring
  rw [e1, e2]
  exact hch

/-- **Paper, Appendix A.27** ("`e^{-ν/3} ≤ δ/4`, because `r ≥ (3M/2) ln(4/δ)`", `ν = 2r/M`). -/
theorem chernoff_exponent_le {M R : ℕ} (hM0 : 0 < M) {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 4)
    (hR : 3 * (M : ℝ) / 2 * Real.log (4 / δ) ≤ R) :
    Real.exp (-(2 * (R : ℝ) / M) / 3) ≤ δ / 4 := by
  have hR' : 3 * (M : ℝ) / (2 * (1 - 0)) * Real.log (4 / δ) ≤ R := by
    rw [sub_zero, mul_one]
    exact hR
  have h := budget_exp_le hM0 (η := 0) le_rfl (by norm_num) hδ0 hδ4 hR'
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM0
  have e : -(2 * (R : ℝ) / M) / 3 = -(2 * R : ℝ) / (3 * M) := by
    field_simp
  rw [e]
  exact h

/-- **Paper, Appendix A.27** ("so the budget changes the output with probability at most
`δ/4`"): for `1/2`-accurate weights and the parameters `M`, `r` of Algorithm 4 (real `K`), the
sampling phase with the budget of `4 r |T|` queries and the sampling phase without it have
different outputs with probability at most `δ/4`. -/
theorem budget_changes_output_le_realK {n : ℕ} (hn : ∀ q, A.level q ≤ n) {K : ℝ}
    (hK0 : 0 ≤ K) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {qF : Q}
    (hco : ∀ q, ∃ v, A.Path q v qF) (W : ValidW A) (hacc : Accurate I (1 / 2) W) :
    (sampleSpace n W (Alg4.MhatR K n δ qF W) (Alg4.RhatR K n δ qF W)).real
        {x | budgetSampleOut I n qF (Alg4.MhatR K n δ qF W)
            (4 * Alg4.RhatR K n δ qF W * Fintype.card A.Trans) x
          ≠ firstSome (attemptOuts I n qF (Alg4.MhatR K n δ qF W) x)}
      ≤ δ / 4 := by
  obtain ⟨v, hv⟩ := hco A.init
  have hM0 : 0 < Alg4.MhatR K n δ qF W :=
    Alg4.MhatR_pos hK0 n hδ0 hδ1 (W.one_le_of_path hv)
  refine (budget_sample_differ_le_half (I := I) hn W (fun q => (hacc q).1) qF hM0 _).trans ?_
  exact budget_exp_le hM0 (by positivity) (by linarith) hδ0 (by linarith) (Nat.le_ceil _)

/-! ### Cost paragraph: expected sampling queries -/

/-- For `1/2`-accurate weights and any cap `M` with `4 exp(-M / (2 B̂)) ≤ δ/4`, the expected
total number of membership queries of the attempts, run until the first success, is at most
`4 M |T|`, for every number `R` of attempts (Lemma A.18 with `σ ≥ 2(1-η)/(3M)`). -/
theorem expected_queries_le_of_cap {n : ℕ} (hn : ∀ q, A.level q ≤ n) {K₀ : ℕ}
    (hK₀ : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K₀ j t) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) {qF : Q} (hco : ∀ q, ∃ v, A.Path q v qF) (W : ValidW A)
    (hacc : Accurate I (1 / 2) W) {M : ℕ}
    (hM : 4 * Real.exp (-(M : ℝ) / (2 * Bhat (1 / 2) K₀ n (W.h qF))) ≤ δ / 4) (R : ℕ) :
    ∫ x, repeatCost
          (fun p : A.Tape n × Fin M =>
            attemptOut (A.algTermSet I qF) (A.algOk I n qF M) p.1 p.2)
          (fun p => (A.genQueries I p.1 n : ℝ)) x ∂(sampleSpace n W M R)
      ≤ 4 * M * Fintype.card A.Trans := by
  have hM0 : 0 < M := cap_pos_of_exp_le hM (by linarith)
  have h := alg_expected_queries_le_of_abort hn W (ε := 1 / 2) (by norm_num) (by norm_num) hacc
    qF hM0 (η := δ / 4) (by positivity) (by linarith)
    (fun u => (alg_abort_hat hn W (ε := 1 / 2) (by norm_num) (by norm_num) hacc hK₀ hco _
      u).trans (mul_le_mul_of_nonneg_right hM (one_div_pos.2 (W.pos qF)).le)) R
  refine h.trans ?_
  have hMT : (0 : ℝ) ≤ M * Fintype.card A.Trans := by positivity
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith

/-- **Paper, Cost paragraph** ("expected sampling queries given accurate weights ... by
Lemma A.18"), for the cap `M = ⌈2 B̄ ln(4/η)⌉` of Algorithm 4 computed from the real `K`: the
expected total number of membership queries of the attempts, run until the first success, is
at most `4 M |T|`. -/
theorem adaptive_expected_queries_le_realK {n : ℕ} (hn : ∀ q, A.level q ≤ n) {K₀ : ℕ}
    (hK₀ : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K₀ j t) {K : ℝ}
    (hK : (K₀ : ℝ) ≤ K) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {qF : Q}
    (hco : ∀ q, ∃ v, A.Path q v qF) (W : ValidW A) (hacc : Accurate I (1 / 2) W) (R : ℕ) :
    ∫ x, repeatCost
          (fun p : A.Tape n × Fin (Alg4.MhatR K n δ qF W) =>
            attemptOut (A.algTermSet I qF) (A.algOk I n qF (Alg4.MhatR K n δ qF W)) p.1 p.2)
          (fun p => (A.genQueries I p.1 n : ℝ)) x
        ∂(sampleSpace n W (Alg4.MhatR K n δ qF W) R)
      ≤ 4 * Alg4.MhatR K n δ qF W * Fintype.card A.Trans := by
  obtain ⟨v, hv⟩ := hco A.init
  exact expected_queries_le_of_cap hn hK₀ hδ0 hδ1 hco W hacc
    (Alg4.MhatR_cap_exp hK n hδ0 hδ1 (W.one_le_of_path hv)) R

/-- **Paper, Cost paragraph** ("expected sampling queries given accurate weights are
`O(K n |T| log(1/δ))`", the form before `|T| ≤ n m² |Σ|`), with the real `K`: for `1/2`-accurate
weights, `0 < δ ≤ 1/2`, `K ≥ 1`, `n ≥ 1`, the expected number of membership queries of the
sampling phase of Algorithm 4 is at most `206 · K n |T| ln(1/δ)`, for every number `R` of
attempts and every budget `B`. -/
theorem expected_sampling_queries_le_realK {n : ℕ} (hn : ∀ q, A.level q ≤ n) {K₀ : ℕ}
    (hK₀ : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K₀ j t) {K : ℝ}
    (hK : (K₀ : ℝ) ≤ K) (hK1 : 1 ≤ K) (hn1 : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
    {qF : Q} (hco : ∀ q, ∃ v, A.Path q v qF) (W : ValidW A) (hacc : Accurate I (1 / 2) W)
    (R B : ℕ) :
    ∫ x, (A.budgetSampleQueries I n qF (Alg4.MhatR K n δ qF W) B x : ℝ)
        ∂(sampleSpace n W (Alg4.MhatR K n δ qF W) R)
      ≤ 206 * K * n * Fintype.card A.Trans * Real.log (1 / δ) := by
  have hδ1 : δ < 1 := by linarith
  obtain ⟨v, hv⟩ := hco A.init
  have hM0 : 0 < Alg4.MhatR K n δ qF W :=
    Alg4.MhatR_pos (by linarith) n hδ0 hδ1 (W.one_le_of_path hv)
  have hprob := sampleSpace_prob n W hM0 R
  have h1 : ∫ x, (A.budgetSampleQueries I n qF (Alg4.MhatR K n δ qF W) B x : ℝ)
        ∂(sampleSpace n W (Alg4.MhatR K n δ qF W) R)
      ≤ ∫ x, repeatCost
          (fun p : A.Tape n × Fin (Alg4.MhatR K n δ qF W) =>
            attemptOut (A.algTermSet I qF) (A.algOk I n qF (Alg4.MhatR K n δ qF W)) p.1 p.2)
          (fun p => (A.genQueries I p.1 n : ℝ)) x
        ∂(sampleSpace n W (Alg4.MhatR K n δ qF W) R) :=
    integral_mono Integrable.of_finite Integrable.of_finite fun x =>
      budgetSampleQueries_le_repeatCost I n qF _ B x
  have h2 := adaptive_expected_queries_le_realK hn hK₀ hK hδ0 hδ1 hco W hacc R
  have h3 := MhatR_le (A := A) hK1 hn1 hδ0 hδ qF W
  have hT : (0 : ℝ) ≤ Fintype.card A.Trans := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right h3 hT]

/-- **Paper, Cost paragraph** ("expected sampling queries given accurate weights are
`O(K n² m² log(1/δ))` by Lemma A.18", fixed alphabet), with the real `K`: for a layered
automaton with levels `≤ n` and at most `m` states per level, `1/2`-accurate weights,
`0 < δ ≤ 1/2`, `K ≥ 1`, `n ≥ 1`, the expected number of membership queries of the sampling
phase of Algorithm 4 is at most `206 · K n² m² |Σ| ln(1/δ)`. -/
theorem expected_sampling_queries_le_sizes_realK {n m : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hm : ∀ i, A.levelCard i ≤ m) {K₀ : ℕ}
    (hK₀ : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K₀ j t) {K : ℝ}
    (hK : (K₀ : ℝ) ≤ K) (hK1 : 1 ≤ K) (hn1 : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
    {qF : Q} (hco : ∀ q, ∃ v, A.Path q v qF) (W : ValidW A) (hacc : Accurate I (1 / 2) W)
    (R B : ℕ) :
    ∫ x, (A.budgetSampleQueries I n qF (Alg4.MhatR K n δ qF W) B x : ℝ)
        ∂(sampleSpace n W (Alg4.MhatR K n δ qF W) R)
      ≤ 206 * K * n ^ 2 * m ^ 2 * Nat.card α * Real.log (1 / δ) := by
  have h := expected_sampling_queries_le_realK hn hK₀ hK hK1 hn1 hδ0 hδ hco W hacc R B
  have hT : (Fintype.card A.Trans : ℝ) ≤ n * m ^ 2 * Nat.card α := by
    exact_mod_cast card_trans_le hn hm
  have hD0 : 0 ≤ Real.log (1 / δ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  have hK0 : (0 : ℝ) ≤ K := by linarith
  have h2 : 206 * K * n * Fintype.card A.Trans * Real.log (1 / δ)
      ≤ 206 * K * n * (n * m ^ 2 * Nat.card α) * Real.log (1 / δ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT (by positivity)) hD0
  have e2 : 206 * K * n * (n * m ^ 2 * Nat.card α) * Real.log (1 / δ)
      = 206 * K * n ^ 2 * m ^ 2 * Nat.card α * Real.log (1 / δ) := by ring
  linarith

/-- **Paper, Cost paragraph, expected sampling queries, for the sampling phase that stops**
(`stoppedSampleLaw`: attempts with fresh coins, one after the other, stopping before the query
that would exceed the budget `B`): for `1/2`-accurate weights the expected number of queries it
asks is at most `206 · K n² m² |Σ| ln(1/δ)`. -/
theorem stoppedSampleLaw_expected_queries_le_realK {n m : ℕ}
    {spairs : List (A.Trans × WordsLE α n)} (hn : ∀ q, A.level q ≤ n)
    (hs : A.LevelOrdered spairs) (hm : ∀ i, A.levelCard i ≤ m) {K₀ : ℕ}
    (hK₀ : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K₀ j t) {K : ℝ}
    (hK : (K₀ : ℝ) ≤ K) (hK1 : 1 ≤ K) (hn1 : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
    {qF : Q} (hco : ∀ q, ∃ v, A.Path q v qF) (W : ValidW A) (hacc : Accurate I (1 / 2) W)
    (R B : ℕ) :
    ∫ z, (z.2 : ℝ) ∂(stoppedSampleLaw I W qF (Alg4.MhatR K n δ qF W) spairs B R)
      ≤ 206 * K * n ^ 2 * m ^ 2 * Nat.card α * Real.log (1 / δ) := by
  have hδ1 : δ < 1 := by linarith
  obtain ⟨v, hv⟩ := hco A.init
  have hM0 : 0 < Alg4.MhatR K n δ qF W :=
    Alg4.MhatR_pos (by linarith) n hδ0 hδ1 (W.one_le_of_path hv)
  have hmeas : Measurable fun z : Option (List α) × ℕ => (z.2 : ℝ) :=
    measurable_from_nat.comp measurable_snd
  rw [stoppedSampleLaw_map hn W qF hM0 hs B R,
    integral_map Measurable.of_discrete.aemeasurable hmeas.aestronglyMeasurable]
  exact expected_sampling_queries_le_sizes_realK hn hm hK₀ hK hK1 hn1 hδ0 hδ hco W hacc R B

/-! ### Cost paragraph: "given the full frozen weights, sampling runs are independent" -/

/-- **Paper, Cost paragraph** ("given the full frozen weights, sampling runs are independent"):
in the joint law `reuseLaw` of `k` outputs from one preprocessing, the probability that output
`i` lies in `E i` for every `i` is the average, over the weights `W` of the preprocessing
phase, of the product of the probabilities that one sampling run with the weights `W` has its
output in `E i`.  (`reuseLaw` is defined as this mixture of product measures; the statement
makes the conditional independence explicit.) -/
theorem reuseLaw_real_pi (I : Indep α) (n γ β : ℕ) (b : ℝ) (κ : ℕ) (qF : Q)
    {M : ValidW A → ℕ} (hM0 : ∀ W, 0 < M W) (R : ValidW A → ℕ) {k : ℕ}
    (E : Fin k → Set (Option (CanWord A I qF))) :
    (A.reuseLaw I n γ β b κ qF M R k).real (Set.pi Set.univ E)
      = ∫ W, ∏ i, (budgetSampleLaw I n W qF (M W) (R W)
            (4 * R W * Fintype.card A.Trans)).real (E i) ∂(A.preWeightLaw I n γ β b κ) := by
  have hprob : ∀ W : ValidW A, IsProbabilityMeasure
      (budgetSampleLaw I n W qF (M W) (R W) (4 * R W * Fintype.card A.Trans)) :=
    fun W => budgetSampleLaw_prob I n W qF (hM0 W) _ _
  unfold reuseLaw
  rw [measureReal_def, Measure.bind_apply MeasurableSet.of_discrete
    Measurable.of_discrete.aemeasurable,
    ← integral_toReal Measurable.of_discrete.aemeasurable
      (ae_of_all _ fun W => measure_lt_top _ _)]
  refine integral_congr_ae (ae_of_all _ fun W => ?_)
  show ((Measure.pi fun _ : Fin k =>
      budgetSampleLaw I n W qF (M W) (R W) (4 * R W * Fintype.card A.Trans))
        (Set.pi Set.univ E)).toReal = _
  rw [Measure.pi_pi, ENNReal.toReal_prod]
  rfl

/-! ### The output of the process that stops is `⊥` or a canonical word -/

/-- **Paper, Theorem 8.1** ("the output of `Sample` is in `𝒯(qF) ∪ {⊥}`"), for an automaton in
the form of lines 1–2 and arbitrary parameters: almost surely the output of the process that
stops is `⊥` or the canonical word of a trace of `𝒯(qF)`. -/
theorem queryStoppedPipelineLaw_out_mem {n : ℕ} {cpairs : ℕ → List (A.Trans × WordsLE α n)}
    {spairs : List (A.Trans × WordsLE α n)} (hn : ∀ q, A.level q ≤ n)
    (hc : ∀ i, A.LevelOrderedUpTo i (cpairs i)) (hs : A.LevelOrdered spairs) (γ β : ℕ) {b : ℝ}
    (hb : 0 ≤ b) (κ : ℕ) (qF : Q) {M : ValidW A → ℕ} (hM0 : ∀ W, 0 < M W)
    (R : ValidW A → ℕ) :
    ∀ᵐ z ∂(A.queryStoppedPipelineLaw I n cpairs spairs γ β b κ qF M R),
      z.out = none ∨ ∃ u : CanWord A I qF, z.out = some u.word := by
  have h := queryStoppedPipelineLaw_map_out (I := I) hn hc hs γ β hb κ qF hM0 R
  have h1 : (A.queryStoppedPipelineLaw I n cpairs spairs γ β b κ qF M R)
        {z | ¬ (z.out = none ∨ ∃ u : CanWord A I qF, z.out = some u.word)}
      = ((A.queryStoppedPipelineLaw I n cpairs spairs γ β b κ qF M R).map StopOutcome.out)
          {y | ¬ (y = none ∨ ∃ u : CanWord A I qF, y = some u.word)} := by
    rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    rfl
  rw [ae_iff, h1, h, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  have hempty : Option.map CanWord.word ⁻¹'
      {y : Option (List α) | ¬ (y = none ∨ ∃ u : CanWord A I qF, y = some u.word)}
        = (∅ : Set (Option (CanWord A I qF))) := by
    refine Set.eq_empty_of_forall_notMem fun y hy => hy ?_
    cases y with
    | none => exact Or.inl rfl
    | some u => exact Or.inr ⟨u, rfl⟩
  rw [hempty, measure_empty]

/-! ## Algorithm 4 on a language slice (end marker and pruning), with the real `K` -/

section Final

variable {F : Set Q} {n₀ : ℕ}

/-- **Paper, Algorithm 4 line 3 and Remark B.1** ("let `n` be the maximum depth", "`n = n₀ + 1`"):
the final state of the automaton on which Algorithm 4 runs has level `n₀ + 1`; by
`finalAut_level_le` no state has a larger level. -/
theorem finalAut_level_final (hne : (A.langTraces I F n₀).Nonempty) :
    (A.finalAut F n₀ hne).level (finalState A F n₀) = n₀ + 1 := rfl

/-- The caps of Algorithm 4 (real `K`) on `finalAut` are positive. -/
lemma finalAut_MhatR_pos (hne : (A.langTraces I F n₀).Nonempty) (ω : ℕ) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (W : ValidW (A.finalAut F n₀ hne)) :
    0 < Alg4.MhatR (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1) δ (finalState A F n₀) W := by
  obtain ⟨v, hv⟩ := finalAut_co hne (A.finalAut F n₀ hne).init
  exact Alg4.MhatR_pos (Alg4.Kreal_nonneg ω (n₀ + 1)) (n₀ + 1) hδ0 hδ1 (W.one_le_of_path hv)

/-- The caps of the remark after Theorem 8.1 (real `K`) on `finalAut` are positive. -/
lemma finalAut_MsharpR_pos (hne : (A.langTraces I F n₀).Nonempty) (ω : ℕ) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (W : ValidW (A.finalAut F n₀ hne)) :
    0 < Alg4.MsharpR (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1) δ (finalState A F n₀) W := by
  obtain ⟨v, hv⟩ := finalAut_co hne (A.finalAut F n₀ hne).init
  exact Alg4.MsharpR_pos (Alg4.Kreal_nonneg ω (n₀ + 1)) (n₀ + 1) hδ0 hδ1 (W.one_le_of_path hv)

/-- **Paper, Theorem 8.1, the displayed formula as stated** (with `𝒯(qF)` and `C(qF)` of the
automaton with the end marker, before the output is mapped back to the original language, and
with the constant `K` of the paper): for a nonempty slice and `0 < δ < 1`, the output law `Π`
of Algorithm 4 on `finalAut` satisfies `(1/2) (Π(⊥) + ∑_{t ∈ 𝒯(qF)} |Π(t) - 1/C(qF)|) ≤ δ`
(the traces of `𝒯(qF)` are represented by their canonical words). -/
theorem finalAut_uniform_realK (hn : ∀ q, A.level q ≤ n₀) (hreach : ∀ q, ∃ w, A.Reach q w)
    {ω : ℕ} (hω : 1 ≤ ω) (hI : I.WidthLE ω) (hne : (A.langTraces I F n₀).Nonempty) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (1 / 2) * (((A.finalAut F n₀ hne).budgetPipelineLaw I.withMarker (n₀ + 1)
            (Alg4.γ ((A.withMarker F n₀).CoState none))
            (Alg4.βR (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1))
            (Alg4.bR (A.finalAut F n₀ hne) (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1)) (Alg4.κ δ)
            (finalState A F n₀)
            (Alg4.MhatR (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1) δ (finalState A F n₀))
            (Alg4.RhatR (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1) δ (finalState A F n₀))).real {none}
        + ∑ u : CanWord (A.finalAut F n₀ hne) I.withMarker (finalState A F n₀),
            |((A.finalAut F n₀ hne).budgetPipelineLaw I.withMarker (n₀ + 1)
                (Alg4.γ ((A.withMarker F n₀).CoState none))
                (Alg4.βR (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1))
                (Alg4.bR (A.finalAut F n₀ hne) (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1)) (Alg4.κ δ)
                (finalState A F n₀)
                (Alg4.MhatR (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1) δ (finalState A F n₀))
                (Alg4.RhatR (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1) δ (finalState A F n₀))).real
                  {some u}
              - 1 / ((A.finalAut F n₀ hne).C I.withMarker (finalState A F n₀) : ℝ)|)
      ≤ δ :=
  adaptive_pipeline_uniform_realK (finalAut_level_le hn hne)
    (finalAut_traces_nonempty hreach hne) (finalAut_factBound hn hω hI hne)
    (Alg4.Kw_le_Kreal ω (n₀ + 1)) hδ0 hδ1 (finalAut_co hne)

/-! ### The process that stops, for arbitrary parameters on `finalAut` -/

/-- The decoded output law of the process that stops on `finalAut` is the decoded law
`budgetPipelineLaw`, for arbitrary parameters. -/
theorem finalAut_queryStopped_map_decode (hn : ∀ q, A.level q ≤ n₀)
    (hne : (A.langTraces I F n₀).Nonempty)
    {cp : ℕ → List ((A.finalAut F n₀ hne).Trans × WordsLE (Option α) (n₀ + 1))}
    {sp : List ((A.finalAut F n₀ hne).Trans × WordsLE (Option α) (n₀ + 1))}
    (hc : ∀ i, (A.finalAut F n₀ hne).LevelOrderedUpTo i (cp i))
    (hs : (A.finalAut F n₀ hne).LevelOrdered sp) (γ β : ℕ) {b : ℝ} (hb : 0 ≤ b) (κ : ℕ)
    {M : ValidW (A.finalAut F n₀ hne) → ℕ} (hM0 : ∀ W, 0 < M W)
    (R : ValidW (A.finalAut F n₀ hne) → ℕ) :
    ((A.finalAut F n₀ hne).queryStoppedPipelineLaw I.withMarker (n₀ + 1) cp sp γ β b κ
        (finalState A F n₀) M R).map (fun z => finalDecodeWord hne z.out)
      = ((A.finalAut F n₀ hne).budgetPipelineLaw I.withMarker (n₀ + 1) γ β b κ
          (finalState A F n₀) M R).map (Option.map (finalDecode hne)) := by
  have h := queryStoppedPipelineLaw_map_out (I := I.withMarker) (finalAut_level_le hn hne) hc hs
    γ β hb κ (finalState A F n₀) hM0 R
  have h1 : ((A.finalAut F n₀ hne).queryStoppedPipelineLaw I.withMarker (n₀ + 1) cp sp γ β b κ
        (finalState A F n₀) M R).map (fun z => finalDecodeWord hne z.out)
      = (((A.finalAut F n₀ hne).queryStoppedPipelineLaw I.withMarker (n₀ + 1) cp sp γ β b κ
          (finalState A F n₀) M R).map StopOutcome.out).map (finalDecodeWord hne) := by
    rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    rfl
  rw [h1, h, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  exact congrArg (fun f => Measure.map f _) (funext fun y => finalDecodeWord_map_word hne y)

/-- **Paper, Theorem 8.1 and Remark B.1** ("the output of `Sample` is in `𝒯(qF) ∪ {⊥}`", "the
end-marker bijection maps its trace back to the original language"), for arbitrary parameters
on `finalAut`: almost surely the output of the process that stops is `⊥`, or a word `w#` where
`w` is a word of length `n₀` of the language, and then it is decoded to the trace `[w]`. -/
theorem finalAut_queryStopped_out_mem (hn : ∀ q, A.level q ≤ n₀)
    (hne : (A.langTraces I F n₀).Nonempty)
    {cp : ℕ → List ((A.finalAut F n₀ hne).Trans × WordsLE (Option α) (n₀ + 1))}
    {sp : List ((A.finalAut F n₀ hne).Trans × WordsLE (Option α) (n₀ + 1))}
    (hc : ∀ i, (A.finalAut F n₀ hne).LevelOrderedUpTo i (cp i))
    (hs : (A.finalAut F n₀ hne).LevelOrdered sp) (γ β : ℕ) {b : ℝ} (hb : 0 ≤ b) (κ : ℕ)
    {M : ValidW (A.finalAut F n₀ hne) → ℕ} (hM0 : ∀ W, 0 < M W)
    (R : ValidW (A.finalAut F n₀ hne) → ℕ) :
    ∀ᵐ z ∂((A.finalAut F n₀ hne).queryStoppedPipelineLaw I.withMarker (n₀ + 1) cp sp γ β b κ
        (finalState A F n₀) M R),
      z.out = none ∨ ∃ f w, f ∈ F ∧ A.level f = n₀ ∧ A.Reach f w
        ∧ z.out = some (w.map some ++ [none])
        ∧ ∃ t : A.langTraces I F n₀, finalDecodeWord hne z.out = some t
          ∧ (t : Trace I) = Trace.mk I w := by
  filter_upwards [queryStoppedPipelineLaw_out_mem (I := I.withMarker) (finalAut_level_le hn hne)
    hc hs γ β hb κ (finalState A F n₀) hM0 R] with z hz
  rcases hz with hz | ⟨u, hu⟩
  · exact Or.inl hz
  · obtain ⟨f, w, hfF, hfn, hw, hword, hdec⟩ := finalDecode_word hne u
    refine Or.inr ⟨f, w, hfF, hfn, hw, by rw [hu, hword], finalDecode hne u, ?_, hdec⟩
    rw [hu]
    exact finalDecodeWord_map_word hne (some u)

/-! ### Theorem 8.1 for the process that stops, with the real `K` -/

/-- **Algorithm 4 for the language with the constant `K` of the paper, every budget stopping
the run before a query**: `queryStoppedPipelineLaw` on `finalAut` (end marker, restriction to
the states that reach the final state) with `n = n₀ + 1` and the parameters of Algorithm 4
computed from the real number `K = min(ω n^ω, (n/ω + 1)^(ω-1))`.  It differs from
`queryStoppedFinalLaw` (`Algorithm4Stop.lean`) only in the constant: that one uses
`Alg4.Kw`, in which `(n/ω + 1)^(ω-1)` is rounded down.  `cp` and `sp` are the orders in which
a generation run of the counter, resp. of an attempt, processes the pairs (transition, word). -/
def queryStoppedFinalLawR (A : LNFA α Q) (I : Indep α) (F : Set Q) (n₀ ω : ℕ) (δ : ℝ)
    (hne : (A.langTraces I F n₀).Nonempty)
    (cp : ℕ → List ((A.finalAut F n₀ hne).Trans × WordsLE (Option α) (n₀ + 1)))
    (sp : List ((A.finalAut F n₀ hne).Trans × WordsLE (Option α) (n₀ + 1))) :
    Measure (StopOutcome (A.finalAut F n₀ hne)) :=
  (A.finalAut F n₀ hne).queryStoppedPipelineLaw I.withMarker (n₀ + 1) cp sp
    (Alg4.γ ((A.withMarker F n₀).CoState none))
    (Alg4.βR (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1))
    (Alg4.bR (A.finalAut F n₀ hne) (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1)) (Alg4.κ δ)
    (finalState A F n₀)
    (Alg4.MhatR (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1) δ (finalState A F n₀))
    (Alg4.RhatR (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1) δ (finalState A F n₀))

/-- **The decoded output law of the process with the real `K` is `finalLawR`**, the law of
`final_uniform_tv_realK`. -/
theorem queryStoppedFinalLawR_map_out (hn : ∀ q, A.level q ≤ n₀)
    (hne : (A.langTraces I F n₀).Nonempty) (ω : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {cp : ℕ → List ((A.finalAut F n₀ hne).Trans × WordsLE (Option α) (n₀ + 1))}
    {sp : List ((A.finalAut F n₀ hne).Trans × WordsLE (Option α) (n₀ + 1))}
    (hc : ∀ i, (A.finalAut F n₀ hne).LevelOrderedUpTo i (cp i))
    (hs : (A.finalAut F n₀ hne).LevelOrdered sp) :
    (A.queryStoppedFinalLawR I F n₀ ω δ hne cp sp).map (fun z => finalDecodeWord hne z.out)
      = A.finalLawR I F n₀ ω δ hne :=
  finalAut_queryStopped_map_decode hn hne hc hs _ _ (Alg4.bR_nonneg _ _ _) _
    (finalAut_MhatR_pos hne ω hδ0 hδ1) _

/-- **Paper, Theorem 8.1 (distance), for the process that stops, with the real `K`**: under
the hypotheses of `final_uniform_tv_realK`, the decoded output law of Algorithm 4 with every
budget stopping the run before a query is within total variation distance `δ` of the uniform
law on the traces of the language slice. -/
theorem query_stopped_finalR_uniform_tv (hn : ∀ q, A.level q ≤ n₀)
    (hreach : ∀ q, ∃ w, A.Reach q w) {ω : ℕ} (hω : 1 ≤ ω) (hI : I.WidthLE ω)
    (hne : (A.langTraces I F n₀).Nonempty) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {cp : ℕ → List ((A.finalAut F n₀ hne).Trans × WordsLE (Option α) (n₀ + 1))}
    {sp : List ((A.finalAut F n₀ hne).Trans × WordsLE (Option α) (n₀ + 1))}
    (hc : ∀ i, (A.finalAut F n₀ hne).LevelOrderedUpTo i (cp i))
    (hs : (A.finalAut F n₀ hne).LevelOrdered sp) :
    CountingToSampling.tvDist
        ((A.queryStoppedFinalLawR I F n₀ ω δ hne cp sp).map fun z => finalDecodeWord hne z.out)
        (uniformSome (A.langTraces I F n₀)) ≤ δ := by
  rw [queryStoppedFinalLawR_map_out hn hne ω hδ0 hδ1 hc hs]
  exact final_uniform_tv_realK hn hreach hω hI hne hδ0 hδ1

/-- **Paper, Theorem 8.1 (the output is in `𝒯(qF) ∪ {⊥}`) and Remark B.1, with the real `K`**:
almost surely the output of the process is `⊥`, or a word `w#` with `w` a word of length `n₀`
of the language, decoded to the trace `[w]`. -/
theorem queryStoppedFinalLawR_out_mem (hn : ∀ q, A.level q ≤ n₀)
    (hne : (A.langTraces I F n₀).Nonempty) (ω : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {cp : ℕ → List ((A.finalAut F n₀ hne).Trans × WordsLE (Option α) (n₀ + 1))}
    {sp : List ((A.finalAut F n₀ hne).Trans × WordsLE (Option α) (n₀ + 1))}
    (hc : ∀ i, (A.finalAut F n₀ hne).LevelOrderedUpTo i (cp i))
    (hs : (A.finalAut F n₀ hne).LevelOrdered sp) :
    ∀ᵐ z ∂(A.queryStoppedFinalLawR I F n₀ ω δ hne cp sp),
      z.out = none ∨ ∃ f w, f ∈ F ∧ A.level f = n₀ ∧ A.Reach f w
        ∧ z.out = some (w.map some ++ [none])
        ∧ ∃ t : A.langTraces I F n₀, finalDecodeWord hne z.out = some t
          ∧ (t : Trace I) = Trace.mk I w :=
  finalAut_queryStopped_out_mem hn hne hc hs _ _ (Alg4.bR_nonneg _ _ _) _
    (finalAut_MhatR_pos hne ω hδ0 hδ1) _

/-- **Paper, Theorem 8.1 (number of queries), for the process that stops, with the real `K`**:
almost surely Algorithm 4 makes at most `κ b + 4 r |T|` membership queries, where
`b = 16 β γ₀ n |T|`, `β = ⌈48 K n⌉`, and `r = ⌈3M / (2(1-η)) ln(4/δ)⌉` is the number of attempts
computed from the weights of that run. -/
theorem queryStoppedFinalLawR_queries_le (hn : ∀ q, A.level q ≤ n₀)
    (hne : (A.langTraces I F n₀).Nonempty) (ω : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {cp : ℕ → List ((A.finalAut F n₀ hne).Trans × WordsLE (Option α) (n₀ + 1))}
    {sp : List ((A.finalAut F n₀ hne).Trans × WordsLE (Option α) (n₀ + 1))}
    (hc : ∀ i, (A.finalAut F n₀ hne).LevelOrderedUpTo i (cp i))
    (hs : (A.finalAut F n₀ hne).LevelOrdered sp) :
    ∀ᵐ z ∂(A.queryStoppedFinalLawR I F n₀ ω δ hne cp sp),
      (z.queries : ℝ)
        ≤ Alg4.κ δ * Alg4.bR (A.finalAut F n₀ hne) (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1)
          + 4 * Alg4.RhatR (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1) δ (finalState A F n₀) z.weights
            * Fintype.card (A.finalAut F n₀ hne).Trans :=
  queryStoppedPipelineLaw_queries_le (I := I.withMarker) (finalAut_level_le hn hne) hc hs _ _
    (Alg4.bR_nonneg _ _ _) _ (finalState A F n₀) (finalAut_MhatR_pos hne ω hδ0 hδ1) _

/-- **Paper, Theorem 8.1 (the two `O(·)` forms), for the process that stops, with the real
`K`**: for `0 < δ ≤ 1/2` and `ω ≥ 1`, almost surely the number of membership queries is at most
`211680 · K n² |T| ln|Q| ln(1/δ) + 1072 · K n |T| ln²(1/δ)`, where `n = n₀ + 1`,
`K = min(ω n^ω, (n/ω + 1)^(ω-1))`, and `|Q|`, `|T|` are the numbers of states and transitions of
`finalAut`.  The first term bounds `κ b`, the second `4 r |T|` for every weight vector (using
`min(n, ln h(qF)) ≤ n`). -/
theorem queryStoppedFinalLawR_queries_le_bigO (hn : ∀ q, A.level q ≤ n₀)
    (hne : (A.langTraces I F n₀).Nonempty) {ω : ℕ} (hω : 1 ≤ ω) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 / 2)
    {cp : ℕ → List ((A.finalAut F n₀ hne).Trans × WordsLE (Option α) (n₀ + 1))}
    {sp : List ((A.finalAut F n₀ hne).Trans × WordsLE (Option α) (n₀ + 1))}
    (hc : ∀ i, (A.finalAut F n₀ hne).LevelOrderedUpTo i (cp i))
    (hs : (A.finalAut F n₀ hne).LevelOrdered sp) :
    ∀ᵐ z ∂(A.queryStoppedFinalLawR I F n₀ ω δ hne cp sp),
      (z.queries : ℝ)
        ≤ 211680 * Alg4.Kreal ω (n₀ + 1) * ((n₀ + 1 : ℕ) : ℝ) ^ 2
            * Fintype.card (A.finalAut F n₀ hne).Trans
            * Real.log (Nat.card ((A.withMarker F n₀).CoState none)) * Real.log (1 / δ)
          + 1072 * Alg4.Kreal ω (n₀ + 1) * ((n₀ + 1 : ℕ) : ℝ)
            * Fintype.card (A.finalAut F n₀ hne).Trans * Real.log (1 / δ) ^ 2 := by
  filter_upwards [queryStoppedFinalLawR_queries_le (I := I) hn hne ω hδ0 (by linarith) hc hs]
    with z hz
  have hK1 : 1 ≤ Alg4.Kreal ω (n₀ + 1) := Alg4.one_le_Kreal hω (Nat.succ_pos n₀)
  have h2 := preprocessing_queries_le_realK (A.finalAut F n₀ hne) hK1 (Nat.succ_pos n₀) hδ0 hδ
    (finalAut_two_le_card_states hne)
  have h3 := sampling_queries_le_realK (A.finalAut F n₀ hne) hK1 (Nat.succ_pos n₀) hδ0 hδ
    (finalState A F n₀) z.weights
  linarith

/-! ### The remark after Theorem 8.1, on a language slice -/

/-- **The output law of Algorithm 4 with the cap of the remark after Theorem 8.1**
(`M = ⌈B̄ ln(8/η)⌉`, `r = ⌈3M / (2(1-η)) ln(4/δ)⌉`) and the constant `K` of the paper, as a law on
the traces of the language slice and `none = ⊥`.  It differs from `finalLawR` only in the cap
`Alg4.MsharpR` and the number of attempts `Alg4.RsharpR` computed from it. -/
def finalLawSharpR (A : LNFA α Q) (I : Indep α) (F : Set Q) (n₀ ω : ℕ) (δ : ℝ)
    (hne : (A.langTraces I F n₀).Nonempty) : Measure (Option (A.langTraces I F n₀)) :=
  ((A.finalAut F n₀ hne).budgetPipelineLaw I.withMarker (n₀ + 1)
      (Alg4.γ ((A.withMarker F n₀).CoState none))
      (Alg4.βR (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1))
      (Alg4.bR (A.finalAut F n₀ hne) (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1)) (Alg4.κ δ)
      (finalState A F n₀)
      (Alg4.MsharpR (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1) δ (finalState A F n₀))
      (Alg4.RsharpR (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1) δ (finalState A F n₀))).map
    (Option.map (finalDecode hne))

/-- **Paper, remark after Theorem 8.1, for the language, with the constant `K` of the paper**:
with `M = ⌈B̄ ln(8/η)⌉` the output law `Π` still satisfies
`(1/2) (Π {⊥} + ∑ t, |Π {t} - 1 / N|) ≤ δ`, `N` the number of traces of the language slice. -/
theorem final_uniform_sharp_realK (hn : ∀ q, A.level q ≤ n₀) (hreach : ∀ q, ∃ w, A.Reach q w)
    {ω : ℕ} (hω : 1 ≤ ω) (hI : I.WidthLE ω) (hne : (A.langTraces I F n₀).Nonempty) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (1 / 2) * ((A.finalLawSharpR I F n₀ ω δ hne).real {none}
        + ∑ t : A.langTraces I F n₀,
            |(A.finalLawSharpR I F n₀ ω δ hne).real {some t}
              - 1 / ((A.langTraces I F n₀).ncard : ℝ)|)
      ≤ δ := by
  unfold finalLawSharpR
  rw [tvQuantity_map_equiv, ← finalAut_C_final hne]
  exact adaptive_pipeline_uniform_sharp_realK (finalAut_level_le hn hne)
    (finalAut_traces_nonempty hreach hne) (finalAut_factBound hn hω hI hne)
    (Alg4.Kw_le_Kreal ω (n₀ + 1)) hδ0 hδ1 (finalAut_co hne)

/-- **Paper, remark after Theorem 8.1, for the language, as a total variation distance.** -/
theorem final_uniform_tv_sharp_realK (hn : ∀ q, A.level q ≤ n₀)
    (hreach : ∀ q, ∃ w, A.Reach q w) {ω : ℕ} (hω : 1 ≤ ω) (hI : I.WidthLE ω)
    (hne : (A.langTraces I F n₀).Nonempty) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    CountingToSampling.tvDist (A.finalLawSharpR I F n₀ ω δ hne)
      (uniformSome (A.langTraces I F n₀)) ≤ δ := by
  rw [tvDist_uniformSome, card_langTraces]
  exact final_uniform_sharp_realK hn hreach hω hI hne hδ0 hδ1

/-- **Algorithm 4 with the cap of the remark after Theorem 8.1, every budget stopping the run
before a query**: `queryStoppedFinalLawR` with the cap `Alg4.MsharpR` and the number of
attempts `Alg4.RsharpR` in place of `Alg4.MhatR`, `Alg4.RhatR`. -/
def queryStoppedFinalLawSharpR (A : LNFA α Q) (I : Indep α) (F : Set Q) (n₀ ω : ℕ) (δ : ℝ)
    (hne : (A.langTraces I F n₀).Nonempty)
    (cp : ℕ → List ((A.finalAut F n₀ hne).Trans × WordsLE (Option α) (n₀ + 1)))
    (sp : List ((A.finalAut F n₀ hne).Trans × WordsLE (Option α) (n₀ + 1))) :
    Measure (StopOutcome (A.finalAut F n₀ hne)) :=
  (A.finalAut F n₀ hne).queryStoppedPipelineLaw I.withMarker (n₀ + 1) cp sp
    (Alg4.γ ((A.withMarker F n₀).CoState none))
    (Alg4.βR (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1))
    (Alg4.bR (A.finalAut F n₀ hne) (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1)) (Alg4.κ δ)
    (finalState A F n₀)
    (Alg4.MsharpR (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1) δ (finalState A F n₀))
    (Alg4.RsharpR (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1) δ (finalState A F n₀))

/-- The decoded output law of the process with the cap of the remark is `finalLawSharpR`. -/
theorem queryStoppedFinalLawSharpR_map_out (hn : ∀ q, A.level q ≤ n₀)
    (hne : (A.langTraces I F n₀).Nonempty) (ω : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {cp : ℕ → List ((A.finalAut F n₀ hne).Trans × WordsLE (Option α) (n₀ + 1))}
    {sp : List ((A.finalAut F n₀ hne).Trans × WordsLE (Option α) (n₀ + 1))}
    (hc : ∀ i, (A.finalAut F n₀ hne).LevelOrderedUpTo i (cp i))
    (hs : (A.finalAut F n₀ hne).LevelOrdered sp) :
    (A.queryStoppedFinalLawSharpR I F n₀ ω δ hne cp sp).map
        (fun z => finalDecodeWord hne z.out)
      = A.finalLawSharpR I F n₀ ω δ hne :=
  finalAut_queryStopped_map_decode hn hne hc hs _ _ (Alg4.bR_nonneg _ _ _) _
    (finalAut_MsharpR_pos hne ω hδ0 hδ1) _

/-- **Paper, remark after Theorem 8.1, number of queries**: with the cap `M = ⌈B̄ ln(8/η)⌉` the
process makes almost surely at most `κ b + 4 r' |T|` membership queries, `r'` the number of
attempts computed from that cap. -/
theorem queryStoppedFinalLawSharpR_queries_le (hn : ∀ q, A.level q ≤ n₀)
    (hne : (A.langTraces I F n₀).Nonempty) (ω : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {cp : ℕ → List ((A.finalAut F n₀ hne).Trans × WordsLE (Option α) (n₀ + 1))}
    {sp : List ((A.finalAut F n₀ hne).Trans × WordsLE (Option α) (n₀ + 1))}
    (hc : ∀ i, (A.finalAut F n₀ hne).LevelOrderedUpTo i (cp i))
    (hs : (A.finalAut F n₀ hne).LevelOrdered sp) :
    ∀ᵐ z ∂(A.queryStoppedFinalLawSharpR I F n₀ ω δ hne cp sp),
      (z.queries : ℝ)
        ≤ Alg4.κ δ * Alg4.bR (A.finalAut F n₀ hne) (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1)
          + 4 * Alg4.RsharpR (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1) δ (finalState A F n₀) z.weights
            * Fintype.card (A.finalAut F n₀ hne).Trans :=
  queryStoppedPipelineLaw_queries_le (I := I.withMarker) (finalAut_level_le hn hne) hc hs _ _
    (Alg4.bR_nonneg _ _ _) _ (finalState A F n₀) (finalAut_MsharpR_pos hne ω hδ0 hδ1) _

/-- **Paper, remark after Theorem 8.1, "with the same guarantee" for the number of queries**:
with the cap `M = ⌈B̄ ln(8/η)⌉` the process makes almost surely at most `κ b + 4 r |T|`
membership queries, with the number `r` of attempts of Algorithm 4 as stated (computed from
`⌈2 B̄ ln(4/η)⌉`), because `⌈B̄ ln(8/η)⌉ ≤ ⌈2 B̄ ln(4/η)⌉`. -/
theorem queryStoppedFinalLawSharpR_queries_le_hat (hn : ∀ q, A.level q ≤ n₀)
    (hne : (A.langTraces I F n₀).Nonempty) (ω : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {cp : ℕ → List ((A.finalAut F n₀ hne).Trans × WordsLE (Option α) (n₀ + 1))}
    {sp : List ((A.finalAut F n₀ hne).Trans × WordsLE (Option α) (n₀ + 1))}
    (hc : ∀ i, (A.finalAut F n₀ hne).LevelOrderedUpTo i (cp i))
    (hs : (A.finalAut F n₀ hne).LevelOrdered sp) :
    ∀ᵐ z ∂(A.queryStoppedFinalLawSharpR I F n₀ ω δ hne cp sp),
      (z.queries : ℝ)
        ≤ Alg4.κ δ * Alg4.bR (A.finalAut F n₀ hne) (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1)
          + 4 * Alg4.RhatR (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1) δ (finalState A F n₀) z.weights
            * Fintype.card (A.finalAut F n₀ hne).Trans := by
  obtain ⟨v, hv⟩ := finalAut_co hne (A.finalAut F n₀ hne).init
  filter_upwards [queryStoppedFinalLawSharpR_queries_le (I := I) hn hne ω hδ0 hδ1 hc hs]
    with z hz
  have h1 : (Alg4.RsharpR (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1) δ (finalState A F n₀) z.weights : ℝ)
      ≤ Alg4.RhatR (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1) δ (finalState A F n₀) z.weights := by
    exact_mod_cast Alg4.RsharpR_le_RhatR (Alg4.Kreal_nonneg ω (n₀ + 1)) (n₀ + 1) hδ0 hδ1
      (z.weights.one_le_of_path hv)
  have h2 : (0 : ℝ) ≤ Fintype.card (A.finalAut F n₀ hne).Trans := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right h1 h2]

/-! ### Cost paragraph: `k` samples from one preprocessing, with the real `K` -/

/-- **The joint law of `k` outputs of Algorithm 4 from one preprocessing, with the constant `K`
of the paper**, as a law on `k`-tuples of traces of the language slice or `none = ⊥`.  It
differs from `finalReuseLaw` (`FinalTheorem.lean`) only in the constant: the parameters are
computed from the real `K = Alg4.Kreal ω (n₀ + 1)` instead of `Alg4.Kw ω (n₀ + 1)`. -/
def finalReuseLawR (A : LNFA α Q) (I : Indep α) (F : Set Q) (n₀ ω : ℕ) (δ : ℝ)
    (hne : (A.langTraces I F n₀).Nonempty) (k : ℕ) :
    Measure (Fin k → Option (A.langTraces I F n₀)) :=
  ((A.finalAut F n₀ hne).reuseLaw I.withMarker (n₀ + 1)
      (Alg4.γ ((A.withMarker F n₀).CoState none))
      (Alg4.βR (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1))
      (Alg4.bR (A.finalAut F n₀ hne) (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1)) (Alg4.κ δ)
      (finalState A F n₀)
      (Alg4.MhatR (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1) δ (finalState A F n₀))
      (Alg4.RhatR (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1) δ (finalState A F n₀)) k).map
    fun x i => Option.map (finalDecode hne) (x i)

/-- Decoding every coordinate does not change the distance to `k` independent uniform
samples. -/
theorem finalAut_tvDist_reuse_decode (hne : (A.langTraces I F n₀).Nonempty) (k : ℕ)
    (P : Measure (Fin k
      → Option (CanWord (A.finalAut F n₀ hne) I.withMarker (finalState A F n₀)))) :
    CountingToSampling.tvDist (P.map fun x i => Option.map (finalDecode hne) (x i))
        (Measure.pi fun _ : Fin k => uniformSome (A.langTraces I F n₀))
      = CountingToSampling.tvDist P (Measure.pi fun _ : Fin k =>
          uniformSome (CanWord (A.finalAut F n₀ hne) I.withMarker (finalState A F n₀))) := by
  have hC : Nonempty (CanWord (A.finalAut F n₀ hne) I.withMarker (finalState A F n₀)) :=
    ⟨(finalDecode hne).symm ⟨hne.some, hne.some_mem⟩⟩
  have hb : Function.Bijective (Option.map (finalDecode hne)) :=
    (Equiv.optionCongr (finalDecode hne)).bijective
  have hbij : Function.Bijective
      (fun (x : Fin k → Option (CanWord (A.finalAut F n₀ hne) I.withMarker (finalState A F n₀)))
        (i : Fin k) => Option.map (finalDecode hne) (x i)) := hb.comp_left
  have hU : (Measure.pi fun _ : Fin k => uniformSome (A.langTraces I F n₀))
      = (Measure.pi fun _ : Fin k =>
          uniformSome (CanWord (A.finalAut F n₀ hne) I.withMarker (finalState A F n₀))).map
        fun x i => Option.map (finalDecode hne) (x i) := by
    rw [Measure.pi_map_pi fun _ => Measurable.of_discrete.aemeasurable]
    simp_rw [uniformSome_map]
  rw [hU, tvDist_map_bijective hbij]

/-- **Paper, Cost paragraph** ("with `k` samples reusing preprocessing, the joint distance to
independent uniform samples is at most `δ/4 + 3kδ/4`"), **for the language, with the constant
`K` of the paper**. -/
theorem final_reuse_uniform_realK (hn : ∀ q, A.level q ≤ n₀) (hreach : ∀ q, ∃ w, A.Reach q w)
    {ω : ℕ} (hω : 1 ≤ ω) (hI : I.WidthLE ω) (hne : (A.langTraces I F n₀).Nonempty) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (k : ℕ) :
    CountingToSampling.tvDist (A.finalReuseLawR I F n₀ ω δ hne k)
        (Measure.pi fun _ : Fin k => uniformSome (A.langTraces I F n₀))
      ≤ δ / 4 + k * (3 * δ / 4) := by
  unfold finalReuseLawR
  rw [finalAut_tvDist_reuse_decode]
  exact adaptive_reuse_uniform_realK (finalAut_level_le hn hne)
    (finalAut_traces_nonempty hreach hne) (finalAut_factBound hn hω hI hne)
    (Alg4.Kw_le_Kreal ω (n₀ + 1)) hδ0 hδ1 (finalAut_co hne) k

/-- **Every one of the `k` outputs has the output law of Algorithm 4** (`finalLawR`). -/
theorem finalReuseLawR_map_eval (hne : (A.langTraces I F n₀).Nonempty) (ω : ℕ) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) {k : ℕ} (i : Fin k) :
    (A.finalReuseLawR I F n₀ ω δ hne k).map (fun x => x i) = A.finalLawR I F n₀ ω δ hne := by
  unfold finalReuseLawR finalLawR
  rw [Measure.map_map (measurable_pi_apply i) Measurable.of_discrete,
    ← reuseLaw_map_eval I.withMarker (n₀ + 1) _ _ _ _ (finalState A F n₀)
      (finalAut_MhatR_pos hne ω hδ0 hδ1) _ i]
  show Measure.map (Option.map (finalDecode hne) ∘ fun x : Fin k
      → Option (CanWord (A.finalAut F n₀ hne) I.withMarker (finalState A F n₀)) => x i) _ = _
  refine (Measure.map_map ?_ ?_).symm
  · exact Measurable.of_discrete
  · exact measurable_pi_apply i

/-! ### Cost paragraph: expected sampling queries on a language slice -/

/-- **Paper, Cost paragraph** ("expected sampling queries given accurate weights are
`O(K n² m² log(1/δ))` by Lemma A.18"), **for the language, the constant `K` of the paper and
the sampling phase that stops**: let `A` have levels `≤ n₀` and at most `m ≥ 1` states per
level, and let `W` be `1/2`-accurate weights of `finalAut`.  For `0 < δ ≤ 1/2` the expected
number of membership queries asked by the sampling phase of Algorithm 4 is at most
`206 · K n² m² (|Σ| + 1) ln(1/δ)`, with `n = n₀ + 1` (the alphabet of `finalAut` has the end
marker as an additional letter). -/
theorem final_expected_sampling_queries_le (hn : ∀ q, A.level q ≤ n₀)
    {m : ℕ} (hm : ∀ i, A.levelCard i ≤ m) (hm1 : 1 ≤ m)
    {ω : ℕ} (hω : 1 ≤ ω) (hI : I.WidthLE ω) (hne : (A.langTraces I F n₀).Nonempty) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
    {sp : List ((A.finalAut F n₀ hne).Trans × WordsLE (Option α) (n₀ + 1))}
    (hs : (A.finalAut F n₀ hne).LevelOrdered sp) (W : ValidW (A.finalAut F n₀ hne))
    (hacc : Accurate I.withMarker (1 / 2) W) (R B : ℕ) :
    ∫ z, (z.2 : ℝ) ∂(stoppedSampleLaw I.withMarker W (finalState A F n₀)
        (Alg4.MhatR (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1) δ (finalState A F n₀) W) sp B R)
      ≤ 206 * Alg4.Kreal ω (n₀ + 1) * ((n₀ + 1 : ℕ) : ℝ) ^ 2 * (m : ℝ) ^ 2
          * Nat.card (Option α) * Real.log (1 / δ) :=
  stoppedSampleLaw_expected_queries_le_realK (finalAut_level_le hn hne) hs
    (FinalCost.finalAut_levelCard_le hn hm hm1 hne) (finalAut_factBound hn hω hI hne)
    (Alg4.Kw_le_Kreal ω (n₀ + 1)) (Alg4.one_le_Kreal hω (Nat.succ_pos n₀)) (Nat.succ_pos n₀)
    hδ0 hδ (finalAut_co hne) W hacc R B

/-- **Paper, Theorem 8.1** ("`κ b = O(K n² |T| log|Q| log(1/δ))`" for `δ ≤ 1/2`), on `finalAut`
with the constant `K` of the paper: `κ b ≤ 211680 · K n² |T| ln|Q| ln(1/δ)`, `n = n₀ + 1`. -/
theorem finalAut_preprocessing_queries_le (hne : (A.langTraces I F n₀).Nonempty) {ω : ℕ}
    (hω : 1 ≤ ω) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    (Alg4.κ δ : ℝ) * Alg4.bR (A.finalAut F n₀ hne) (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1)
      ≤ 211680 * Alg4.Kreal ω (n₀ + 1) * ((n₀ + 1 : ℕ) : ℝ) ^ 2
          * Fintype.card (A.finalAut F n₀ hne).Trans
          * Real.log (Nat.card ((A.withMarker F n₀).CoState none)) * Real.log (1 / δ) :=
  preprocessing_queries_le_realK (A.finalAut F n₀ hne)
    (Alg4.one_le_Kreal hω (Nat.succ_pos n₀)) (Nat.succ_pos n₀) hδ0 hδ
    (finalAut_two_le_card_states hne)

/-- **Paper, Theorem 8.1** ("`4 r |T| = O(n K |T| log²(1/δ))`" for `δ ≤ 1/2`, "using
`min(n, ln h(qF)) ≤ n` for every `h`"), on `finalAut` with the constant `K` of the paper:
`4 r |T| ≤ 1072 · K n |T| ln²(1/δ)` for the number `r` of attempts computed from any weight
vector `W`, `n = n₀ + 1`. -/
theorem finalAut_sampling_queries_le (hne : (A.langTraces I F n₀).Nonempty) {ω : ℕ}
    (hω : 1 ≤ ω) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (W : ValidW (A.finalAut F n₀ hne)) :
    4 * (Alg4.RhatR (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1) δ (finalState A F n₀) W : ℝ)
        * Fintype.card (A.finalAut F n₀ hne).Trans
      ≤ 1072 * Alg4.Kreal ω (n₀ + 1) * ((n₀ + 1 : ℕ) : ℝ)
          * Fintype.card (A.finalAut F n₀ hne).Trans * Real.log (1 / δ) ^ 2 :=
  sampling_queries_le_realK (A.finalAut F n₀ hne) (Alg4.one_le_Kreal hω (Nat.succ_pos n₀))
    (Nat.succ_pos n₀) hδ0 hδ (finalState A F n₀) W

end Final

end LNFA

/-! ## An NFA and a length: Theorem 8.1 as stated -/

section NFASpec

open LNFA

variable {α S : Type*} [Finite α] [Finite S] (N : NFA α S) (I : Indep α)

/-- **`Sample(N, n₀, δ)` of Algorithm 4 as a process, for an NFA with a nonempty slice**:
unroll `N` to length `n₀`, add the end marker, keep the states that reach the final state, and
run `queryStoppedFinalLawR`: `κ` independent counter runs that stop before the first query that
would exceed `b`, medians and monotone correction, then at most `r` attempts with fresh
randomness that stop before the first query that would exceed `4 r |T|`; all parameters are
computed from the real `K = min(ω n^ω, (n/ω + 1)^(ω-1))`, `n = n₀ + 1`.  The value is the
outcome of a run: the weights, the output word or `⊥`, and the number of queries asked. -/
def nfaSampleProcess (n₀ ω : ℕ) (δ : ℝ)
    (hne : ((N.unroll n₀).langTraces I (N.ufinal n₀) n₀).Nonempty)
    (cp : ℕ → List (((N.unroll n₀).finalAut (N.ufinal n₀) n₀ hne).Trans
      × WordsLE (Option α) (n₀ + 1)))
    (sp : List (((N.unroll n₀).finalAut (N.ufinal n₀) n₀ hne).Trans
      × WordsLE (Option α) (n₀ + 1))) :
    Measure (StopOutcome ((N.unroll n₀).finalAut (N.ufinal n₀) n₀ hne)) :=
  (N.unroll n₀).queryStoppedFinalLawR I (N.ufinal n₀) n₀ ω δ hne cp sp

/-- **Paper, Theorem 8.1 (almost-uniform sampler), for an NFA and a length, with the constant
`K` of the paper and the process that stops at its budgets.**

Let `N` be an NFA over a finite alphabet, `n₀` a length such that the slice (the set of traces
of the accepted words of length `n₀`) is nonempty, `I` an independence relation of width at
most `ω ≥ 1`, and `0 < δ < 1`.  For the process `nfaSampleProcess` (Algorithm 4):

1. almost surely the output is `⊥`, or a word `w#` with `w` an accepted word of length `n₀`,
   and then it is decoded to the trace `[w]` of the slice ("the output of `Sample` is in
   `𝒯(qF) ∪ {⊥}`", and Remark B.1);
2. the law of the decoded output is `nfaSampleLaw`, and its total variation distance to the
   uniform law on the slice is at most `δ`;
3. almost surely the number of membership queries is at most `κ b + 4 r |T|`, with
   `κ = ⌈7 ln(4/δ)⌉`, `b = 16 β γ₀ n |T|`, `β = ⌈48 K n⌉`, `γ₀ = ⌈2 ln(8|Q|) / ln(16/7)⌉` and
   `r = ⌈3M / (2(1-η)) ln(4/δ)⌉` computed from the weights of the run. -/
theorem nfa_sample_process_spec (n₀ : ℕ) {ω : ℕ} (hω : 1 ≤ ω) (hI : I.WidthLE ω)
    (hne : ((N.unroll n₀).langTraces I (N.ufinal n₀) n₀).Nonempty) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1)
    {cp : ℕ → List (((N.unroll n₀).finalAut (N.ufinal n₀) n₀ hne).Trans
      × WordsLE (Option α) (n₀ + 1))}
    {sp : List (((N.unroll n₀).finalAut (N.ufinal n₀) n₀ hne).Trans
      × WordsLE (Option α) (n₀ + 1))}
    (hc : ∀ i, ((N.unroll n₀).finalAut (N.ufinal n₀) n₀ hne).LevelOrderedUpTo i (cp i))
    (hs : ((N.unroll n₀).finalAut (N.ufinal n₀) n₀ hne).LevelOrdered sp) :
    (∀ᵐ z ∂(nfaSampleProcess N I n₀ ω δ hne cp sp),
        z.out = none ∨ ∃ w : List α, w.length = n₀ ∧ N.Accepts w
          ∧ z.out = some (w.map some ++ [none])
          ∧ ∃ t : (N.unroll n₀).langTraces I (N.ufinal n₀) n₀,
              finalDecodeWord hne z.out = some t ∧ (t : Trace I) = Trace.mk I w)
      ∧ (nfaSampleProcess N I n₀ ω δ hne cp sp).map (fun z => finalDecodeWord hne z.out)
          = nfaSampleLaw N I n₀ ω δ
      ∧ CountingToSampling.tvDist (nfaSampleLaw N I n₀ ω δ)
          (uniformSome ((N.unroll n₀).langTraces I (N.ufinal n₀) n₀)) ≤ δ
      ∧ ∀ᵐ z ∂(nfaSampleProcess N I n₀ ω δ hne cp sp),
          (z.queries : ℝ)
            ≤ Alg4.κ δ * Alg4.bR ((N.unroll n₀).finalAut (N.ufinal n₀) n₀ hne)
                (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1)
              + 4 * Alg4.RhatR (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1) δ
                  (finalState (N.unroll n₀) (N.ufinal n₀) n₀) z.weights
                * Fintype.card ((N.unroll n₀).finalAut (N.ufinal n₀) n₀ hne).Trans := by
  have hn := NFA.unroll_level_le (N := N) n₀
  unfold nfaSampleProcess
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [queryStoppedFinalLawR_out_mem (I := I) hn hne ω hδ0 hδ1 hc hs] with z hz
    rcases hz with hz | ⟨f, w, hfF, hfn, hw, hout, hdec⟩
    · exact Or.inl hz
    · obtain ⟨hlen, hrun⟩ := NFA.reach_unroll.1 hw
      exact Or.inr ⟨w, hlen.trans hfn, ⟨f.st, hfF, hrun⟩, hout, hdec⟩
  · unfold nfaSampleLaw
    rw [totalSampleLawR_of_nonempty hne]
    exact queryStoppedFinalLawR_map_out hn hne ω hδ0 hδ1 hc hs
  · exact nfa_sample_uniform_tv N I n₀ hω hI ((nfa_slice_nonempty_iff N I n₀).1 hne) hδ0 hδ1
  · exact queryStoppedFinalLawR_queries_le (I := I) hn hne ω hδ0 hδ1 hc hs

/-- **Paper, Theorem 8.1, the `O(·)` forms of the number of queries, for an NFA**: for
`0 < δ ≤ 1/2`, almost surely the process `nfaSampleProcess` makes at most
`211680 · K n² |T| ln|Q| ln(1/δ) + 1072 · K n |T| ln²(1/δ)` membership queries, where
`n = n₀ + 1`, `K = min(ω n^ω, (n/ω + 1)^(ω-1))` and `|Q|`, `|T|` are the numbers of states and
transitions of the automaton on which the algorithm runs.  The two terms bound `κ b` and
`4 r |T|` (`finalAut_preprocessing_queries_le`, `finalAut_sampling_queries_le`). -/
theorem nfa_sample_process_queries_le_bigO (n₀ : ℕ) {ω : ℕ} (hω : 1 ≤ ω)
    (hne : ((N.unroll n₀).langTraces I (N.ufinal n₀) n₀).Nonempty) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 / 2)
    {cp : ℕ → List (((N.unroll n₀).finalAut (N.ufinal n₀) n₀ hne).Trans
      × WordsLE (Option α) (n₀ + 1))}
    {sp : List (((N.unroll n₀).finalAut (N.ufinal n₀) n₀ hne).Trans
      × WordsLE (Option α) (n₀ + 1))}
    (hc : ∀ i, ((N.unroll n₀).finalAut (N.ufinal n₀) n₀ hne).LevelOrderedUpTo i (cp i))
    (hs : ((N.unroll n₀).finalAut (N.ufinal n₀) n₀ hne).LevelOrdered sp) :
    ∀ᵐ z ∂(nfaSampleProcess N I n₀ ω δ hne cp sp),
      (z.queries : ℝ)
        ≤ 211680 * Alg4.Kreal ω (n₀ + 1) * ((n₀ + 1 : ℕ) : ℝ) ^ 2
            * Fintype.card ((N.unroll n₀).finalAut (N.ufinal n₀) n₀ hne).Trans
            * Real.log (Nat.card (((N.unroll n₀).withMarker (N.ufinal n₀) n₀).CoState none))
            * Real.log (1 / δ)
          + 1072 * Alg4.Kreal ω (n₀ + 1) * ((n₀ + 1 : ℕ) : ℝ)
            * Fintype.card ((N.unroll n₀).finalAut (N.ufinal n₀) n₀ hne).Trans
            * Real.log (1 / δ) ^ 2 :=
  queryStoppedFinalLawR_queries_le_bigO (I := I) (NFA.unroll_level_le n₀) hne hω hδ0 hδ hc hs

/-- **Paper, Theorem 8.1, the displayed formula, for an NFA** (with the constant `K` of the
paper): if some word of length `n₀` is accepted and `0 < δ < 1`, the output law `Π` of `Sample`
satisfies `(1/2) (Π(⊥) + ∑_t |Π(t) - 1/N|) ≤ δ`, where `t` ranges over the traces of the
accepted words of length `n₀` and `N` is their number. -/
theorem nfa_sample_uniform_display (n₀ : ℕ) {ω : ℕ} (hω : 1 ≤ ω) (hI : I.WidthLE ω)
    (hacc : ∃ w : List α, w.length = n₀ ∧ N.Accepts w) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (1 / 2) * ((nfaSampleLaw N I n₀ ω δ).real {none}
        + ∑ t : (N.unroll n₀).langTraces I (N.ufinal n₀) n₀,
            |(nfaSampleLaw N I n₀ ω δ).real {some t}
              - 1 / ((N.sliceTraces I n₀).ncard : ℝ)|)
      ≤ δ := by
  have hne := (nfa_slice_nonempty_iff N I n₀).2 hacc
  have h := final_uniform_realK (NFA.unroll_level_le n₀) (NFA.unroll_reachable n₀) hω hI hne
    hδ0 hδ1
  have e : ((N.unroll n₀).langTraces I (N.ufinal n₀) n₀).ncard = (N.sliceTraces I n₀).ncard := by
    rw [NFA.langTraces_unroll]
  rw [← e]
  unfold nfaSampleLaw
  rw [totalSampleLawR_of_nonempty hne]
  exact h

/-! ### The remark after Theorem 8.1, for an NFA -/

open Classical in
/-- **The output law of `Sample(N, n₀, δ)` with the cap of the remark after Theorem 8.1**
(`M = ⌈B̄ ln(8/η)⌉`), with the constant `K` of the paper and the branch `⊥`.  It differs from
`nfaSampleLaw` only in the cap and in the number of attempts computed from it. -/
def nfaSampleLawSharp (n₀ ω : ℕ) (δ : ℝ) :
    Measure (Option ((N.unroll n₀).langTraces I (N.ufinal n₀) n₀)) :=
  if hne : ((N.unroll n₀).langTraces I (N.ufinal n₀) n₀).Nonempty then
    (N.unroll n₀).finalLawSharpR I (N.ufinal n₀) n₀ ω δ hne
  else Measure.dirac none

/-- **Paper, remark after Theorem 8.1, for an NFA and a length, with the constant `K` of the
paper**: "the sharper tail of Corollary A.13 allows `M = ⌈B̄ ln(8/η)⌉` instead, with the same
guarantee".  If some word of length `n₀` is accepted and `0 < δ < 1`, the output law of
`Sample` with that cap is within total variation distance `δ` of the uniform law on the traces
of the accepted words of length `n₀`. -/
theorem nfa_sample_sharp_uniform_tv (n₀ : ℕ) {ω : ℕ} (hω : 1 ≤ ω) (hI : I.WidthLE ω)
    (hacc : ∃ w : List α, w.length = n₀ ∧ N.Accepts w) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    CountingToSampling.tvDist (nfaSampleLawSharp N I n₀ ω δ)
      (uniformSome ((N.unroll n₀).langTraces I (N.ufinal n₀) n₀)) ≤ δ := by
  have hne := (nfa_slice_nonempty_iff N I n₀).2 hacc
  unfold nfaSampleLawSharp
  rw [dite_eq_left hne]
  exact final_uniform_tv_sharp_realK (NFA.unroll_level_le n₀) (NFA.unroll_reachable n₀) hω hI
    hne hδ0 hδ1

/-- With the cap of the remark, `Sample` returns `⊥` if no word of length `n₀` is accepted. -/
theorem nfa_sample_sharp_empty (n₀ ω : ℕ) (δ : ℝ)
    (hacc : ¬ ∃ w : List α, w.length = n₀ ∧ N.Accepts w) :
    nfaSampleLawSharp N I n₀ ω δ = Measure.dirac none := by
  have hempty : ¬ ((N.unroll n₀).langTraces I (N.ufinal n₀) n₀).Nonempty :=
    fun hne => hacc ((nfa_slice_nonempty_iff N I n₀).1 hne)
  unfold nfaSampleLawSharp
  rw [dite_eq_right hempty]

/-! ### Cost paragraph, for an NFA -/

/-- **Paper, Cost paragraph** ("with `k` samples reusing preprocessing, the joint distance to
independent uniform samples is at most `δ/4 + 3kδ/4`"), **for an NFA and a length, with the
constant `K` of the paper**: the joint law of `k` outputs of the sampling phase of Algorithm 4,
run with the weights of one preprocessing phase, is within total variation distance
`δ/4 + k · 3δ/4` of the law of `k` independent uniform traces of the slice. -/
theorem nfa_reuse_uniform_realK (n₀ : ℕ) {ω : ℕ} (hω : 1 ≤ ω) (hI : I.WidthLE ω)
    (hne : ((N.unroll n₀).langTraces I (N.ufinal n₀) n₀).Nonempty) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (k : ℕ) :
    CountingToSampling.tvDist ((N.unroll n₀).finalReuseLawR I (N.ufinal n₀) n₀ ω δ hne k)
        (Measure.pi fun _ : Fin k =>
          uniformSome ((N.unroll n₀).langTraces I (N.ufinal n₀) n₀))
      ≤ δ / 4 + k * (3 * δ / 4) :=
  final_reuse_uniform_realK (NFA.unroll_level_le n₀) (NFA.unroll_reachable n₀) hω hI hne hδ0
    hδ1 k

/-- **Paper, Cost paragraph** ("expected sampling queries given accurate weights are
`O(K n² m² log(1/δ))` by Lemma A.18"), **for an NFA with state set `S` and a length, with the
constant `K` of the paper**: for `1/2`-accurate weights `W` and `0 < δ ≤ 1/2`, the expected
number of membership queries asked by the sampling phase of Algorithm 4 (the process that
stops) is at most `206 · K n² |S|² (|Σ| + 1) ln(1/δ)`, with `n = n₀ + 1`. -/
theorem nfa_expected_sampling_queries_le (n₀ : ℕ) {ω : ℕ} (hω : 1 ≤ ω) (hI : I.WidthLE ω)
    (hne : ((N.unroll n₀).langTraces I (N.ufinal n₀) n₀).Nonempty) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 / 2)
    {sp : List (((N.unroll n₀).finalAut (N.ufinal n₀) n₀ hne).Trans
      × WordsLE (Option α) (n₀ + 1))}
    (hs : ((N.unroll n₀).finalAut (N.ufinal n₀) n₀ hne).LevelOrdered sp)
    (W : ValidW ((N.unroll n₀).finalAut (N.ufinal n₀) n₀ hne))
    (hacc : Accurate I.withMarker (1 / 2) W) (R B : ℕ) :
    ∫ z, (z.2 : ℝ) ∂(stoppedSampleLaw I.withMarker W
        (finalState (N.unroll n₀) (N.ufinal n₀) n₀)
        (Alg4.MhatR (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1) δ
          (finalState (N.unroll n₀) (N.ufinal n₀) n₀) W) sp B R)
      ≤ 206 * Alg4.Kreal ω (n₀ + 1) * ((n₀ + 1 : ℕ) : ℝ) ^ 2 * (Nat.card S : ℝ) ^ 2
          * Nat.card (Option α) * Real.log (1 / δ) := by
  have hS : 1 ≤ Nat.card S := Nat.card_pos_iff.2 ⟨⟨N.start⟩, inferInstance⟩
  exact final_expected_sampling_queries_le (NFA.unroll_level_le n₀)
    (FinalCost.unroll_levelCard_le N n₀) hS hω hI hne hδ0 hδ hs W hacc R B

end NFASpec

end CountingToSampling

/-! ## Axiom audit -/

#print axioms CountingToSampling.LNFA.Alg4.βR_eq_lemma_half
#print axioms CountingToSampling.LNFA.Alg4.κ_eq_lemma_quarter
#print axioms CountingToSampling.LNFA.Alg4.bR_eq_lemma_half
#print axioms CountingToSampling.LNFA.Alg4.bR_nonneg
#print axioms CountingToSampling.LNFA.Alg4.two_le_BhatR
#print axioms CountingToSampling.LNFA.Alg4.Bhat_le_BhatR
#print axioms CountingToSampling.LNFA.Alg4.le_βR_of_le
#print axioms CountingToSampling.LNFA.finalAut_MhatR_pos
#print axioms CountingToSampling.LNFA.finalAut_MsharpR_pos
#print axioms CountingToSampling.LNFA.Alg4.MsharpR_natCast
#print axioms CountingToSampling.LNFA.Alg4.RsharpR_natCast
#print axioms CountingToSampling.LNFA.Alg4.MhatR_cap_exp
#print axioms CountingToSampling.LNFA.Alg4.MsharpR_cap_exp
#print axioms CountingToSampling.LNFA.Alg4.MsharpR_pos
#print axioms CountingToSampling.LNFA.Alg4.MsharpR_le_MhatR
#print axioms CountingToSampling.LNFA.Alg4.RsharpR_le_RhatR
#print axioms CountingToSampling.LNFA.adaptive_pipeline_uniform_sharp_realK
#print axioms CountingToSampling.LNFA.adaptive_reuse_uniform_sharp_realK
#print axioms CountingToSampling.LNFA.preWeightLaw_fail_le_realK
#print axioms CountingToSampling.LNFA.canonTree_bound_le_BhatR
#print axioms CountingToSampling.LNFA.alg_abort_le_eta_realK
#print axioms CountingToSampling.LNFA.attempt_success_ge_realK
#print axioms CountingToSampling.LNFA.sampling_tv_le_exp_realK
#print axioms CountingToSampling.LNFA.attempt_cost_unit_interval
#print axioms CountingToSampling.LNFA.attempt_cost_mean_le
#print axioms CountingToSampling.LNFA.attempt_costs_chernoff
#print axioms CountingToSampling.LNFA.chernoff_exponent_le
#print axioms CountingToSampling.LNFA.budget_changes_output_le_realK
#print axioms CountingToSampling.LNFA.expected_queries_le_of_cap
#print axioms CountingToSampling.LNFA.adaptive_expected_queries_le_realK
#print axioms CountingToSampling.LNFA.expected_sampling_queries_le_realK
#print axioms CountingToSampling.LNFA.expected_sampling_queries_le_sizes_realK
#print axioms CountingToSampling.LNFA.stoppedSampleLaw_expected_queries_le_realK
#print axioms CountingToSampling.LNFA.reuseLaw_real_pi
#print axioms CountingToSampling.LNFA.queryStoppedPipelineLaw_out_mem
#print axioms CountingToSampling.LNFA.finalAut_level_final
#print axioms CountingToSampling.LNFA.finalAut_uniform_realK
#print axioms CountingToSampling.LNFA.finalAut_queryStopped_map_decode
#print axioms CountingToSampling.LNFA.finalAut_queryStopped_out_mem
#print axioms CountingToSampling.LNFA.queryStoppedFinalLawR_map_out
#print axioms CountingToSampling.LNFA.query_stopped_finalR_uniform_tv
#print axioms CountingToSampling.LNFA.queryStoppedFinalLawR_out_mem
#print axioms CountingToSampling.LNFA.queryStoppedFinalLawR_queries_le
#print axioms CountingToSampling.LNFA.queryStoppedFinalLawR_queries_le_bigO
#print axioms CountingToSampling.LNFA.final_uniform_sharp_realK
#print axioms CountingToSampling.LNFA.final_uniform_tv_sharp_realK
#print axioms CountingToSampling.LNFA.queryStoppedFinalLawSharpR_map_out
#print axioms CountingToSampling.LNFA.queryStoppedFinalLawSharpR_queries_le
#print axioms CountingToSampling.LNFA.queryStoppedFinalLawSharpR_queries_le_hat
#print axioms CountingToSampling.LNFA.finalAut_tvDist_reuse_decode
#print axioms CountingToSampling.LNFA.final_reuse_uniform_realK
#print axioms CountingToSampling.LNFA.finalReuseLawR_map_eval
#print axioms CountingToSampling.LNFA.final_expected_sampling_queries_le
#print axioms CountingToSampling.LNFA.finalAut_preprocessing_queries_le
#print axioms CountingToSampling.LNFA.finalAut_sampling_queries_le
#print axioms CountingToSampling.nfa_sample_process_spec
#print axioms CountingToSampling.nfa_sample_process_queries_le_bigO
#print axioms CountingToSampling.nfa_sample_uniform_display
#print axioms CountingToSampling.nfa_sample_sharp_uniform_tv
#print axioms CountingToSampling.nfa_sample_sharp_empty
#print axioms CountingToSampling.nfa_reuse_uniform_realK
#print axioms CountingToSampling.nfa_expected_sampling_queries_le
