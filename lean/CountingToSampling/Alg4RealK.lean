import CountingToSampling.Unroll

/-!
# Algorithm 4 with the real constant `K` of the paper, and its `⊥` branch

Algorithm 4 of the paper sets `K = min(ω n^ω, (n/ω + 1)^(ω-1))`, a real number, and computes
`β = ⌈48 K n⌉`, `b = 16 β γ₀ n |T|`, `B̄ = 2 + 3 K min(n, ln h(qF))`, `M = ⌈2 B̄ ln(4/η)⌉`,
`r = ⌈3M / (2(1-η)) ln(4/δ)⌉` from it.  `FinalTheorem.lean` uses the natural number
`Alg4.Kw ω n = min(ω n^ω, ⌊(n/ω + 1)^(ω-1)⌋)` instead, so its parameters differ from those of
the paper when `(n/ω + 1)^(ω-1)` is not an integer.  It also assumes that the language slice is
nonempty; the branch "return `⊥` if no final state is reachable" is not part of its law.
This file closes both gaps.

## The parameters for a real `K`

* `Alg4.Kreal ω n = min(ω n^ω, (n/ω + 1)^(ω-1)) : ℝ`: the constant of the paper.
  `Alg4.Kw_le_Kreal`, `Alg4.floor_Kreal`: `⌊Kreal ω n⌋ = Alg4.Kw ω n ≤ Kreal ω n`.
* For `K : ℝ`: `Alg4.βR K n = ⌈48 K n⌉`, `Alg4.bR A K n = 16 β γ₀ n |T|`,
  `Alg4.BhatR K n hF = 2 + 3 K min(n, ln hF)`, `Alg4.MhatR K n δ qF W = ⌈2 B̄ ln(4/η)⌉`,
  `Alg4.RhatR K n δ qF W = ⌈3M / (2(1-η)) ln(4/δ)⌉`, with `η = δ/4`.
  `Alg4.βR_natCast`, `Alg4.bR_natCast`, `Alg4.BhatR_natCast`, `Alg4.MhatR_natCast`,
  `Alg4.RhatR_natCast`: for a natural number `K` these are the parameters `Alg4.β`, `Alg4.b`,
  `Bhat (1/2)`, `Alg4.Mhat`, `Alg4.Rhat` of `AdaptivePipeline.lean`.

## Results

* **`adaptive_pipeline_uniform_realK`** (Theorem `thm:e2e` for a real `K`): if a natural number
  `K₀ ≤ K` is a factorization bound, the law `budgetPipelineLaw` with the parameters computed
  from the real `K` satisfies the guarantee `≤ δ`.  It is an instance of the general theorem
  `adaptive_pipeline_uniform`, whose hypotheses on `β`, `M`, `r` are inequalities.
  `adaptive_pipeline_uniform_factBoundR`: the same when `K` is any real upper bound on the
  factorization numbers (`Indep.FactBoundR`), with `K₀ = ⌊K⌋`.
* `A.finalLawR I F n₀ ω δ hne`: the output law of Algorithm 4 on the language slice, with
  `n = n₀ + 1` and `K = Alg4.Kreal ω n` (no floor).  **`final_uniform_realK`,
  `final_uniform_tv_realK`**: it is within total variation distance `δ` of the uniform law on
  the traces of the language slice.  `finalLawR_prob`: it is a probability measure.
* **The `⊥` branch.**  `A.totalSampleLaw I F n₀ ω δ` (with `finalLaw`, the constant
  `Alg4.Kw`) and `A.totalSampleLawR I F n₀ ω δ` (with `finalLawR`, the real constant): the
  total output law of `Sample`, equal to `Measure.dirac none` (the output `⊥`) if the language
  slice is empty and to the law of steps 2–4 otherwise.  `langTraces_nonempty_iff`: the slice
  is nonempty iff some final state of level `n₀` is reachable.
  `totalSample_uniform_tv`, `totalSampleR_uniform_tv`: nonempty slice, distance at most `δ`
  to the uniform law; `totalSampleLaw_of_empty`, `totalSampleLawR_of_empty`,
  `totalSampleLaw_empty_real_none`, `totalSampleLawR_empty_real_none`: empty slice, the output
  is `⊥` with probability `1`; `totalSampleLaw_prob`, `totalSampleLawR_prob`.
* For an NFA `N` and a length `n₀`: `nfaSampleLaw N I n₀ ω δ` (real `K`, with the `⊥` branch),
  `nfa_sample_uniform_tv` (some word of length `n₀` is accepted) and `nfa_sample_empty` (no
  word of length `n₀` is accepted: the output is `⊥`).

## Modelling choices and deviations from the paper

* `ω` is any number with `1 ≤ ω` and `I.WidthLE ω` (the paper computes the width).
* The automaton on which steps 2–4 run is `finalAut` (end marker, restriction to the states
  that reach the final state), as in `FinalTheorem.lean`; `n = n₀ + 1` is the bound on the
  levels used there (the paper takes the maximum depth, which is `n₀ + 1` when the slice is
  nonempty).
* The test "no final state is reachable" is the proposition
  `¬ (A.langTraces I F n₀).Nonempty`, decided classically (`langTraces_nonempty_iff`); when it
  holds the law is `Measure.dirac none`, and the type of the outputs
  `Option (A.langTraces I F n₀)` has `none` as its only element.
* `K` enters the analysis only through `⌊K⌋ ≤ K`: the factorization numbers are integers, so
  `⌊K⌋` is a factorization bound whenever `K` is.

There is no `sorry` and no axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable section

namespace CountingToSampling

/-! ## Real upper bounds on the factorization numbers -/

namespace Indep

variable {α : Type*}

/-- The real number `K` bounds the number of factorizations `t = t₁ · t₂` with `|t₁| = j`. -/
def FactBoundR (I : Indep α) (K : ℝ) (j : ℕ) (t : Trace I) : Prop :=
  {p : Trace I × Trace I | p.1.length = j ∧ p.1 * p.2 = t}.Finite ∧
    ({p : Trace I × Trace I | p.1.length = j ∧ p.1 * p.2 = t}.ncard : ℝ) ≤ K

variable {I : Indep α}

/-- A real upper bound `K` gives the natural upper bound `⌊K⌋`. -/
lemma FactBoundR.floor {K : ℝ} {j : ℕ} {t : Trace I} (h : I.FactBoundR K j t) :
    I.FactBound ⌊K⌋₊ j t :=
  ⟨h.1, Nat.le_floor h.2⟩

/-- A natural upper bound is a real upper bound, and so is every larger real number. -/
lemma FactBound.toReal {K₀ j : ℕ} {t : Trace I} (h : I.FactBound K₀ j t) {K : ℝ}
    (hK : (K₀ : ℝ) ≤ K) : I.FactBoundR K j t :=
  ⟨h.1, (Nat.cast_le.2 h.2).trans hK⟩

lemma FactBoundR.nonneg {K : ℝ} {j : ℕ} {t : Trace I} (h : I.FactBoundR K j t) : 0 ≤ K :=
  (Nat.cast_nonneg _).trans h.2

end Indep

namespace LNFA

/-! ## The constant `K` of the paper -/

namespace Alg4

/-- **The constant `K` of step 1 of Algorithm 4, as in the paper**:
`K = min(ω n^ω, (n/ω + 1)^(ω-1))`, a real number. -/
def Kreal (ω n : ℕ) : ℝ := min ((ω : ℝ) * (n : ℝ) ^ ω) (((n : ℝ) / ω + 1) ^ (ω - 1))

lemma Kreal_nonneg (ω n : ℕ) : 0 ≤ Kreal ω n :=
  le_min (by positivity) (by positivity)

/-- The natural constant of `FinalTheorem.lean` is at most the real constant of the paper. -/
lemma Kw_le_Kreal (ω n : ℕ) : (Kw ω n : ℝ) ≤ Kreal ω n := by
  unfold Kw Kreal
  refine le_min ?_ ?_
  · calc ((min (ω * n ^ ω) ⌊((n : ℝ) / ω + 1) ^ (ω - 1)⌋₊ : ℕ) : ℝ)
        ≤ ((ω * n ^ ω : ℕ) : ℝ) := Nat.cast_le.2 (min_le_left _ _)
      _ = (ω : ℝ) * (n : ℝ) ^ ω := by push_cast; ring
  · calc ((min (ω * n ^ ω) ⌊((n : ℝ) / ω + 1) ^ (ω - 1)⌋₊ : ℕ) : ℝ)
        ≤ ((⌊((n : ℝ) / ω + 1) ^ (ω - 1)⌋₊ : ℕ) : ℝ) := Nat.cast_le.2 (min_le_right _ _)
      _ ≤ ((n : ℝ) / ω + 1) ^ (ω - 1) := Nat.floor_le (by positivity)

/-- The natural constant is the integer part of the real one. -/
lemma floor_Kreal (ω n : ℕ) : ⌊Kreal ω n⌋₊ = Kw ω n := by
  unfold Kreal Kw
  have h1 : (ω : ℝ) * (n : ℝ) ^ ω = ((ω * n ^ ω : ℕ) : ℝ) := by push_cast; ring
  rw [h1, (Nat.floor_mono (R := ℝ)).map_min, Nat.floor_natCast]

lemma one_le_Kreal {ω n : ℕ} (hω : 1 ≤ ω) (hn : 1 ≤ n) : 1 ≤ Kreal ω n := by
  have h : (1 : ℝ) ≤ Kw ω n := by exact_mod_cast one_le_Kw hω hn
  exact h.trans (Kw_le_Kreal ω n)

end Alg4

variable {α Q : Type*} [Finite α] [Finite Q] {A : LNFA α Q} {I : Indep α}

/-! ## The parameters of Algorithm 4 for a real constant `K` -/

namespace Alg4

/-- `β = ⌈48 K n⌉`: the number of runs per batch. -/
def βR (K : ℝ) (n : ℕ) : ℕ := ⌈48 * K * n⌉₊

/-- `b = 16 β γ₀ n |T|`: the query budget of one run of the counter. -/
def bR (A : LNFA α Q) (K : ℝ) (n : ℕ) : ℝ :=
  16 * (βR K n : ℝ) * γ Q * n * Fintype.card A.Trans

/-- `B̄ = 2 + 3 K min(n, ln h(qF))`. -/
def BhatR (K : ℝ) (n : ℕ) (hF : ℝ) : ℝ := 2 + 3 * K * min (n : ℝ) (Real.log hF)

/-- `M = ⌈2 B̄ ln(4/η)⌉` with `η = δ/4`: the cap of the sampler, computed from the weights. -/
def MhatR (K : ℝ) (n : ℕ) (δ : ℝ) (qF : Q) (W : ValidW A) : ℕ :=
  ⌈2 * BhatR K n (W.h qF) * Real.log (4 / (δ / 4))⌉₊

/-- `r = ⌈3M / (2 (1 - η)) · ln(4/δ)⌉` with `η = δ/4`: the number of attempts. -/
def RhatR (K : ℝ) (n : ℕ) (δ : ℝ) (qF : Q) (W : ValidW A) : ℕ :=
  ⌈3 * (MhatR K n δ qF W : ℝ) / (2 * (1 - δ / 4)) * Real.log (4 / δ)⌉₊

lemma βR_natCast (K n : ℕ) : βR (K : ℝ) n = β K n := by
  unfold βR β
  have h : (48 : ℝ) * K * n = ((48 * K * n : ℕ) : ℝ) := by push_cast; ring
  rw [h, Nat.ceil_natCast]

lemma bR_natCast (A : LNFA α Q) (K n : ℕ) : bR A (K : ℝ) n = b A K n := by
  unfold bR b
  rw [βR_natCast]

lemma BhatR_natCast (K n : ℕ) (hF : ℝ) : BhatR (K : ℝ) n hF = Bhat (1 / 2) K n hF :=
  (Bhat_half K n hF).symm

omit [Finite α] [Finite Q] in
lemma MhatR_natCast (K n : ℕ) (δ : ℝ) (qF : Q) (W : ValidW A) :
    MhatR (K : ℝ) n δ qF W = Mhat K n δ qF W := by
  unfold MhatR Mhat
  rw [BhatR_natCast]

omit [Finite α] [Finite Q] in
lemma RhatR_natCast (K n : ℕ) (δ : ℝ) (qF : Q) (W : ValidW A) :
    RhatR (K : ℝ) n δ qF W = Rhat K n δ qF W := by
  unfold RhatR Rhat
  rw [MhatR_natCast]

omit [Finite α] [Finite Q] in
/-- The cap is positive. -/
lemma MhatR_pos {K : ℝ} (hK : 0 ≤ K) (n : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {qF : Q}
    {W : ValidW A} (hF : 1 ≤ W.h qF) : 0 < MhatR K n δ qF W := by
  unfold MhatR
  rw [Nat.ceil_pos]
  have hmin : 0 ≤ min (n : ℝ) (Real.log (W.h qF)) :=
    le_min (Nat.cast_nonneg n) (Real.log_nonneg hF)
  have hB : 2 ≤ BhatR K n (W.h qF) := by
    unfold BhatR
    nlinarith [mul_nonneg hK hmin]
  have hL : 0 < Real.log (4 / (δ / 4)) :=
    Real.log_pos (by rw [lt_div_iff₀ (by positivity)]; linarith)
  exact mul_pos (mul_pos two_pos (by linarith)) hL

end Alg4

/-! ## Theorem `thm:e2e` for a real constant `K` -/

/-- **Theorem `thm:e2e` with a real constant `K`.**  Let `A` be a layered automaton all of
whose states are reachable, have level at most `n` and have a path to `qF`.  Let the natural
number `K₀` be a factorization bound and `K ≥ K₀` a real number.  Algorithm 4 run with
`β = ⌈48 K n⌉`, `γ₀ = ⌈2 ln(8|Q|) / ln(16/7)⌉`, `b = 16 β γ₀ n |T|`, `κ = ⌈7 ln(4/δ)⌉`,
`η = δ/4` and, for the weights `W` of the preprocessing phase,
`B̄ = 2 + 3 K min(n, ln h(qF))`, `M = ⌈2 B̄ ln(4/η)⌉`, `r = ⌈3M / (2 (1 - η)) · ln(4/δ)⌉`, has
an output law within `δ` of the uniform law on the canonical words of `𝒯(qF)`. -/
theorem adaptive_pipeline_uniform_realK {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {K₀ : ℕ}
    (hK₀ : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K₀ j t) {K : ℝ}
    (hK : (K₀ : ℝ) ≤ K) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {qF : Q}
    (hco : ∀ q, ∃ v, A.Path q v qF) :
    (1 / 2) * ((A.budgetPipelineLaw I n (Alg4.γ Q) (Alg4.βR K n) (Alg4.bR A K n) (Alg4.κ δ) qF
          (Alg4.MhatR K n δ qF) (Alg4.RhatR K n δ qF)).real {none}
        + ∑ u : CanWord A I qF,
            |(A.budgetPipelineLaw I n (Alg4.γ Q) (Alg4.βR K n) (Alg4.bR A K n) (Alg4.κ δ) qF
                (Alg4.MhatR K n δ qF) (Alg4.RhatR K n δ qF)).real {some u}
              - 1 / (A.C I qF : ℝ)|)
      ≤ δ := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hβ : 48 * (K₀ : ℝ) * n ≤ (Alg4.βR K n : ℕ) := by
    have h1 : 48 * (K₀ : ℝ) * n ≤ 48 * K * n := by nlinarith
    exact h1.trans (Nat.le_ceil _)
  obtain ⟨v, hv⟩ := hco A.init
  have hL : 0 ≤ Real.log (4 / (δ / 4)) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith)
  have hM : ∀ W : ValidW A, 4 * Real.exp (-(Alg4.MhatR K n δ qF W : ℝ)
      / (2 * Bhat (1 / 2) K₀ n (W.h qF))) ≤ δ / 4 := by
    intro W
    have hF : 1 ≤ W.h qF := W.one_le_of_path hv
    have hmin : 0 ≤ min (n : ℝ) (Real.log (W.h qF)) := le_min hn0 (Real.log_nonneg hF)
    have hB : Bhat (1 / 2) K₀ n (W.h qF) ≤ Alg4.BhatR K n (W.h qF) := by
      rw [Bhat_half]
      unfold Alg4.BhatR
      nlinarith [mul_le_mul_of_nonneg_right hK hmin]
    refine cap_exp_le (Bhat_pos (by norm_num) (by norm_num) K₀ n hF) (by positivity) ?_
    calc 2 * Bhat (1 / 2) K₀ n (W.h qF) * Real.log (4 / (δ / 4))
        ≤ 2 * Alg4.BhatR K n (W.h qF) * Real.log (4 / (δ / 4)) :=
          mul_le_mul_of_nonneg_right (by linarith) hL
      _ ≤ (Alg4.MhatR K n δ qF W : ℕ) := Nat.le_ceil _
  exact adaptive_pipeline_uniform hn hreach hK₀ hδ0 hδ1 hβ (Nat.le_ceil _) le_rfl
    (Nat.le_ceil _) hco hM (fun W => Nat.le_ceil _)

/-- **Theorem `thm:e2e` for any real upper bound `K` on the factorization numbers** (the
hypothesis of the paper: "let `K` be an upper bound on the factorization numbers").  The
integer part `⌊K⌋` is then a factorization bound, and `⌊K⌋ ≤ K`. -/
theorem adaptive_pipeline_uniform_factBoundR {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {K : ℝ}
    (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBoundR K j t) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) {qF : Q} (hco : ∀ q, ∃ v, A.Path q v qF) :
    (1 / 2) * ((A.budgetPipelineLaw I n (Alg4.γ Q) (Alg4.βR K n) (Alg4.bR A K n) (Alg4.κ δ) qF
          (Alg4.MhatR K n δ qF) (Alg4.RhatR K n δ qF)).real {none}
        + ∑ u : CanWord A I qF,
            |(A.budgetPipelineLaw I n (Alg4.γ Q) (Alg4.βR K n) (Alg4.bR A K n) (Alg4.κ δ) qF
                (Alg4.MhatR K n δ qF) (Alg4.RhatR K n δ qF)).real {some u}
              - 1 / (A.C I qF : ℝ)|)
      ≤ δ := by
  obtain ⟨t, ht⟩ := hreach A.init
  have hK0 : 0 ≤ K := (hK A.init 0 (Nat.zero_le _) t ht).nonneg
  exact adaptive_pipeline_uniform_realK hn hreach
    (fun q j hj t ht => (hK q j hj t ht).floor) (Nat.floor_le hK0) hδ0 hδ1 hco

/-! ## Algorithm 4 on the language, with the real constant -/

section Final

variable {F : Set Q} {n₀ : ℕ}

/-- **The output law of Algorithm 4 with the constant `K` of the paper**, as a law on the
traces of the language slice and `none = ⊥`.  Step 1: `finalAut`, `n = n₀ + 1`,
`K = min(ω n^ω, (n/ω + 1)^(ω-1))` (a real number).  Steps 2–4: the law `budgetPipelineLaw`
with `β = ⌈48 K n⌉`, `γ₀ = ⌈2 ln(8|Q|) / ln(16/7)⌉`, `b = 16 β γ₀ n |T|`, `κ = ⌈7 ln(4/δ)⌉`,
`η = δ/4`, `B̄ = 2 + 3 K min(n, ln h(qF))`, `M = ⌈2 B̄ ln(4/η)⌉`,
`r = ⌈3M / (2 (1 - η)) · ln(4/δ)⌉` and a budget of `4 r |T|` queries for the sampling phase.
The output word is decoded by `finalDecode`. -/
def finalLawR (A : LNFA α Q) (I : Indep α) (F : Set Q) (n₀ ω : ℕ) (δ : ℝ)
    (hne : (A.langTraces I F n₀).Nonempty) : Measure (Option (A.langTraces I F n₀)) :=
  ((A.finalAut F n₀ hne).budgetPipelineLaw I.withMarker (n₀ + 1)
      (Alg4.γ ((A.withMarker F n₀).CoState none))
      (Alg4.βR (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1))
      (Alg4.bR (A.finalAut F n₀ hne) (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1)) (Alg4.κ δ)
      (finalState A F n₀)
      (Alg4.MhatR (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1) δ (finalState A F n₀))
      (Alg4.RhatR (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1) δ (finalState A F n₀))).map
    (Option.map (finalDecode hne))

/-- The output law of Algorithm 4 with the real constant is a probability measure. -/
theorem finalLawR_prob (hne : (A.langTraces I F n₀).Nonempty) (ω : ℕ) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) : IsProbabilityMeasure (A.finalLawR I F n₀ ω δ hne) := by
  obtain ⟨v, hv⟩ := finalAut_co hne (A.finalAut F n₀ hne).init
  have := budgetPipelineLaw_prob I.withMarker (n₀ + 1)
    (Alg4.γ ((A.withMarker F n₀).CoState none)) (Alg4.βR (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1))
    (Alg4.bR (A.finalAut F n₀ hne) (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1)) (Alg4.κ δ)
    (finalState A F n₀)
    (M := Alg4.MhatR (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1) δ (finalState A F n₀))
    (fun W => Alg4.MhatR_pos (Alg4.Kreal_nonneg ω (n₀ + 1)) (n₀ + 1) hδ0 hδ1
      (W.one_le_of_path hv))
    (Alg4.RhatR (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1) δ (finalState A F n₀))
  unfold finalLawR
  infer_instance

/-- **Theorem `thm:e2e` for the language, with the constant `K` of the paper.**  Under the
hypotheses of `final_uniform`, the output law `Π = A.finalLawR I F n₀ ω δ hne` satisfies
`(1/2) (Π {⊥} + ∑ t, |Π {t} - 1 / N|) ≤ δ`, where `N` is the number of traces of the language
slice. -/
theorem final_uniform_realK (hn : ∀ q, A.level q ≤ n₀) (hreach : ∀ q, ∃ w, A.Reach q w)
    {ω : ℕ} (hω : 1 ≤ ω) (hI : I.WidthLE ω) (hne : (A.langTraces I F n₀).Nonempty) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (1 / 2) * ((A.finalLawR I F n₀ ω δ hne).real {none}
        + ∑ t : A.langTraces I F n₀,
            |(A.finalLawR I F n₀ ω δ hne).real {some t}
              - 1 / ((A.langTraces I F n₀).ncard : ℝ)|)
      ≤ δ := by
  unfold finalLawR
  rw [tvQuantity_map_equiv, ← finalAut_C_final hne]
  exact adaptive_pipeline_uniform_realK (finalAut_level_le hn hne)
    (finalAut_traces_nonempty hreach hne) (finalAut_factBound hn hω hI hne)
    (Alg4.Kw_le_Kreal ω (n₀ + 1)) hδ0 hδ1 (finalAut_co hne)

/-- **Theorem `thm:e2e` for the language, with the constant `K` of the paper, as a total
variation distance.** -/
theorem final_uniform_tv_realK (hn : ∀ q, A.level q ≤ n₀) (hreach : ∀ q, ∃ w, A.Reach q w)
    {ω : ℕ} (hω : 1 ≤ ω) (hI : I.WidthLE ω) (hne : (A.langTraces I F n₀).Nonempty) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    tvDist (A.finalLawR I F n₀ ω δ hne) (uniformSome (A.langTraces I F n₀)) ≤ δ := by
  rw [tvDist_uniformSome, card_langTraces]
  exact final_uniform_realK hn hreach hω hI hne hδ0 hδ1

/-! ## The branch `⊥`: the total output law of `Sample` -/

omit [Finite α] [Finite Q] in
/-- The language slice is nonempty iff some final state of level `n₀` is reachable. -/
theorem langTraces_nonempty_iff (A : LNFA α Q) (I : Indep α) (F : Set Q) (n₀ : ℕ) :
    (A.langTraces I F n₀).Nonempty ↔ ∃ f ∈ F, A.level f = n₀ ∧ ∃ w, A.Reach f w := by
  constructor
  · rintro ⟨t, f, hfF, hfn, w, hw, -⟩
    exact ⟨f, hfF, hfn, w, hw⟩
  · rintro ⟨f, hfF, hfn, w, hw⟩
    exact ⟨Trace.mk I w, f, hfF, hfn, mk_mem_traces hw⟩

open Classical in
/-- **The total output law of `Sample(A, n₀, δ)`**, with the constant `Alg4.Kw` of
`FinalTheorem.lean`: `⊥` if no final state of level `n₀` is reachable (the language slice is
empty), and the law `finalLaw` of steps 2–4 otherwise. -/
def totalSampleLaw (A : LNFA α Q) (I : Indep α) (F : Set Q) (n₀ ω : ℕ) (δ : ℝ) :
    Measure (Option (A.langTraces I F n₀)) :=
  if hne : (A.langTraces I F n₀).Nonempty then A.finalLaw I F n₀ ω δ hne
  else Measure.dirac none

open Classical in
/-- **The total output law of `Sample(A, n₀, δ)` with the constant `K` of the paper**: `⊥` if
no final state of level `n₀` is reachable, and the law `finalLawR` of steps 2–4 otherwise. -/
def totalSampleLawR (A : LNFA α Q) (I : Indep α) (F : Set Q) (n₀ ω : ℕ) (δ : ℝ) :
    Measure (Option (A.langTraces I F n₀)) :=
  if hne : (A.langTraces I F n₀).Nonempty then A.finalLawR I F n₀ ω δ hne
  else Measure.dirac none

theorem totalSampleLaw_of_nonempty (hne : (A.langTraces I F n₀).Nonempty) (ω : ℕ) (δ : ℝ) :
    A.totalSampleLaw I F n₀ ω δ = A.finalLaw I F n₀ ω δ hne := by
  unfold totalSampleLaw
  rw [dite_eq_left hne]

/-- **Empty slice: the output is `⊥`.** -/
theorem totalSampleLaw_of_empty (hempty : ¬ (A.langTraces I F n₀).Nonempty) (ω : ℕ) (δ : ℝ) :
    A.totalSampleLaw I F n₀ ω δ = Measure.dirac none := by
  unfold totalSampleLaw
  rw [dite_eq_right hempty]

theorem totalSampleLawR_of_nonempty (hne : (A.langTraces I F n₀).Nonempty) (ω : ℕ) (δ : ℝ) :
    A.totalSampleLawR I F n₀ ω δ = A.finalLawR I F n₀ ω δ hne := by
  unfold totalSampleLawR
  rw [dite_eq_left hne]

/-- **Empty slice: the output is `⊥`.** -/
theorem totalSampleLawR_of_empty (hempty : ¬ (A.langTraces I F n₀).Nonempty) (ω : ℕ) (δ : ℝ) :
    A.totalSampleLawR I F n₀ ω δ = Measure.dirac none := by
  unfold totalSampleLawR
  rw [dite_eq_right hempty]

/-- Empty slice: `Sample` returns `⊥` with probability `1`. -/
theorem totalSampleLaw_empty_real_none (hempty : ¬ (A.langTraces I F n₀).Nonempty) (ω : ℕ)
    (δ : ℝ) : (A.totalSampleLaw I F n₀ ω δ).real {none} = 1 := by
  rw [totalSampleLaw_of_empty hempty, measureReal_def,
    Measure.dirac_apply' _ MeasurableSet.of_discrete,
    Set.indicator_of_mem (Set.mem_singleton _)]
  rfl

/-- Empty slice: `Sample` (with the constant of the paper) returns `⊥` with probability
`1`. -/
theorem totalSampleLawR_empty_real_none (hempty : ¬ (A.langTraces I F n₀).Nonempty) (ω : ℕ)
    (δ : ℝ) : (A.totalSampleLawR I F n₀ ω δ).real {none} = 1 := by
  rw [totalSampleLawR_of_empty hempty, measureReal_def,
    Measure.dirac_apply' _ MeasurableSet.of_discrete,
    Set.indicator_of_mem (Set.mem_singleton _)]
  rfl

/-- The total output law of `Sample` is a probability measure. -/
theorem totalSampleLaw_prob (A : LNFA α Q) (I : Indep α) (F : Set Q) (n₀ ω : ℕ) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) : IsProbabilityMeasure (A.totalSampleLaw I F n₀ ω δ) := by
  by_cases hne : (A.langTraces I F n₀).Nonempty
  · rw [totalSampleLaw_of_nonempty hne]
    exact finalLaw_prob hne ω hδ0 hδ1
  · rw [totalSampleLaw_of_empty hne]
    infer_instance

/-- The total output law of `Sample` with the constant of the paper is a probability
measure. -/
theorem totalSampleLawR_prob (A : LNFA α Q) (I : Indep α) (F : Set Q) (n₀ ω : ℕ) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) : IsProbabilityMeasure (A.totalSampleLawR I F n₀ ω δ) := by
  by_cases hne : (A.langTraces I F n₀).Nonempty
  · rw [totalSampleLawR_of_nonempty hne]
    exact finalLawR_prob hne ω hδ0 hδ1
  · rw [totalSampleLawR_of_empty hne]
    infer_instance

/-- **Theorem `thm:e2e` for the total law, nonempty slice** (constant `Alg4.Kw`): the output
of `Sample` is within total variation distance `δ` of the uniform law on the traces of the
language slice. -/
theorem totalSample_uniform_tv (hn : ∀ q, A.level q ≤ n₀) (hreach : ∀ q, ∃ w, A.Reach q w)
    {ω : ℕ} (hω : 1 ≤ ω) (hI : I.WidthLE ω) (hne : (A.langTraces I F n₀).Nonempty) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    tvDist (A.totalSampleLaw I F n₀ ω δ) (uniformSome (A.langTraces I F n₀)) ≤ δ := by
  rw [totalSampleLaw_of_nonempty hne]
  exact final_uniform_tv hn hreach hω hI hne hδ0 hδ1

/-- **Theorem `thm:e2e` for the total law, nonempty slice, with the constant `K` of the
paper.** -/
theorem totalSampleR_uniform_tv (hn : ∀ q, A.level q ≤ n₀) (hreach : ∀ q, ∃ w, A.Reach q w)
    {ω : ℕ} (hω : 1 ≤ ω) (hI : I.WidthLE ω) (hne : (A.langTraces I F n₀).Nonempty) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    tvDist (A.totalSampleLawR I F n₀ ω δ) (uniformSome (A.langTraces I F n₀)) ≤ δ := by
  rw [totalSampleLawR_of_nonempty hne]
  exact final_uniform_tv_realK hn hreach hω hI hne hδ0 hδ1

end Final

end LNFA

/-! ## An NFA and a length -/

section NFASample

open LNFA

variable {α S : Type*} [Finite α] [Finite S] (N : NFA α S) (I : Indep α)

/-- **The output law of `Sample(N, n₀, δ)` for an NFA**, with the constant `K` of the paper and
the branch `⊥`: unroll `N` to length `n₀`; return `⊥` if no word of length `n₀` is accepted;
otherwise run steps 2–4 of Algorithm 4. -/
def nfaSampleLaw (n₀ ω : ℕ) (δ : ℝ) :
    Measure (Option ((N.unroll n₀).langTraces I (N.ufinal n₀) n₀)) :=
  (N.unroll n₀).totalSampleLawR I (N.ufinal n₀) n₀ ω δ

/-- **Theorem `thm:e2e` for an NFA, total law, nonempty slice.**  If some word of length `n₀`
is accepted, the output of `Sample` is within total variation distance `δ` of the uniform law
on the traces of the accepted words of length `n₀`. -/
theorem nfa_sample_uniform_tv (n₀ : ℕ) {ω : ℕ} (hω : 1 ≤ ω) (hI : I.WidthLE ω)
    (hacc : ∃ w : List α, w.length = n₀ ∧ N.Accepts w) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    tvDist (nfaSampleLaw N I n₀ ω δ)
      (uniformSome ((N.unroll n₀).langTraces I (N.ufinal n₀) n₀)) ≤ δ :=
  totalSampleR_uniform_tv (NFA.unroll_level_le n₀) (NFA.unroll_reachable n₀) hω hI
    ((nfa_slice_nonempty_iff N I n₀).2 hacc) hδ0 hδ1

/-- **Empty slice.**  If no word of length `n₀` is accepted, `Sample` returns `⊥`. -/
theorem nfa_sample_empty (n₀ ω : ℕ) (δ : ℝ)
    (hacc : ¬ ∃ w : List α, w.length = n₀ ∧ N.Accepts w) :
    nfaSampleLaw N I n₀ ω δ = Measure.dirac none :=
  totalSampleLawR_of_empty (fun hne => hacc ((nfa_slice_nonempty_iff N I n₀).1 hne)) ω δ

end NFASample

end CountingToSampling

/-! ## Axiom audit -/

#print axioms CountingToSampling.LNFA.Alg4.Kw_le_Kreal
#print axioms CountingToSampling.LNFA.Alg4.floor_Kreal
#print axioms CountingToSampling.LNFA.Alg4.MhatR_natCast
#print axioms CountingToSampling.LNFA.Alg4.RhatR_natCast
#print axioms CountingToSampling.LNFA.adaptive_pipeline_uniform_realK
#print axioms CountingToSampling.LNFA.adaptive_pipeline_uniform_factBoundR
#print axioms CountingToSampling.LNFA.finalLawR_prob
#print axioms CountingToSampling.LNFA.final_uniform_realK
#print axioms CountingToSampling.LNFA.final_uniform_tv_realK
#print axioms CountingToSampling.LNFA.langTraces_nonempty_iff
#print axioms CountingToSampling.LNFA.totalSampleLaw_of_empty
#print axioms CountingToSampling.LNFA.totalSampleLawR_of_empty
#print axioms CountingToSampling.LNFA.totalSampleLaw_empty_real_none
#print axioms CountingToSampling.LNFA.totalSampleLawR_empty_real_none
#print axioms CountingToSampling.LNFA.totalSampleLaw_prob
#print axioms CountingToSampling.LNFA.totalSampleLawR_prob
#print axioms CountingToSampling.LNFA.totalSample_uniform_tv
#print axioms CountingToSampling.LNFA.totalSampleR_uniform_tv
#print axioms CountingToSampling.nfa_sample_uniform_tv
#print axioms CountingToSampling.nfa_sample_empty
