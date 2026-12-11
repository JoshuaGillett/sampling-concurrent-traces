import CountingToSampling.Alg4RealK
import CountingToSampling.FprasCost
import CountingToSampling.FreshPipeline

/-!
# Algorithm 4 with the real constant `K`: cost, reuse, and all features in one statement

`Alg4RealK.lean` proves the guarantee `≤ δ` for the parameters computed from the real number
`K = min(ω n^ω, (n/ω+1)^(ω-1))` of the paper.  This file adds the statements about the number
of queries and about `k` samples for these parameters, and one statement that combines step 1,
the real `K`, fresh coins and counter runs that stop.

* `realK_queries_le`: at most `κ b + 4 r |T|` queries on every sample point, with the adaptive
  `r` of the weights.
* **`preprocessing_queries_le_realK`**: `κ b ≤ 211680 · K n² |T| ln|Q| ln(1/δ)` for a real
  `K ≥ 1`, `n ≥ 1`, `|Q| ≥ 2`, `0 < δ ≤ 1/2`.
* **`sampling_queries_le_realK`**: `4 r |T| ≤ 1072 · K n |T| ln²(1/δ)` for every weight vector.
* **`adaptive_reuse_uniform_realK`**: `k` samples from one preprocessing are within
  `δ/4 + k · 3δ/4` of `k` independent uniform samples (joint law).
* `freshFinalLawR`, `freshFinalLawR_eq`, **`freshFinalR_uniform_tv`**: Theorem `thm:e2e` for
  Algorithm 4 on a language slice with the end marker and pruning, the real `K`, a fresh coin
  at each successful test, and counter runs that stop; `exists_orders`: the orders of the pairs
  that the statement takes as parameters exist.

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open MeasureTheory ProbabilityTheory Finset

noncomputable section

namespace CountingToSampling.LNFA

section Cost

variable {α Q : Type*} [Finite α] [Finite Q] {A : LNFA α Q}

/-- (a) `κ b + 4 r |T|` for the parameters computed from a real `K`. -/
theorem realK_queries_le (K : ℝ) (n : ℕ) (δ : ℝ) (s : Fin (Alg4.κ δ) → CState A) (I : Indep α)
    (qF : Q)
    (x : Fin (Alg4.RhatR K n δ qF (medW fun i => budgetOut (Alg4.bR A K n) (s i)))
      → A.Tape n × Fin (Alg4.MhatR K n δ qF (medW fun i => budgetOut (Alg4.bR A K n) (s i)))) :
    preQueries (Alg4.bR A K n) s
        + (A.budgetSampleQueries I n qF
            (Alg4.MhatR K n δ qF (medW fun i => budgetOut (Alg4.bR A K n) (s i)))
            (4 * Alg4.RhatR K n δ qF (medW fun i => budgetOut (Alg4.bR A K n) (s i))
              * Fintype.card A.Trans) x : ℝ)
      ≤ Alg4.κ δ * Alg4.bR A K n
        + 4 * Alg4.RhatR K n δ qF (medW fun i => budgetOut (Alg4.bR A K n) (s i))
          * Fintype.card A.Trans :=
  adaptive_pipeline_queries_le (Alg4.bR A K n) s I n qF (Alg4.MhatR K n δ qF)
    (Alg4.RhatR K n δ qF) x

omit [Finite α] [Finite Q] in
/-- `β = ⌈48 K n⌉ ≤ 49 K n` for a real `K ≥ 1` and `n ≥ 1`. -/
lemma βR_le {K : ℝ} (hK : 1 ≤ K) {n : ℕ} (hn : 1 ≤ n) : (Alg4.βR K n : ℝ) ≤ 49 * K * n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hKn : (1 : ℝ) ≤ K * n := by nlinarith
  have h0 : 0 ≤ 48 * K * n := by nlinarith
  have hc := (Nat.ceil_lt_add_one h0).le
  unfold Alg4.βR
  nlinarith

/-- (b) `κ b = O(K n² |T| log|Q| log(1/δ))` for the real `K`. -/
theorem preprocessing_queries_le_realK (A : LNFA α Q) {K : ℝ} (hK : 1 ≤ K) {n : ℕ} (hn : 1 ≤ n)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (hQ : 2 ≤ Nat.card Q) :
    (Alg4.κ δ : ℝ) * Alg4.bR A K n
      ≤ 211680 * K * n ^ 2 * Fintype.card A.Trans * Real.log (Nat.card Q)
        * Real.log (1 / δ) := by
  have hκ := Alg4.κ_le hδ0 hδ
  have hγ := Alg4.γ_le (Q := Q) hQ
  have hL := two_thirds_le_log_inv hδ0 hδ
  have hβ := βR_le hK hn
  have hK0 : (0 : ℝ) ≤ K := by linarith
  have hQ' : (2 : ℝ) ≤ Nat.card Q := by exact_mod_cast hQ
  have hlogQ0 : 0 ≤ Real.log (Nat.card Q : ℝ) := Real.log_nonneg (by linarith)
  have hprod : (Alg4.βR K n : ℝ) * (Alg4.γ Q : ℝ)
      ≤ 49 * K * n * (12 * Real.log (Nat.card Q)) :=
    mul_le_mul hβ hγ (Nat.cast_nonneg _) (by positivity)
  have hc : (0 : ℝ) ≤ 16 * n * Fintype.card A.Trans := by positivity
  have hb : Alg4.bR A K n
      ≤ 49 * K * n * (12 * Real.log (Nat.card Q)) * (16 * n * Fintype.card A.Trans) := by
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
          * (49 * K * n * (12 * Real.log (Nat.card Q)) * (16 * n * Fintype.card A.Trans)) :=
        mul_le_mul hκ hb hb0 (by linarith)
    _ = 211680 * K * n ^ 2 * Fintype.card A.Trans * Real.log (Nat.card Q)
          * Real.log (1 / δ) := by ring

omit [Finite α] [Finite Q] in
/-- `M = ⌈2 B̄ ln(4/η)⌉ ≤ (103/2) K n ln(1/δ)` for a real `K ≥ 1`. -/
lemma MhatR_le {K : ℝ} (hK : 1 ≤ K) {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 / 2) (qF : Q) (W : ValidW A) :
    (Alg4.MhatR K n δ qF W : ℝ) ≤ 103 / 2 * K * n * Real.log (1 / δ) := by
  have hL := two_thirds_le_log_inv hδ0 hδ
  have h16 := log_sixteen_div_le hδ0 hδ
  have hℓ0 : 0 ≤ Real.log (4 / (δ / 4)) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hK0 : (0 : ℝ) ≤ K := by linarith
  have hP : (1 : ℝ) ≤ K * n := by nlinarith
  have hBle : Alg4.BhatR K n (W.h qF) ≤ 2 + 3 * K * n := by
    unfold Alg4.BhatR
    have hmin : min (n : ℝ) (Real.log (W.h qF)) ≤ n := min_le_left _ _
    nlinarith [mul_le_mul_of_nonneg_left hmin hK0]
  have hB : (0 : ℝ) ≤ 2 * (2 + 3 * K * n) := by nlinarith
  have hup : 2 * Alg4.BhatR K n (W.h qF) * Real.log (4 / (δ / 4))
      ≤ 2 * (2 + 3 * K * n) * Real.log (4 / (δ / 4)) :=
    mul_le_mul_of_nonneg_right (by linarith) hℓ0
  have h0 : 0 ≤ 2 * (2 + 3 * K * n) * Real.log (4 / (δ / 4)) := mul_nonneg hB hℓ0
  have hc := (Nat.ceil_lt_add_one h0).le
  have hmono : (Alg4.MhatR K n δ qF W : ℝ)
      ≤ (⌈2 * (2 + 3 * K * n) * Real.log (4 / (δ / 4))⌉₊ : ℕ) := by
    unfold Alg4.MhatR
    exact_mod_cast Nat.ceil_le_ceil hup
  have hA := mul_le_mul_of_nonneg_left h16 hB
  have hPL : 1 * Real.log (1 / δ) ≤ K * n * Real.log (1 / δ) :=
    mul_le_mul_of_nonneg_right hP (by linarith)
  nlinarith

omit [Finite α] [Finite Q] in
/-- `r = ⌈3M / (2 (1 - η)) ln(4/δ)⌉ ≤ 268 K n ln²(1/δ)` for a real `K ≥ 1`. -/
lemma RhatR_le {K : ℝ} (hK : 1 ≤ K) {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 / 2) (qF : Q) (W : ValidW A) :
    (Alg4.RhatR K n δ qF W : ℝ) ≤ 268 * K * n * Real.log (1 / δ) ^ 2 := by
  have hL := two_thirds_le_log_inv hδ0 hδ
  have hL0 : 0 ≤ Real.log (1 / δ) := by linarith
  have h4 := log_four_div_le hδ0 hδ
  have hℓ0 : 0 ≤ Real.log (4 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hP : (1 : ℝ) ≤ K * n := by nlinarith
  have hM := MhatR_le (A := A) hK hn hδ0 hδ qF W
  have hM0 : (0 : ℝ) ≤ Alg4.MhatR K n δ qF W := Nat.cast_nonneg _
  have hden : 0 < 2 * (1 - δ / 4) := by linarith
  have h1 : 3 * (Alg4.MhatR K n δ qF W : ℝ) / (2 * (1 - δ / 4))
      ≤ 12 / 7 * Alg4.MhatR K n δ qF W := by
    rw [div_le_iff₀ hden]
    nlinarith [mul_le_mul_of_nonneg_left (show (7 : ℝ) / 8 ≤ 1 - δ / 4 by linarith) hM0]
  have h10 : 0 ≤ 3 * (Alg4.MhatR K n δ qF W : ℝ) / (2 * (1 - δ / 4)) := by positivity
  have h2 : 3 * (Alg4.MhatR K n δ qF W : ℝ) / (2 * (1 - δ / 4)) * Real.log (4 / δ)
      ≤ 12 / 7 * Alg4.MhatR K n δ qF W * (3 * Real.log (1 / δ)) :=
    mul_le_mul h1 h4 hℓ0 (by positivity)
  have h3 : (Alg4.MhatR K n δ qF W : ℝ) * Real.log (1 / δ)
      ≤ 103 / 2 * K * n * Real.log (1 / δ) * Real.log (1 / δ) :=
    mul_le_mul_of_nonneg_right hM hL0
  have h5 : (2 / 3 : ℝ) * (2 / 3) ≤ Real.log (1 / δ) * Real.log (1 / δ) :=
    mul_le_mul hL hL (by norm_num) hL0
  have h6 : 1 * (Real.log (1 / δ) * Real.log (1 / δ))
      ≤ K * n * (Real.log (1 / δ) * Real.log (1 / δ)) :=
    mul_le_mul_of_nonneg_right hP (mul_nonneg hL0 hL0)
  have hc := (Nat.ceil_lt_add_one (mul_nonneg h10 hℓ0)).le
  unfold Alg4.RhatR
  nlinarith

/-- (c) `4 r |T| = O(n K |T| log²(1/δ))` for the real `K` and the adaptive `r`. -/
theorem sampling_queries_le_realK (A : LNFA α Q) {K : ℝ} (hK : 1 ≤ K) {n : ℕ} (hn : 1 ≤ n)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (qF : Q) (W : ValidW A) :
    4 * (Alg4.RhatR K n δ qF W : ℝ) * Fintype.card A.Trans
      ≤ 1072 * K * n * Fintype.card A.Trans * Real.log (1 / δ) ^ 2 := by
  have hR := RhatR_le (A := A) hK hn hδ0 hδ qF W
  have hT : (0 : ℝ) ≤ Fintype.card A.Trans := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right hR hT]

end Cost

section Reuse

variable {α Q : Type*} [Finite α] [Finite Q] {A : LNFA α Q} {I : Indep α}

theorem adaptive_reuse_uniform_realK {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {K₀ : ℕ}
    (hK₀ : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K₀ j t) {K : ℝ}
    (hK : (K₀ : ℝ) ≤ K) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {qF : Q}
    (hco : ∀ q, ∃ v, A.Path q v qF) (k : ℕ) :
    CountingToSampling.tvDist
        (A.reuseLaw I n (Alg4.γ Q) (Alg4.βR K n) (Alg4.bR A K n) (Alg4.κ δ) qF
          (Alg4.MhatR K n δ qF) (Alg4.RhatR K n δ qF) k)
        (Measure.pi fun _ : Fin k => uniformSome (CanWord A I qF))
      ≤ δ / 4 + k * (3 * δ / 4) := by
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
  exact adaptive_reuse_uniform hn hreach hK₀ hδ0 hδ1 hβ (Nat.le_ceil _) le_rfl
    (Nat.le_ceil _) hco hM (fun W => Nat.le_ceil _) k

end Reuse

section Fresh

variable {α Q : Type*} [Finite α] [Finite Q] {A : LNFA α Q} {I : Indep α} {F : Set Q} {n₀ : ℕ}

/-- Algorithm 4 on the language slice with the real constant `K` of the paper, fresh coins in
every generation run and counter runs that stop (at the granularity of rounds). -/
def freshFinalLawR (A : LNFA α Q) (I : Indep α) (F : Set Q) (n₀ ω : ℕ) (δ : ℝ)
    (hne : (A.langTraces I F n₀).Nonempty)
    (cpairs : ℕ → List ((A.finalAut F n₀ hne).Trans × WordsLE (Option α) (n₀ + 1)))
    (spairs : List ((A.finalAut F n₀ hne).Trans × WordsLE (Option α) (n₀ + 1))) :
    Measure (Option (A.langTraces I F n₀)) :=
  ((A.finalAut F n₀ hne).freshPipelineLaw I.withMarker (n₀ + 1) cpairs spairs
      (Alg4.γ ((A.withMarker F n₀).CoState none))
      (Alg4.βR (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1))
      (Alg4.bR (A.finalAut F n₀ hne) (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1)) (Alg4.κ δ)
      (finalState A F n₀)
      (Alg4.MhatR (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1) δ (finalState A F n₀))
      (Alg4.RhatR (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1) δ (finalState A F n₀))).map
    (Option.map (finalDecode hne))

theorem freshFinalLawR_eq (hn : ∀ q, A.level q ≤ n₀) {ω : ℕ}
    (hne : (A.langTraces I F n₀).Nonempty) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {cpairs : ℕ → List ((A.finalAut F n₀ hne).Trans × WordsLE (Option α) (n₀ + 1))}
    {spairs : List ((A.finalAut F n₀ hne).Trans × WordsLE (Option α) (n₀ + 1))}
    (hc : ∀ i, (A.finalAut F n₀ hne).LevelOrderedUpTo i (cpairs i))
    (hs : (A.finalAut F n₀ hne).LevelOrdered spairs) :
    freshFinalLawR A I F n₀ ω δ hne cpairs spairs = A.finalLawR I F n₀ ω δ hne := by
  have hb : 0 ≤ Alg4.bR (A.finalAut F n₀ hne) (Alg4.Kreal ω (n₀ + 1)) (n₀ + 1) := by
    have hK := Alg4.Kreal_nonneg ω (n₀ + 1)
    unfold Alg4.bR
    positivity
  obtain ⟨v, hv⟩ := finalAut_co hne (A.finalAut F n₀ hne).init
  unfold freshFinalLawR finalLawR
  rw [freshPipelineLaw_eq (finalAut_level_le hn hne) hc hs _ _ hb _ _
    (fun W => Alg4.MhatR_pos (Alg4.Kreal_nonneg ω (n₀ + 1)) (n₀ + 1) hδ0 hδ1
      (W.one_le_of_path hv))]

/-- **Theorem `thm:e2e` for Algorithm 4 with step 1, the real `K`, fresh coins and stopped
counter runs.** -/
theorem freshFinalR_uniform_tv (hn : ∀ q, A.level q ≤ n₀) (hreach : ∀ q, ∃ w, A.Reach q w)
    {ω : ℕ} (hω : 1 ≤ ω) (hI : I.WidthLE ω) (hne : (A.langTraces I F n₀).Nonempty) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {cpairs : ℕ → List ((A.finalAut F n₀ hne).Trans × WordsLE (Option α) (n₀ + 1))}
    {spairs : List ((A.finalAut F n₀ hne).Trans × WordsLE (Option α) (n₀ + 1))}
    (hc : ∀ i, (A.finalAut F n₀ hne).LevelOrderedUpTo i (cpairs i))
    (hs : (A.finalAut F n₀ hne).LevelOrdered spairs) :
    CountingToSampling.tvDist (freshFinalLawR A I F n₀ ω δ hne cpairs spairs)
      (uniformSome (A.langTraces I F n₀)) ≤ δ := by
  rw [freshFinalLawR_eq hn hne hδ0 hδ1 hc hs]
  exact final_uniform_tv_realK hn hreach hω hI hne hδ0 hδ1

/-- The orders of the pairs exist, so the statement is not vacuous. -/
theorem exists_orders (hne : (A.langTraces I F n₀).Nonempty) :
    (∃ cpairs : ℕ → List ((A.finalAut F n₀ hne).Trans × WordsLE (Option α) (n₀ + 1)),
        ∀ i, (A.finalAut F n₀ hne).LevelOrderedUpTo i (cpairs i))
      ∧ ∃ spairs : List ((A.finalAut F n₀ hne).Trans × WordsLE (Option α) (n₀ + 1)),
        (A.finalAut F n₀ hne).LevelOrdered spairs :=
  ⟨(A.finalAut F n₀ hne).exists_levelOrderedUpTo_family (n₀ + 1),
    (A.finalAut F n₀ hne).exists_levelOrdered (n₀ + 1)⟩

end Fresh

end CountingToSampling.LNFA

#print axioms CountingToSampling.LNFA.realK_queries_le
#print axioms CountingToSampling.LNFA.preprocessing_queries_le_realK
#print axioms CountingToSampling.LNFA.sampling_queries_le_realK
#print axioms CountingToSampling.LNFA.adaptive_reuse_uniform_realK
#print axioms CountingToSampling.LNFA.freshFinalLawR_eq
#print axioms CountingToSampling.LNFA.freshFinalR_uniform_tv
#print axioms CountingToSampling.LNFA.exists_orders
