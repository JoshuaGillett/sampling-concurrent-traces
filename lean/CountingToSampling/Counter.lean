import CountingToSampling.Percolation
import CountingToSampling.Median

/-!
# The count estimator: exact mean, variance, and median of means

Notation: `T : WTree N`, `P = T.coins`, `S : Finset N` a set of nodes of common weight `hq`,
`X ω = T.count S ω` the number of retained nodes of `S`, `μ = |S| · w(root) / hq` and
`B = T.bound S hq Λ L = μ + Λ L`.

* `WTree.integral_count`: `E[X] = μ` (exact mean).
* `WTree.moment_succ_bound`: `E[X^(k+1)] ≤ μ · k! · B^k`; `WTree.integral_count_sq_le`:
  `E[X^2] ≤ μ · B`.
* `WTree.variance_count_le`: `Var[X] ≤ μ · Λ L`.
* `WTree.setIntegral_count_retained`: the exact conditional mean
  `E[X ; τ retained] = Pr[τ retained] · attMass S (path τ) / hq`.
* `WTree.batchMean`: the mean of `β` runs; `WTree.integral_batchMean`,
  `WTree.variance_batchMean`: its mean is `μ` and its variance is `Var[X] / β` under the product
  measure; `WTree.batchMean_chebyshev`: Chebyshev's inequality for one batch.
* `WTree.batch_bad_le`, `WTree.majority_batches_fail`: one batch is bad with probability at most
  `1/8` as soon as `8 Λ L ≤ β ε² μ`, hence at most half of `γ` independent batches are good with
  probability at most `(√(7/16))^γ`.
* `WTree.median_of_means_accurate`: every median of the `γ` independent batch means is within
  relative error `ε` of `μ`, except with probability `(√(7/16))^γ`.
* `WTree.median_of_means_count_of_notMem`, `WTree.median_of_means_count_fail`,
  `WTree.median_of_means_count`: the same in terms of the estimate `hq · m` of `|S| · w(root)`.

The `γ` independent batches of `β` independent runs are modelled by the iterated product measure
`Measure.pi fun _ : Fin γ => Measure.pi fun _ : Fin β => T.coins`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

noncomputable section

namespace CountingToSampling

namespace WTree

variable {N : Type*} [Fintype N] (T : WTree N)

/-! ## Mean, second moment and variance of one run -/

/-- **Exact mean.** The expected number of retained nodes of a set `S` of nodes of common weight
`hq` is `|S| · w(root) / hq`. -/
theorem integral_count {S : Finset N} {hq : ℝ} (hw : ∀ x ∈ S, T.w x = hq) :
    ∫ ω, (T.count S ω : ℝ) ∂T.coins = (S.card : ℝ) * T.w T.root / hq := by
  classical
  simp_rw [T.count_eq_sum]
  rw [integral_finsetSum _ (fun x _ => Integrable.of_finite)]
  have hterm : ∀ x ∈ S, ∫ ω, (if T.Retained ω x then (1 : ℝ) else 0) ∂T.coins
      = T.w T.root / hq := by
    intro x hx
    have hind : (fun ω : N → Bool => if T.Retained ω x then (1 : ℝ) else 0)
        = Set.indicator {ω | T.Retained ω x} (fun _ => (1 : ℝ)) := by
      funext ω
      by_cases hω : T.Retained ω x
      · rw [Set.indicator_of_mem (by exact hω)]; simp [hω]
      · rw [Set.indicator_of_notMem (by exact hω)]; simp [hω]
    rw [hind, integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, mul_one,
      T.coins_retained, hw x hx]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_div_assoc]

/-- **Sharper unconditional moments.** `E[X^(k+1)] ≤ μ · k! · B^k`, where `μ = E[X]`. -/
theorem moment_succ_bound {S : Finset N} {hq Λ L : ℝ} (h : T.Spread S hq Λ L) (k : ℕ) :
    ∫ ω, (T.count S ω : ℝ) ^ (k + 1) ∂T.coins
      ≤ (S.card : ℝ) * T.w T.root / hq * (k.factorial : ℝ) * T.bound S hq Λ L ^ k := by
  classical
  have hE : T.E (T.path T.root) = Set.univ := by
    ext ω
    simp only [E, T.path_root, Finset.mem_singleton, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    intro y hy hne
    exact absurd hy hne
  have hint := T.integral_count_pow h.weight (k + 1) (T.ancClosed_path T.root)
  rw [hE, setIntegral_univ, probReal_univ, one_mul, T.Mom_succ] at hint
  rw [hint]
  have hterm : ∀ x ∈ S,
      T.w (T.att (T.path T.root) x) / hq * T.Mom S hq k (T.path T.root ∪ T.path x)
        ≤ T.w T.root / hq * ((k.factorial : ℝ) * T.bound S hq Λ L ^ k) := by
    intro x _
    have hsub : T.path T.root ∪ T.path x = T.path x := by
      rw [T.path_root]
      exact Finset.union_eq_right.2
        (Finset.singleton_subset_iff.2 (T.ancClosed_path x).root_mem)
    have hM := h.Mom_le k (T.ancClosed_path x) h.bound_nonneg (h.attMass_path_le x)
    rw [prod_fact] at hM
    rw [hsub, T.att_path_root]
    exact mul_le_mul_of_nonneg_left hM (div_nonneg (T.w_pos _).le h.hq_pos.le)
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

/-- **Second moment.** `E[X^2] ≤ μ · B`. -/
theorem integral_count_sq_le {S : Finset N} {hq Λ L : ℝ} (h : T.Spread S hq Λ L) :
    ∫ ω, (T.count S ω : ℝ) ^ 2 ∂T.coins
      ≤ (S.card : ℝ) * T.w T.root / hq * T.bound S hq Λ L := by
  have h1 := T.moment_succ_bound h 1
  simpa using h1

/-- **Variance.** `Var[X] ≤ μ · Λ L`. -/
theorem variance_count_le {S : Finset N} {hq Λ L : ℝ} (h : T.Spread S hq Λ L) :
    variance (fun ω => (T.count S ω : ℝ)) T.coins
      ≤ (S.card : ℝ) * T.w T.root / hq * (Λ * L) := by
  have h2 := T.integral_count_sq_le h
  have h1 := T.integral_count h.weight
  rw [variance_eq_sub MemLp.of_discrete]
  simp only [Pi.pow_apply]
  rw [h1]
  unfold bound at h2
  nlinarith [h2]

/-- **Exact conditional mean.** On the event that `τ` is retained, the expected number of retained
nodes of `S` is the attachment mass of the root path of `τ`, divided by `hq`. -/
theorem setIntegral_count_retained {S : Finset N} {hq : ℝ} (hw : ∀ x ∈ S, T.w x = hq) (τ : N) :
    ∫ ω in {ω | T.Retained ω τ}, (T.count S ω : ℝ) ∂T.coins
      = T.coins.real {ω | T.Retained ω τ} * (T.attMass S (T.path τ) / hq) := by
  classical
  have hint := T.integral_count_pow hw 1 (T.ancClosed_path τ)
  simp only [pow_one, T.Mom_succ, T.Mom_zero, mul_one] at hint
  rw [T.retained_eq, hint, ← Finset.sum_div]
  rfl

/-! ## The mean of a batch of independent runs -/

/-- The mean of the counts of the `β` runs of a batch. -/
def batchMean (S : Finset N) (β : ℕ) (ω₀ : Fin β → (N → Bool)) : ℝ :=
  (∑ j, (T.count S (ω₀ j) : ℝ)) / β

/-- The batch mean of `β ≥ 1` independent runs has the same expectation as one run. -/
theorem integral_batchMean {S : Finset N} {hq : ℝ} (hw : ∀ x ∈ S, T.w x = hq) {β : ℕ}
    (hβ : 1 ≤ β) :
    ∫ ω₀, T.batchMean S β ω₀ ∂(Measure.pi fun _ : Fin β => T.coins)
      = (S.card : ℝ) * T.w T.root / hq := by
  have hβ0 : (β : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hj : ∀ j : Fin β,
      ∫ ω₀ : Fin β → (N → Bool), (T.count S (ω₀ j) : ℝ) ∂(Measure.pi fun _ : Fin β => T.coins)
        = (S.card : ℝ) * T.w T.root / hq := by
    intro j
    rw [integral_comp_eval (μ := fun _ : Fin β => T.coins) (i := j)
      (f := fun ω : N → Bool => (T.count S ω : ℝ)) AEStronglyMeasurable.of_discrete,
      T.integral_count hw]
  unfold batchMean
  rw [integral_div, integral_finsetSum _ (fun j _ => Integrable.of_finite),
    Finset.sum_congr rfl (fun j _ => hj j), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ hβ0

/-- The variance of the batch mean of `β` independent runs is the variance of one run divided
by `β`. -/
theorem variance_batchMean (S : Finset N) (β : ℕ) :
    variance (T.batchMean S β) (Measure.pi fun _ : Fin β => T.coins)
      = variance (fun ω => (T.count S ω : ℝ)) T.coins / β := by
  have hfun : T.batchMean S β = fun ω₀ => (β : ℝ)⁻¹ *
      (∑ j : Fin β, fun ω : Fin β → (N → Bool) => (T.count S (ω j) : ℝ)) ω₀ := by
    funext ω₀
    simp only [batchMean, Finset.sum_apply]
    rw [div_eq_inv_mul]
  rw [hfun, variance_const_mul,
    variance_sum_pi (μ := fun _ : Fin β => T.coins)
      (X := fun _ (ω : N → Bool) => (T.count S ω : ℝ)) (fun _ => MemLp.of_discrete),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos β with rfl | hβ
  · simp
  · have hβ0 : (β : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hβ.ne'
    field_simp

/-- **Chebyshev's inequality for one batch.** -/
theorem batchMean_chebyshev {S : Finset N} {hq Λ L : ℝ} (h : T.Spread S hq Λ L) {β : ℕ}
    (hβ : 1 ≤ β) {t : ℝ} (ht : 0 < t) :
    (Measure.pi fun _ : Fin β => T.coins).real
        {ω₀ | t ≤ |T.batchMean S β ω₀ - (S.card : ℝ) * T.w T.root / hq|}
      ≤ (S.card : ℝ) * T.w T.root / hq * (Λ * L) / (β * t ^ 2) := by
  have hβ0 : (0 : ℝ) < β := Nat.cast_pos.2 (by omega)
  have hcheb := meas_ge_le_variance_div_sq (μ := Measure.pi fun _ : Fin β => T.coins)
    (X := T.batchMean S β) MemLp.of_discrete ht
  rw [T.integral_batchMean h.weight hβ, T.variance_batchMean] at hcheb
  have hV := T.variance_count_le h
  have hle : variance (fun ω => (T.count S ω : ℝ)) T.coins / β / t ^ 2
      ≤ (S.card : ℝ) * T.w T.root / hq * (Λ * L) / (β * t ^ 2) := by
    rw [div_div]
    exact div_le_div_of_nonneg_right hV (by positivity)
  rw [measureReal_def]
  exact (ENNReal.toReal_le_of_le_ofReal
    (div_nonneg (div_nonneg (variance_nonneg _ _) hβ0.le) (sq_nonneg t)) hcheb).trans hle

/-! ## Median of means -/

private lemma cheb_param {μ ε V β : ℝ} (hμ : 0 < μ) (hε : 0 < ε) (hβ : 0 < β)
    (h : 8 * V ≤ β * ε ^ 2 * μ) : μ * V / (β * (ε * μ) ^ 2) ≤ 1 / 8 := by
  rw [div_le_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left h hμ.le
  linarith

/-- One batch is bad (its mean is not within relative error `ε` of `μ`) with probability at most
`1/8`, as soon as `8 Λ L ≤ β ε² μ`. -/
theorem batch_bad_le {S : Finset N} {hq Λ L : ℝ} (h : T.Spread S hq Λ L) {ε : ℝ} {β : ℕ}
    (hε : 0 < ε) (hμ : 0 < (S.card : ℝ) * T.w T.root / hq) (hβ : 1 ≤ β)
    (hβε : 8 * (Λ * L) ≤ β * ε ^ 2 * ((S.card : ℝ) * T.w T.root / hq)) :
    (Measure.pi fun _ : Fin β => T.coins).real
        {ω₀ | |T.batchMean S β ω₀ - (S.card : ℝ) * T.w T.root / hq|
          ≤ ε * ((S.card : ℝ) * T.w T.root / hq)}ᶜ ≤ 1 / 8 := by
  have hβ0 : (0 : ℝ) < β := Nat.cast_pos.2 (by omega)
  have hsub : {ω₀ | |T.batchMean S β ω₀ - (S.card : ℝ) * T.w T.root / hq|
        ≤ ε * ((S.card : ℝ) * T.w T.root / hq)}ᶜ
      ⊆ {ω₀ | ε * ((S.card : ℝ) * T.w T.root / hq)
        ≤ |T.batchMean S β ω₀ - (S.card : ℝ) * T.w T.root / hq|} := by
    intro ω₀ hω₀
    have hω₀' : ¬ (|T.batchMean S β ω₀ - (S.card : ℝ) * T.w T.root / hq|
        ≤ ε * ((S.card : ℝ) * T.w T.root / hq)) := hω₀
    exact (not_le.1 hω₀').le
  exact (measureReal_mono hsub).trans
    ((T.batchMean_chebyshev h hβ (mul_pos hε hμ)).trans (cheb_param hμ hε hβ0 hβε))

open Classical in
/-- **Majority of the batches.** The probability that at most half of `γ` independent batches are
good is at most `(√(7/16))^γ`. -/
theorem majority_batches_fail {S : Finset N} {hq Λ L : ℝ} (h : T.Spread S hq Λ L) {ε : ℝ}
    {β : ℕ} (γ : ℕ) (hε : 0 < ε) (hμ : 0 < (S.card : ℝ) * T.w T.root / hq) (hβ : 1 ≤ β)
    (hβε : 8 * (Λ * L) ≤ β * ε ^ 2 * ((S.card : ℝ) * T.w T.root / hq)) :
    (Measure.pi fun _ : Fin γ => Measure.pi fun _ : Fin β => T.coins).real
        {ω | 2 * #{b | |T.batchMean S β (ω b) - (S.card : ℝ) * T.w T.root / hq|
          ≤ ε * ((S.card : ℝ) * T.w T.root / hq)} ≤ γ}
      ≤ Real.sqrt (7 / 16) ^ γ := by
  have hmaj := majority_fail (Measure.pi fun _ : Fin β => T.coins)
    (Good := {ω₀ | |T.batchMean S β ω₀ - (S.card : ℝ) * T.w T.root / hq|
      ≤ ε * ((S.card : ℝ) * T.w T.root / hq)})
    MeasurableSet.of_discrete (p := 1 / 8) (by norm_num) (by norm_num)
    (T.batch_bad_le h hε hμ hβ hβε) γ
  have hval : (4 : ℝ) * (1 / 8) * (1 - 1 / 8) = 7 / 16 := by norm_num
  rw [hval] at hmaj
  exact hmaj

/-- **Median of means.** Take `γ` independent batches of `β` independent runs each.  If
`8 Λ L ≤ β ε² μ`, then, except with probability `(√(7/16))^γ`, every median of the `γ` batch means
is within relative error `ε` of `μ = |S| · w(root) / hq`. -/
theorem median_of_means_accurate {S : Finset N} {hq Λ L : ℝ} (h : T.Spread S hq Λ L) {ε : ℝ}
    {β : ℕ} (γ : ℕ) (hε : 0 < ε) (hμ : 0 < (S.card : ℝ) * T.w T.root / hq) (hβ : 1 ≤ β)
    (hβε : 8 * (Λ * L) ≤ β * ε ^ 2 * ((S.card : ℝ) * T.w T.root / hq)) :
    (Measure.pi fun _ : Fin γ => Measure.pi fun _ : Fin β => T.coins).real
        {ω | ∃ m, IsMedian (fun b => T.batchMean S β (ω b)) m ∧
          ¬ (|m - (S.card : ℝ) * T.w T.root / hq| ≤ ε * ((S.card : ℝ) * T.w T.root / hq))}
      ≤ Real.sqrt (7 / 16) ^ γ := by
  classical
  refine le_trans (measureReal_mono ?_) (T.majority_batches_fail h γ hε hμ hβ hβε)
  rintro ω ⟨m, hm, hbad⟩
  by_contra hmaj
  change ¬ (2 * #{b | |T.batchMean S β (ω b) - (S.card : ℝ) * T.w T.root / hq|
    ≤ ε * ((S.card : ℝ) * T.w T.root / hq)} ≤ γ) at hmaj
  apply hbad
  have hsub : ({b | |T.batchMean S β (ω b) - (S.card : ℝ) * T.w T.root / hq|
        ≤ ε * ((S.card : ℝ) * T.w T.root / hq)} : Finset (Fin γ))
      ⊆ ({b | (S.card : ℝ) * T.w T.root / hq - ε * ((S.card : ℝ) * T.w T.root / hq)
            ≤ T.batchMean S β (ω b)
          ∧ T.batchMean S β (ω b)
            ≤ (S.card : ℝ) * T.w T.root / hq + ε * ((S.card : ℝ) * T.w T.root / hq)} :
          Finset (Fin γ)) := by
    intro b hb
    rw [mem_filter] at hb ⊢
    have := abs_le.1 hb.2
    exact ⟨hb.1, by linarith [this.1], by linarith [this.2]⟩
  have hcard := card_le_card hsub
  have hmed := median_mem_of_majority (f := fun b => T.batchMean S β (ω b))
    (lo := (S.card : ℝ) * T.w T.root / hq - ε * ((S.card : ℝ) * T.w T.root / hq))
    (hi := (S.card : ℝ) * T.w T.root / hq + ε * ((S.card : ℝ) * T.w T.root / hq))
    (by rw [Fintype.card_fin]; omega) hm
  rw [abs_le]
  exact ⟨by linarith [hmed.1], by linarith [hmed.2]⟩

/-! ## The estimate of `|S| · w(root)` -/

omit [Fintype N] in
/-- If `m` is within relative error `ε` of `μ = |S| · w(root) / hq`, then `hq · m` is within
relative error `ε` of `|S| · w(root)`. -/
theorem count_estimate_of_abs_le {S : Finset N} {hq : ℝ} (hq0 : 0 < hq) {ε m : ℝ}
    (hm : |m - (S.card : ℝ) * T.w T.root / hq| ≤ ε * ((S.card : ℝ) * T.w T.root / hq)) :
    (1 - ε) * ((S.card : ℝ) * T.w T.root) ≤ hq * m
      ∧ hq * m ≤ (1 + ε) * ((S.card : ℝ) * T.w T.root) := by
  have hA : hq * ((S.card : ℝ) * T.w T.root / hq) = (S.card : ℝ) * T.w T.root :=
    mul_div_cancel₀ _ hq0.ne'
  obtain ⟨h1, h2⟩ := abs_le.1 hm
  have h1' := mul_le_mul_of_nonneg_left h1 hq0.le
  have h2' := mul_le_mul_of_nonneg_left h2 hq0.le
  rw [mul_sub, hA] at h2'
  rw [mul_sub, hA, mul_neg, mul_left_comm, hA] at h1'
  rw [mul_left_comm, hA] at h2'
  constructor <;> linarith

omit [Fintype N] in
/-- **Count estimate, pointwise form.** Outside the exceptional event of
`median_of_means_accurate`, for every median `m` of the batch means, `hq · m` is within relative
error `ε` of `|S| · w(root)`. -/
theorem median_of_means_count_of_notMem {S : Finset N} {hq : ℝ} (hq0 : 0 < hq) {ε : ℝ}
    {β γ : ℕ} {ω : Fin γ → Fin β → (N → Bool)}
    (hω : ω ∉ {ω : Fin γ → Fin β → (N → Bool) |
      ∃ m, IsMedian (fun b => T.batchMean S β (ω b)) m ∧
        ¬ (|m - (S.card : ℝ) * T.w T.root / hq| ≤ ε * ((S.card : ℝ) * T.w T.root / hq))})
    {m : ℝ} (hm : IsMedian (fun b => T.batchMean S β (ω b)) m) :
    (1 - ε) * ((S.card : ℝ) * T.w T.root) ≤ hq * m
      ∧ hq * m ≤ (1 + ε) * ((S.card : ℝ) * T.w T.root) := by
  refine T.count_estimate_of_abs_le hq0 ?_
  by_contra hbad
  exact hω ⟨m, hm, hbad⟩

/-- **Count estimate, failure form.** Except with probability `(√(7/16))^γ`, for every median
`m` of the `γ` batch means, `hq · m` is within relative error `ε` of `|S| · w(root)`. -/
theorem median_of_means_count_fail {S : Finset N} {hq Λ L : ℝ} (h : T.Spread S hq Λ L) {ε : ℝ}
    {β : ℕ} (γ : ℕ) (hε : 0 < ε) (hμ : 0 < (S.card : ℝ) * T.w T.root / hq) (hβ : 1 ≤ β)
    (hβε : 8 * (Λ * L) ≤ β * ε ^ 2 * ((S.card : ℝ) * T.w T.root / hq)) :
    (Measure.pi fun _ : Fin γ => Measure.pi fun _ : Fin β => T.coins).real
        {ω | ∃ m, IsMedian (fun b => T.batchMean S β (ω b)) m ∧
          ¬ ((1 - ε) * ((S.card : ℝ) * T.w T.root) ≤ hq * m
            ∧ hq * m ≤ (1 + ε) * ((S.card : ℝ) * T.w T.root))}
      ≤ Real.sqrt (7 / 16) ^ γ := by
  refine le_trans (measureReal_mono ?_) (T.median_of_means_accurate h γ hε hμ hβ hβε)
  rintro ω ⟨m, hm, hbad⟩
  exact ⟨m, hm, fun hgood => hbad (T.count_estimate_of_abs_le h.hq_pos hgood)⟩

/-- **Count estimate.** With probability at least `1 - (√(7/16))^γ`, for every median `m` of the
`γ` batch means, `hq · m` is within relative error `ε` of `|S| · w(root)`. -/
theorem median_of_means_count {S : Finset N} {hq Λ L : ℝ} (h : T.Spread S hq Λ L) {ε : ℝ}
    {β : ℕ} (γ : ℕ) (hε : 0 < ε) (hμ : 0 < (S.card : ℝ) * T.w T.root / hq) (hβ : 1 ≤ β)
    (hβε : 8 * (Λ * L) ≤ β * ε ^ 2 * ((S.card : ℝ) * T.w T.root / hq)) :
    1 - Real.sqrt (7 / 16) ^ γ ≤
      (Measure.pi fun _ : Fin γ => Measure.pi fun _ : Fin β => T.coins).real
        {ω | ∀ m, IsMedian (fun b => T.batchMean S β (ω b)) m →
          (1 - ε) * ((S.card : ℝ) * T.w T.root) ≤ hq * m
            ∧ hq * m ≤ (1 + ε) * ((S.card : ℝ) * T.w T.root)} := by
  have hbad := T.median_of_means_count_fail h γ hε hμ hβ hβε
  have hcompl : {ω : Fin γ → Fin β → (N → Bool) |
        ∀ m, IsMedian (fun b => T.batchMean S β (ω b)) m →
          (1 - ε) * ((S.card : ℝ) * T.w T.root) ≤ hq * m
            ∧ hq * m ≤ (1 + ε) * ((S.card : ℝ) * T.w T.root)}
      = {ω | ∃ m, IsMedian (fun b => T.batchMean S β (ω b)) m ∧
          ¬ ((1 - ε) * ((S.card : ℝ) * T.w T.root) ≤ hq * m
            ∧ hq * m ≤ (1 + ε) * ((S.card : ℝ) * T.w T.root))}ᶜ := by
    ext ω
    rw [Set.mem_compl_iff]
    constructor
    · rintro hall ⟨m, hm, hbad⟩
      exact hbad (hall m hm)
    · intro hnot m hm
      by_contra hbad
      exact hnot ⟨m, hm, hbad⟩
  rw [hcompl, probReal_compl_eq_one_sub MeasurableSet.of_discrete]
  linarith

end WTree

end CountingToSampling

#print axioms CountingToSampling.WTree.integral_count
#print axioms CountingToSampling.WTree.moment_succ_bound
#print axioms CountingToSampling.WTree.integral_count_sq_le
#print axioms CountingToSampling.WTree.variance_count_le
#print axioms CountingToSampling.WTree.setIntegral_count_retained
#print axioms CountingToSampling.WTree.integral_batchMean
#print axioms CountingToSampling.WTree.variance_batchMean
#print axioms CountingToSampling.WTree.batchMean_chebyshev
#print axioms CountingToSampling.WTree.majority_batches_fail
#print axioms CountingToSampling.WTree.median_of_means_accurate
#print axioms CountingToSampling.WTree.median_of_means_count_of_notMem
#print axioms CountingToSampling.WTree.median_of_means_count_fail
#print axioms CountingToSampling.WTree.median_of_means_count
