import CountingToSampling.Percolation

/-!
# The rest of Corollary `cor:tail`: the second tail and the unconditional generating function

Notation: `T : WTree N`, `S : Finset N`, `X ω = T.count S ω`, `μ = |S| · w(root) / hq` and
`B = T.bound S hq Λ L = μ + Λ L`.  `Percolation.lean` proves the conditional generating function
`E[e^{sX} ; τ] ≤ Pr[τ] / (1 - sB)` (`mgf_bound`) and the tail `2 e^{-M/(2B)}` (`tail_bound`).
This file proves the two remaining statements of the corollary.

* `WTree.tail_bound_sharp`: for `M ≥ B > 0`,
  `Pr[τ retained, X ≥ M] ≤ (e M / B) · e^{-M/B} · Pr[τ retained]`
  (Markov's inequality with `mgf_bound` at `s = 1/B - 1/M`).
* `WTree.mgf_bound_uncond`: for `0 ≤ s` with `s B < 1`,
  `E[e^{sX}] ≤ (1 - sB)^(-μ/B)` (real power).  No hypothesis `B > 0` is needed: for `B = 0` both
  sides are `1`.

Auxiliary results:

* `hasSum_rising`: the binomial series `∑ₙ (∏_{i<n} (a + i)) / n! · xⁿ = (1 - x)^(-a)` for
  `|x| < 1`, from Mathlib's `Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero`.
* `hasSum_gamma_series`: `∑ₖ sᵏ/k! · ∏_{i<k} (μ + iB) = (1 - sB)^(-μ/B)`, the generating function
  of the moments of the Gamma distribution.
* `WTree.markov_of_mgf`: Markov's inequality for an exponential moment on an event.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

namespace CountingToSampling

/-! ### The binomial series with rising factorials -/

lemma ascPochhammer_eval_eq_prod_range (a : ℝ) (n : ℕ) :
    (ascPochhammer ℝ n).eval a = ∏ i ∈ Finset.range n, (a + (i : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]

lemma ring_choose_eq_prod_div (a : ℝ) (n : ℕ) :
    Ring.choose (a + n - 1) n = (∏ i ∈ Finset.range n, (a + (i : ℝ))) / (n.factorial : ℝ) := by
  rw [← Ring.multichoose_eq, eq_div_iff (Nat.cast_ne_zero.2 n.factorial_ne_zero),
    ← ascPochhammer_eval_eq_prod_range, ← Polynomial.ascPochhammer_smeval_eq_eval,
    ← Ring.factorial_nsmul_multichoose_eq_ascPochhammer, nsmul_eq_mul, mul_comm]

/-- **Binomial series**, with rising factorials:
`∑ₙ (∏_{i<n} (a + i)) / n! · xⁿ = (1 - x)^(-a)` for `|x| < 1`. -/
theorem hasSum_rising (a : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ => (∏ i ∈ Finset.range n, (a + (i : ℝ))) / (n.factorial : ℝ) * x ^ n)
      ((1 - x) ^ (-a)) := by
  have hmem : x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal, Metric.mem_ball, dist_zero_right,
      Real.norm_eq_abs]
    exact hx
  have h := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero a).hasSum hmem
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, zero_add, smul_eq_mul] at h
  have h0 : 0 ≤ 1 - x := by linarith [(abs_lt.1 hx).2]
  rw [Real.rpow_neg h0, ← one_div]
  refine h.congr_fun fun n => ?_
  rw [ring_choose_eq_prod_div]

lemma prod_range_add_mul (μ B : ℝ) (hB : B ≠ 0) (k : ℕ) :
    ∏ i ∈ Finset.range k, (μ + (i : ℝ) * B) = B ^ k * ∏ i ∈ Finset.range k, (μ / B + (i : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : μ + (k : ℝ) * B = B * (μ / B + (k : ℝ)) := by
      field_simp
    rw [Finset.prod_range_succ, Finset.prod_range_succ, ih, hk, pow_succ]
    ring

/-- The generating function of the moments of `Gamma(μ/B, B)`:
`∑ₖ sᵏ/k! · ∏_{i<k} (μ + iB) = (1 - sB)^(-μ/B)` for `0 ≤ sB < 1`. -/
theorem hasSum_gamma_series {μ B s : ℝ} (hB : 0 < B) (hs : 0 ≤ s) (hsB : s * B < 1) :
    HasSum (fun k : ℕ => s ^ k / (k.factorial : ℝ) * ∏ i ∈ Finset.range k, (μ + (i : ℝ) * B))
      ((1 - s * B) ^ (-(μ / B))) := by
  have hx : |s * B| < 1 := by
    rw [abs_of_nonneg (mul_nonneg hs hB.le)]
    exact hsB
  refine (hasSum_rising (μ / B) hx).congr_fun fun k => ?_
  rw [prod_range_add_mul μ B hB.ne', mul_pow]
  ring

namespace WTree

variable {N : Type*} [Fintype N] (T : WTree N)

/-! ### The second conditional tail -/

/-- **Markov's inequality** for an exponential moment on an event `G` of the coin space. -/
lemma markov_of_mgf {G : Set (N → Bool)} {X : (N → Bool) → ℝ} {s c : ℝ} (hs : 0 ≤ s)
    (hmgf : ∫ ω in G, Real.exp (s * X ω) ∂T.coins ≤ c * T.coins.real G) (M : ℝ) :
    T.coins.real (G ∩ {ω | M ≤ X ω}) ≤ c * Real.exp (-(s * M)) * T.coins.real G := by
  have h1 : Real.exp (s * M) * T.coins.real (G ∩ {ω | M ≤ X ω})
      ≤ ∫ ω in G, Real.exp (s * X ω) ∂T.coins := by
    have hle : (G ∩ {ω | M ≤ X ω}).indicator (fun _ => Real.exp (s * M))
        ≤ G.indicator (fun ω => Real.exp (s * X ω)) := by
      intro ω
      by_cases hω : ω ∈ G ∩ {ω | M ≤ X ω}
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω.1]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hω.2 hs)
      · rw [Set.indicator_of_notMem hω]
        exact Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) ω
    have := integral_mono (μ := T.coins) Integrable.of_finite Integrable.of_finite hle
    rwa [integral_indicator_const _ MeasurableSet.of_discrete,
      integral_indicator MeasurableSet.of_discrete, smul_eq_mul, mul_comm] at this
  have h2 : T.coins.real (G ∩ {ω | M ≤ X ω})
      = Real.exp (-(s * M)) * (Real.exp (s * M) * T.coins.real (G ∩ {ω | M ≤ X ω})) := by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  calc T.coins.real (G ∩ {ω | M ≤ X ω})
      = Real.exp (-(s * M)) * (Real.exp (s * M) * T.coins.real (G ∩ {ω | M ≤ X ω})) := h2
    _ ≤ Real.exp (-(s * M)) * (c * T.coins.real G) :=
        mul_le_mul_of_nonneg_left (h1.trans hmgf) (Real.exp_pos _).le
    _ = c * Real.exp (-(s * M)) * T.coins.real G := by ring

/-- Chernoff bound at the optimal parameter `s = 1/B - 1/M`, for an event `G` and a random
variable `X` whose exponential moments on `G` are at most `Pr[G] / (1 - sB)`. -/
lemma tail_of_mgf_inv {G : Set (N → Bool)} {X : (N → Bool) → ℝ} {B : ℝ} (hB : 0 < B)
    (hmgf : ∀ s : ℝ, 0 ≤ s → s * B < 1 →
      ∫ ω in G, Real.exp (s * X ω) ∂T.coins ≤ (1 - s * B)⁻¹ * T.coins.real G)
    {M : ℝ} (hM : B ≤ M) :
    T.coins.real (G ∩ {ω | M ≤ X ω})
      ≤ Real.exp 1 * M / B * Real.exp (-M / B) * T.coins.real G := by
  have hM0 : 0 < M := hB.trans_le hM
  have hs : 0 ≤ 1 / B - 1 / M := sub_nonneg.2 (one_div_le_one_div_of_le hB hM)
  have hsB : (1 / B - 1 / M) * B = 1 - B / M := by
    field_simp
  have hlt : (1 / B - 1 / M) * B < 1 := by
    rw [hsB]
    linarith [div_pos hB hM0]
  have h1 := hmgf _ hs hlt
  have hinv : (1 - (1 / B - 1 / M) * B)⁻¹ = M / B := by
    rw [hsB, sub_sub_cancel, inv_div]
  rw [hinv] at h1
  refine (T.markov_of_mgf hs h1 M).trans (le_of_eq ?_)
  have hexp : Real.exp (-((1 / B - 1 / M) * M)) = Real.exp 1 * Real.exp (-M / B) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [hexp]
  ring

/-- **Second conditional tail bound** (Corollary `cor:tail`). For `M ≥ B > 0`,
`Pr[τ retained, X ≥ M] ≤ (e M / B) · e^{-M/B} · Pr[τ retained]`. -/
theorem tail_bound_sharp {S : Finset N} {hq Λ L : ℝ} (h : T.Spread S hq Λ L) (τ : N)
    (hB : 0 < T.bound S hq Λ L) {M : ℝ} (hM : T.bound S hq Λ L ≤ M) :
    T.coins.real ({ω | T.Retained ω τ} ∩ {ω | M ≤ (T.count S ω : ℝ)})
      ≤ Real.exp 1 * M / T.bound S hq Λ L * Real.exp (-M / T.bound S hq Λ L)
        * T.coins.real {ω | T.Retained ω τ} :=
  T.tail_of_mgf_inv hB (fun _ hs hsB => T.mgf_bound h τ hs hsB) hM

/-! ### The unconditional generating function -/

/-- **Unconditional moment generating function** (Corollary `cor:tail`).
`E[e^{sX}] ≤ (1 - sB)^(-μ/B)` for `0 ≤ s` and `s B < 1`. -/
theorem mgf_bound_uncond {S : Finset N} {hq Λ L : ℝ} (h : T.Spread S hq Λ L) {s : ℝ}
    (hs : 0 ≤ s) (hsB : s * T.bound S hq Λ L < 1) :
    ∫ ω, Real.exp (s * (T.count S ω : ℝ)) ∂T.coins
      ≤ (1 - s * T.bound S hq Λ L)
          ^ (-((S.card : ℝ) * T.w T.root / hq / T.bound S hq Λ L)) := by
  have hμ0 : 0 ≤ (S.card : ℝ) * T.w T.root / hq :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (T.w_pos _).le) h.hq_pos.le
  -- the comparison series and its sum
  have hser : HasSum (fun k : ℕ => s ^ k / (k.factorial : ℝ)
        * ∏ i ∈ Finset.range k, ((S.card : ℝ) * T.w T.root / hq + (i : ℝ) * T.bound S hq Λ L))
      ((1 - s * T.bound S hq Λ L)
          ^ (-((S.card : ℝ) * T.w T.root / hq / T.bound S hq Λ L))) := by
    rcases h.bound_nonneg.eq_or_lt with hB0 | hB
    · -- `B = 0`: then `μ = 0`, and only the term `k = 0` remains
      have hΛL : 0 ≤ Λ * L := mul_nonneg h.Λ_nonneg h.L_nonneg
      have hμ : (S.card : ℝ) * T.w T.root / hq = 0 := by
        have hb : T.bound S hq Λ L = (S.card : ℝ) * T.w T.root / hq + Λ * L := rfl
        linarith
      rw [← hB0, hμ, mul_zero, sub_zero, Real.one_rpow]
      have hfun : (fun k : ℕ => s ^ k / (k.factorial : ℝ)
          * ∏ i ∈ Finset.range k, ((0 : ℝ) + (i : ℝ) * 0))
          = fun k : ℕ => if k = 0 then (1 : ℝ) else 0 := by
        funext k
        cases k with
        | zero => simp
        | succ k =>
          rw [Finset.prod_eq_zero (Finset.mem_range.2 (Nat.succ_pos k)) (by simp), mul_zero]
          simp
      rw [hfun]
      exact hasSum_ite_eq 0 1
    · exact hasSum_gamma_series hB hs hsB
  have hF_nonneg : ∀ (k : ℕ) (ω : N → Bool),
      0 ≤ (s * (T.count S ω : ℝ)) ^ k / (k.factorial : ℝ) := fun k ω =>
    div_nonneg (pow_nonneg (mul_nonneg hs (Nat.cast_nonneg _)) _) (Nat.cast_nonneg _)
  have hF_int : ∀ k : ℕ,
      ∫ ω, (s * (T.count S ω : ℝ)) ^ k / (k.factorial : ℝ) ∂T.coins
        ≤ s ^ k / (k.factorial : ℝ) * ∏ i ∈ Finset.range k,
            ((S.card : ℝ) * T.w T.root / hq + (i : ℝ) * T.bound S hq Λ L) := by
    intro k
    have hmom := T.moment_bound_uncond h k
    have hfk : (0 : ℝ) < k.factorial := Nat.cast_pos.2 (Nat.factorial_pos k)
    have heq : ∀ ω : N → Bool, (s * (T.count S ω : ℝ)) ^ k / (k.factorial : ℝ)
        = s ^ k / (k.factorial : ℝ) * (T.count S ω : ℝ) ^ k := fun ω => by
      rw [mul_pow]; ring
    simp_rw [heq]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hmom (div_nonneg (pow_nonneg hs _) hfk.le)
  have hsum : Summable fun k : ℕ =>
      ∫ ω, ‖(s * (T.count S ω : ℝ)) ^ k / (k.factorial : ℝ)‖ ∂T.coins := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun ω => norm_nonneg _)
      (fun k => ?_) hser.summable
    simp_rw [Real.norm_of_nonneg (hF_nonneg k _)]
    exact hF_int k
  have hhas := hasSum_integral_of_summable_integral_norm (μ := T.coins)
    (F := fun (k : ℕ) (ω : N → Bool) => (s * (T.count S ω : ℝ)) ^ k / (k.factorial : ℝ))
    (fun k => Integrable.of_finite) hsum
  have hexp : ∀ ω : N → Bool,
      ∑' k : ℕ, (s * (T.count S ω : ℝ)) ^ k / (k.factorial : ℝ)
        = Real.exp (s * (T.count S ω : ℝ)) := fun ω => by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (s * (T.count S ω : ℝ))).tsum_eq
  simp_rw [hexp] at hhas
  exact hasSum_le hF_int hhas hser

end WTree

end CountingToSampling

#print axioms CountingToSampling.hasSum_rising
#print axioms CountingToSampling.hasSum_gamma_series
#print axioms CountingToSampling.WTree.tail_bound_sharp
#print axioms CountingToSampling.WTree.mgf_bound_uncond
