import Mathlib

/-!
# Moments of the Gamma distribution

The paper compares its moment bounds with the moments of Gamma distributions: `k! B^k` is the
`k`-th moment of an exponential variable with mean `B`, `∏_{i<k} (μ + i B)` that of a Gamma
variable with shape `μ / B` and scale `B`, and `(k+1)! (B*/2)^k` that of a Gamma variable with
shape `2` and scale `B*/2`.  This file proves these three statements.

`ProbabilityTheory.gammaMeasure a r` is the Gamma distribution with shape `a` and rate `r`
(scale `1 / r`).

* `integral_pow_gammaMeasure`: the `k`-th moment is `∏_{i<k} (a + i) / r^k`.
* `moment_gamma_shape_scale`: shape `μ / B`, scale `B`: `∏_{i<k} (μ + i B)`
  (the unconditional bound of Theorem 5.4).
* `moment_exponential`: shape `1`, scale `B`: `k! B^k` (the conditional bound of Theorem 5.4).
* `moment_gamma_two`: shape `2`, scale `B*/2`: `(k+1)! (B*/2)^k` (the bound of Theorem 5.11).
-/

open MeasureTheory ProbabilityTheory Set

noncomputable section

namespace CountingToSampling

namespace GammaMoments

/-- `Γ(a + k) = ∏_{i<k} (a + i) · Γ(a)` for `a > 0`. -/
lemma Gamma_add_nat {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Real.Gamma (a + k) = (∏ i ∈ Finset.range k, (a + i)) * Real.Gamma a := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hne : a + (k : ℝ) ≠ 0 := by positivity
    rw [Finset.prod_range_succ, Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hne, ih]
    ring

/-- **Moments of the Gamma distribution** with shape `a > 0` and rate `r > 0`:
`E[X^k] = ∏_{i<k} (a + i) / r^k`. -/
theorem integral_pow_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (k : ℕ) :
    ∫ x, x ^ k ∂(gammaMeasure a r) = (∏ i ∈ Finset.range k, (a + i)) / r ^ k := by
  have hΓ : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  unfold gammaMeasure
  have hmeas : Measurable (gammaPDF a r) := (measurable_gammaPDFReal a r).ennreal_ofReal
  have hfin : ∀ᵐ x ∂(volume : Measure ℝ), gammaPDF a r x < ⊤ :=
    ae_of_all _ fun x => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hmeas hfin]
  -- the integrand vanishes on the negative reals
  have hzero : ∀ x : ℝ, x ∉ Ici (0 : ℝ) → (gammaPDF a r x).toReal • x ^ k = 0 := by
    intro x hx
    rw [gammaPDF_of_neg (not_le.1 hx)]
    simp
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero, integral_Ici_eq_integral_Ioi]
  -- on the positive reals it is `r^a / Γ(a) · x^(a + k - 1) e^{-r x}`
  have hpos : ∀ x ∈ Ioi (0 : ℝ), (gammaPDF a r x).toReal • x ^ k
      = r ^ a / Real.Gamma a * (x ^ (a + k - 1) * Real.exp (-(r * x))) := by
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    have hnn : 0 ≤ r ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(r * x)) := by positivity
    rw [gammaPDF_of_nonneg hx0.le, ENNReal.toReal_ofReal hnn, smul_eq_mul]
    have hxp : x ^ (a + k - 1) = x ^ (a - 1) * x ^ k := by
      rw [show a + (k : ℝ) - 1 = (a - 1) + k by ring, Real.rpow_add hx0, Real.rpow_natCast]
    rw [hxp]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpos, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity : 0 < a + (k : ℝ)) hr, Gamma_add_nat ha]
  have hr' : (1 / r) ^ (a + (k : ℝ)) = (1 / r) ^ a * (1 / r) ^ k := by
    rw [Real.rpow_add (by positivity), Real.rpow_natCast]
  have hra : r ^ a * (1 / r) ^ a = 1 := by
    rw [← Real.mul_rpow hr.le (by positivity), mul_one_div_cancel hr.ne', Real.one_rpow]
  rw [hr']
  have hrk : (1 / r) ^ k = 1 / r ^ k := by rw [one_div, inv_pow, one_div]
  rw [hrk]
  calc r ^ a / Real.Gamma a
        * ((1 / r) ^ a * (1 / r ^ k) * ((∏ i ∈ Finset.range k, (a + i)) * Real.Gamma a))
      = (r ^ a * (1 / r) ^ a) * (Real.Gamma a / Real.Gamma a)
          * ((∏ i ∈ Finset.range k, (a + i)) / r ^ k) := by ring
    _ = (∏ i ∈ Finset.range k, (a + i)) / r ^ k := by
        rw [hra, div_self hΓ.ne', one_mul, one_mul]

/-- The `k`-th moment of the Gamma distribution with shape `μ / B` and scale `B` is
`∏_{i<k} (μ + i B)`: the unconditional bound of Theorem 5.4. -/
theorem moment_gamma_shape_scale {μ B : ℝ} (hμ : 0 < μ) (hB : 0 < B) (k : ℕ) :
    ∫ x, x ^ k ∂(gammaMeasure (μ / B) (1 / B)) = ∏ i ∈ Finset.range k, (μ + i * B) := by
  rw [integral_pow_gammaMeasure (div_pos hμ hB) (by positivity)]
  have hterm : ∀ i ∈ Finset.range k, μ / B + (i : ℝ) = (μ + i * B) / B := by
    intro i _
    field_simp
  have h : B ^ k * (1 / B) ^ k = 1 := by
    rw [← mul_pow, mul_one_div_cancel hB.ne', one_pow]
  rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range,
    div_div, h, div_one]

/-- The `k`-th moment of the exponential distribution with mean `B` (Gamma with shape `1` and
scale `B`) is `k! B^k`: the conditional bound of Theorem 5.4. -/
theorem moment_exponential {B : ℝ} (hB : 0 < B) (k : ℕ) :
    ∫ x, x ^ k ∂(gammaMeasure 1 (1 / B)) = (k.factorial : ℝ) * B ^ k := by
  rw [integral_pow_gammaMeasure one_pos (by positivity)]
  have hprod : ∏ i ∈ Finset.range k, ((1 : ℝ) + i) = (k.factorial : ℝ) := by
    rw [← Finset.prod_range_add_one_eq_factorial]
    push_cast
    exact Finset.prod_congr rfl fun i _ => add_comm _ _
  rw [hprod, one_div, inv_pow, div_inv_eq_mul]

/-- The `k`-th moment of the Gamma distribution with shape `2` and scale `B*/2` is
`(k+1)! (B*/2)^k`: the bound of Theorem 5.11. -/
theorem moment_gamma_two {Bstar : ℝ} (hB : 0 < Bstar) (k : ℕ) :
    ∫ x, x ^ k ∂(gammaMeasure 2 (2 / Bstar)) = ((k + 1).factorial : ℝ) * (Bstar / 2) ^ k := by
  rw [integral_pow_gammaMeasure two_pos (by positivity)]
  have hprod : ∏ i ∈ Finset.range k, ((2 : ℝ) + i) = ((k + 1).factorial : ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ (k + 1)]
      push_cast
      ring
  have hinv : (2 / Bstar) ^ k = ((Bstar / 2) ^ k)⁻¹ := by rw [← inv_pow, inv_div]
  rw [hprod, hinv, div_inv_eq_mul]

end GammaMoments

end CountingToSampling

#print axioms CountingToSampling.GammaMoments.integral_pow_gammaMeasure
#print axioms CountingToSampling.GammaMoments.moment_gamma_shape_scale
#print axioms CountingToSampling.GammaMoments.moment_exponential
#print axioms CountingToSampling.GammaMoments.moment_gamma_two
