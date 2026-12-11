import CountingToSampling.SeriesOrder

/-!
# The comparison series as substitutions, and Lemma 5.9

`SeriesOrder.lean` defines `PS.E a ζ` as the series with constant term `1` and logarithmic
derivative `a / (1 - ζ s)²`.  This file identifies it with the composition used in the notes
and records Lemma 5.9.

* `PS.geo a ζ = a s / (1 - ζ s)` (`geo_mul`: `geo a ζ * (1 - ζ s) = a s`).
* `PS.E_eq_subst`: `E a ζ = exp (a s / (1 - ζ s))`, the exponential series with
  `a s / (1 - ζ s)` substituted for the variable.
* `PS.Q_mul`: `Q ζ * (1 - ζ s)² = 1`, so `Q ζ = 1 / (1 - ζ s)²`, and `PS.G_eq_subst`:
  `G m y = exp (m s / (1 - s y / 2)) / (1 - s y / 2)²`.
* **`PS.one_coin`** (Lemma 5.9): `1 - ρ + ρ eᵘ ≼ exp (ρ u / (1 - (1 - ρ) u / 2))` for
  `ρ ∈ [0, 1]`.  It is the case `m = 1`, `y' = 0` of `PS.coin_step`.
-/

open PowerSeries

noncomputable section

namespace CountingToSampling

namespace PS

/-- `geo a ζ = a s / (1 - ζ s) = ∑_{k ≥ 1} a ζ^(k-1) s^k`. -/
def geo (a ζ : ℝ) : ℝ⟦X⟧ := mk fun k => if k = 0 then 0 else a * ζ ^ (k - 1)

lemma coeff_zero_geo (a ζ : ℝ) : coeff 0 (geo a ζ) = 0 := by
  rw [geo, coeff_mk]
  simp

lemma coeff_succ_geo (a ζ : ℝ) (k : ℕ) : coeff (k + 1) (geo a ζ) = a * ζ ^ k := by
  rw [geo, coeff_mk]
  simp

lemma constantCoeff_geo (a ζ : ℝ) : constantCoeff (geo a ζ) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  exact coeff_zero_geo a ζ

/-- `geo a ζ` is `a s / (1 - ζ s)`. -/
lemma geo_mul (a ζ : ℝ) : geo a ζ * (1 - C ζ * X) = C a * X := by
  ext k
  rw [mul_sub, mul_one, map_sub, ← mul_assoc]
  cases k with
  | zero =>
    rw [coeff_zero_geo, coeff_zero_mul_X, coeff_zero_mul_X, sub_zero]
  | succ k =>
    rw [coeff_succ_mul_X, coeff_succ_mul_X, coeff_succ_geo, mul_comm (geo a ζ), coeff_C_mul]
    cases k with
    | zero =>
      rw [coeff_zero_geo, coeff_zero_C]
      simp
    | succ k =>
      rw [coeff_succ_geo, coeff_C]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [pow_succ]
      ring

lemma derivative_geo (a ζ : ℝ) : d⁄dX (geo a ζ) = C a * Q ζ := by
  ext k
  rw [coeff_derivative, coeff_succ_geo, coeff_CQ]
  ring

/-- **`E a ζ` is `exp (a s / (1 - ζ s))`**: the exponential series with `a s / (1 - ζ s)`
substituted for the variable. -/
theorem E_eq_subst (a ζ : ℝ) : E a ζ = (exp ℝ).subst (geo a ζ) := by
  have hg : HasSubst (geo a ζ) := HasSubst.of_constantCoeff_zero' (constantCoeff_geo a ζ)
  refine (IsLExp.eq_lexp ⟨?_, ?_⟩).symm
  · have h := constantCoeff_subst_of_constantCoeff_zero (a := geo a ζ) (constantCoeff_geo a ζ)
      (exp ℝ)
    have h' : MvPowerSeries.constantCoeff ((exp ℝ).subst (geo a ζ)) = (1 : ℝ) := by
      simpa using h
    rw [coeff_zero_eq_constantCoeff_apply]
    exact h'
  · rw [derivative_subst hg, derivative_exp, derivative_geo, mul_comm]

/-- `Q ζ` is `1 / (1 - ζ s)²`. -/
lemma Q_mul (ζ : ℝ) : Q ζ * (1 - C ζ * X) ^ 2 = 1 := by
  have h1 : (mk fun k => ζ ^ k : ℝ⟦X⟧) * (1 - C ζ * X) = 1 := by
    ext k
    rw [mul_sub, mul_one, map_sub, ← mul_assoc]
    cases k with
    | zero =>
      rw [coeff_zero_mul_X, coeff_mk, coeff_one]
      simp
    | succ k =>
      rw [coeff_succ_mul_X, mul_comm _ (C ζ), coeff_C_mul, coeff_mk, coeff_mk, coeff_one]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [pow_succ]
      ring
  have h2 : Q ζ * (1 - C ζ * X) = (mk fun k => ζ ^ k : ℝ⟦X⟧) := by
    ext k
    rw [mul_sub, mul_one, map_sub, ← mul_assoc]
    cases k with
    | zero =>
      rw [coeff_zero_mul_X, Q, coeff_mk, coeff_mk]
      simp
    | succ k =>
      rw [coeff_succ_mul_X, mul_comm _ (C ζ), coeff_C_mul, Q, coeff_mk, coeff_mk, coeff_mk]
      push_cast
      rw [pow_succ]
      ring
  rw [pow_two, ← mul_assoc, h2, h1]

/-- **`G m y` is `exp (m s / (1 - s y / 2)) / (1 - s y / 2)²`.** -/
theorem G_eq_subst (m y : ℝ) : G m y = Q (y / 2) * (exp ℝ).subst (geo m (y / 2)) := by
  rw [G_eq, E_eq_subst]

/-- **Lemma 5.9 (one coin).**  For `ρ ∈ [0, 1]` and `t = 1 - ρ`, coefficient by coefficient,
`1 - ρ + ρ eᵘ ≼ exp (ρ u / (1 - t u / 2))`. -/
theorem one_coin {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    C (1 - ρ) + C ρ * exp ℝ ≼ (exp ℝ).subst (geo ρ ((1 - ρ) / 2)) := by
  have h := coin_step (F := exp ℝ) (m := 1) (y' := 0) hρ0 hρ1 zero_le_one le_rfl
    (by rw [zero_div, E_one_zero]; exact Le.rfl' _)
  rw [mul_one, zero_add, mul_one, E_eq_subst] at h
  exact h

end PS

end CountingToSampling

#print axioms CountingToSampling.PS.E_eq_subst
#print axioms CountingToSampling.PS.G_eq_subst
#print axioms CountingToSampling.PS.one_coin
