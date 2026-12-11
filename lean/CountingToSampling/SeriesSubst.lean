import CountingToSampling.SeriesExplicit

/-!
# The coefficientwise order is preserved by substitution

The subsection "Auxiliary inequalities for the sharp moment bound" of the paper says: on
series with nonnegative coefficients, `≼` is preserved by sums and products, *and by
substitution: if `P ≼ Q`, `F ≼ G`, and `F`, `G` have zero constant term, then
`P(F) ≼ Q(G)`*.  `SeriesOrder.lean` proves the statements for sums and products and avoids
substitution.  This file proves the statement for substitution, with Mathlib's
`PowerSeries.subst`, and uses it to derive the step of the unconditional induction of
Theorem `thm:sharp` exactly as the paper does: Lemma `lem:coin` with `u = μ_c s / (1 - s ζ(c))`
substituted.

## What is proved

* `PS.nonneg_pow`, `PS.Le.pow`: powers of series with nonnegative coefficients.
* `PS.coeff_pow_eq_zero_of_lt`: `[sⁿ] F^d = 0` for `d > n` when `F` has zero constant term;
  `PS.coeff_subst_eq_sum`: `[sⁿ] P(F) = ∑_{d ≤ n} [s^d] P · [sⁿ] F^d`.
* **`PS.Le.subst`**: if `0 ≼ P ≼ Q`, `0 ≼ F ≼ G` and `F`, `G` have zero constant term, then
  `P.subst F ≼ Q.subst G`.  `PS.nonneg_subst`: `0 ≼ P.subst F`.
* `PS.geo_subst_geo`: the composition of two Möbius-type series,
  `(a u / (1 - t u)) ∘ (u = m s / (1 - ζ s)) = a m s / (1 - (ζ + t m) s)`.
* **`PS.one_coin_subst`**: Lemma `lem:coin` with `u = m s / (1 - ζ s)`:
  `1 - ρ + ρ exp (m s / (1 - ζ s)) ≼ exp (ρ m s / (1 - s (ζ + (1 - ρ) m / 2)))`.
* **`PS.coin_step_subst`**: the step of the unconditional induction in the paper's composed
  form: if `F ≼ exp (m s / (1 - ζ s))` then
  `1 - ρ + ρ F ≼ exp (ρ m s / (1 - s (ζ + (1 - ρ) m / 2)))`; and `PS.coin_step_subst_le`: the
  full displayed chain of the paper, ending with `exp (ρ m s / (1 - s ζ'))` for any
  `ζ' ≥ ζ + (1 - ρ) m / 2` (equation `eq:beta` supplies `ζ' = ζ(a)`).

## Deviations from the paper

* Of the four series in "`P ≼ Q`, `F ≼ G`" only `P` and `F` are assumed to have nonnegative
  coefficients; for `Q` and `G` this follows.
* `PS.one_coin` (Lemma `lem:coin`) is taken from `SeriesExplicit.lean`, where it is derived
  from Lemma `lem:tel`; the paper proves it by comparing coefficients.  So the theorems
  `one_coin_subst`, `coin_step_subst` follow the paper's derivation of the induction step from
  Lemma `lem:coin`, but Lemma `lem:coin` itself has a different proof in Lean.
* `coin_step_subst` needs `0 ≤ m` and `0 ≤ ζ` (in the paper `m = μ_c ≥ 0`, `ζ = ζ(c) ≥ 0`);
  no sign condition on `F` is needed.
-/

open PowerSeries

noncomputable section

namespace CountingToSampling

namespace PS

/-! ## Powers -/

lemma nonneg_pow {F : ℝ⟦X⟧} (h : 0 ≼ F) (d : ℕ) : 0 ≼ F ^ d := by
  induction d with
  | zero => rw [pow_zero]; exact nonneg_one
  | succ d ih => rw [pow_succ]; exact nonneg_mul ih h

lemma Le.pow {F G : ℝ⟦X⟧} (h0 : 0 ≼ F) (h : F ≼ G) (d : ℕ) : F ^ d ≼ G ^ d := by
  induction d with
  | zero => rw [pow_zero, pow_zero]; exact Le.rfl' 1
  | succ d ih => rw [pow_succ, pow_succ]; exact Le.mul (nonneg_pow h0 d) h0 ih h

/-- If `F` has zero constant term, then `F ^ d` has no terms of degree less than `d`. -/
lemma coeff_pow_eq_zero_of_lt {F : ℝ⟦X⟧} (hF : constantCoeff F = 0) {n d : ℕ} (h : n < d) :
    coeff n (F ^ d) = 0 := by
  refine coeff_of_lt_order n (lt_of_lt_of_le ?_ (le_order_pow_of_constantCoeff_eq_zero d hF))
  exact_mod_cast h

/-- The coefficients of a substitution as a finite sum:
`[sⁿ] P(F) = ∑_{d ≤ n} [s^d] P · [sⁿ] F^d`. -/
lemma coeff_subst_eq_sum (P : ℝ⟦X⟧) {F : ℝ⟦X⟧} (hF : constantCoeff F = 0) (n : ℕ) :
    coeff n (P.subst F) = ∑ d ∈ Finset.range (n + 1), coeff d P * coeff n (F ^ d) := by
  have hsupp : (Function.support fun d => coeff d P • coeff n (F ^ d))
      ⊆ ↑(Finset.range (n + 1)) := by
    intro d hd
    rw [Function.mem_support] at hd
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hlt
    exact hd (by rw [coeff_pow_eq_zero_of_lt hF (by omega), smul_zero])
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hF),
    finsum_eq_sum_of_support_subset _ hsupp]
  simp only [smul_eq_mul]

/-! ## Monotonicity of substitution -/

/-- **The coefficientwise order is preserved by substitution.**  If `0 ≼ P ≼ Q`,
`0 ≼ F ≼ G`, and `F`, `G` have zero constant term, then `P(F) ≼ Q(G)`. -/
theorem Le.subst {P Q F G : ℝ⟦X⟧} (hP : 0 ≼ P) (hPQ : P ≼ Q) (hF : 0 ≼ F) (hFG : F ≼ G)
    (hF0 : constantCoeff F = 0) (hG0 : constantCoeff G = 0) : P.subst F ≼ Q.subst G := by
  intro n
  rw [coeff_subst_eq_sum P hF0, coeff_subst_eq_sum Q hG0]
  refine Finset.sum_le_sum fun d _ => ?_
  have h1 : 0 ≤ coeff d P := nonneg_iff.1 hP d
  have h2 : 0 ≤ coeff n (F ^ d) := nonneg_iff.1 (nonneg_pow hF d) n
  exact mul_le_mul (hPQ d) (Le.pow hF hFG d n) h2 (h1.trans (hPQ d))

/-- A substitution of series with nonnegative coefficients has nonnegative coefficients. -/
theorem nonneg_subst {P F : ℝ⟦X⟧} (hP : 0 ≼ P) (hF : 0 ≼ F) (hF0 : constantCoeff F = 0) :
    0 ≼ P.subst F := by
  rw [nonneg_iff]
  intro n
  rw [coeff_subst_eq_sum P hF0]
  exact Finset.sum_nonneg fun d _ =>
    mul_nonneg (nonneg_iff.1 hP d) (nonneg_iff.1 (nonneg_pow hF d) n)

/-! ## The series `a s / (1 - ζ s)` under composition -/

lemma nonneg_geo {a ζ : ℝ} (ha : 0 ≤ a) (hζ : 0 ≤ ζ) : 0 ≼ geo a ζ := by
  rw [nonneg_iff]
  intro k
  cases k with
  | zero => rw [coeff_zero_geo]
  | succ k =>
    rw [coeff_succ_geo]
    positivity

lemma nonneg_exp : (0 : ℝ⟦X⟧) ≼ exp ℝ := by
  rw [nonneg_iff]
  intro k
  rw [coeff_exp]
  simp only [one_div, eq_ratCast, Rat.cast_inv, Rat.cast_natCast]
  positivity

lemma one_sub_C_mul_X_ne_zero (c : ℝ) : (1 - C c * X : ℝ⟦X⟧) ≠ 0 := by
  intro h
  have h' := congrArg (coeff 0) h
  rw [map_sub, coeff_zero_mul_X, coeff_one] at h'
  simp at h'

/-- **Composition of Möbius-type series**:
`(a u / (1 - t u)) ∘ (u = m s / (1 - ζ s)) = a m s / (1 - (ζ + t m) s)`. -/
theorem geo_subst_geo (a t m ζ : ℝ) :
    (geo a t).subst (geo m ζ) = geo (a * m) (ζ + t * m) := by
  have hg : HasSubst (geo m ζ) := HasSubst.of_constantCoeff_zero' (constantCoeff_geo m ζ)
  have h1 : (geo a t).subst (geo m ζ) * (1 - C t * geo m ζ) = C a * geo m ζ := by
    have h := congrArg (PowerSeries.subst (geo m ζ)) (geo_mul a t)
    rw [subst_mul hg, subst_sub hg, subst_mul hg, subst_mul hg, subst_X hg] at h
    have hC : ∀ r : ℝ, (C r : ℝ⟦X⟧).subst (geo m ζ) = C r := fun r => subst_C r
    have h1' : (1 : ℝ⟦X⟧).subst (geo m ζ) = 1 := by
      rw [← map_one (C (R := ℝ)), hC]
    rw [hC, hC, h1'] at h
    exact h
  have h3 : (geo a t).subst (geo m ζ) * (1 - C (ζ + t * m) * X) = C (a * m) * X := by
    rw [map_add, map_mul, map_mul]
    linear_combination (1 - C ζ * X) * h1
      + ((geo a t).subst (geo m ζ) * C t + C a) * geo_mul m ζ
  exact mul_right_cancel₀ (one_sub_C_mul_X_ne_zero (ζ + t * m))
    (h3.trans (geo_mul (a * m) (ζ + t * m)).symm)

/-! ## The step of the unconditional induction, in the paper's form -/

/-- **Lemma `lem:coin` with `u = m s / (1 - ζ s)` substituted**:
`1 - ρ + ρ exp (m s / (1 - ζ s)) ≼ exp (ρ m s / (1 - s (ζ + (1 - ρ) m / 2)))`.
It follows from `one_coin` because substitution preserves `≼`. -/
theorem one_coin_subst {ρ m ζ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hm : 0 ≤ m) (hζ : 0 ≤ ζ) :
    C (1 - ρ) + C ρ * (exp ℝ).subst (geo m ζ)
      ≼ (exp ℝ).subst (geo (ρ * m) (ζ + (1 - ρ) * m / 2)) := by
  have hg0 : constantCoeff (geo m ζ) = 0 := constantCoeff_geo m ζ
  have hg : HasSubst (geo m ζ) := HasSubst.of_constantCoeff_zero' hg0
  have ha : HasSubst (geo ρ ((1 - ρ) / 2)) :=
    HasSubst.of_constantCoeff_zero' (constantCoeff_geo _ _)
  have hP : (0 : ℝ⟦X⟧) ≼ C (1 - ρ) + C ρ * exp ℝ :=
    nonneg_add (nonneg_C (sub_nonneg.2 hρ1)) (nonneg_mul (nonneg_C hρ0) nonneg_exp)
  have h := Le.subst hP (one_coin hρ0 hρ1) (nonneg_geo hm hζ) (Le.rfl' _) hg0 hg0
  have hC : ∀ r : ℝ, (C r : ℝ⟦X⟧).subst (geo m ζ) = C r := fun r => subst_C r
  have e1 : (C (1 - ρ) + C ρ * exp ℝ).subst (geo m ζ)
      = C (1 - ρ) + C ρ * (exp ℝ).subst (geo m ζ) := by
    rw [subst_add hg, subst_mul hg, hC, hC]
  have e2 : PowerSeries.subst (geo m ζ) ((exp ℝ).subst (geo ρ ((1 - ρ) / 2)) : ℝ⟦X⟧)
      = (exp ℝ).subst (geo (ρ * m) (ζ + (1 - ρ) * m / 2)) := by
    rw [subst_comp_subst_apply ha hg, geo_subst_geo]
    congr 2
    ring
  rwa [e1, e2] at h

/-- **The step of the unconditional induction of Theorem `thm:sharp`, composed form.**
If `F ≼ exp (m s / (1 - ζ s))`, then
`1 - ρ + ρ F ≼ exp (ρ m s / (1 - s (ζ + (1 - ρ) m / 2)))`. -/
theorem coin_step_subst {F : ℝ⟦X⟧} {ρ m ζ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hm : 0 ≤ m)
    (hζ : 0 ≤ ζ) (hF : F ≼ (exp ℝ).subst (geo m ζ)) :
    C (1 - ρ) + C ρ * F ≼ (exp ℝ).subst (geo (ρ * m) (ζ + (1 - ρ) * m / 2)) := by
  have h1 : C (1 - ρ) + C ρ * F ≼ C (1 - ρ) + C ρ * (exp ℝ).subst (geo m ζ) :=
    Le.add (Le.rfl' _) fun k => by
      rw [coeff_C_mul, coeff_C_mul]
      exact mul_le_mul_of_nonneg_left (hF k) hρ0
  exact h1.trans (one_coin_subst hρ0 hρ1 hm hζ)

/-- **The displayed chain in the proof of Theorem `thm:sharp`.**  If
`F ≼ exp (m s / (1 - ζ s))` and `ζ + (1 - ρ) m / 2 ≤ ζ'`, then
`1 - ρ + ρ F ≼ exp (ρ m s / (1 - s ζ'))`.  In the paper `F = φ_c`, `m = μ_c`, `ζ = ζ(c)`,
`ρ = ρ(c)` and `ζ' = ζ(a)`; the hypothesis on `ζ'` is equation `eq:beta`. -/
theorem coin_step_subst_le {F : ℝ⟦X⟧} {ρ m ζ ζ' : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hm : 0 ≤ m) (hζ : 0 ≤ ζ) (hζ' : ζ + (1 - ρ) * m / 2 ≤ ζ')
    (hF : F ≼ (exp ℝ).subst (geo m ζ)) :
    C (1 - ρ) + C ρ * F ≼ (exp ℝ).subst (geo (ρ * m) ζ') := by
  have h0 : 0 ≤ ζ + (1 - ρ) * m / 2 :=
    add_nonneg hζ (div_nonneg (mul_nonneg (sub_nonneg.2 hρ1) hm) (by norm_num))
  have h2 := E_mono (mul_nonneg hρ0 hm) h0 hζ'
  rw [E_eq_subst, E_eq_subst] at h2
  exact (coin_step_subst hρ0 hρ1 hm hζ hF).trans h2

end PS

end CountingToSampling

#print axioms CountingToSampling.PS.Le.subst
#print axioms CountingToSampling.PS.nonneg_subst
#print axioms CountingToSampling.PS.geo_subst_geo
#print axioms CountingToSampling.PS.one_coin_subst
#print axioms CountingToSampling.PS.coin_step_subst
#print axioms CountingToSampling.PS.coin_step_subst_le
