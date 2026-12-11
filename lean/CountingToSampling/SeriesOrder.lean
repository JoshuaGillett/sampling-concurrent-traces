import Mathlib

/-!
# Coefficientwise comparison of real power series

The sharp moment bound (Theorem 5.11 of the proof notes) compares moment generating functions
coefficient by coefficient.  This file contains the formal-power-series part of the argument.

* `F ≼ G` (`PS.Le`): every coefficient of `F` is at most the corresponding one of `G`.
* `PS.lexp D`: the power series `H` with constant term `1` and `H' = D * H`, that is, the
  exponential of a primitive of `D` (`isLExp_lexp`, uniqueness `IsLExp.unique`).  It turns sums
  into products (`lexp_add`, `lexp_sum`) and is monotone on series with nonnegative
  coefficients (`lexp_mono`).
* `PS.E a ζ = exp (a s / (1 - ζ s))` and `PS.G m y = exp (m s / (1 - s y / 2)) / (1 - s y / 2)²`,
  both defined through `lexp`.
* `tel`: Lemma 5.10 of the notes.
* `coin_step`: `1 - ρ + ρ F ≼ E (ρ m) ((y + (1 - ρ) m) / 2)` if `F ≼ E m (y / 2)`; this is the
  step of the unconditional induction.  In the notes it is obtained from Lemma 5.9 and a
  substitution; here it follows from `tel` by comparing derivatives.
* `G_step`: `E b (y/2) * G m y' ≼ G (b + ρ m) y` for `y = y' + (1 - ρ) m`; the step of the
  conditional induction.
* `coeff_G_le`: the `k`-th coefficient of `G μ L` is at most `(k + 1) ((μ + L) / 2) ^ k`.
-/

open PowerSeries

noncomputable section

namespace CountingToSampling

namespace PS

/-! ## The coefficientwise order -/

/-- Coefficientwise order on real power series. -/
def Le (F G : ℝ⟦X⟧) : Prop := ∀ k, coeff k F ≤ coeff k G

@[inherit_doc] scoped infix:50 " ≼ " => Le

lemma Le.rfl' (F : ℝ⟦X⟧) : F ≼ F := fun _ => le_rfl

lemma Le.of_eq {F G : ℝ⟦X⟧} (h : F = G) : F ≼ G := h ▸ Le.rfl' F

lemma Le.trans {F G H : ℝ⟦X⟧} (h₁ : F ≼ G) (h₂ : G ≼ H) : F ≼ H :=
  fun k => (h₁ k).trans (h₂ k)

lemma nonneg_iff {F : ℝ⟦X⟧} : 0 ≼ F ↔ ∀ k, 0 ≤ coeff k F := by
  unfold Le
  simp only [map_zero]

lemma Le.add {F G F' G' : ℝ⟦X⟧} (h : F ≼ G) (h' : F' ≼ G') : F + F' ≼ G + G' := fun k => by
  rw [map_add, map_add]
  exact add_le_add (h k) (h' k)

lemma nonneg_add {F G : ℝ⟦X⟧} (h : 0 ≼ F) (h' : 0 ≼ G) : 0 ≼ F + G := by
  rw [nonneg_iff] at *
  intro k
  rw [map_add]
  exact add_nonneg (h k) (h' k)

lemma nonneg_mul {F G : ℝ⟦X⟧} (h : 0 ≼ F) (h' : 0 ≼ G) : 0 ≼ F * G := by
  rw [nonneg_iff] at *
  intro k
  rw [coeff_mul]
  exact Finset.sum_nonneg fun p _ => mul_nonneg (h p.1) (h' p.2)

lemma Le.mul {F G F' G' : ℝ⟦X⟧} (h0 : 0 ≼ F) (h0' : 0 ≼ F') (h : F ≼ G) (h' : F' ≼ G') :
    F * F' ≼ G * G' := fun k => by
  rw [nonneg_iff] at h0 h0'
  rw [coeff_mul, coeff_mul]
  exact Finset.sum_le_sum fun p _ =>
    mul_le_mul (h p.1) (h' p.2) (h0' p.2) ((h0 p.1).trans (h p.1))

lemma nonneg_one : (0 : ℝ⟦X⟧) ≼ 1 := by
  rw [nonneg_iff]
  intro k
  rw [coeff_one]
  split_ifs <;> norm_num

lemma nonneg_C {a : ℝ} (ha : 0 ≤ a) : 0 ≼ C a := by
  rw [nonneg_iff]
  intro k
  rw [coeff_C]
  split_ifs
  · exact ha
  · exact le_rfl

lemma Le.C {a b : ℝ} (h : a ≤ b) : C a ≼ C b := fun k => by
  rw [coeff_C, coeff_C]
  split_ifs
  · exact h
  · exact le_rfl

lemma nonneg_prod {ι : Type*} (s : Finset ι) (F : ι → ℝ⟦X⟧) (h : ∀ i ∈ s, 0 ≼ F i) :
    0 ≼ ∏ i ∈ s, F i := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact nonneg_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact nonneg_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma Le.prod {ι : Type*} (s : Finset ι) (F G : ι → ℝ⟦X⟧) (h0 : ∀ i ∈ s, 0 ≼ F i)
    (h : ∀ i ∈ s, F i ≼ G i) : ∏ i ∈ s, F i ≼ ∏ i ∈ s, G i := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact Le.rfl' 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact Le.mul (h0 a (Finset.mem_insert_self a s))
      (nonneg_prod s F fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
        fun i hi => h i (Finset.mem_insert_of_mem hi))

/-! ## The exponential of a primitive -/

/-- The coefficients of `lexp`: `h 0 = 1` and `(k + 1) h (k + 1) = ∑ i ≤ k, d i * h (k - i)`. -/
def lexpCoeff (d : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => (∑ i : Fin (k + 1), d i * lexpCoeff d (k - i)) / (k + 1)
decreasing_by omega

/-- `lexp D` is the power series `H` with `H(0) = 1` and `H' = D * H`: the exponential of the
primitive of `D`. -/
def lexp (D : ℝ⟦X⟧) : ℝ⟦X⟧ := mk (lexpCoeff fun i => coeff i D)

/-- `H` has constant term `1` and logarithmic derivative `D`. -/
structure IsLExp (D H : ℝ⟦X⟧) : Prop where
  coeff_zero : coeff 0 H = 1
  deriv : d⁄dX H = D * H

lemma IsLExp.coeff_succ {D H : ℝ⟦X⟧} (h : IsLExp D H) (k : ℕ) :
    coeff (k + 1) H * (k + 1) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, coeff p.1 D * coeff p.2 H := by
  rw [← coeff_derivative, h.2, coeff_mul]

lemma isLExp_lexp (D : ℝ⟦X⟧) : IsLExp D (lexp D) := by
  refine ⟨?_, ?_⟩
  · rw [lexp, coeff_mk, lexpCoeff]
  · ext k
    rw [coeff_derivative, coeff_mul, lexp, coeff_mk, lexpCoeff]
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [div_mul_cancel₀ _ hk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => coeff i D * coeff j (mk (lexpCoeff fun i => coeff i D))) k,
      ← Fin.sum_univ_eq_sum_range
        (fun i => coeff i D * coeff (k - i) (mk (lexpCoeff fun i => coeff i D))) (k + 1)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_mk]

/-- Comparison principle: nonnegative logarithmic derivatives in coefficientwise order give
solutions in coefficientwise order. -/
lemma IsLExp.mono {D₁ D₂ H₁ H₂ : ℝ⟦X⟧} (h₁ : IsLExp D₁ H₁) (h₂ : IsLExp D₂ H₂)
    (h0 : 0 ≼ D₁) (h : D₁ ≼ D₂) : ∀ k, 0 ≤ coeff k H₁ ∧ coeff k H₁ ≤ coeff k H₂ := by
  rw [nonneg_iff] at h0
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => rw [h₁.1, h₂.1]; exact ⟨zero_le_one, le_rfl⟩
    | succ k =>
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have e₁ := h₁.coeff_succ k
      have e₂ := h₂.coeff_succ k
      have hmem : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal k, p.2 < k + 1 := fun p hp => by
        have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
        omega
      have hs0 : 0 ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, coeff p.1 D₁ * coeff p.2 H₁ :=
        Finset.sum_nonneg fun p hp => mul_nonneg (h0 p.1) (ih p.2 (hmem p hp)).1
      have hs : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, coeff p.1 D₁ * coeff p.2 H₁
          ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, coeff p.1 D₂ * coeff p.2 H₂ :=
        Finset.sum_le_sum fun p hp =>
          mul_le_mul (h p.1) (ih p.2 (hmem p hp)).2 (ih p.2 (hmem p hp)).1
            ((h0 p.1).trans (h p.1))
      rw [← e₁] at hs0
      rw [← e₁, ← e₂] at hs
      exact ⟨nonneg_of_mul_nonneg_left hs0 hk, le_of_mul_le_mul_right hs hk⟩

lemma IsLExp.unique {D H₁ H₂ : ℝ⟦X⟧} (h₁ : IsLExp D H₁) (h₂ : IsLExp D H₂) : H₁ = H₂ := by
  ext k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => rw [h₁.1, h₂.1]
    | succ k =>
      have hk : (k : ℝ) + 1 ≠ 0 := by positivity
      have e₁ := h₁.coeff_succ k
      have e₂ := h₂.coeff_succ k
      have hs : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, coeff p.1 D * coeff p.2 H₁
          = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, coeff p.1 D * coeff p.2 H₂ :=
        Finset.sum_congr rfl fun p hp => by
          have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
          rw [ih p.2 (by omega)]
      rw [← e₁, ← e₂] at hs
      exact mul_right_cancel₀ hk hs

lemma IsLExp.eq_lexp {D H : ℝ⟦X⟧} (h : IsLExp D H) : H = lexp D := h.unique (isLExp_lexp D)

lemma IsLExp.mul {D₁ D₂ H₁ H₂ : ℝ⟦X⟧} (h₁ : IsLExp D₁ H₁) (h₂ : IsLExp D₂ H₂) :
    IsLExp (D₁ + D₂) (H₁ * H₂) := by
  refine ⟨?_, ?_⟩
  · rw [coeff_zero_eq_constantCoeff_apply, map_mul, ← coeff_zero_eq_constantCoeff_apply,
      ← coeff_zero_eq_constantCoeff_apply, h₁.1, h₂.1, mul_one]
  · rw [Derivation.leibniz, h₁.2, h₂.2, smul_eq_mul, smul_eq_mul]
    ring

lemma isLExp_one : IsLExp 0 1 := by
  refine ⟨?_, ?_⟩
  · rw [coeff_one]; simp
  · rw [derivative_one, zero_mul]

lemma lexp_zero : lexp 0 = 1 := isLExp_one.eq_lexp.symm

lemma lexp_add (D₁ D₂ : ℝ⟦X⟧) : lexp (D₁ + D₂) = lexp D₁ * lexp D₂ :=
  ((isLExp_lexp D₁).mul (isLExp_lexp D₂)).eq_lexp.symm

lemma lexp_sum {ι : Type*} (s : Finset ι) (D : ι → ℝ⟦X⟧) :
    lexp (∑ i ∈ s, D i) = ∏ i ∈ s, lexp (D i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, lexp_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, lexp_add, ih]

lemma lexp_nonneg {D : ℝ⟦X⟧} (h0 : 0 ≼ D) : 0 ≼ lexp D := by
  rw [nonneg_iff]
  exact fun k => ((isLExp_lexp D).mono (isLExp_lexp D) h0 (Le.rfl' D) k).1

lemma lexp_mono {D₁ D₂ : ℝ⟦X⟧} (h0 : 0 ≼ D₁) (h : D₁ ≼ D₂) : lexp D₁ ≼ lexp D₂ :=
  fun k => ((isLExp_lexp D₁).mono (isLExp_lexp D₂) h0 h k).2

lemma coeff_zero_lexp (D : ℝ⟦X⟧) : coeff 0 (lexp D) = 1 := (isLExp_lexp D).1

/-- `lexp 1` is the exponential series. -/
lemma lexp_C_one : lexp (C (1 : ℝ)) = exp ℝ := by
  refine (IsLExp.eq_lexp ⟨?_, ?_⟩).symm
  · rw [coeff_exp]; simp
  · rw [derivative_exp, map_one, one_mul]

/-! ## The series `1 / (1 - ζ s)²` and `y / (1 - s y / 2)` -/

/-- `Q ζ = 1 / (1 - ζ s)² = ∑ (k + 1) ζ^k s^k`. -/
def Q (ζ : ℝ) : ℝ⟦X⟧ := mk fun k => ((k : ℝ) + 1) * ζ ^ k

/-- `Jd y = y / (1 - s y / 2) = ∑ y (y/2)^k s^k`, the logarithmic derivative of `Q (y / 2)`. -/
def Jd (y : ℝ) : ℝ⟦X⟧ := mk fun k => y * (y / 2) ^ k

lemma nonneg_Q {ζ : ℝ} (hζ : 0 ≤ ζ) : 0 ≼ Q ζ := by
  rw [nonneg_iff]
  intro k
  rw [Q, coeff_mk]
  positivity

lemma nonneg_Jd {y : ℝ} (hy : 0 ≤ y) : 0 ≼ Jd y := by
  rw [nonneg_iff]
  intro k
  rw [Jd, coeff_mk]
  positivity

lemma Q_mono {ζ ζ' : ℝ} (hζ : 0 ≤ ζ) (h : ζ ≤ ζ') : Q ζ ≼ Q ζ' := fun k => by
  rw [Q, Q, coeff_mk, coeff_mk]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hζ h k) (by positivity)

lemma Q_zero : Q 0 = C (1 : ℝ) := by
  ext k
  rw [Q, coeff_mk, coeff_C]
  cases k with
  | zero => simp
  | succ k => simp

lemma sum_range_succ_cast (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), ((j : ℝ) + 1) = ((k : ℝ) + 1) * ((k : ℝ) + 2) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- `Q (y / 2) = 1 / (1 - s y / 2)²` is the exponential of the primitive of `Jd y`. -/
lemma lexp_Jd (y : ℝ) : lexp (Jd y) = Q (y / 2) := by
  refine (IsLExp.eq_lexp ⟨?_, ?_⟩).symm
  · rw [Q, coeff_mk]; simp
  · ext k
    rw [coeff_derivative, coeff_mul, Q, coeff_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hterm : ∀ i ∈ Finset.range (k + 1),
        coeff (i, k - i).1 (Jd y) * coeff (i, k - i).2 (mk fun k => ((k : ℝ) + 1) * (y / 2) ^ k)
          = y * (y / 2) ^ k * (((k - i : ℕ) : ℝ) + 1) := by
      intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rw [Jd, coeff_mk, coeff_mk]
      have hpow : (y / 2) ^ k = (y / 2) ^ i * (y / 2) ^ (k - i) := by
        rw [← pow_add, Nat.add_sub_cancel' hik]
      rw [hpow]
      ring
    have hrefl : ∑ i ∈ Finset.range (k + 1), (((k - i : ℕ) : ℝ) + 1)
        = ∑ j ∈ Finset.range (k + 1), ((j : ℝ) + 1) := by
      have := Finset.sum_range_reflect (fun j => ((j : ℝ) + 1)) (k + 1)
      simpa using this
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hrefl, sum_range_succ_cast]
    push_cast
    ring

/-! ## The comparison series `E` and `G` -/

/-- `E a ζ = exp (a s / (1 - ζ s))`. -/
def E (a ζ : ℝ) : ℝ⟦X⟧ := lexp (C a * Q ζ)

/-- `G m y = exp (m s / (1 - s y / 2)) / (1 - s y / 2)²`. -/
def G (m y : ℝ) : ℝ⟦X⟧ := lexp (Jd y + C m * Q (y / 2))

lemma nonneg_CQ {a ζ : ℝ} (ha : 0 ≤ a) (hζ : 0 ≤ ζ) : 0 ≼ C a * Q ζ :=
  nonneg_mul (nonneg_C ha) (nonneg_Q hζ)

lemma coeff_CQ (a ζ : ℝ) (k : ℕ) : coeff k (C a * Q ζ) = a * (((k : ℝ) + 1) * ζ ^ k) := by
  rw [coeff_C_mul, Q, coeff_mk]

lemma E_nonneg {a ζ : ℝ} (ha : 0 ≤ a) (hζ : 0 ≤ ζ) : 0 ≼ E a ζ := lexp_nonneg (nonneg_CQ ha hζ)

lemma coeff_zero_E (a ζ : ℝ) : coeff 0 (E a ζ) = 1 := coeff_zero_lexp _

lemma E_zero (ζ : ℝ) : E 0 ζ = 1 := by
  rw [E, map_zero, zero_mul, lexp_zero]

lemma E_add (a b ζ : ℝ) : E (a + b) ζ = E a ζ * E b ζ := by
  rw [E, E, E, ← lexp_add, map_add, add_mul]

lemma E_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) (ζ : ℝ) :
    E (∑ i ∈ s, a i) ζ = ∏ i ∈ s, E (a i) ζ := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, E_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, E_add, ih]

lemma E_mono {a ζ ζ' : ℝ} (ha : 0 ≤ a) (hζ : 0 ≤ ζ) (h : ζ ≤ ζ') : E a ζ ≼ E a ζ' :=
  lexp_mono (nonneg_CQ ha hζ) (Le.mul (nonneg_C ha) (nonneg_Q hζ) (Le.rfl' _) (Q_mono hζ h))

/-- `E 1 0` is the exponential series, the moment series of the constant `1`. -/
lemma E_one_zero : E 1 0 = exp ℝ := by
  rw [E, Q_zero, ← map_mul, mul_one, lexp_C_one]

lemma exp_le_E {y : ℝ} (hy : 0 ≤ y) : exp ℝ ≼ E 1 (y / 2) := by
  rw [← E_one_zero]
  exact E_mono zero_le_one le_rfl (by positivity)

lemma one_le_E {a ζ : ℝ} (ha : 0 ≤ a) (hζ : 0 ≤ ζ) : 1 ≼ E a ζ := by
  rw [← lexp_zero]
  exact lexp_mono (Le.rfl' 0) (nonneg_CQ ha hζ)

lemma G_eq (m y : ℝ) : G m y = Q (y / 2) * E m (y / 2) := by
  rw [G, lexp_add, lexp_Jd, E]

lemma G_nonneg {m y : ℝ} (hm : 0 ≤ m) (hy : 0 ≤ y) : 0 ≼ G m y :=
  lexp_nonneg (nonneg_add (nonneg_Jd hy) (nonneg_CQ hm (by positivity)))

lemma E_le_G {m y : ℝ} (hm : 0 ≤ m) (hy : 0 ≤ y) : E m (y / 2) ≼ G m y := by
  have h0 : 0 ≼ C m * Q (y / 2) := nonneg_CQ hm (by positivity)
  refine lexp_mono h0 ?_
  have := Le.add (nonneg_Jd hy) (Le.rfl' (C m * Q (y / 2)))
  rwa [zero_add] at this

lemma G_zero_zero : G 0 0 = 1 := by
  rw [G_eq, E_zero, mul_one, zero_div, Q_zero, map_one]

/-! ## Lemma 5.10 and the two induction steps -/

/-- For `0 ≤ z ≤ y`: `(k + 1) z^k (y - z) ≤ y^(k+1) - z^(k+1)`. -/
lemma pow_succ_sub_ge {y z : ℝ} (hz : 0 ≤ z) (hzy : z ≤ y) (k : ℕ) :
    ((k : ℝ) + 1) * z ^ k * (y - z) ≤ y ^ (k + 1) - z ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hy : 0 ≤ y := hz.trans hzy
    have h1 : z * (((k : ℝ) + 1) * z ^ k * (y - z)) ≤ y * (y ^ (k + 1) - z ^ (k + 1)) := by
      have h2 : 0 ≤ ((k : ℝ) + 1) * z ^ k * (y - z) :=
        mul_nonneg (by positivity) (sub_nonneg.2 hzy)
      exact mul_le_mul hzy ih h2 hy
    have e1 : y ^ (k + 1 + 1) - z ^ (k + 1 + 1)
        = y * (y ^ (k + 1) - z ^ (k + 1)) + z ^ (k + 1) * (y - z) := by ring
    have e2 : ((k : ℝ) + 1 + 1) * z ^ (k + 1) * (y - z)
        = z * (((k : ℝ) + 1) * z ^ k * (y - z)) + z ^ (k + 1) * (y - z) := by ring
    push_cast
    rw [e1, e2]
    linarith

/-- **Lemma 5.10.**  For `M ≥ 0`, `δ ∈ [0, 1]`, `z ≥ 0` and `y = z + M δ`:
`(k + 1) M (z^k - (1 - δ) y^k) ≤ y^(k+1) - z^(k+1)`. -/
theorem tel {M δ z : ℝ} (hM : 0 ≤ M) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hz : 0 ≤ z) (k : ℕ) :
    ((k : ℝ) + 1) * M * (z ^ k - (1 - δ) * (z + M * δ) ^ k)
      ≤ (z + M * δ) ^ (k + 1) - z ^ (k + 1) := by
  have hzy : z ≤ z + M * δ := le_add_of_nonneg_right (mul_nonneg hM hδ0)
  have h1 := pow_succ_sub_ge hz hzy k
  have h2 : z ^ k ≤ (z + M * δ) ^ k := pow_le_pow_left₀ hz hzy k
  have h3 : z ^ k - (1 - δ) * (z + M * δ) ^ k ≤ δ * z ^ k := by
    have := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hδ1)
    linarith
  have h4 : ((k : ℝ) + 1) * M * (z ^ k - (1 - δ) * (z + M * δ) ^ k)
      ≤ ((k : ℝ) + 1) * M * (δ * z ^ k) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  have h5 : ((k : ℝ) + 1) * M * (δ * z ^ k) = ((k : ℝ) + 1) * z ^ k * (z + M * δ - z) := by ring
  linarith

/-- The comparison of logarithmic derivatives behind both induction steps: with
`y = y' + (1 - ρ) m`,
`y' / (1 - s y'/2) + m / (1 - s y'/2)² ≼ y / (1 - s y/2) + ρ m / (1 - s y/2)²`. -/
lemma tel_D {ρ m y' : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hm : 0 ≤ m) (hy' : 0 ≤ y') :
    Jd y' + C m * Q (y' / 2)
      ≼ Jd (y' + (1 - ρ) * m) + C (ρ * m) * Q ((y' + (1 - ρ) * m) / 2) := fun k => by
  rw [map_add, map_add, coeff_CQ, coeff_CQ, Jd, Jd, coeff_mk, coeff_mk]
  have h := tel hm (sub_nonneg.2 hρ1) (by linarith : 1 - ρ ≤ 1) hy' k
  have e : y' + m * (1 - ρ) = y' + (1 - ρ) * m := by ring
  rw [e, sub_sub_cancel] at h
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  rw [div_pow, div_pow]
  have key : y' * (y' ^ k / 2 ^ k) + m * (((k : ℝ) + 1) * (y' ^ k / 2 ^ k))
      = (y' ^ (k + 1) + ((k : ℝ) + 1) * m * y' ^ k) / 2 ^ k := by
    rw [pow_succ]; ring
  have key' : (y' + (1 - ρ) * m) * ((y' + (1 - ρ) * m) ^ k / 2 ^ k)
        + ρ * m * (((k : ℝ) + 1) * ((y' + (1 - ρ) * m) ^ k / 2 ^ k))
      = ((y' + (1 - ρ) * m) ^ (k + 1) + ((k : ℝ) + 1) * m * (ρ * (y' + (1 - ρ) * m) ^ k))
          / 2 ^ k := by
    rw [pow_succ]; ring
  rw [key, key']
  refine div_le_div_of_nonneg_right ?_ h2.le
  have h' : ((k : ℝ) + 1) * m * (y' ^ k - ρ * (y' + (1 - ρ) * m) ^ k)
      = ((k : ℝ) + 1) * m * y' ^ k - ((k : ℝ) + 1) * m * (ρ * (y' + (1 - ρ) * m) ^ k) := by
    ring
  linarith

lemma nonneg_tel_D {m y' : ℝ} (hm : 0 ≤ m) (hy' : 0 ≤ y') : 0 ≼ Jd y' + C m * Q (y' / 2) :=
  nonneg_add (nonneg_Jd hy') (nonneg_CQ hm (by positivity))

/-- `G m y' ≼ G (ρ m) y` for `y = y' + (1 - ρ) m`. -/
lemma G_le_G {ρ m y' : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hm : 0 ≤ m) (hy' : 0 ≤ y') :
    G m y' ≼ G (ρ * m) (y' + (1 - ρ) * m) :=
  lexp_mono (nonneg_tel_D hm hy') (tel_D hρ0 hρ1 hm hy')

/-- **The step of the conditional induction.**  With `y = y' + (1 - ρ) m`:
`E b (y / 2) * G m y' ≼ G (b + ρ m) y`. -/
theorem G_step {ρ m y' b : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hm : 0 ≤ m) (hy' : 0 ≤ y')
    (hb : 0 ≤ b) :
    E b ((y' + (1 - ρ) * m) / 2) * G m y' ≼ G (b + ρ * m) (y' + (1 - ρ) * m) := by
  have hy : 0 ≤ y' + (1 - ρ) * m := add_nonneg hy' (mul_nonneg (sub_nonneg.2 hρ1) hm)
  have h1 : E b ((y' + (1 - ρ) * m) / 2) * G m y'
      = lexp (C b * Q ((y' + (1 - ρ) * m) / 2) + (Jd y' + C m * Q (y' / 2))) := by
    rw [lexp_add, E, G]
  have h2 : G (b + ρ * m) (y' + (1 - ρ) * m)
      = lexp (C b * Q ((y' + (1 - ρ) * m) / 2)
          + (Jd (y' + (1 - ρ) * m) + C (ρ * m) * Q ((y' + (1 - ρ) * m) / 2))) := by
    rw [G, map_add, add_mul]
    congr 1
    ring
  rw [h1, h2]
  exact lexp_mono (nonneg_add (nonneg_CQ hb (by positivity)) (nonneg_tel_D hm hy'))
    (Le.add (Le.rfl' _) (tel_D hρ0 hρ1 hm hy'))

/-- **The step of the unconditional induction.**  If `F ≼ E m (y' / 2)` and
`y = y' + (1 - ρ) m`, then `1 - ρ + ρ F ≼ E (ρ m) (y / 2)`. -/
theorem coin_step {F : ℝ⟦X⟧} {ρ m y' : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hm : 0 ≤ m)
    (hy' : 0 ≤ y') (hF : F ≼ E m (y' / 2)) :
    C (1 - ρ) + C ρ * F ≼ E (ρ * m) ((y' + (1 - ρ) * m) / 2) := by
  have hy : 0 ≤ y' + (1 - ρ) * m := add_nonneg hy' (mul_nonneg (sub_nonneg.2 hρ1) hm)
  -- `Q(y'/2) E(m, y'/2) ≼ Q(y/2) E(ρ m, y/2)`
  have hG := G_le_G hρ0 hρ1 hm hy'
  rw [G_eq, G_eq] at hG
  have hH := isLExp_lexp (C m * Q (y' / 2))
  have hK := isLExp_lexp (C (ρ * m) * Q ((y' + (1 - ρ) * m) / 2))
  intro k
  cases k with
  | zero =>
    rw [map_add, coeff_C_mul, coeff_zero_C, coeff_zero_E]
    have h0 := hF 0
    rw [coeff_zero_E] at h0
    nlinarith
  | succ k =>
    have hc : coeff (k + 1) (C (1 - ρ) : ℝ⟦X⟧) = 0 := by
      rw [coeff_C]
      simp
    rw [map_add, coeff_C_mul, hc, zero_add]
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    refine (mul_le_mul_of_nonneg_left (hF (k + 1)) hρ0).trans ?_
    -- compare derivatives
    have e₁ : coeff (k + 1) (E m (y' / 2)) * ((k : ℝ) + 1)
        = m * coeff k (Q (y' / 2) * E m (y' / 2)) := by
      rw [E, ← coeff_derivative, hH.2, mul_assoc, coeff_C_mul]
    have e₂ : coeff (k + 1) (E (ρ * m) ((y' + (1 - ρ) * m) / 2)) * ((k : ℝ) + 1)
        = ρ * m * coeff k (Q ((y' + (1 - ρ) * m) / 2) * E (ρ * m) ((y' + (1 - ρ) * m) / 2)) := by
      rw [E, ← coeff_derivative, hK.2, mul_assoc, coeff_C_mul]
    have h3 := mul_le_mul_of_nonneg_left (hG k) (mul_nonneg hρ0 hm)
    rw [← e₂, mul_assoc, ← e₁] at h3
    have h4 : ρ * coeff (k + 1) (E m (y' / 2)) * ((k : ℝ) + 1)
        ≤ coeff (k + 1) (E (ρ * m) ((y' + (1 - ρ) * m) / 2)) * ((k : ℝ) + 1) := by
      rw [mul_assoc]; exact h3
    exact le_of_mul_le_mul_right h4 hk

/-- `G μ L ≼ 1 / (1 - s (μ + L) / 2)²`. -/
lemma G_le_Q {μ L : ℝ} (hμ : 0 ≤ μ) (hL : 0 ≤ L) : G μ L ≼ Q ((μ + L) / 2) := by
  have h := G_le_G (ρ := 0) le_rfl zero_le_one hμ hL
  have e : G (0 * μ) (L + (1 - 0) * μ) = Q ((μ + L) / 2) := by
    rw [zero_mul, sub_zero, one_mul, G_eq, E_zero, mul_one, add_comm]
  rwa [e] at h

/-- **The coefficients of the conditional bound**: the `k`-th coefficient of `G μ L` is at most
`(k + 1) ((μ + L) / 2)^k`. -/
theorem coeff_G_le {μ L : ℝ} (hμ : 0 ≤ μ) (hL : 0 ≤ L) (k : ℕ) :
    coeff k (G μ L) ≤ ((k : ℝ) + 1) * ((μ + L) / 2) ^ k := by
  have h := G_le_Q hμ hL k
  rwa [Q, coeff_mk] at h

end PS

end CountingToSampling

#print axioms CountingToSampling.PS.lexp_add
#print axioms CountingToSampling.PS.lexp_mono
#print axioms CountingToSampling.PS.tel
#print axioms CountingToSampling.PS.coin_step
#print axioms CountingToSampling.PS.G_step
#print axioms CountingToSampling.PS.coeff_G_le
