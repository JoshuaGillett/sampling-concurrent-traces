import CountingToSampling.Sharp

/-!
# The complete binary tree (Proposition 7.2)

Percolation with retention probability `1/2` on a tree in which every node above level `n` has
exactly two children is a critical branching process.  This file computes its moment series
exactly and proves the bounds of Proposition 7.2 for an abstract weighted tree; the
instantiation for the canonical tree of the two-letter automaton is in `TightBinaryMoments`.

## The series

* `Binary.A m`: the moment series of generation `m`: `A 0 = eˢ`, `A (m+1) = ((1 + A m) / 2)²`.
* `Binary.D n = eˢ ∏_{j<n} (1 + A j) / 2`, and `derivative_A`: `(A n)' = D n`.
* `Binary.coeff_A_ge`: `[s^(j+1)] A n ≥ n (n-1) ⋯ (n-j+1) / 4^j`.

## The tree

`T.IsBinary n`: the root has depth `0`, every non-root node has `ρ = 1/2`, and every node of
depth `< n` has exactly two children.  `T.level n` is the set of nodes of depth `n`, and
`X = T.count (T.level n)`.

* `Φ_level`: the moment series of the subtree count of a node of depth `d ≤ n` is `A (n - d)`.
* `Ψ_level`: on the event that a node `τ` of depth `n` is retained, the moment series of `X` is
  `2⁻ⁿ D n`; `coins_retained_level`: `τ` is retained with probability `2⁻ⁿ`.
* **`binary_moment_eq`**: `E[X^k ; τ retained] = (k+1)! [s^(k+1)] A n · Pr[τ retained]`.
* **`binary_moment_lower`**: `E[X^k ; τ retained] ≥ (k+1)! n(n-1)⋯(n-k+1) / 4^k · Pr[τ retained]`.
* **`binary_moment_upper`**: `E[X^k ; τ retained] ≤ (k+1)! ((n+2)/4)^k · Pr[τ retained]`, from
  the sharp moment bound with `μ = 1` and `B* = 1 + n/2`.
* **`binary_survival`**: `Pr[X ≠ 0] ≤ 4 / (n + 4)`.
-/

open MeasureTheory ProbabilityTheory PowerSeries
open scoped BigOperators unitInterval

noncomputable section

namespace CountingToSampling

namespace Binary

/-! ## The moment series of the critical binary branching process -/

/-- The moment series of generation `m`: `A 0 = eˢ` and `A (m + 1) = ((1 + A m) / 2)²`. -/
def A : ℕ → ℝ⟦X⟧
  | 0 => exp ℝ
  | m + 1 => (C (1 / 2 : ℝ) + C (1 / 2 : ℝ) * A m) ^ 2

/-- `D n = eˢ ∏_{j < n} (1 + A j) / 2`, the moment series of generation `n` given that one
node of that generation is retained (up to the factor `2⁻ⁿ`). -/
def D (n : ℕ) : ℝ⟦X⟧ :=
  exp ℝ * ∏ j ∈ Finset.range n, (C (1 / 2 : ℝ) + C (1 / 2 : ℝ) * A j)

lemma A_zero : A 0 = exp ℝ := rfl

lemma A_succ (m : ℕ) : A (m + 1) = (C (1 / 2 : ℝ) + C (1 / 2 : ℝ) * A m) ^ 2 := rfl

lemma D_succ (n : ℕ) : D (n + 1) = D n * (C (1 / 2 : ℝ) + C (1 / 2 : ℝ) * A n) := by
  rw [D, D, Finset.prod_range_succ, mul_assoc]

lemma C_half_add : (C (1 / 2 : ℝ) : ℝ⟦X⟧) + C (1 / 2 : ℝ) = 1 := by
  rw [← map_add]
  norm_num

lemma C_half_mul : (C (1 / 2 : ℝ) : ℝ⟦X⟧) * C (1 / 2 : ℝ) = C (1 / 4 : ℝ) := by
  rw [← map_mul]
  norm_num

lemma C_quarter_add : (C (1 / 4 : ℝ) : ℝ⟦X⟧) + C (1 / 4 : ℝ) = C (1 / 2 : ℝ) := by
  rw [← map_add]
  norm_num

lemma coeff_zero_A (m : ℕ) : coeff 0 (A m) = 1 := by
  induction m with
  | zero => rw [A_zero, coeff_exp]; simp
  | succ m ih =>
    rw [A_succ, coeff_zero_eq_constantCoeff_apply, map_pow, map_add, map_mul, constantCoeff_C,
      ← coeff_zero_eq_constantCoeff_apply, ih]
    norm_num

lemma coeff_zero_D (n : ℕ) : coeff 0 (D n) = 1 := by
  induction n with
  | zero =>
    rw [D, Finset.range_zero, Finset.prod_empty, mul_one, coeff_exp]
    simp
  | succ n ih =>
    rw [D_succ, coeff_zero_eq_constantCoeff_apply, map_mul, map_add, map_mul, constantCoeff_C,
      ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, ih,
      coeff_zero_A]
    norm_num

/-- `(A n)' = D n`. -/
theorem derivative_A (n : ℕ) : d⁄dX (A n) = D n := by
  induction n with
  | zero => rw [A_zero, D, Finset.range_zero, Finset.prod_empty, mul_one, derivative_exp]
  | succ n ih =>
    rw [A_succ, D_succ, pow_two, Derivation.leibniz, map_add, Derivation.leibniz, derivative_C,
      ih]
    simp only [smul_eq_mul, mul_zero, zero_add, add_zero]
    linear_combination ((C (1 / 2 : ℝ) + C (1 / 2 : ℝ) * A n) * D n) * C_half_add

lemma coeff_D (n k : ℕ) : coeff k (D n) = coeff (k + 1) (A n) * ((k : ℝ) + 1) := by
  rw [← derivative_A, coeff_derivative]

/-- `A (n + 1) - 1 = (A n - 1) + (A n - 1)² / 4`. -/
lemma A_succ_sub_one (n : ℕ) :
    A (n + 1) - 1 = (A n - 1) + C (1 / 4 : ℝ) * ((A n - 1) * (A n - 1)) := by
  rw [A_succ]
  linear_combination (1 + A n) ^ 2 * C_half_mul + A n * (2 * C_quarter_add + C_half_add)

lemma coeff_A_sub_one_nonneg (n j : ℕ) : 0 ≤ coeff j (A n - 1) := by
  induction n generalizing j with
  | zero =>
    rw [A_zero, map_sub, coeff_exp, coeff_one]
    cases j with
    | zero => simp
    | succ j =>
      simp only [one_div, eq_ratCast, Rat.cast_inv, Rat.cast_natCast, Nat.succ_ne_zero,
        ↓reduceIte, sub_zero]
      positivity
  | succ n ih =>
    rw [A_succ_sub_one, map_add, coeff_C_mul, coeff_mul]
    exact add_nonneg (ih j) (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun p _ => mul_nonneg (ih p.1) (ih p.2)))

/-- `(n+1)^(j+1) = n^(j+1) + (j+1) n^(j)` for falling factorials. -/
lemma descFactorial_succ_succ (n j : ℕ) :
    (n + 1).descFactorial (j + 1) = n.descFactorial (j + 1) + (j + 1) * n.descFactorial j := by
  rw [Nat.succ_descFactorial_succ, Nat.descFactorial_succ]
  by_cases h : j ≤ n
  · have e : n + 1 = (n - j) + (j + 1) := by omega
    nth_rewrite 1 [e]
    ring
  · rw [Nat.descFactorial_of_lt (by omega)]
    simp

/-- `n^(j) ≤ n^(i) n^(j-i)` for falling factorials. -/
lemma descFactorial_le_mul {n i j : ℕ} (h : i ≤ j) :
    n.descFactorial j ≤ n.descFactorial i * n.descFactorial (j - i) := by
  rw [← Nat.descFactorial_mul_descFactorial h, mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.descFactorial_le _ (Nat.sub_le n i))

/-- **Lower bound for the coefficients**: `[s^(j+1)] (A n - 1) ≥ n (n-1) ⋯ (n-j+1) / 4^j`. -/
theorem coeff_A_sub_one_ge (n : ℕ) :
    ∀ j : ℕ, (n.descFactorial j : ℝ) / 4 ^ j ≤ coeff (j + 1) (A n - 1) := by
  induction n with
  | zero =>
    intro j
    cases j with
    | zero =>
      rw [A_zero, map_sub, coeff_exp, coeff_one]
      simp
    | succ j =>
      rw [Nat.zero_descFactorial_succ, Nat.cast_zero, zero_div]
      exact coeff_A_sub_one_nonneg 0 _
  | succ n ih =>
    intro j
    rw [A_succ_sub_one, map_add, coeff_C_mul]
    have hnn : 0 ≤ coeff (j + 1) ((A n - 1) * (A n - 1)) := by
      rw [coeff_mul]
      exact Finset.sum_nonneg fun p _ =>
        mul_nonneg (coeff_A_sub_one_nonneg n p.1) (coeff_A_sub_one_nonneg n p.2)
    cases j with
    | zero =>
      have h0 := ih 0
      rw [Nat.descFactorial_zero] at h0 ⊢
      linarith
    | succ j =>
      -- the middle terms of the Cauchy product
      have hsum : ((j : ℝ) + 1) * ((n.descFactorial j : ℝ) / 4 ^ j)
          ≤ coeff (j + 1 + 1) ((A n - 1) * (A n - 1)) := by
        rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ',
          Finset.sum_range_succ]
        have hterm : ∀ k ∈ Finset.range (j + 1), (n.descFactorial j : ℝ) / 4 ^ j
            ≤ coeff (k + 1, j + 1 + 1 - (k + 1)).1 (A n - 1)
              * coeff (k + 1, j + 1 + 1 - (k + 1)).2 (A n - 1) := by
          intro k hk
          have hkj : k ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
          have e : j + 1 + 1 - (k + 1) = (j - k) + 1 := by omega
          show (n.descFactorial j : ℝ) / 4 ^ j
            ≤ coeff (k + 1) (A n - 1) * coeff (j + 1 + 1 - (k + 1)) (A n - 1)
          rw [e]
          have h1 := ih k
          have h2 := ih (j - k)
          have h3 : (n.descFactorial j : ℝ)
              ≤ (n.descFactorial k : ℝ) * (n.descFactorial (j - k) : ℝ) := by
            exact_mod_cast descFactorial_le_mul hkj
          have h4 : (n.descFactorial j : ℝ) / 4 ^ j
              ≤ (n.descFactorial k : ℝ) / 4 ^ k * ((n.descFactorial (j - k) : ℝ) / 4 ^ (j - k)) := by
            have hpow : (4 : ℝ) ^ j = 4 ^ k * 4 ^ (j - k) := by
              rw [← pow_add, Nat.add_sub_cancel' hkj]
            rw [hpow, div_mul_div_comm]
            exact div_le_div_of_nonneg_right h3 (by positivity)
          exact h4.trans (mul_le_mul h1 h2 (by positivity)
            ((by positivity : (0 : ℝ) ≤ (n.descFactorial k : ℝ) / 4 ^ k).trans h1))
        have hs := Finset.sum_le_sum hterm
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
        have hx1 : 0 ≤ coeff (j + 1 + 1, j + 1 + 1 - (j + 1 + 1)).1 (A n - 1)
            * coeff (j + 1 + 1, j + 1 + 1 - (j + 1 + 1)).2 (A n - 1) :=
          mul_nonneg (coeff_A_sub_one_nonneg n _) (coeff_A_sub_one_nonneg n _)
        have hx2 : 0 ≤ coeff (0, j + 1 + 1 - 0).1 (A n - 1)
            * coeff (0, j + 1 + 1 - 0).2 (A n - 1) :=
          mul_nonneg (coeff_A_sub_one_nonneg n _) (coeff_A_sub_one_nonneg n _)
        rw [Nat.cast_add, Nat.cast_one] at hs
        linarith
      have h1 := ih (j + 1)
      have hd : ((n + 1).descFactorial (j + 1) : ℝ)
          = (n.descFactorial (j + 1) : ℝ) + ((j : ℝ) + 1) * (n.descFactorial j : ℝ) := by
        exact_mod_cast descFactorial_succ_succ n j
      rw [hd, pow_succ, add_div]
      have h5 : ((j : ℝ) + 1) * (n.descFactorial j : ℝ) / (4 ^ j * 4)
          = 1 / 4 * (((j : ℝ) + 1) * ((n.descFactorial j : ℝ) / 4 ^ j)) := by
        field_simp
      rw [h5]
      have h6 : (n.descFactorial (j + 1) : ℝ) / (4 ^ j * 4) = (n.descFactorial (j + 1) : ℝ) / 4 ^ (j + 1) := by
        rw [pow_succ]
      rw [h6]
      linarith

/-- `[s^(j+1)] A n ≥ n (n-1) ⋯ (n-j+1) / 4^j`. -/
theorem coeff_A_ge (n j : ℕ) : (n.descFactorial j : ℝ) / 4 ^ j ≤ coeff (j + 1) (A n) := by
  have h := coeff_A_sub_one_ge n j
  rw [map_sub, coeff_one] at h
  simpa using h

lemma coeff_zero_A_sub_one (n : ℕ) : coeff 0 (A n - 1) = 0 := by
  rw [map_sub, coeff_zero_A, coeff_one]
  simp

/-- Every generation has mean `1`. -/
lemma coeff_one_A (n : ℕ) : coeff 1 (A n) = 1 := by
  have key : ∀ n, coeff 1 (A n - 1) = 1 := by
    intro n
    induction n with
    | zero =>
      rw [A_zero, map_sub, coeff_exp, coeff_one]
      simp
    | succ n ih =>
      rw [A_succ_sub_one, map_add, coeff_C_mul, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero]
      show coeff 1 (A n - 1) + 1 / 4 * (0 + coeff 0 (A n - 1) * coeff (1 - 0) (A n - 1)
        + coeff 1 (A n - 1) * coeff (1 - 1) (A n - 1)) = 1
      rw [Nat.sub_self, coeff_zero_A_sub_one, ih]
      ring
  have h := key n
  rw [map_sub, coeff_one] at h
  simpa using h

/-- The second moment: `[s²] A n = (n + 2) / 4`, that is, `E Z_n² = 1 + n / 2`. -/
lemma coeff_two_A (n : ℕ) : coeff 2 (A n) = ((n : ℝ) + 2) / 4 := by
  have h1 : ∀ n, coeff 1 (A n - 1) = 1 := by
    intro n
    rw [map_sub, coeff_one_A, coeff_one]
    simp
  have key : ∀ n, coeff 2 (A n - 1) = ((n : ℝ) + 2) / 4 := by
    intro n
    induction n with
    | zero =>
      rw [A_zero, map_sub, coeff_exp, coeff_one]
      norm_num [Nat.factorial]
    | succ n ih =>
      rw [A_succ_sub_one, map_add, coeff_C_mul, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      show coeff 2 (A n - 1) + 1 / 4 * (0 + coeff 0 (A n - 1) * coeff (2 - 0) (A n - 1)
        + coeff 1 (A n - 1) * coeff (2 - 1) (A n - 1)
        + coeff 2 (A n - 1) * coeff (2 - 2) (A n - 1)) = (((n + 1 : ℕ) : ℝ) + 2) / 4
      rw [Nat.sub_self, coeff_zero_A_sub_one, show 2 - 1 = 1 from rfl, h1, ih]
      push_cast
      ring
  have h := key n
  rw [map_sub, coeff_one] at h
  simpa using h

/-- The extinction probability of generation `m`: `Z 0 = 0`, `Z (m+1) = ((1 + Z m) / 2)²`. -/
def Z : ℕ → ℝ
  | 0 => 0
  | m + 1 => ((1 + Z m) / 2) ^ 2

/-- The survival probability `1 - Z m` is in `[0, 4 / (m + 4)]`. -/
lemma surv_bounds (m : ℕ) : 0 ≤ 1 - Z m ∧ 1 - Z m ≤ 4 / ((m : ℝ) + 4) := by
  induction m with
  | zero => simp [Z]
  | succ m ih =>
    obtain ⟨h0, h1⟩ := ih
    have hm : (0 : ℝ) < (m : ℝ) + 4 := by positivity
    have hq1 : 4 / ((m : ℝ) + 4) ≤ 1 := by
      rw [div_le_one hm]
      linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    set p := 1 - Z m with hp
    have hZ : Z (m + 1) = ((2 - p) / 2) ^ 2 := by
      rw [Z, hp]
      ring
    have hval : 1 - Z (m + 1) = p - p ^ 2 / 4 := by
      rw [hZ]
      ring
    rw [hval]
    constructor
    · nlinarith
    · -- `p - p²/4` is increasing on `[0, 2]`
      set q := 4 / ((m : ℝ) + 4) with hq
      have hmono : p - p ^ 2 / 4 ≤ q - q ^ 2 / 4 := by nlinarith
      have hqv : q - q ^ 2 / 4 ≤ 4 / (((m + 1 : ℕ) : ℝ) + 4) := by
        rw [hq]
        push_cast
        rw [div_pow, div_div, div_sub_div _ _ hm.ne' (by positivity),
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      exact hmono.trans hqv

end Binary

/-! ## The tree -/

namespace WTree

open Classical PS Binary

variable {N : Type*} (T : WTree N) [Fintype N]

/-- The nodes of depth `n`. -/
def level (n : ℕ) : Finset N := Finset.univ.filter fun x => T.depth x = n

lemma mem_level {n : ℕ} {x : N} : x ∈ T.level n ↔ T.depth x = n := by
  simp [level]

/-- A complete binary tree with retention probability `1/2` down to level `n`. -/
structure IsBinary (n : ℕ) : Prop where
  depth_root : T.depth T.root = 0
  rho : ∀ x, x ≠ T.root → T.ρ x = 1 / 2
  two : ∀ x, T.depth x < n → (T.children x).card = 2

variable {T} {n : ℕ}

omit [Fintype N] in
lemma eq_root_of_depth_zero {x : N} (hx : T.depth x = 0) : x = T.root := by
  by_contra h
  have := T.depth_par x h
  omega

omit [Fintype N] in
lemma depth_iterate (hroot : T.depth T.root = 0) (x : N) :
    ∀ i, i ≤ T.depth x → T.depth (T.par^[i] x) = T.depth x - i := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have h := ih (by omega)
    have hne : T.par^[i] x ≠ T.root := fun hr => by
      rw [hr, hroot] at h
      omega
    rw [Function.iterate_succ_apply']
    have := T.depth_par _ hne
    omega

omit [Fintype N] in
lemma iterate_depth_eq_root (hroot : T.depth T.root = 0) (x : N) :
    T.par^[T.depth x] x = T.root :=
  eq_root_of_depth_zero (by rw [depth_iterate hroot x _ le_rfl]; omega)

lemma card_path (hroot : T.depth T.root = 0) (x : N) : (T.path x).card = T.depth x + 1 := by
  refine T.tree_induction (P := fun x => (T.path x).card = T.depth x + 1) ?_ ?_ x
  · rw [T.path_root, Finset.card_singleton, hroot]
  · intro x hx ih
    rw [T.path_eq_insert x, Finset.card_insert_of_notMem (T.not_mem_path_par hx), ih,
      T.depth_par x hx]

lemma sub_level_eq_zero {a : N} (h : n < T.depth a) (ω : N → Bool) :
    T.sub (T.level n) a ω = 0 := by
  unfold sub
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx hk
  have h1 := T.anc_depth_le hk.1
  have h2 := T.mem_level.1 hx
  omega

lemma desc_level_eq_zero {a : N} (h : n < T.depth a) : T.desc (T.level n) a = 0 := by
  rw [← T.sub_allTrue]
  exact sub_level_eq_zero h _

lemma Φ_level_of_lt {a : N} (h : n < T.depth a) : T.Φ (T.level n) a = 1 := by
  have e : (fun ω => (T.sub (T.level n) a ω : ℝ)) = fun _ => 0 := by
    funext ω
    rw [sub_level_eq_zero h]
    simp
  rw [Φ, e]
  exact T.ms_one_zero

/-- **The moment series of a subtree**: a node of depth `n - m` has the moment series `A m`. -/
theorem Φ_level (hT : T.IsBinary n) :
    ∀ (m : ℕ) (a : N), T.depth a + m = n → T.Φ (T.level n) a = A m := by
  intro m
  induction m with
  | zero =>
    intro a ha
    have haS : a ∈ T.level n := T.mem_level.2 (by omega)
    rw [T.Φ_rec, A_zero]
    simp only [haS, ↓reduceIte]
    rw [Finset.prod_eq_one, mul_one]
    intro c hc
    have hd := T.depth_of_mem_children hc
    rw [Φ_level_of_lt (by omega), mul_one, ← map_add, sub_add_cancel, map_one]
  | succ m ih =>
    intro a ha
    have haS : a ∉ T.level n := fun h => by
      have := T.mem_level.1 h
      omega
    rw [T.Φ_rec, A_succ]
    simp only [haS, ↓reduceIte, one_mul]
    have hfac : ∀ c ∈ T.children a, C (1 - T.ρ c) + C (T.ρ c) * T.Φ (T.level n) c
        = C (1 / 2 : ℝ) + C (1 / 2 : ℝ) * A m := by
      intro c hc
      have hd := T.depth_of_mem_children hc
      have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [hT.rho c (T.mem_children.1 hc).2, ih c (by omega), h12]
    rw [Finset.prod_congr rfl hfac, Finset.prod_const, hT.two a (by omega)]

/-- **The moment series given a retained leaf**: for a node `τ` of depth `n`, the moment series
of the subtree count of its ancestor `i` levels up, on the event that the path is forced, is
`2⁻ⁱ eˢ ∏_{j<i} (1 + A j) / 2`. -/
theorem Ψ_level (hT : T.IsBinary n) {τ : N} (hτ : T.depth τ = n) :
    ∀ i, i ≤ n → T.Ψ (T.level n) (T.par^[i] τ) τ
      = C ((1 / 2 : ℝ) ^ i)
        * (exp ℝ * ∏ j ∈ Finset.range i, (C (1 / 2 : ℝ) + C (1 / 2 : ℝ) * A j)) := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [Function.iterate_zero, id, T.Ψ_self, Φ_level hT 0 τ (by omega), A_zero]
    simp
  | succ i ih =>
    intro hi
    have ih' := ih (by omega)
    have hd : T.depth (T.par^[i] τ) = n - i := by
      rw [depth_iterate hT.depth_root τ i (by omega), hτ]
    rw [Function.iterate_succ_apply']
    generalize hc₀ : T.par^[i] τ = c₀ at ih' hd ⊢
    have hne : c₀ ≠ T.root := fun h => by
      rw [h, hT.depth_root] at hd
      omega
    have hmem : c₀ ∈ T.children (T.par c₀) := T.mem_children.2 ⟨rfl, hne⟩
    have hda := T.depth_of_mem_children hmem
    have haS : T.par c₀ ∉ T.level n := fun h => by
      have := T.mem_level.1 h
      omega
    have hcard : ((T.children (T.par c₀)).erase c₀).card = 1 := by
      rw [Finset.card_erase_of_mem hmem, hT.two _ (by omega)]
    obtain ⟨c₁, hc₁⟩ := Finset.card_eq_one.1 hcard
    have hc₁mem : c₁ ∈ T.children (T.par c₀) := by
      have : c₁ ∈ (T.children (T.par c₀)).erase c₀ := by
        rw [hc₁]
        exact Finset.mem_singleton_self c₁
      exact Finset.mem_of_mem_erase this
    have hΦ : T.Φ (T.level n) c₁ = A i := by
      have := T.depth_of_mem_children hc₁mem
      exact Φ_level hT i c₁ (by omega)
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [T.Ψ_rec _ hmem ⟨i, hc₀⟩]
    simp only [haS, ↓reduceIte, one_mul]
    rw [hc₁, Finset.prod_singleton, hΦ, hT.rho c₁ (T.mem_children.1 hc₁mem).2, hT.rho c₀ hne,
      ih', Finset.prod_range_succ, pow_succ, map_mul, h12]
    ring

theorem Ψ_root_level (hT : T.IsBinary n) {τ : N} (hτ : T.depth τ = n) :
    T.Ψ (T.level n) T.root τ = C ((1 / 2 : ℝ) ^ n) * D n := by
  have h := Ψ_level hT hτ n le_rfl
  have hr : T.par^[n] τ = T.root := by
    rw [← hτ]
    exact iterate_depth_eq_root hT.depth_root τ
  rw [hr] at h
  exact h

/-- A node of depth `n` is retained with probability `2⁻ⁿ`. -/
theorem coins_retained_level (hT : T.IsBinary n) {τ : N} (hτ : T.depth τ = n) :
    T.coins.real {ω | T.Retained ω τ} = (1 / 2 : ℝ) ^ n := by
  have h := T.integral_retained_count_pow (T.level n) τ 0
  simp only [pow_zero] at h
  rw [setIntegral_const, smul_eq_mul, mul_one, Ψ_root_level hT hτ, coeff_C_mul, coeff_zero_D,
    Nat.factorial_zero, Nat.cast_one, one_mul, mul_one] at h
  exact h

/-- **Exact conditional moments** of generation `n` given a retained node `τ` of that
generation: `E[X^k ; τ retained] = (k+1)! [s^(k+1)] A n · Pr[τ retained]`. -/
theorem binary_moment_eq (hT : T.IsBinary n) {τ : N} (hτ : T.depth τ = n) (k : ℕ) :
    ∫ ω in {ω | T.Retained ω τ}, (T.count (T.level n) ω : ℝ) ^ k ∂T.coins
      = ((k + 1).factorial : ℝ) * coeff (k + 1) (A n) * T.coins.real {ω | T.Retained ω τ} := by
  rw [T.integral_retained_count_pow, Ψ_root_level hT hτ, coins_retained_level hT hτ,
    coeff_C_mul, coeff_D, Nat.factorial_succ]
  push_cast
  ring

/-- **Proposition 7.2, lower bound.**
`E[X^k ; τ retained] ≥ (k+1)! n (n-1) ⋯ (n-k+1) / 4^k · Pr[τ retained]`. -/
theorem binary_moment_lower (hT : T.IsBinary n) {τ : N} (hτ : T.depth τ = n) (k : ℕ) :
    ((k + 1).factorial : ℝ) * ((n.descFactorial k : ℝ) / 4 ^ k)
        * T.coins.real {ω | T.Retained ω τ}
      ≤ ∫ ω in {ω | T.Retained ω τ}, (T.count (T.level n) ω : ℝ) ^ k ∂T.coins := by
  rw [binary_moment_eq hT hτ]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (coeff_A_ge n k) (Nat.cast_nonneg _)) measureReal_nonneg

/-! ### The constants of the binary tree -/

omit [Fintype N] in
/-- The weight of a node of depth `d` is `2^d w(root)`. -/
lemma w_eq_of_binary (hrho : ∀ x, x ≠ T.root → T.ρ x = 1 / 2) (hroot : T.depth T.root = 0)
    (x : N) : T.w x = 2 ^ T.depth x * T.w T.root := by
  refine T.tree_induction (P := fun x => T.w x = 2 ^ T.depth x * T.w T.root) ?_ ?_ x
  · rw [hroot, pow_zero, one_mul]
  · intro x hx ih
    have h := hrho x hx
    unfold ρ at h
    rw [div_eq_iff (T.w_pos x).ne'] at h
    rw [T.depth_par x hx, pow_succ]
    linarith

/-- The subtree mean of every node of depth at most `n` is `1`. -/
lemma subMean_level (hT : T.IsBinary n) :
    ∀ (m : ℕ) (a : N), T.depth a + m = n →
      T.subMean (T.level n) (2 ^ n * T.w T.root) a = 1 := by
  have hq0 : (0 : ℝ) < 2 ^ n * T.w T.root := mul_pos (by positivity) (T.w_pos _)
  have hw : ∀ x ∈ T.level n, T.w x = 2 ^ n * T.w T.root := fun x hx => by
    rw [w_eq_of_binary hT.rho hT.depth_root x, T.mem_level.1 hx]
  intro m
  induction m with
  | zero =>
    intro a ha
    have haS : a ∈ T.level n := T.mem_level.2 (by omega)
    rw [T.subMean_rec hq0 hw a]
    simp only [haS, ↓reduceIte]
    rw [Finset.sum_eq_zero, add_zero]
    intro c hc
    have hd := T.depth_of_mem_children hc
    rw [subMean, desc_level_eq_zero (by omega)]
    simp
  | succ m ih =>
    intro a ha
    have haS : a ∉ T.level n := fun h => by
      have := T.mem_level.1 h
      omega
    rw [T.subMean_rec hq0 hw a]
    simp only [haS, ↓reduceIte, zero_add]
    have hterm : ∀ c ∈ T.children a,
        T.ρ c * T.subMean (T.level n) (2 ^ n * T.w T.root) c = 1 / 2 := by
      intro c hc
      have hd := T.depth_of_mem_children hc
      rw [hT.rho c (T.mem_children.1 hc).2, ih c (by omega), mul_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hT.two a (by omega)]
    norm_num

/-- **Proposition 7.2, upper bound** (the sharp moment bound with `μ = 1`, `B* = 1 + n/2`):
`E[X^k ; τ retained] ≤ (k+1)! ((n+2)/4)^k · Pr[τ retained]` for every node `τ`. -/
theorem binary_moment_upper (hT : T.IsBinary n) (τ : N) (k : ℕ) :
    ∫ ω in {ω | T.Retained ω τ}, (T.count (T.level n) ω : ℝ) ^ k ∂T.coins
      ≤ ((k + 1).factorial : ℝ) * (((n : ℝ) + 2) / 4) ^ k
        * T.coins.real {ω | T.Retained ω τ} := by
  have hq0 : (0 : ℝ) < 2 ^ n * T.w T.root := mul_pos (by positivity) (T.w_pos _)
  have hw : ∀ x ∈ T.level n, T.w x = 2 ^ n * T.w T.root := fun x hx => by
    rw [w_eq_of_binary hT.rho hT.depth_root x, T.mem_level.1 hx]
  have hLm : ∀ x ∈ T.level n, ∑ v ∈ (T.path x).erase T.root,
      (1 - T.ρ v) * (T.w v * (T.desc (T.level n) v : ℝ) / (2 ^ n * T.w T.root))
        ≤ (n : ℝ) / 2 := by
    intro x hx
    have hdx := T.mem_level.1 hx
    have hterm : ∀ v ∈ (T.path x).erase T.root,
        (1 - T.ρ v) * (T.w v * (T.desc (T.level n) v : ℝ) / (2 ^ n * T.w T.root)) = 1 / 2 := by
      intro v hv
      obtain ⟨hne, hvx⟩ := Finset.mem_erase.1 hv
      have hdv := T.anc_depth_le (T.mem_path.1 hvx)
      have hm := subMean_level hT (n - T.depth v) v (by omega)
      unfold subMean at hm
      rw [hT.rho v hne, hm]
      norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const,
      Finset.card_erase_of_mem (T.ancClosed_path x).root_mem, card_path hT.depth_root x, hdx]
    simp
    linarith
  have h := T.sharp_moment_bound hq0 hw (by positivity) hLm τ k
  have hμ : (((T.level n).card : ℝ) * T.w T.root / (2 ^ n * T.w T.root)) = 1 := by
    rw [← T.subMean_root]
    exact subMean_level hT n T.root (by rw [hT.depth_root]; omega)
  rw [hμ] at h
  have e : ((1 : ℝ) + (n : ℝ) / 2) / 2 = ((n : ℝ) + 2) / 4 := by ring
  rwa [e] at h

/-- **The conditional mean** of generation `n` given a retained node of that generation is
exactly `1 + n / 2`; the upper bound of Proposition 7.2 is an equality for `k = 1`. -/
theorem binary_cond_mean (hT : T.IsBinary n) {τ : N} (hτ : T.depth τ = n) :
    ∫ ω in {ω | T.Retained ω τ}, (T.count (T.level n) ω : ℝ) ∂T.coins
      = (1 + (n : ℝ) / 2) * T.coins.real {ω | T.Retained ω τ} := by
  have h := binary_moment_eq hT hτ 1
  simp only [pow_one] at h
  have e : (((1 + 1 : ℕ).factorial : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [h, coeff_two_A, e]
  ring

/-- **The constants of Definition 5.1 on the binary tree**: `Λ = 1` and `L = n / 2` are
admissible. -/
theorem binary_spread (hT : T.IsBinary n) :
    T.Spread (T.level n) (2 ^ n * T.w T.root) 1 ((n : ℝ) / 2) := by
  have hq0 : (0 : ℝ) < 2 ^ n * T.w T.root := mul_pos (by positivity) (T.w_pos _)
  refine ⟨hq0, fun x hx => ?_, fun a => ?_, fun p => ?_⟩
  · rw [w_eq_of_binary hT.rho hT.depth_root x, T.mem_level.1 hx]
  · by_cases h : T.depth a ≤ n
    · have hm := subMean_level hT (n - T.depth a) a (by omega)
      unfold subMean at hm
      rw [div_eq_one_iff_eq hq0.ne'] at hm
      rw [hm, one_mul]
    · rw [desc_level_eq_zero (by omega), Nat.cast_zero, mul_zero, one_mul]
      exact hq0.le
  · have hterm : ∀ y ∈ (T.path p).filter (fun y => y ≠ T.root ∧ T.desc (T.level n) y ≠ 0),
        (1 - T.ρ y) = 1 / 2 := by
      intro y hy
      rw [hT.rho y (Finset.mem_filter.1 hy).2.1]
      norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((T.path p).filter (fun y => y ≠ T.root ∧ T.desc (T.level n) y ≠ 0)).card
        ≤ n := by
      have h1 : ((T.path p).filter (fun y => y ≠ T.root ∧ T.desc (T.level n) y ≠ 0)).card
          ≤ (Finset.Icc 1 n).card := by
        refine Finset.card_le_card_of_injOn T.depth ?_ ?_
        · intro y hy
          obtain ⟨_, hne, hd⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hy)
          rw [Finset.mem_coe, Finset.mem_Icc]
          constructor
          · by_contra h0
            exact hne (eq_root_of_depth_zero (by omega))
          · by_contra hgt
            exact hd (desc_level_eq_zero (by omega))
        · intro y hy y' hy' hdd
          have hyp := T.mem_path.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).1
          have hyp' := T.mem_path.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hy')).1
          rcases T.anc_total hyp hyp' with h | h
          · exact T.anc_eq_of_depth_eq h hdd
          · exact (T.anc_eq_of_depth_eq h hdd.symm).symm
      simpa using h1
    have hc : (((T.path p).filter (fun y => y ≠ T.root ∧ T.desc (T.level n) y ≠ 0)).card : ℝ)
        ≤ n := by exact_mod_cast hcard
    linarith

/-- On the binary tree `B = 1 + n / 2`, which is the conditional mean and `B*`. -/
theorem binary_bound (hT : T.IsBinary n) :
    T.bound (T.level n) (2 ^ n * T.w T.root) 1 ((n : ℝ) / 2) = 1 + (n : ℝ) / 2 := by
  have hμ : (((T.level n).card : ℝ) * T.w T.root / (2 ^ n * T.w T.root)) = 1 := by
    rw [← T.subMean_root]
    exact subMean_level hT n T.root (by rw [hT.depth_root]; omega)
  rw [bound, hμ, one_mul]

/-! ### Extinction -/

/-- The probability that no node of `S` is kept below `a`. -/
def zeroProb (S : Finset N) (a : N) : ℝ :=
  ∫ ω, (if T.sub S a ω = 0 then (1 : ℝ) else 0) ∂T.coins

variable (T) in
/-- **Extinction recursion.**  For `a ∉ S`:
`Pr[X_a = 0] = ∏_{c child of a} (1 - ρ_c + ρ_c Pr[X_c = 0])`. -/
theorem zeroProb_rec (S : Finset N) {a : N} (ha : a ∉ S) :
    T.zeroProb S a = ∏ c ∈ T.children a, (1 - T.ρ c + T.ρ c * T.zeroProb S c) := by
  have hpt : ∀ ω : N → Bool, (if T.sub S a ω = 0 then (1 : ℝ) else 0)
      = ∏ c ∈ T.children a, (1 - (if ω c = true then (1 : ℝ) else 0)
          * (1 - (if T.sub S c ω = 0 then (1 : ℝ) else 0))) := by
    intro ω
    have hrec := T.sub_rec S a ω
    simp only [ha, ↓reduceIte, zero_add] at hrec
    have hiff : T.sub S a ω = 0 ↔ ∀ c ∈ T.children a, ¬ (ω c = true ∧ T.sub S c ω ≠ 0) := by
      have h1 : T.sub S a ω = 0 ↔ (T.sub S a ω : ℝ) = 0 := by
        exact_mod_cast Iff.rfl
      rw [h1, hrec, Finset.sum_eq_zero_iff_of_nonneg
        (fun c _ => by split_ifs <;> simp)]
      refine forall_congr' fun c => forall_congr' fun _ => ?_
      by_cases hω : ω c = true
      · simp [hω]
      · simp [hω]
    have hfac : ∀ c ∈ T.children a, (1 - (if ω c = true then (1 : ℝ) else 0)
          * (1 - (if T.sub S c ω = 0 then (1 : ℝ) else 0)))
        = if ¬ (ω c = true ∧ T.sub S c ω ≠ 0) then (1 : ℝ) else 0 := by
      intro c _
      by_cases hω : ω c = true <;> by_cases hs : T.sub S c ω = 0 <;> simp [hω, hs]
    rw [Finset.prod_congr rfl hfac, Finset.prod_boole]
    by_cases h0 : T.sub S a ω = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h0), ite_eq_left_of_eq_true _ _ (eq_true (hiff.1 h0))]
    · have h1 : ¬ ∀ c ∈ T.children a, ¬ (ω c = true ∧ T.sub S c ω ≠ 0) := fun h =>
        h0 (hiff.2 h)
      rw [ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_right_of_eq_false _ _ (eq_false h1)]
  have hsubeq : ∀ (c : N) (ω ω' : N → Bool), (∀ i ∈ T.sbelow c, ω i = ω' i) →
      T.sub S c ω = T.sub S c ω' := by
    intro c ω ω' hω
    have h1 : (T.sub S c ω : ℝ) = (T.sub S c ω' : ℝ) := T.depOn_sub S c ω ω' hω
    exact_mod_cast h1
  have hdep : ∀ c ∈ T.children a, DepOn (fun ω => (1 - (if ω c = true then (1 : ℝ) else 0)
      * (1 - (if T.sub S c ω = 0 then (1 : ℝ) else 0)))) (T.below c) := by
    intro c _ ω ω' hω
    show (1 - (if ω c = true then (1 : ℝ) else 0)
        * (1 - (if T.sub S c ω = 0 then (1 : ℝ) else 0)))
      = (1 - (if ω' c = true then (1 : ℝ) else 0)
        * (1 - (if T.sub S c ω' = 0 then (1 : ℝ) else 0)))
    rw [hω c (T.self_mem_below c),
      hsubeq c ω ω' fun i hi => hω i (T.sbelow_subset_below c hi)]
  unfold zeroProb
  simp_rw [hpt]
  rw [T.integral_prod_of_depOn (T.children a) _ T.below
    (fun c hc c' hc' hne => T.disjoint_below hc hc' hne) hdep]
  refine Finset.prod_congr rfl fun c _ => ?_
  have hH : DepOn (fun ω => 1 - (if T.sub S c ω = 0 then (1 : ℝ) else 0)) (T.sbelow c) := by
    intro ω ω' hω
    show 1 - (if T.sub S c ω = 0 then (1 : ℝ) else 0)
      = 1 - (if T.sub S c ω' = 0 then (1 : ℝ) else 0)
    rw [hsubeq c ω ω' hω]
  rw [integral_sub (integrable_const _) Integrable.of_finite, integral_const, probReal_univ,
    one_smul, T.integral_coin_mul hH (T.self_not_mem_sbelow c),
    integral_sub (integrable_const _) Integrable.of_finite, integral_const, probReal_univ,
    one_smul]
  ring

lemma zeroProb_level (hT : T.IsBinary n) :
    ∀ (m : ℕ) (a : N), T.depth a + m = n → T.zeroProb (T.level n) a = Z m := by
  intro m
  induction m with
  | zero =>
    intro a ha
    have haS : a ∈ T.level n := T.mem_level.2 (by omega)
    have hpos : ∀ ω : N → Bool, T.sub (T.level n) a ω ≠ 0 := by
      intro ω h0
      unfold sub at h0
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
      exact h0 haS (T.kept_self ω a)
    unfold zeroProb
    simp only [hpos, ↓reduceIte, integral_zero, Z]
  | succ m ih =>
    intro a ha
    have haS : a ∉ T.level n := fun h => by
      have := T.mem_level.1 h
      omega
    rw [T.zeroProb_rec _ haS]
    have hfac : ∀ c ∈ T.children a,
        (1 - T.ρ c + T.ρ c * T.zeroProb (T.level n) c) = (1 + Z m) / 2 := by
      intro c hc
      have hd := T.depth_of_mem_children hc
      rw [hT.rho c (T.mem_children.1 hc).2, ih c (by omega)]
      ring
    rw [Finset.prod_congr rfl hfac, Finset.prod_const, hT.two a (by omega), Z]

/-- **Proposition 7.2, survival.**  The probability that generation `n` is not empty is at
most `4 / (n + 4)`. -/
theorem binary_survival (hT : T.IsBinary n) :
    T.coins.real {ω | T.count (T.level n) ω ≠ 0} ≤ 4 / ((n : ℝ) + 4) := by
  have hz := zeroProb_level hT n T.root (by rw [hT.depth_root]; omega)
  have hset : {ω : N → Bool | T.count (T.level n) ω ≠ 0}
      = {ω | T.sub (T.level n) T.root ω = 0}ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, T.count_eq_sub_root]
  have hprob : T.coins.real {ω | T.sub (T.level n) T.root ω = 0} = Z n := by
    rw [← hz, zeroProb, ← integral_indicator_one MeasurableSet.of_discrete]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases h : T.sub (T.level n) T.root ω = 0
    · simp [Set.indicator, h]
    · simp [Set.indicator, h]
  rw [hset, probReal_compl_eq_one_sub MeasurableSet.of_discrete, hprob]
  exact (surv_bounds n).2

end WTree

end CountingToSampling

#print axioms CountingToSampling.Binary.derivative_A
#print axioms CountingToSampling.Binary.coeff_A_ge
#print axioms CountingToSampling.WTree.Φ_level
#print axioms CountingToSampling.WTree.Ψ_level
#print axioms CountingToSampling.WTree.coins_retained_level
#print axioms CountingToSampling.WTree.binary_moment_eq
#print axioms CountingToSampling.WTree.binary_moment_lower
#print axioms CountingToSampling.WTree.binary_moment_upper
#print axioms CountingToSampling.WTree.zeroProb_rec
#print axioms CountingToSampling.WTree.binary_survival
#print axioms CountingToSampling.WTree.binary_cond_mean
#print axioms CountingToSampling.WTree.binary_spread
#print axioms CountingToSampling.WTree.binary_bound
