import CountingToSampling.TightWidthExact
import CountingToSampling.BinaryAsymptotic
import CountingToSampling.BinaryOffspring
import CountingToSampling.CondMean

/-!
# Optimality statements of the tightness section

The section on tightness makes three statements in words that the earlier files prove only
through their ingredients.  This file states them.

* **`Tight.bound_ge_pow`**, `Tight.bound_ge_choose`: "the order of the constant `B` cannot be
  improved".  On the family of Proposition `prop:tight`, *every* admissible pair `(Λ, L)` of
  Definition `def:const` has `B = μ + Λ L ≥ (ω-1)! / (2 (2ω-1)!) · n^ω`.  With `Tight.bound_le`
  (`B ≤ 2^ω n^ω` for the constant from Dilworth's theorem) the worst-case scale is `Θ_ω(n^ω)`.
* **`Tight.sharp_factor_optimal`**: "for fixed `k` the factor `(k+1)!` of Theorem `thm:sharp`
  cannot be improved" at the scale `B*/2 = (n+2)/4`: for every `k ≥ 1` and every
  `c < (k+1)!` there is an `n` such that on the binary tree of depth `n`,
  `E[X^k ; τ ∈ R] > c (B*/2)^k Pr[τ ∈ R]` for every leaf `τ`.
* `Tight.Remark.cω_mul_exact_bound_le_zero`: the inequality `c_ω · B ≤ E` of the remark after
  Corollary `cor:cap` also holds for `n = 0` (`cω_mul_exact_bound_le` assumes `1 ≤ n`).
* **`WTree.offspring_indep_past`**: the branching property behind "a critical Galton–Watson
  process".  For every weighted tree and every `d`, a function of the offspring counts of the
  nodes of depth `d` is independent of every function of the coins of the nodes of depth at
  most `d`, in particular of the set of retained nodes of the generations `0, …, d`.
  (`BinaryOffspring.lean` has the independence of the offspring counts among themselves and
  their law.)

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open MeasureTheory ProbabilityTheory

noncomputable section

namespace CountingToSampling

namespace Tight

/-- **The order of `B` cannot be improved.**  On the family of Proposition `prop:tight`, every
admissible pair `(Λ, L)` has `B = μ + Λ L ≥ (ω-1)!/(2 (2ω-1)!) · n^ω`. -/
theorem bound_ge_pow (ω n : ℕ) [NeZero ω] {hq Λ L : ℝ}
    (h : (tree ω n).Spread ((aut ω n).nodesAt (ind ω) (Fin.last n)) hq Λ L) :
    ((ω - 1).factorial : ℝ) / (2 * ((2 * ω - 1).factorial : ℝ)) * (n : ℝ) ^ ω
      ≤ (tree ω n).bound ((aut ω n).nodesAt (ind ω) (Fin.last n)) hq Λ L := by
  have hu : (List.replicate n true).length = n := by simp
  have h1 := meanGiven_ge_pow ω n (List.replicate n true) hu
  have h2 : (tree ω n).meanGiven ((aut ω n).nodesAt (ind ω) (Fin.last n))
      (pnode (List.replicate n true) hu.le)
      ≤ (tree ω n).bound ((aut ω n).nodesAt (ind ω) (Fin.last n)) hq Λ L :=
    h.condMean_le_bound (pnode (List.replicate n true) hu.le)
  have hb : ((2 * ω - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have e : ((ω - 1).factorial : ℝ) / (2 * ((2 * ω - 1).factorial : ℝ)) * (n : ℝ) ^ ω
      = ((ω - 1).factorial : ℝ) / ((2 * ω - 1).factorial : ℝ) * (n : ℝ) ^ ω / 2 := by
    field_simp
  rw [e]
  exact h1.trans h2

/-- The same with the first bound of Proposition `prop:tight`. -/
theorem bound_ge_choose (ω n : ℕ) [NeZero ω] {hq Λ L : ℝ}
    (h : (tree ω n).Spread ((aut ω n).nodesAt (ind ω) (Fin.last n)) hq Λ L) :
    (1 / 2 : ℝ) * (((n + 2 * ω - 1).choose (2 * ω - 1) : ℝ) / ((n + ω - 1).choose (ω - 1) : ℝ))
      ≤ (tree ω n).bound ((aut ω n).nodesAt (ind ω) (Fin.last n)) hq Λ L := by
  have hu : (List.replicate n true).length = n := by simp
  exact (meanGiven_pnode_ge (ω := ω) (List.replicate n true) hu).trans
    (h.condMean_le_bound (pnode (List.replicate n true) hu.le))

/-- **The factor `(k+1)!` of Theorem `thm:sharp` cannot be improved** at the scale
`B*/2 = (n+2)/4`: for every `k ≥ 1` and every `c < (k+1)!` there is an `n` such that, on the
binary tree of depth `n`, `E[X^k ; τ ∈ R] > c (B*/2)^k Pr[τ ∈ R]` for every leaf `τ`. -/
theorem sharp_factor_optimal (k : ℕ) (hk : 1 ≤ k) (c : ℝ) (hc : c < ((k + 1).factorial : ℝ)) :
    ∃ n : ℕ, ∀ τ ∈ (aut 1 n).nodesAt (ind 1) (Fin.last n),
      c * (((n : ℝ) + 2) / 4) ^ k * (tree 1 n).coins.real {ω | (tree 1 n).Retained ω τ}
        < ∫ ω in {ω | (tree 1 n).Retained ω τ},
            ((tree 1 n).count ((aut 1 n).nodesAt (ind 1) (Fin.last n)) ω : ℝ) ^ k
              ∂(tree 1 n).coins := by
  have hFc : 0 < ((k + 1).factorial : ℝ) - c := sub_pos.2 hc
  obtain ⟨m, hm⟩ := exists_nat_gt (9 * (k : ℝ) ^ 2 * |c| / (((k + 1).factorial : ℝ) - c))
  obtain ⟨n, hkn, hmn⟩ : ∃ n : ℕ, k ^ 2 ≤ n ∧ m < n := ⟨k ^ 2 + m + 1, by omega, by omega⟩
  refine ⟨n, fun τ hτ => ?_⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hmn' : (m : ℝ) < n := by exact_mod_cast hmn
  have hup := BinaryAsymptotic.upper_le_moment τ hτ hk hkn
  have hP : 0 < (tree 1 n).coins.real {ω | (tree 1 n).Retained ω τ} :=
    (tree 1 n).coins_real_retained_pos τ
  have hhi : 0 < (((n : ℝ) + 2) / 4) ^ k := by positivity
  have hf : 0 < 1 + 9 * (k : ℝ) ^ 2 / n := by positivity
  have hcf : c * (1 + 9 * (k : ℝ) ^ 2 / n) < ((k + 1).factorial : ℝ) := by
    have h1 : 9 * (k : ℝ) ^ 2 * |c| / (((k + 1).factorial : ℝ) - c) < n := hm.trans hmn'
    rw [div_lt_iff₀ hFc] at h1
    have h3 : 9 * (k : ℝ) ^ 2 * |c| / n < ((k + 1).factorial : ℝ) - c := by
      rw [div_lt_iff₀ hnpos]
      linarith
    have h4 : c * (9 * (k : ℝ) ^ 2 / n) ≤ 9 * (k : ℝ) ^ 2 * |c| / n := by
      have e : c * (9 * (k : ℝ) ^ 2 / n) = 9 * (k : ℝ) ^ 2 * c / n := by ring
      rw [e]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_abs_self c) (by positivity)) hnpos.le
    have e : c * (1 + 9 * (k : ℝ) ^ 2 / n) = c + c * (9 * (k : ℝ) ^ 2 / n) := by ring
    rw [e]
    linarith
  have h5 := mul_lt_mul_of_pos_right hcf (mul_pos hhi hP)
  have h6 : (1 + 9 * (k : ℝ) ^ 2 / n)
        * (c * (((n : ℝ) + 2) / 4) ^ k * (tree 1 n).coins.real {ω | (tree 1 n).Retained ω τ})
      < (1 + 9 * (k : ℝ) ^ 2 / n)
        * ∫ ω in {ω | (tree 1 n).Retained ω τ},
            ((tree 1 n).count ((aut 1 n).nodesAt (ind 1) (Fin.last n)) ω : ℝ) ^ k
              ∂(tree 1 n).coins := by
    calc (1 + 9 * (k : ℝ) ^ 2 / n)
          * (c * (((n : ℝ) + 2) / 4) ^ k * (tree 1 n).coins.real {ω | (tree 1 n).Retained ω τ})
        = c * (1 + 9 * (k : ℝ) ^ 2 / n)
          * ((((n : ℝ) + 2) / 4) ^ k
            * (tree 1 n).coins.real {ω | (tree 1 n).Retained ω τ}) := by ring
      _ < ((k + 1).factorial : ℝ)
          * ((((n : ℝ) + 2) / 4) ^ k
            * (tree 1 n).coins.real {ω | (tree 1 n).Retained ω τ}) := h5
      _ = ((k + 1).factorial : ℝ) * (((n : ℝ) + 2) / 4) ^ k
          * (tree 1 n).coins.real {ω | (tree 1 n).Retained ω τ} := by ring
      _ ≤ _ := hup
  exact lt_of_mul_lt_mul_left h6 hf.le

namespace Remark

/-- **`c_ω · B ≤ E` also for `n = 0`**: the hypothesis `1 ≤ n` of `cω_mul_exact_bound_le` is
not needed for the sentence "`E/B` is bounded below by a positive constant `c_ω`". -/
theorem cω_mul_exact_bound_le_zero (ω : ℕ) [NeZero ω] (u : List Bool) (hu : u.length = 0) :
    cω ω * (1 + Lam ω 0 * (0 : ℕ))
      ≤ (tree ω 0).meanGiven ((aut ω 0).nodesAt (ind ω) (Fin.last 0)) (pnode u hu.le) := by
  have h1 := meanGiven_pnode_ge (ω := ω) u hu
  have hc : cω ω ≤ 1 / 2 := by
    unfold cω
    have hb : (0 : ℝ) < ((2 * ω - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have h2 : ((ω - 1).factorial : ℝ) ≤ ((2 * ω - 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    have h3 : ((ω - 1).factorial : ℝ) / ((2 * ω - 1).factorial : ℝ) ≤ 1 := (div_le_one hb).2 h2
    have h4 : (2 : ℝ) ≤ 2 ^ (ω + 1) := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (ω + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h5 : (0 : ℝ) ≤ ((ω - 1).factorial : ℝ) / ((2 * ω - 1).factorial : ℝ) := by positivity
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h0 : (((0 + 2 * ω - 1).choose (2 * ω - 1) : ℝ) / ((0 + ω - 1).choose (ω - 1) : ℝ)) = 1 := by
    simp
  rw [h0] at h1
  simp only [Nat.cast_zero, mul_zero, add_zero, mul_one]
  linarith

end Remark

end Tight

namespace WTree

open Classical in
/-- **Branching property.**  Every function `g` of the offspring counts of the nodes of depth
`d` is independent of every function `F` of the coins of the nodes of depth at most `d` (in
particular of the set of retained nodes of the generations `0, …, d`). -/
theorem offspring_indep_past {N : Type*} [Fintype N] (T : WTree N) (d : ℕ)
    (F : (N → Bool) → ℝ) (hF : DepOn F (Finset.univ.filter fun x => T.depth x ≤ d))
    (g : (N → ℕ) → ℝ) :
    ∫ ω, F ω * g (fun a => if T.depth a = d then T.offspring a ω else 0) ∂T.coins
      = (∫ ω, F ω ∂T.coins)
        * ∫ ω, g (fun a => if T.depth a = d then T.offspring a ω else 0) ∂T.coins := by
  refine T.integral_mul_of_depOn (A := Finset.univ.filter fun x => T.depth x ≤ d)
    (B := Finset.univ.filter fun x => T.depth x = d + 1) ?_ hF ?_
  · rw [Finset.disjoint_left]
    intro x hx hx'
    have h1 := (Finset.mem_filter.1 hx).2
    have h2 := (Finset.mem_filter.1 hx').2
    omega
  · intro ω ω' h
    show g _ = g _
    congr 1
    funext a
    by_cases ha : T.depth a = d
    · simp only [ha, ↓reduceIte]
      exact T.depOn_offspring a ω ω' fun c hc =>
        h c (Finset.mem_filter.2 ⟨Finset.mem_univ c, by rw [T.depth_of_mem_children hc, ha]⟩)
    · simp only [ha, ↓reduceIte]

end WTree

end CountingToSampling

#print axioms CountingToSampling.Tight.bound_ge_pow
#print axioms CountingToSampling.Tight.bound_ge_choose
#print axioms CountingToSampling.Tight.sharp_factor_optimal
#print axioms CountingToSampling.Tight.Remark.cω_mul_exact_bound_le_zero
#print axioms CountingToSampling.WTree.offspring_indep_past
