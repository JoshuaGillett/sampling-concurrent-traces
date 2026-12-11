import CountingToSampling.TightRemark

/-!
# The tightness family: the width is exactly `ω`, and `c_ω · B ≤ E` with the paper's `B`

Two claims about the instance of Proposition `prop:tight` (alphabet `Sig ω = Fin ω × Bool`,
independence `ind ω` = "different index", automaton `aut ω n`, exact weights, canonical tree
`tree ω n`, target set `nodesAt (Fin.last n)`) that the other `Tight*.lean` files leave open.

## What is proved

### 1. "so that the width is `ω`" (statement of Proposition `prop:tight`)

`TightCapWidth.lean` proves only `Tight.widthLE`: the width is at most `ω`.

* `Tight.exists_indep_set`: the `ω` letters `a_g = (g, true)` are pairwise independent.
* `Tight.widthLE_iff`: `(ind ω).WidthLE k ↔ ω ≤ k`.
* `Tight.not_widthLE_pred`: `¬ (ind ω).WidthLE (ω - 1)` for `ω ≥ 1`.
* `Tight.isGreatest_width`: `ω` is the largest size of a set of pairwise independent letters,
  i.e. the width of the paper's definition is exactly `ω`.

### 2. "Here `B ≤ 1 + nΛ` with `Λ = max_j …`, so `E/B` is bounded below by a positive constant `c_ω`" (the paragraph after Corollary `cor:cap`)

`TightCapWidth.lean` proves `c_ω · B ≤ E` for `B = 1 + ⌊(n/ω+1)^(ω-1)⌋ · n`
(`Tight.cω_mul_bound_le`); the header of `TightRemark.lean` announces the same with the paper's
exact constant under the name `cω_mul_exact_bound_le`, but that theorem was missing.  Here
`E = (tree ω n).meanGiven (nodesAt (Fin.last n)) τ` is the conditional mean of Proposition
`prop:tight` for the node `τ = pnode u` (letters of the last index), `Λ = Remark.Lam ω n` is
`max_{j ≤ n} C(j+ω-1, ω-1) C(n-j+ω-1, ω-1) / C(n+ω-1, ω-1)` and `c_ω = Tight.cω ω`.

* `Tight.Remark.Lam_le_Kfact`: `Λ ≤ ⌊(n/ω+1)^(ω-1)⌋` (`Lam_le_of_spread` applied to
  `tree_spread`: the exact spread is the smallest admissible one).
* `Tight.Remark.cω_mul_exact_bound_le`: **`c_ω · (1 + Λ n) ≤ E`** for `n ≥ 1`.
* `Tight.Remark.cω_mul_tree_bound_le`: the same with `B` written as the constant
  `(tree ω n).bound …` of Definition `def:const` for the admissible pair `(Λ, n)`.
* `Tight.Remark.cω_le_meanGiven_div`: `c_ω ≤ E / B`.
* `Tight.Remark.cω_sq_le`: `c_ω² / 8 ≤ E² / (8 B²)`.
* `Tight.Remark.cap_tight_exact_const`: **Corollary `cor:cap` on this family with the paper's
  `B`**: `Pr[τ ∈ R, X > E/2] ≥ c_ω² / 8 · Pr[τ ∈ R]`, obtained from `cap_tight_exact`
  (`Pr[τ ∈ R, X > E/2] ≥ E² / (8 B²) · Pr[τ ∈ R]` with `B = 1 + Λ n`).

## Deviations from the paper and hypotheses

* `n ≥ 1` is assumed in part 2 (as in `cω_mul_bound_le`); `ω ≥ 1` is the instance `[NeZero ω]`.
* The paper writes `B ≤ 1 + nΛ`; here `B = 1 + Λ n` exactly (`Remark.tree_bound_eq`), with the
  path loss `L = n`.
* Probabilities conditional on `τ ∈ R` are written in product form, as in the other files.

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

namespace CountingToSampling

namespace Tight

/-! ## 1. The width is exactly `ω` -/

/-- The `ω` letters `a_g = (g, true)`, `g < ω`, are pairwise independent. -/
theorem exists_indep_set (ω : ℕ) :
    ∃ s : Finset (Sig ω), (∀ a ∈ s, ∀ b ∈ s, a ≠ b → (ind ω).rel a b) ∧ s.card = ω := by
  classical
  refine ⟨Finset.univ.image fun g : Fin ω => ((g, true) : Sig ω), ?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨g, -, hg⟩ := Finset.mem_image.1 ha
    obtain ⟨g', -, hg'⟩ := Finset.mem_image.1 hb
    rw [← hg, ← hg'] at hab ⊢
    show g ≠ g'
    intro hgg
    exact hab (by rw [hgg])
  · rw [Finset.card_image_of_injective _ (fun g g' hgg => (Prod.mk.inj hgg).1), Finset.card_univ,
      Fintype.card_fin]

/-- The width of `ind ω` is at most `k` iff `ω ≤ k`. -/
theorem widthLE_iff (ω k : ℕ) : (ind ω).WidthLE k ↔ ω ≤ k := by
  constructor
  · intro h
    obtain ⟨s, hs, hcard⟩ := exists_indep_set ω
    rw [← hcard]
    exact h s hs
  · intro h s hs
    exact (widthLE ω s hs).trans h

/-- The width of `ind ω` is not at most `ω - 1`, for `ω ≥ 1`. -/
theorem not_widthLE_pred {ω : ℕ} (hω : 1 ≤ ω) : ¬ (ind ω).WidthLE (ω - 1) := by
  rw [widthLE_iff]
  omega

/-- **The width is exactly `ω`**: `ω` is the largest size of a set of pairwise independent
letters of the alphabet of Proposition `prop:tight`. -/
theorem isGreatest_width (ω : ℕ) :
    IsGreatest {k | ∃ s : Finset (Sig ω), (∀ a ∈ s, ∀ b ∈ s, a ≠ b → (ind ω).rel a b) ∧
      s.card = k} ω := by
  refine ⟨exists_indep_set ω, ?_⟩
  rintro k ⟨s, hs, hk⟩
  rw [← hk]
  exact widthLE ω s hs

/-- The width is exactly `ω`, in terms of `Indep.WidthLE`: it is at most `ω` and, for `ω ≥ 1`,
not at most `ω - 1`. -/
theorem width_exact {ω : ℕ} (hω : 1 ≤ ω) : (ind ω).WidthLE ω ∧ ¬ (ind ω).WidthLE (ω - 1) :=
  ⟨widthLE ω, not_widthLE_pred hω⟩

namespace Remark

variable {ω n : ℕ}

/-! ## 2. `c_ω · B ≤ E` with the exact spread constant -/

lemma lam_nonneg (ω n j : ℕ) : 0 ≤ lam ω n j := by
  unfold lam
  positivity

lemma Lam_nonneg (ω n : ℕ) : 0 ≤ Lam ω n :=
  (lam_nonneg ω n 0).trans (lam_le_Lam ω (Nat.zero_le n))

/-- The exact constant `B = 1 + Λ n` is positive. -/
lemma exact_bound_pos (ω n : ℕ) : 0 < 1 + Lam ω n * n := by
  have h : 0 ≤ Lam ω n * n := mul_nonneg (Lam_nonneg ω n) (Nat.cast_nonneg n)
  linarith

/-- The exact spread constant is at most the factorization bound of Proposition
`prop:fact`(c): `Λ ≤ ⌊(n/ω + 1)^(ω-1)⌋`. -/
theorem Lam_le_Kfact (ω n : ℕ) [NeZero ω] : Lam ω n ≤ (Kfact ω n : ℝ) :=
  Lam_le_of_spread ω n (tree_spread ω n)

/-- **`c_ω · B ≤ E` with the paper's `B = 1 + n Λ`**, `Λ = max_j Λ_j` the exact spread
constant, for `n ≥ 1`: the conditional mean of Proposition `prop:tight` and the constant of the
moment bound have the same order, with the constant `c_ω = (ω-1)! / ((2ω-1)! 2^(ω+1))`. -/
theorem cω_mul_exact_bound_le (ω n : ℕ) [NeZero ω] (hn : 1 ≤ n) (u : List Bool)
    (hu : u.length = n) :
    cω ω * (1 + Lam ω n * n)
      ≤ (tree ω n).meanGiven ((aut ω n).nodesAt (ind ω) (Fin.last n)) (pnode u hu.le) := by
  refine le_trans ?_ (cω_mul_bound_le ω n hn u hu)
  refine mul_le_mul_of_nonneg_left ?_ (cω_pos ω).le
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith [mul_le_mul_of_nonneg_right (Lam_le_Kfact ω n) hn0]

/-- The same with `B` written as the constant `μ + Λ L` of Definition `def:const` for the
admissible pair `Λ = Lam ω n`, `L = n` (`tree_spread_exact`). -/
theorem cω_mul_tree_bound_le (ω n : ℕ) [NeZero ω] (hn : 1 ≤ n) (u : List Bool)
    (hu : u.length = n) :
    cω ω * (tree ω n).bound ((aut ω n).nodesAt (ind ω) (Fin.last n)) (cnt ω n : ℝ) (Lam ω n) n
      ≤ (tree ω n).meanGiven ((aut ω n).nodesAt (ind ω) (Fin.last n)) (pnode u hu.le) := by
  rw [tree_bound_eq]
  exact cω_mul_exact_bound_le ω n hn u hu

/-- **`E / B ≥ c_ω`** with the paper's `B = 1 + n Λ`. -/
theorem cω_le_meanGiven_div (ω n : ℕ) [NeZero ω] (hn : 1 ≤ n) (u : List Bool)
    (hu : u.length = n) :
    cω ω ≤ (tree ω n).meanGiven ((aut ω n).nodesAt (ind ω) (Fin.last n)) (pnode u hu.le)
      / (1 + Lam ω n * n) := by
  rw [le_div_iff₀ (exact_bound_pos ω n)]
  exact cω_mul_exact_bound_le ω n hn u hu

/-- `c_ω² / 8 ≤ E² / (8 B²)` with the paper's `B = 1 + n Λ`. -/
theorem cω_sq_le (ω n : ℕ) [NeZero ω] (hn : 1 ≤ n) (u : List Bool) (hu : u.length = n) :
    cω ω ^ 2 / 8
      ≤ (tree ω n).meanGiven ((aut ω n).nodesAt (ind ω) (Fin.last n)) (pnode u hu.le) ^ 2
        / (8 * (1 + Lam ω n * n) ^ 2) := by
  have hB : (0 : ℝ) < 1 + Lam ω n * n := exact_bound_pos ω n
  have hcB := cω_mul_exact_bound_le ω n hn u hu
  have hsq := pow_le_pow_left₀ (mul_nonneg (cω_pos ω).le hB.le) hcB 2
  rw [mul_pow] at hsq
  have h8 : (0 : ℝ) < 8 * (1 + Lam ω n * n) ^ 2 := mul_pos (by norm_num) (pow_pos hB 2)
  rw [div_le_div_iff₀ (by norm_num) h8]
  linarith

/-- **Corollary `cor:cap` on the tightness family with the paper's `B = 1 + n Λ`**: given that
`τ` is retained, the terminal set has more than `E/2` elements with probability at least
`E² / (8 B²) ≥ c_ω² / 8`, a constant depending only on `ω`. -/
theorem cap_tight_exact_const (ω n : ℕ) [NeZero ω] (hn : 1 ≤ n) (u : List Bool)
    (hu : u.length = n) :
    cω ω ^ 2 / 8 * (tree ω n).coins.real {c | (tree ω n).Retained c (pnode u hu.le)}
      ≤ (tree ω n).coins.real ({c | (tree ω n).Retained c (pnode u hu.le)} ∩
          {c | (tree ω n).meanGiven ((aut ω n).nodesAt (ind ω) (Fin.last n)) (pnode u hu.le) / 2
            < ((tree ω n).count ((aut ω n).nodesAt (ind ω) (Fin.last n)) c : ℝ)}) :=
  le_trans (mul_le_mul_of_nonneg_right (cω_sq_le ω n hn u hu) measureReal_nonneg)
    (cap_tight_exact ω n u hu)

end Remark

end Tight

end CountingToSampling

/-! ## Axiom audit -/

section AxiomAudit

open CountingToSampling

#print axioms Tight.exists_indep_set
#print axioms Tight.widthLE_iff
#print axioms Tight.not_widthLE_pred
#print axioms Tight.isGreatest_width
#print axioms Tight.width_exact
#print axioms Tight.Remark.Lam_le_Kfact
#print axioms Tight.Remark.cω_mul_exact_bound_le
#print axioms Tight.Remark.cω_mul_tree_bound_le
#print axioms Tight.Remark.cω_le_meanGiven_div
#print axioms Tight.Remark.cω_sq_le
#print axioms Tight.Remark.cap_tight_exact_const

end AxiomAudit
