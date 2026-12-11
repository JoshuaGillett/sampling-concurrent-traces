import CountingToSampling.AdaptiveBound

/-!
# The product formula in the paper's form, and the path loss `min(ℓ, ln h(q))`

Lemma `lem:prod` of the paper is about the event `U ⊆ R` ("every node of the closed set `U`
is retained").  `Percolation.lean` works with the event `T.E U` ("the coins of the non-root
members of `U` are `true`") and has the conditional probability only in product form for
`T.E (U ∪ path x)`.  This file proves that the two events coincide for a closed `U` and
restates the lemma and its consequence for the attachment mass with the event `U ⊆ R`.
It also proves, for the canonical tree with arbitrary valid weights, that the path loss of
Definition `def:const` can be taken as `L = min(ℓ, ln h(q))`.

Notation: `T : WTree N`, `R = {x | T.Retained ω x}`, `{ω | ∀ y ∈ U, T.Retained ω y}` is the
event `U ⊆ R`, `T.AncClosed U` says that `U` is closed (contains the root and the parent of
each member), `T.att U x` is the attachment point and `T.attMass S U = A(U)`.

## What is proved

* **`WTree.AncClosed.setOf_subset_retained`**: for a closed `U`,
  `{ω | ∀ y ∈ U, T.Retained ω y} = T.E U` (the first sentence of the proof of `lem:prod`).
* **`WTree.AncClosed.coins_subset_retained`**:
  `Pr[U ⊆ R] = ∏ y ∈ U.erase root, ρ y`; `coins_subset_retained_pos`: it is positive.
* **`WTree.AncClosed.coins_subset_retained_inter`**:
  `Pr[U ⊆ R and x ∈ R] = Pr[U ⊆ R] · w(att U x) / w x`, and
  **`WTree.AncClosed.cond_retained`**: `Pr[x ∈ R | U ⊆ R] = w(att U x) / w x`, with Mathlib's
  conditional measure `ProbabilityTheory.cond`.
* **`WTree.AncClosed.setIntegral_count_subset_retained`**:
  `E[X ; U ⊆ R] = Pr[U ⊆ R] · A(U) / hq`, and
  **`WTree.AncClosed.integral_count_cond`**: `E[X | U ⊆ R] = A(U) / hq`
  ("`A(U)/h(q)` is the conditional expectation of `X` given `U ⊆ R`").
* **`LNFA.canonTree_loss_le_min`**: for the canonical tree of a layered automaton with valid
  weights (`h > 0`, `h init = 1`, `h` nondecreasing along transitions) and a reachable state
  `q`, for every node `p`,
  `∑ y ∈ path p, y ≠ root, D(y) ≠ 0, (1 - ρ y) ≤ min (level q) (log (h q))`.
  No accuracy of the weights, no factorization bound and no spread constant is assumed
  (`LNFA.canonTree_spread_log` has the same inequality under those extra hypotheses).

## Deviations from the paper

* The tree is abstract and its root weight need not be `1`: in the paper `w x = h(st(x))` and
  `h(q_I) = 1`.  The formulas are the paper's with `w` in place of `h ∘ st`.
* The conditional statements are given both in product form (`Pr[A ∩ B] = Pr[A] · c`) and with
  `ProbabilityTheory.cond`, the measure `(Pr[A])⁻¹ • Pr.restrict A`.
* In `canonTree_loss_le_min` the state `q` must be reachable (`(A.traces I q).Nonempty`): for
  an unreachable state the sum is `0`, but valid weights do not force `ln h(q) ≥ 0` there.
  In the paper every state is reachable.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

namespace CountingToSampling

namespace WTree

open Classical

variable {N : Type*} {T : WTree N}

/-! ## The event `U ⊆ R` -/

/-- **For a closed set `U`, the event `U ⊆ R` is the event that the coins of all non-root
members of `U` are `true`.** -/
theorem AncClosed.setOf_subset_retained {U : Finset N} (hU : T.AncClosed U) :
    {ω : N → Bool | ∀ y ∈ U, T.Retained ω y} = T.E U := by
  ext ω
  show (∀ y ∈ U, T.Retained ω y) ↔ ∀ y ∈ U, y ≠ T.root → ω y = true
  constructor
  · intro h y hy hne
    exact h y hy y (T.anc_refl y) hne
  · intro h y hy a hay hne
    exact h a (hU.anc_mem hy hay) hne

variable [Fintype N]

/-! ## Lemma `lem:prod` -/

/-- **Product formula** (Lemma `lem:prod`, first formula):
`Pr[U ⊆ R] = ∏_{y ∈ U ∖ {root}} ρ(y)` for a closed set `U`. -/
theorem AncClosed.coins_subset_retained {U : Finset N} (hU : T.AncClosed U) :
    T.coins.real {ω | ∀ y ∈ U, T.Retained ω y} = ∏ y ∈ U.erase T.root, T.ρ y := by
  rw [hU.setOf_subset_retained, T.coins_E, Finset.prod_erase _ T.ρ_root]

/-- `Pr[U ⊆ R] > 0` for a closed set `U`. -/
theorem AncClosed.coins_subset_retained_pos {U : Finset N} (hU : T.AncClosed U) :
    0 < T.coins.real {ω | ∀ y ∈ U, T.Retained ω y} := by
  rw [hU.coins_subset_retained]
  refine Finset.prod_pos fun y _ => ?_
  show 0 < T.w (T.par y) / T.w y
  exact div_pos (T.w_pos _) (T.w_pos _)

/-- **Product formula** (Lemma `lem:prod`, second formula, product form):
`Pr[U ⊆ R and x ∈ R] = Pr[U ⊆ R] · w(att(x; U)) / w(x)` for a closed set `U`. -/
theorem AncClosed.coins_subset_retained_inter {U : Finset N} (hU : T.AncClosed U) (x : N) :
    T.coins.real ({ω | ∀ y ∈ U, T.Retained ω y} ∩ {ω | T.Retained ω x})
      = T.coins.real {ω | ∀ y ∈ U, T.Retained ω y} * (T.w (T.att U x) / T.w x) := by
  rw [hU.setOf_subset_retained, T.retained_eq, ← T.E_union, hU.coins_E_union_path]

/-- **Product formula** (Lemma `lem:prod`, second formula):
`Pr[x ∈ R | U ⊆ R] = w(att(x; U)) / w(x)` for a closed set `U`. -/
theorem AncClosed.cond_retained {U : Finset N} (hU : T.AncClosed U) (x : N) :
    (T.coins[|{ω | ∀ y ∈ U, T.Retained ω y}]).real {ω | T.Retained ω x}
      = T.w (T.att U x) / T.w x := by
  have hpos := hU.coins_subset_retained_pos
  rw [measureReal_def, cond_apply MeasurableSet.of_discrete, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, hU.coins_subset_retained_inter,
    inv_mul_cancel_left₀ hpos.ne']

/-! ## The attachment mass is a conditional expectation -/

/-- **`A(U) / hq` is the conditional expectation of `X` given `U ⊆ R`**, integral form:
`E[X ; U ⊆ R] = Pr[U ⊆ R] · A(U) / hq` for a closed set `U` and a target set `S` of nodes of
common weight `hq`. -/
theorem AncClosed.setIntegral_count_subset_retained {S : Finset N} {hq : ℝ}
    (hw : ∀ x ∈ S, T.w x = hq) {U : Finset N} (hU : T.AncClosed U) :
    ∫ ω in {ω | ∀ y ∈ U, T.Retained ω y}, (T.count S ω : ℝ) ∂T.coins
      = T.coins.real {ω | ∀ y ∈ U, T.Retained ω y} * (T.attMass S U / hq) := by
  have h := T.integral_count_pow hw 1 hU
  simp only [pow_one, T.Mom_succ, T.Mom_zero, mul_one] at h
  rw [hU.setOf_subset_retained, h, attMass, Finset.sum_div]

/-- **`A(U) / hq = E[X | U ⊆ R]`** for a closed set `U` (the paragraph after
Definition `def:const`). -/
theorem AncClosed.integral_count_cond {S : Finset N} {hq : ℝ} (hw : ∀ x ∈ S, T.w x = hq)
    {U : Finset N} (hU : T.AncClosed U) :
    ∫ ω, (T.count S ω : ℝ) ∂T.coins[|{ω | ∀ y ∈ U, T.Retained ω y}] = T.attMass S U / hq := by
  have hpos := hU.coins_subset_retained_pos
  rw [ProbabilityTheory.cond, integral_smul_measure, hU.setIntegral_count_subset_retained hw,
    ENNReal.toReal_inv, ← measureReal_def, smul_eq_mul, inv_mul_cancel_left₀ hpos.ne']

end WTree

/-! ## The path loss of the canonical tree for arbitrary valid weights -/

namespace LNFA

variable {α Q : Type*} [Finite α] [Finite Q] {A : LNFA α Q} {I : Indep α}

open Classical in
/-- **The path loss can be taken as `L = min(ℓ, ln h(q))`** (the paragraph after
Definition `def:const`).  For valid weights `h` (`h > 0`, `h init = 1`, nondecreasing along
transitions) and a reachable state `q`, the sum of `1 - ρ(y)` over the non-root nodes `y` of
any root path of the canonical tree that have a node of `N_q` below them is at most
`min (level q) (log (h q))`.  No accuracy of the weights is assumed. -/
theorem canonTree_loss_le_min (h : Q → ℝ) (hpos : ∀ q, 0 < h q)
    (hmono : ∀ {p a q}, A.δ p a q → h p ≤ h q) (h_init : h A.init = 1) (q : Q)
    (hq : (A.traces I q).Nonempty) (p : A.Node I) :
    ∑ y ∈ ((A.canonTree I h hpos hmono).path p).filter
        (fun y => y ≠ (A.canonTree I h hpos hmono).root
          ∧ (A.canonTree I h hpos hmono).desc (A.nodesAt I q) y ≠ 0),
        (1 - (A.canonTree I h hpos hmono).ρ y)
      ≤ min (A.level q : ℝ) (Real.log (h q)) := by
  refine le_min ?_ ?_
  · refine TreeAux.loss_le (A.canonTree I h hpos hmono) (A.nodesAt I q) (A.level q)
      (fun y hy => ?_) p
    obtain ⟨x, hx, hyx⟩ := TreeAux.exists_of_desc_ne_zero _ hy
    have hxq : x.state = q := mem_nodesAt.1 hx
    have h2 : A.level y.state ≤ A.level x.state := TreeAux.depth_le_of_anc _ hyx
    rw [hxq] at h2
    exact h2
  · have hroot : (A.canonTree I h hpos hmono).w (A.canonTree I h hpos hmono).root = 1 := by
      show h (A.root I).state = 1
      rw [root_state, h_init]
    have h1 : (A.canonTree I h hpos hmono).w (A.canonTree I h hpos hmono).root ≤ h q := by
      rw [hroot]
      exact one_le_h_of_nonempty h_init hmono hq
    have hw : ∀ x ∈ A.nodesAt I q, (A.canonTree I h hpos hmono).w x = h q := fun x hx => by
      show h x.state = h q
      rw [mem_nodesAt.1 hx]
    have hloss := (A.canonTree I h hpos hmono).loss_le_log (A.nodesAt I q) hw h1 p
    rw [hroot, div_one] at hloss
    exact hloss

end LNFA

end CountingToSampling

#print axioms CountingToSampling.WTree.AncClosed.setOf_subset_retained
#print axioms CountingToSampling.WTree.AncClosed.coins_subset_retained
#print axioms CountingToSampling.WTree.AncClosed.coins_subset_retained_inter
#print axioms CountingToSampling.WTree.AncClosed.cond_retained
#print axioms CountingToSampling.WTree.AncClosed.setIntegral_count_subset_retained
#print axioms CountingToSampling.WTree.AncClosed.integral_count_cond
#print axioms CountingToSampling.LNFA.canonTree_loss_le_min
