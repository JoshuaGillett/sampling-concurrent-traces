import CountingToSampling.CondMean
import CountingToSampling.SeriesExplicit
import CountingToSampling.TightBinaryMoments

/-!
# The function `ζ(a)` of the sharp moment bound

Before Theorem `thm:sharp` the paper defines, for a node `a` with `D(a) > 0`, the number
`ζ(a)` as half the maximum, over the nodes `x ∈ N_q` below `a`, of the weighted loss
`∑ (1 - ρ(y)) μ_y` over the nodes `y ≠ a` of the path from `a` to `x`, and states
`ζ(x) = 0` for `x ∈ N_q`, `ζ(rt) = ζ = L_m / 2` and the recursion `eq:beta`.  `Sharp.lean`
proves the two inductions for an arbitrary upper bound `y` of the weighted losses and never
defines `ζ(a)`.  This file defines it and proves the displayed identities, the paper's form of
the unconditional bound, and the values on the binary tree.

Notation: `T : WTree N`, `S` the target set (`N_q`), `hq` the common weight of its nodes,
`T.wloss S hq a x` the weighted loss of the path from `a` (excluded) to `x` (included),
`T.subMean S hq a = μ_a`, `T.condMeanLoss S hq x = T.wloss S hq root x` the weighted loss of
the root path of `x`, and `L_m = S.sup' hS (T.condMeanLoss S hq)` as in `CondMean.lean`.

## What is proved

* `WTree.zeta S hq a`: **the definition**.  It is
  `((S.filter fun x => T.Anc a x).sup' _ (T.wloss S hq a)) / 2` when some node of `S` lies
  below `a` (`zeta_eq_sup'`), and `0` otherwise (`zeta_of_desc_eq_zero`).
  `wloss_le_two_zeta`, `exists_wloss_eq_two_zeta`, `two_zeta_le`: `2 ζ(a)` is the maximum of
  the weighted losses below `a`, and it is attained.
* **`zeta_of_mem_of_antichain`**, **`zeta_of_mem_of_depth`**: `ζ(x) = 0` for `x ∈ S` when no
  other node of `S` lies below `x`, in particular when all nodes of `S` have one depth.
* **`zeta_root`**: `ζ(root) = L_m / 2`; `bstar_eq_add_two_zeta`: `B* = μ + 2 ζ(root)`.
* **`zeta_rec`** (equation `eq:beta`): for `a ∉ S` with `D(a) ≠ 0`,
  `ζ(a) = max over the children c of a with D(c) ≠ 0 of (ζ(c) + (1 - ρ(c)) μ_c / 2)`.
* **`Φ_le_zeta`**: `E e^{s X_a} ≼ exp (μ_a s / (1 - s ζ(a)))` for every node `a` (the
  unconditional induction of Theorem `thm:sharp` in the paper's form); `Φ_le_zeta_subst` is
  the same with the right side written as a substitution into the exponential series.
  `Φ_root_le_zeta`, `Φ_root_le_Lm`: the first statement of Theorem `thm:sharp`,
  `E e^{sX} ≼ exp (μ s / (1 - s ζ))` with `ζ = L_m / 2`.
  `Ψ_root_le_zeta`, `Ψ_root_le_Q`: the second statement of Theorem `thm:sharp`,
  `E[e^{sX} ; τ ∈ R] ≼ Pr[τ ∈ R] exp (μ s / (1 - s ζ)) / (1 - s ζ)² ≼ Pr[τ ∈ R] / (1 - s B*/2)²`.
  `sharp_moment_bound_zeta`: Theorem `thm:sharp` with `B* = μ + 2 ζ(root)`.
* `LNFA.canonTree_zeta_of_mem`: `ζ(x) = 0` for `x ∈ N_q` in the canonical tree.
* The binary tree (`T.IsBinary n`, `S` the nodes of depth `n`, `hq = 2ⁿ w(root)`):
  `condMeanLoss_level` (the weighted path loss of every node of depth `n` is exactly `n / 2`),
  `sup'_condMeanLoss_level` (`L_m = n / 2`), `zeta_level` (`ζ(a) = (n - depth a) / 4`, by the
  recursion `eq:beta`), `zeta_root_level` (`ζ = n / 4`), `binary_bstar`
  (`B* = μ + L_m = 1 + n / 2`), `binary_bstar_eq_bound` (`B* = B`) and
  `isGreatest_condMean_level` (`1 + n / 2` is the maximum conditional mean).
* The same for `Tight.tree 1 n`, the canonical tree of the two-letter automaton:
  `Tight.prop_binary_wloss`, `Tight.prop_binary_Lm`, `Tight.prop_binary_zeta`,
  `Tight.prop_binary_bstar`, `Tight.prop_binary_bstar_eq_bound`.

## Deviations from the paper

* The paper defines `ζ(a)` only when `D(a) > 0`.  Here `zeta S hq a = 0` when no node of `S`
  lies below `a`; this matches the paper's convention of reading the bound as `1` there
  (`μ_a = 0` and `exp 0 = 1`).
* The target set is any finite set of nodes; the paper's `N_q` lies at one depth.  For that
  reason `ζ(x) = 0` for `x ∈ S` carries the hypothesis that no other node of `S` lies below
  `x` (`zeta_of_mem_of_antichain`); `zeta_of_mem_of_depth` is the paper's situation.
* In `zeta_rec` the hypothesis `a ∉ S` replaces the paper's "`a` of depth less than `ℓ`"; with
  `D(a) ≠ 0` it guarantees that some child `c` has `D(c) ≠ 0`
  (`exists_child_desc_ne_zero`), so the maximum is over a nonempty set (`Finset.sup'`).
* `L_m` is a `Finset.sup'` and needs `S ≠ ∅`.  On the binary tree the set of nodes of depth
  `n` is nonempty (`level_nonempty`); the statements take an arbitrary proof `hS` of this so
  that they can be rewritten along `Tight.level_eq`.
-/

open MeasureTheory ProbabilityTheory PowerSeries
open scoped BigOperators

noncomputable section

namespace CountingToSampling

namespace WTree

open Classical PS

variable {N : Type*} (T : WTree N) [Fintype N]

/-! ## The definition -/

/-- **`ζ(a)`**: half the maximum, over the nodes `x ∈ S` below `a`, of the weighted loss
`∑ (1 - ρ(y)) μ_y` over the nodes `y ≠ a` of the path from `a` to `x`.  It is `0` when no
node of `S` lies below `a` (the paper defines `ζ(a)` only when `D(a) > 0`). -/
def zeta (S : Finset N) (hq : ℝ) (a : N) : ℝ :=
  if h : (S.filter fun x => T.Anc a x).Nonempty then
    (S.filter fun x => T.Anc a x).sup' h (T.wloss S hq a) / 2
  else 0

variable {S : Finset N} {hq : ℝ}

omit [Fintype N] in
lemma filter_anc_nonempty_iff {a : N} :
    (S.filter fun x => T.Anc a x).Nonempty ↔ T.desc S a ≠ 0 := by
  unfold desc
  rw [← Finset.card_pos, Nat.pos_iff_ne_zero]

omit [Fintype N] in
lemma desc_ne_zero_of_anc {a x : N} (hx : x ∈ S) (hax : T.Anc a x) : T.desc S a ≠ 0 :=
  T.filter_anc_nonempty_iff.1 ⟨x, Finset.mem_filter.2 ⟨hx, hax⟩⟩

lemma zeta_eq_sup' {a : N} (h : (S.filter fun x => T.Anc a x).Nonempty) :
    T.zeta S hq a = (S.filter fun x => T.Anc a x).sup' h (T.wloss S hq a) / 2 := by
  unfold zeta
  rw [dite_eq_left h]

/-- `ζ(a) = 0` when no node of `S` lies below `a`. -/
lemma zeta_of_desc_eq_zero {a : N} (h : T.desc S a = 0) : T.zeta S hq a = 0 := by
  have hne : ¬ (S.filter fun x => T.Anc a x).Nonempty := fun hne =>
    T.filter_anc_nonempty_iff.1 hne h
  unfold zeta
  rw [dite_eq_right hne]

/-- `2 ζ(a)` bounds the weighted loss of every path from `a` to a node of `S`. -/
lemma wloss_le_two_zeta {a x : N} (hx : x ∈ S) (hax : T.Anc a x) :
    T.wloss S hq a x ≤ 2 * T.zeta S hq a := by
  have hmem : x ∈ S.filter fun x => T.Anc a x := Finset.mem_filter.2 ⟨hx, hax⟩
  rw [T.zeta_eq_sup' ⟨x, hmem⟩]
  have h := Finset.le_sup' (T.wloss S hq a) hmem
  linarith

/-- The maximum in the definition of `ζ(a)` is attained. -/
lemma exists_wloss_eq_two_zeta {a : N} (h : T.desc S a ≠ 0) :
    ∃ x ∈ S, T.Anc a x ∧ T.wloss S hq a x = 2 * T.zeta S hq a := by
  have hne := T.filter_anc_nonempty_iff.2 h
  obtain ⟨x, hx, hxe⟩ := Finset.exists_mem_eq_sup' hne (T.wloss S hq a)
  obtain ⟨hxS, hax⟩ := Finset.mem_filter.1 hx
  refine ⟨x, hxS, hax, ?_⟩
  rw [T.zeta_eq_sup' hne, hxe]
  ring

/-- `2 ζ(a)` is the least nonnegative bound of the weighted losses below `a`. -/
lemma two_zeta_le {a : N} {y : ℝ} (hy : 0 ≤ y)
    (h : ∀ x ∈ S, T.Anc a x → T.wloss S hq a x ≤ y) : 2 * T.zeta S hq a ≤ y := by
  by_cases hD : T.desc S a = 0
  · rw [T.zeta_of_desc_eq_zero hD, mul_zero]
    exact hy
  · obtain ⟨x, hxS, hax, hxe⟩ := T.exists_wloss_eq_two_zeta (hq := hq) hD
    rw [← hxe]
    exact h x hxS hax

lemma zeta_nonneg (hq0 : 0 < hq) (a : N) : 0 ≤ T.zeta S hq a := by
  by_cases hD : T.desc S a = 0
  · rw [T.zeta_of_desc_eq_zero hD]
  · obtain ⟨x, -, -, hxe⟩ := T.exists_wloss_eq_two_zeta (hq := hq) hD
    have h := T.wloss_nonneg (S := S) hq0 a x
    linarith

/-! ## `ζ(x) = 0` for `x ∈ S` -/

/-- The weighted loss of the empty path. -/
lemma wloss_self (a : N) : T.wloss S hq a a = 0 := by
  rw [wloss, T.path_filter_self, Finset.sum_empty]

/-- **`ζ(x) = 0` for `x ∈ S`**, when no other node of `S` lies below `x`. -/
theorem zeta_of_mem_of_antichain {x : N} (hx : x ∈ S) (hanti : ∀ y ∈ S, T.Anc x y → y = x) :
    T.zeta S hq x = 0 := by
  have h2 : 2 * T.zeta S hq x ≤ 0 := T.two_zeta_le le_rfl fun y hy hxy => by
    rw [hanti y hy hxy, T.wloss_self]
  have h1 := T.wloss_le_two_zeta (hq := hq) hx (T.anc_refl x)
  rw [T.wloss_self] at h1
  linarith

/-- **`ζ(x) = 0` for `x ∈ S`** when all nodes of `S` have the same depth (the paper's
`N_q`). -/
theorem zeta_of_mem_of_depth {ℓ : ℕ} (hd : ∀ y ∈ S, T.depth y = ℓ) {x : N} (hx : x ∈ S) :
    T.zeta S hq x = 0 :=
  T.zeta_of_mem_of_antichain hx fun y hy hxy =>
    (T.anc_eq_of_depth_eq hxy (by rw [hd x hx, hd y hy])).symm

/-! ## `ζ(root) = L_m / 2` -/

/-- The weighted loss from the root is the weighted loss of the root path
(`condMeanLoss` of `CondMean.lean`). -/
lemma wloss_root_eq_condMeanLoss (x : N) : T.wloss S hq T.root x = T.condMeanLoss S hq x := by
  rw [T.wloss_root]
  rfl

/-- **`ζ(root) = ζ = L_m / 2`**, where `L_m = max_{x ∈ S}` of the weighted loss of the root
path of `x` (Definition `def:bstar`). -/
theorem zeta_root (hS : S.Nonempty) :
    T.zeta S hq T.root = S.sup' hS (T.condMeanLoss S hq) / 2 := by
  have hD : T.desc S T.root ≠ 0 := by
    obtain ⟨x₀, hx₀⟩ := hS
    exact T.desc_ne_zero_of_anc hx₀ (T.anc_root x₀)
  obtain ⟨x₁, hx₁S, -, hx₁e⟩ := T.exists_wloss_eq_two_zeta (hq := hq) hD
  have hle : 2 * T.zeta S hq T.root ≤ S.sup' hS (T.condMeanLoss S hq) := by
    rw [← hx₁e, T.wloss_root_eq_condMeanLoss]
    exact Finset.le_sup' (T.condMeanLoss S hq) hx₁S
  have hge : S.sup' hS (T.condMeanLoss S hq) ≤ 2 * T.zeta S hq T.root :=
    Finset.sup'_le hS _ fun x hx => by
      rw [← T.wloss_root_eq_condMeanLoss (S := S) (hq := hq) x]
      exact T.wloss_le_two_zeta hx (T.anc_root x)
  linarith

/-- `B* = μ + L_m = μ + 2 ζ(root)`. -/
theorem bstar_eq_add_two_zeta (hS : S.Nonempty) :
    (S.card : ℝ) * T.w T.root / hq + S.sup' hS (T.condMeanLoss S hq)
      = (S.card : ℝ) * T.w T.root / hq + 2 * T.zeta S hq T.root := by
  rw [T.zeta_root hS]
  ring

/-! ## The recursion `eq:beta` -/

/-- A node outside `S` with a node of `S` below it has a child with a node of `S` below it. -/
lemma exists_child_desc_ne_zero {a : N} (ha : a ∉ S) (hD : T.desc S a ≠ 0) :
    ((T.children a).filter fun c => T.desc S c ≠ 0).Nonempty := by
  obtain ⟨x, hxS, hax⟩ := T.exists_mem_of_desc_ne_zero hD
  have hxa : x ≠ a := fun h => ha (h ▸ hxS)
  obtain ⟨c, hc, hcx⟩ := T.exists_child hax hxa
  exact ⟨c, Finset.mem_filter.2 ⟨hc, T.desc_ne_zero_of_anc hxS hcx⟩⟩

/-- **Equation `eq:beta`.**  For a node `a ∉ S` with `D(a) ≠ 0`,
`ζ(a) = max_{c child of a, D(c) ≠ 0} (ζ(c) + (1 - ρ(c)) μ_c / 2)`. -/
theorem zeta_rec {a : N} (ha : a ∉ S) (hD : T.desc S a ≠ 0) :
    T.zeta S hq a
      = ((T.children a).filter fun c => T.desc S c ≠ 0).sup'
          (T.exists_child_desc_ne_zero ha hD)
          (fun c => T.zeta S hq c + (1 - T.ρ c) * T.subMean S hq c / 2) := by
  apply le_antisymm
  · obtain ⟨x, hxS, hax, hxe⟩ := T.exists_wloss_eq_two_zeta (hq := hq) hD
    have hxa : x ≠ a := fun h => ha (h ▸ hxS)
    obtain ⟨c, hc, hcx⟩ := T.exists_child hax hxa
    have h1 := T.wloss_child (S := S) (hq := hq) hc hcx
    have h2 := T.wloss_le_two_zeta (hq := hq) hxS hcx
    have hmem : c ∈ (T.children a).filter fun c => T.desc S c ≠ 0 :=
      Finset.mem_filter.2 ⟨hc, T.desc_ne_zero_of_anc hxS hcx⟩
    have h3 := Finset.le_sup' (fun c => T.zeta S hq c + (1 - T.ρ c) * T.subMean S hq c / 2)
      hmem
    linarith
  · refine Finset.sup'_le _ _ fun c hc => ?_
    obtain ⟨hc, hcD⟩ := Finset.mem_filter.1 hc
    obtain ⟨x, hxS, hcx, hxe⟩ := T.exists_wloss_eq_two_zeta (hq := hq) hcD
    have h1 := T.wloss_child (S := S) (hq := hq) hc hcx
    have h2 := T.wloss_le_two_zeta (hq := hq) hxS (T.anc_trans (T.anc_of_mem_children hc) hcx)
    linarith

/-! ## The unconditional bound in the paper's form -/

/-- **The unconditional bound of Theorem `thm:sharp`, for every node**:
`E e^{s X_a} ≼ exp (μ_a s / (1 - s ζ(a)))`. -/
theorem Φ_le_zeta (hq0 : 0 < hq) (hw : ∀ x ∈ S, T.w x = hq) (a : N) :
    T.Φ S a ≼ PS.E (T.subMean S hq a) (T.zeta S hq a) := by
  have h0 := T.zeta_nonneg (S := S) hq0 a
  have h := T.Φ_le hq0 hw a (2 * T.zeta S hq a) (by linarith)
    (fun x hx hax => T.wloss_le_two_zeta hx hax)
  rwa [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] at h

/-- The same bound, with the right side written as the composition
`exp ∘ (μ_a s / (1 - ζ(a) s))`. -/
theorem Φ_le_zeta_subst (hq0 : 0 < hq) (hw : ∀ x ∈ S, T.w x = hq) (a : N) :
    T.Φ S a ≼ (exp ℝ).subst (PS.geo (T.subMean S hq a) (T.zeta S hq a)) := by
  rw [← E_eq_subst]
  exact T.Φ_le_zeta hq0 hw a

/-- **Theorem `thm:sharp`, first statement**: `E e^{sX} ≼ exp (μ s / (1 - s ζ))` with
`ζ = ζ(root)`; the left side is the moment series of the number `X` of retained nodes of
`S`. -/
theorem Φ_root_le_zeta (hq0 : 0 < hq) (hw : ∀ x ∈ S, T.w x = hq) :
    T.Φ S T.root ≼ PS.E ((S.card : ℝ) * T.w T.root / hq) (T.zeta S hq T.root) := by
  have h := T.Φ_le_zeta hq0 hw T.root
  rwa [T.subMean_root] at h

/-- **Theorem `thm:sharp`, first statement**, with `ζ = L_m / 2`. -/
theorem Φ_root_le_Lm (hq0 : 0 < hq) (hw : ∀ x ∈ S, T.w x = hq) (hS : S.Nonempty) :
    T.Φ S T.root
      ≼ PS.E ((S.card : ℝ) * T.w T.root / hq) (S.sup' hS (T.condMeanLoss S hq) / 2) := by
  rw [← T.zeta_root hS]
  exact T.Φ_root_le_zeta hq0 hw

/-- **Theorem `thm:sharp`, second statement**:
`E[e^{sX} ; τ ∈ R] ≼ Pr[τ ∈ R] · exp (μ s / (1 - s ζ)) / (1 - s ζ)²` with `ζ = ζ(root)`.
Here `PS.Q ζ = 1 / (1 - ζ s)²` (`PS.Q_mul`) and `T.Ψ S root τ` is the moment series of `X` on
the event that `τ` is retained (`integral_retained_count_pow`). -/
theorem Ψ_root_le_zeta (hq0 : 0 < hq) (hw : ∀ x ∈ S, T.w x = hq) (τ : N) :
    T.Ψ S T.root τ
      ≼ C (T.coins.real {ω | T.Retained ω τ})
        * (PS.Q (T.zeta S hq T.root)
          * PS.E ((S.card : ℝ) * T.w T.root / hq) (T.zeta S hq T.root)) := by
  have h0 := T.zeta_nonneg (S := S) hq0 T.root
  obtain ⟨i, hi⟩ := T.anc_root τ
  have hΨ := T.Ψ_le hq0 hw τ i (2 * T.zeta S hq T.root) (by linarith) (by
    intro x hx _
    rw [hi]
    exact T.wloss_le_two_zeta hx (T.anc_root x))
  rwa [hi, T.pp_root, T.subMean_root, G_eq, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] at hΨ

/-- **Theorem `thm:sharp`, last inequality**:
`E[e^{sX} ; τ ∈ R] ≼ Pr[τ ∈ R] / (1 - s B* / 2)²` with `B* = μ + 2 ζ(root)`. -/
theorem Ψ_root_le_Q (hq0 : 0 < hq) (hw : ∀ x ∈ S, T.w x = hq) (τ : N) :
    T.Ψ S T.root τ
      ≼ C (T.coins.real {ω | T.Retained ω τ})
        * PS.Q (((S.card : ℝ) * T.w T.root / hq + 2 * T.zeta S hq T.root) / 2) := by
  have h0 := T.zeta_nonneg (S := S) hq0 T.root
  have hμ : 0 ≤ (S.card : ℝ) * T.w T.root / hq :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (T.w_pos _).le) hq0.le
  have h1 := T.Ψ_root_le_zeta hq0 hw τ
  have h2 := G_le_Q hμ (by linarith : (0 : ℝ) ≤ 2 * T.zeta S hq T.root)
  rw [G_eq, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] at h2
  exact h1.trans (Le.mul (nonneg_C measureReal_nonneg)
    (nonneg_mul (nonneg_Q h0) (E_nonneg hμ h0)) (Le.rfl' _) h2)

/-- **Theorem `thm:sharp`** with `B* = μ + 2 ζ(root)`:
`E[X^k ; τ ∈ R] ≤ (k + 1)! (B* / 2)^k Pr[τ ∈ R]`. -/
theorem sharp_moment_bound_zeta (hq0 : 0 < hq) (hw : ∀ x ∈ S, T.w x = hq) (τ : N) (k : ℕ) :
    ∫ ω in {ω | T.Retained ω τ}, (T.count S ω : ℝ) ^ k ∂T.coins
      ≤ ((k + 1).factorial : ℝ)
        * (((S.card : ℝ) * T.w T.root / hq + 2 * T.zeta S hq T.root) / 2) ^ k
        * T.coins.real {ω | T.Retained ω τ} := by
  have h0 := T.zeta_nonneg (S := S) hq0 T.root
  refine T.sharp_moment_bound hq0 hw (by linarith) (fun x hx => ?_) τ k
  have h := T.wloss_le_two_zeta (hq := hq) hx (T.anc_root x)
  rw [T.wloss_root] at h
  exact h

/-! ## The binary tree -/

section BinaryTree

variable {T} {n : ℕ}

/-- The binary tree has a node of depth `n`. -/
lemma level_nonempty (hT : T.IsBinary n) : (T.level n).Nonempty := by
  have h := subMean_level hT n T.root (by rw [hT.depth_root]; omega)
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  rw [T.subMean_root, hne, Finset.card_empty] at h
  norm_num at h

/-- **On the binary tree the weighted path loss of every node of depth `n` is exactly
`n / 2`.** -/
theorem condMeanLoss_level (hT : T.IsBinary n) {x : N} (hx : T.depth x = n) :
    T.condMeanLoss (T.level n) (2 ^ n * T.w T.root) x = (n : ℝ) / 2 := by
  have hterm : ∀ v ∈ (T.path x).erase T.root,
      (1 - T.ρ v) * T.condMeanM (T.level n) (2 ^ n * T.w T.root) v = 1 / 2 := by
    intro v hv
    obtain ⟨hne, hvx⟩ := Finset.mem_erase.1 hv
    have hdv := T.anc_depth_le (T.mem_path.1 hvx)
    have hm := subMean_level hT (n - T.depth v) v (by omega)
    unfold subMean at hm
    unfold condMeanM
    rw [hT.rho v hne, hm]
    norm_num
  unfold condMeanLoss
  rw [Finset.sum_congr rfl hterm, Finset.sum_const,
    Finset.card_erase_of_mem (T.ancClosed_path x).root_mem, card_path hT.depth_root x, hx,
    Nat.add_sub_cancel, nsmul_eq_mul]
  ring

/-- **`L_m = n / 2` on the binary tree.** -/
theorem sup'_condMeanLoss_level (hT : T.IsBinary n) (hS : (T.level n).Nonempty) :
    (T.level n).sup' hS (T.condMeanLoss (T.level n) (2 ^ n * T.w T.root)) = (n : ℝ) / 2 := by
  apply le_antisymm
  · exact Finset.sup'_le hS _ fun x hx => (condMeanLoss_level hT (T.mem_level.1 hx)).le
  · obtain ⟨x, hx⟩ := hS
    exact (condMeanLoss_level hT (T.mem_level.1 hx)).symm.le.trans (Finset.le_sup' _ hx)

/-- **`ζ = L_m / 2 = n / 4` on the binary tree.** -/
theorem zeta_root_level (hT : T.IsBinary n) :
    T.zeta (T.level n) (2 ^ n * T.w T.root) T.root = (n : ℝ) / 4 := by
  rw [T.zeta_root (level_nonempty hT), sup'_condMeanLoss_level hT]
  ring

/-- On the binary tree `ζ(a) = (n - depth a) / 4` for every node `a` of depth at most `n`;
the proof is the recursion `eq:beta`. -/
theorem zeta_level (hT : T.IsBinary n) :
    ∀ (m : ℕ) (a : N), T.depth a + m = n →
      T.zeta (T.level n) (2 ^ n * T.w T.root) a = (m : ℝ) / 4 := by
  intro m
  induction m with
  | zero =>
    intro a ha
    have haS : a ∈ T.level n := T.mem_level.2 (by omega)
    rw [T.zeta_of_mem_of_depth (fun y hy => T.mem_level.1 hy) haS]
    simp
  | succ m ih =>
    intro a ha
    have haS : a ∉ T.level n := fun h => by
      have := T.mem_level.1 h
      omega
    have hD : T.desc (T.level n) a ≠ 0 := by
      intro h0
      have hm := subMean_level hT (m + 1) a ha
      rw [subMean, h0] at hm
      norm_num at hm
    have hterm : ∀ c ∈ (T.children a).filter fun c => T.desc (T.level n) c ≠ 0,
        T.zeta (T.level n) (2 ^ n * T.w T.root) c
          + (1 - T.ρ c) * T.subMean (T.level n) (2 ^ n * T.w T.root) c / 2
            = ((m + 1 : ℕ) : ℝ) / 4 := by
      intro c hc
      have hc' := (Finset.mem_filter.1 hc).1
      have hd := T.depth_of_mem_children hc'
      rw [ih c (by omega), hT.rho c (T.mem_children.1 hc').2,
        subMean_level hT m c (by omega)]
      push_cast
      ring
    rw [T.zeta_rec haS hD]
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun c hc => (hterm c hc).le
    · obtain ⟨c, hc⟩ := T.exists_child_desc_ne_zero haS hD
      exact (hterm c hc).symm.le.trans
        (Finset.le_sup'
          (fun c => T.zeta (T.level n) (2 ^ n * T.w T.root) c
            + (1 - T.ρ c) * T.subMean (T.level n) (2 ^ n * T.w T.root) c / 2) hc)

/-- **`B* = μ + L_m = 1 + n / 2` on the binary tree.** -/
theorem binary_bstar (hT : T.IsBinary n) (hS : (T.level n).Nonempty) :
    ((T.level n).card : ℝ) * T.w T.root / (2 ^ n * T.w T.root)
        + (T.level n).sup' hS (T.condMeanLoss (T.level n) (2 ^ n * T.w T.root))
      = 1 + (n : ℝ) / 2 := by
  have hμ : (((T.level n).card : ℝ) * T.w T.root / (2 ^ n * T.w T.root)) = 1 := by
    rw [← T.subMean_root]
    exact subMean_level hT n T.root (by rw [hT.depth_root]; omega)
  rw [hμ, sup'_condMeanLoss_level hT]

/-- **`B* = B` on the binary tree**, with `Λ = 1` and `L = n / 2`. -/
theorem binary_bstar_eq_bound (hT : T.IsBinary n) (hS : (T.level n).Nonempty) :
    ((T.level n).card : ℝ) * T.w T.root / (2 ^ n * T.w T.root)
        + (T.level n).sup' hS (T.condMeanLoss (T.level n) (2 ^ n * T.w T.root))
      = T.bound (T.level n) (2 ^ n * T.w T.root) 1 ((n : ℝ) / 2) := by
  rw [binary_bstar hT hS, binary_bound hT]

/-- On the binary tree `1 + n / 2` is the greatest value of the conditional mean
`E[X | τ ∈ R]` over all nodes `τ`. -/
theorem isGreatest_condMean_level (hT : T.IsBinary n) :
    IsGreatest (Set.range (T.condMean (T.level n))) (1 + (n : ℝ) / 2) := by
  have hw : ∀ x ∈ T.level n, T.w x = 2 ^ n * T.w T.root := fun x hx => by
    rw [w_eq_of_binary hT.rho hT.depth_root x, T.mem_level.1 hx]
  have h := T.isGreatest_condMean hw (level_nonempty hT)
  rwa [binary_bstar hT (level_nonempty hT)] at h

end BinaryTree

end WTree

/-! ## The canonical tree: `ζ(x) = 0` for `x ∈ N_q` -/

namespace LNFA

variable {α Q : Type*} [Finite α] [Finite Q] {A : LNFA α Q} {I : Indep α}

/-- **`ζ(x) = 0` for `x ∈ N_q`** in the canonical tree of a layered automaton: all nodes with
state `q` have depth `level q`. -/
theorem canonTree_zeta_of_mem (h : Q → ℝ) (hpos : ∀ q, 0 < h q)
    (hmono : ∀ {p a q}, A.δ p a q → h p ≤ h q) (q : Q) {x : A.Node I}
    (hx : x ∈ A.nodesAt I q) :
    (A.canonTree I h hpos hmono).zeta (A.nodesAt I q) (h q) x = 0 :=
  (A.canonTree I h hpos hmono).zeta_of_mem_of_depth (ℓ := A.level q)
    (fun y hy => by
      show A.level y.state = A.level q
      rw [mem_nodesAt.1 hy]) hx

end LNFA

/-! ## The canonical tree of the two-letter automaton -/

namespace Tight

open WTree

variable {n : ℕ}

/-- The set of nodes at the last state of the two-letter automaton is not empty. -/
lemma nodesAt_last_nonempty (n : ℕ) : ((aut 1 n).nodesAt (ind 1) (Fin.last n)).Nonempty := by
  rw [← level_eq]
  exact level_nonempty (tree_isBinary n)

/-- **The weighted path loss of every node at the last state is exactly `n / 2`.** -/
theorem prop_binary_wloss (τ : (aut 1 n).Node (ind 1))
    (hτ : τ ∈ (aut 1 n).nodesAt (ind 1) (Fin.last n)) :
    (tree 1 n).condMeanLoss ((aut 1 n).nodesAt (ind 1) (Fin.last n)) (2 ^ n) τ
      = (n : ℝ) / 2 := by
  have h := condMeanLoss_level (tree_isBinary n) ((mem_nodesAt_last_iff τ).1 hτ)
  rwa [tree_w_root, mul_one, level_eq] at h

/-- **`L_m = n / 2`** for the two-letter automaton. -/
theorem prop_binary_Lm (hS : ((aut 1 n).nodesAt (ind 1) (Fin.last n)).Nonempty) :
    ((aut 1 n).nodesAt (ind 1) (Fin.last n)).sup' hS
        ((tree 1 n).condMeanLoss ((aut 1 n).nodesAt (ind 1) (Fin.last n)) (2 ^ n))
      = (n : ℝ) / 2 := by
  apply le_antisymm
  · exact Finset.sup'_le hS _ fun x hx => (prop_binary_wloss x hx).le
  · obtain ⟨x, hx⟩ := hS
    exact (prop_binary_wloss x hx).symm.le.trans (Finset.le_sup' _ hx)

/-- **`ζ = n / 4`** for the two-letter automaton. -/
theorem prop_binary_zeta :
    (tree 1 n).zeta ((aut 1 n).nodesAt (ind 1) (Fin.last n)) (2 ^ n) (tree 1 n).root
      = (n : ℝ) / 4 := by
  have h := zeta_root_level (tree_isBinary n)
  rwa [tree_w_root, mul_one, level_eq] at h

/-- **`B* = μ + L_m = 1 + n / 2`** for the two-letter automaton (`μ = 1`, `L_m = n / 2`). -/
theorem prop_binary_bstar (hS : ((aut 1 n).nodesAt (ind 1) (Fin.last n)).Nonempty) :
    (((aut 1 n).nodesAt (ind 1) (Fin.last n)).card : ℝ) * (tree 1 n).w (tree 1 n).root / 2 ^ n
        + ((aut 1 n).nodesAt (ind 1) (Fin.last n)).sup' hS
            ((tree 1 n).condMeanLoss ((aut 1 n).nodesAt (ind 1) (Fin.last n)) (2 ^ n))
      = 1 + (n : ℝ) / 2 := by
  rw [prop_binary_Lm hS, binary_card_nodesAt, tree_w_root]
  push_cast
  field_simp

/-- **`B* = B = 1 + n / 2`** for the two-letter automaton: the sharp constant, the constant of
Definition `def:const` with `Λ = 1`, `L = n / 2`, and the conditional mean agree. -/
theorem prop_binary_bstar_eq_bound (hS : ((aut 1 n).nodesAt (ind 1) (Fin.last n)).Nonempty) :
    (((aut 1 n).nodesAt (ind 1) (Fin.last n)).card : ℝ) * (tree 1 n).w (tree 1 n).root / 2 ^ n
        + ((aut 1 n).nodesAt (ind 1) (Fin.last n)).sup' hS
            ((tree 1 n).condMeanLoss ((aut 1 n).nodesAt (ind 1) (Fin.last n)) (2 ^ n))
      = (tree 1 n).bound ((aut 1 n).nodesAt (ind 1) (Fin.last n)) (2 ^ n) 1 ((n : ℝ) / 2) := by
  rw [prop_binary_bstar hS, prop_binary_bound.2]

end Tight

end CountingToSampling

#print axioms CountingToSampling.WTree.zeta_of_mem_of_antichain
#print axioms CountingToSampling.WTree.zeta_of_mem_of_depth
#print axioms CountingToSampling.WTree.zeta_root
#print axioms CountingToSampling.WTree.zeta_rec
#print axioms CountingToSampling.WTree.Φ_le_zeta
#print axioms CountingToSampling.WTree.Φ_le_zeta_subst
#print axioms CountingToSampling.WTree.Φ_root_le_Lm
#print axioms CountingToSampling.WTree.Ψ_root_le_zeta
#print axioms CountingToSampling.WTree.Ψ_root_le_Q
#print axioms CountingToSampling.WTree.sharp_moment_bound_zeta
#print axioms CountingToSampling.LNFA.canonTree_zeta_of_mem
#print axioms CountingToSampling.WTree.condMeanLoss_level
#print axioms CountingToSampling.WTree.sup'_condMeanLoss_level
#print axioms CountingToSampling.WTree.zeta_level
#print axioms CountingToSampling.WTree.zeta_root_level
#print axioms CountingToSampling.WTree.binary_bstar
#print axioms CountingToSampling.WTree.binary_bstar_eq_bound
#print axioms CountingToSampling.WTree.isGreatest_condMean_level
#print axioms CountingToSampling.Tight.prop_binary_wloss
#print axioms CountingToSampling.Tight.prop_binary_Lm
#print axioms CountingToSampling.Tight.prop_binary_zeta
#print axioms CountingToSampling.Tight.prop_binary_bstar
#print axioms CountingToSampling.Tight.prop_binary_bstar_eq_bound
