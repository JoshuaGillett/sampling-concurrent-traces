import CountingToSampling.Counter

/-!
# The conditional mean of the count (Lemma `lem:condmean`) and `B* ≤ B`

Notation: `T : WTree N`, `S : Finset N` a set of nodes of common weight `hq`,
`X ω = T.count S ω`, `μ = |S| · w(root) / hq`.

* `WTree.condMeanM S hq y = w y · D(y) / hq`, the quantity `m(y)` of the paper, and
  `WTree.condMeanLoss S hq p = ∑ y ∈ path p, y ≠ root, (1 - ρ y) · m(y)`, the weighted loss of the
  root path of `p`.
* `WTree.attMass_path_eq`: the exact summation by parts
  `A(path p) = |S| · w(root) + ∑ y ∈ path p, y ≠ root, (w y - w (par y)) · D(y)`
  (the inequality version is `Spread.attMass_path_le_aux`).
* `WTree.setIntegral_count_retained_eq`: `E[X ; τ retained] = Pr[τ retained] · (μ + loss(τ))`.
* `WTree.condMean_eq`: `E[X | τ retained] = μ + loss(τ)`, where
  `WTree.condMean S τ = E[X ; τ retained] / Pr[τ retained]`.
* `WTree.condMeanLoss_eq_depth`: if all nodes of `S` have depth `ℓ`, only the nodes of the path
  of depth at most `ℓ` contribute (the upper summation limit `min(d, ℓ)` of the paper).
* `WTree.condMeanLoss_le_of_mem`: a bound for the weighted loss of the paths of the nodes of `S`
  is a bound for the weighted loss of every path.
* `WTree.condMean_le`, `WTree.condMean_eq_of_max`, `WTree.isGreatest_condMean`:
  `B* = μ + max_{x ∈ S} loss(x)` is the maximum of `E[X | τ retained]` over all nodes `τ`, and it
  is attained at a node of `S`.
* `WTree.Spread.condMeanM_le`, `WTree.Spread.condMeanLoss_le`, `WTree.Spread.bstar_le_bound`,
  `WTree.Spread.sup_bstar_le_bound`: `m(y) ≤ Λ`, `loss(p) ≤ Λ · L` and `B* ≤ B`.

No hypothesis that `S` is an antichain is needed: the nodes `y` of a path with `D(y) ≠ 0` always
lie on the root path of one node of `S`, and the other terms vanish.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

namespace CountingToSampling

namespace WTree

open Classical

variable {N : Type*} [Fintype N] (T : WTree N)

/-- The quantity `m(y) = w y · D(y) / hq` of the paper: the expected number of nodes of `S` below
`y` that are joined to `y` by retained edges. -/
def condMeanM (S : Finset N) (hq : ℝ) (y : N) : ℝ := T.w y * (T.desc S y : ℝ) / hq

/-- The weighted loss of the root path of `p`: `∑ (1 - ρ y) · m(y)` over the non-root nodes `y`
of the path. -/
def condMeanLoss (S : Finset N) (hq : ℝ) (p : N) : ℝ :=
  ∑ y ∈ (T.path p).erase T.root, (1 - T.ρ y) * T.condMeanM S hq y

/-- The conditional mean of the count given that `τ` is retained. -/
def condMean (S : Finset N) (τ : N) : ℝ :=
  (∫ ω in {ω | T.Retained ω τ}, (T.count S ω : ℝ) ∂T.coins) / T.coins.real {ω | T.Retained ω τ}

omit [Fintype N] in
lemma condMean_anc_trans {a b c : N} (hab : T.Anc a b) (hbc : T.Anc b c) : T.Anc a c := by
  obtain ⟨i, rfl⟩ := hab
  obtain ⟨j, rfl⟩ := hbc
  exact ⟨i + j, Function.iterate_add_apply _ _ _ _⟩

omit [Fintype N] in
lemma exists_mem_of_desc_ne_zero {S : Finset N} {y : N} (h : T.desc S y ≠ 0) :
    ∃ x ∈ S, T.Anc y x := by
  unfold desc at h
  obtain ⟨x, hx⟩ := Finset.card_ne_zero.1 h
  rw [Finset.mem_filter] at hx
  exact ⟨x, hx.1, hx.2⟩

omit [Fintype N] in
lemma condMeanM_eq_zero {S : Finset N} (hq : ℝ) {y : N} (h : T.desc S y = 0) :
    T.condMeanM S hq y = 0 := by
  unfold condMeanM
  rw [h, Nat.cast_zero, mul_zero, zero_div]

omit [Fintype N] in
lemma condMeanM_nonneg {S : Finset N} {hq : ℝ} (hw : ∀ x ∈ S, T.w x = hq) (y : N) :
    0 ≤ T.condMeanM S hq y := by
  by_cases hd : T.desc S y = 0
  · rw [T.condMeanM_eq_zero hq hd]
  · obtain ⟨x, hx, -⟩ := T.exists_mem_of_desc_ne_zero hd
    have hq0 : 0 < hq := hw x hx ▸ T.w_pos x
    exact div_nonneg (mul_nonneg (T.w_pos y).le (Nat.cast_nonneg _)) hq0.le

omit [Fintype N] in
lemma condMeanLoss_term_nonneg {S : Finset N} {hq : ℝ} (hw : ∀ x ∈ S, T.w x = hq) (y : N) :
    0 ≤ (1 - T.ρ y) * T.condMeanM S hq y :=
  mul_nonneg (sub_nonneg.2 (T.ρ_mem y).2) (T.condMeanM_nonneg hw y)

lemma condMeanLoss_nonneg {S : Finset N} {hq : ℝ} (hw : ∀ x ∈ S, T.w x = hq) (p : N) :
    0 ≤ T.condMeanLoss S hq p :=
  Finset.sum_nonneg fun y _ => T.condMeanLoss_term_nonneg hw y

/-! ### The exact attachment mass of a path -/

/-- **Summation by parts** (the identity in the proof of Lemma `lem:onepath`). -/
theorem attMass_path_eq (S : Finset N) (p : N) :
    T.attMass S (T.path p) = (S.card : ℝ) * T.w T.root
      + ∑ y ∈ (T.path p).erase T.root, (T.w y - T.w (T.par y)) * (T.desc S y : ℝ) := by
  refine T.tree_induction (P := fun p => T.attMass S (T.path p) = (S.card : ℝ) * T.w T.root
      + ∑ y ∈ (T.path p).erase T.root, (T.w y - T.w (T.par y)) * (T.desc S y : ℝ)) ?_ ?_ p
  · rw [T.attMass_path_root, T.path_root, Finset.erase_singleton, Finset.sum_empty, add_zero]
  · intro p hp ih
    have hp' := T.not_mem_path_par hp
    have hp'' : p ∉ (T.path (T.par p)).erase T.root := fun h => hp' (Finset.mem_of_mem_erase h)
    rw [T.path_eq_insert p,
      (T.ancClosed_path (T.par p)).attMass_insert S hp' (T.mem_path.2 (T.anc_refl _)), ih,
      Finset.erase_insert_of_ne hp, Finset.sum_insert hp'']
    ring

/-- The attachment mass of a path, in terms of the weighted loss. -/
theorem attMass_path_div (S : Finset N) (hq : ℝ) (p : N) :
    T.attMass S (T.path p) / hq
      = (S.card : ℝ) * T.w T.root / hq + T.condMeanLoss S hq p := by
  rw [T.attMass_path_eq, add_div, Finset.sum_div]
  congr 1
  unfold condMeanLoss
  refine Finset.sum_congr rfl fun y _ => ?_
  have hwy := (T.w_pos y).ne'
  have h1 : T.w y - T.w (T.par y) = (1 - T.w (T.par y) / T.w y) * T.w y := by
    field_simp
  unfold condMeanM ρ
  rw [h1]
  ring

/-! ### The conditional mean -/

/-- **Conditional mean, integral form** (Lemma `lem:condmean`).
`E[X ; τ retained] = Pr[τ retained] · (μ + ∑ y ∈ path τ, y ≠ root, (1 - ρ y) · m(y))`. -/
theorem setIntegral_count_retained_eq {S : Finset N} {hq : ℝ} (hw : ∀ x ∈ S, T.w x = hq)
    (τ : N) :
    ∫ ω in {ω | T.Retained ω τ}, (T.count S ω : ℝ) ∂T.coins
      = T.coins.real {ω | T.Retained ω τ}
        * ((S.card : ℝ) * T.w T.root / hq
          + ∑ y ∈ (T.path τ).erase T.root, (1 - T.ρ y) * (T.w y * (T.desc S y : ℝ) / hq)) := by
  rw [T.setIntegral_count_retained hw τ, T.attMass_path_div]
  rfl

lemma coins_retained_pos (τ : N) : 0 < T.coins.real {ω | T.Retained ω τ} := by
  rw [T.coins_retained]
  exact div_pos (T.w_pos _) (T.w_pos _)

/-- The conditional mean is the attachment mass of the root path, divided by `hq`
(Lemma `lem:prod`). -/
theorem condMean_eq_attMass {S : Finset N} {hq : ℝ} (hw : ∀ x ∈ S, T.w x = hq) (τ : N) :
    T.condMean S τ = T.attMass S (T.path τ) / hq := by
  unfold condMean
  rw [T.setIntegral_count_retained hw τ, mul_div_cancel_left₀ _ (T.coins_retained_pos τ).ne']

/-- **Conditional mean** (Lemma `lem:condmean`). `E[X | τ retained] = μ + loss(τ)`. -/
theorem condMean_eq {S : Finset N} {hq : ℝ} (hw : ∀ x ∈ S, T.w x = hq) (τ : N) :
    T.condMean S τ = (S.card : ℝ) * T.w T.root / hq + T.condMeanLoss S hq τ := by
  unfold condMean
  rw [T.setIntegral_count_retained hw τ, T.attMass_path_div,
    mul_div_cancel_left₀ _ (T.coins_retained_pos τ).ne']

/-- If all nodes of `S` have depth `ℓ`, only the nodes of depth at most `ℓ` of a path contribute
to its weighted loss: this is the upper summation limit `min(d, ℓ)` of the paper. -/
theorem condMeanLoss_eq_depth {S : Finset N} (hq : ℝ) {ℓ : ℕ} (hd : ∀ x ∈ S, T.depth x = ℓ)
    (τ : N) :
    T.condMeanLoss S hq τ
      = ∑ y ∈ ((T.path τ).erase T.root).filter (fun y => T.depth y ≤ ℓ),
          (1 - T.ρ y) * T.condMeanM S hq y := by
  unfold condMeanLoss
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : T.depth y ≤ ℓ
  · rw [ite_eq_left hy]
  · rw [ite_eq_right hy]
    have hdesc : T.desc S y = 0 := by
      by_contra hne
      obtain ⟨x, hx, hax⟩ := T.exists_mem_of_desc_ne_zero hne
      exact hy (hd x hx ▸ T.anc_depth_le hax)
    rw [T.condMeanM_eq_zero hq hdesc, mul_zero]

/-! ### The maximum of the conditional mean -/

/-- A bound for the weighted loss of the root paths of the nodes of `S` is a bound for the
weighted loss of every root path: the nodes `y` of `path τ` with `D(y) ≠ 0` lie on the root path
of one node of `S`, and the other terms vanish. -/
theorem condMeanLoss_le_of_mem {S : Finset N} {hq Lm : ℝ} (hw : ∀ x ∈ S, T.w x = hq)
    (hLm0 : 0 ≤ Lm) (hLm : ∀ x ∈ S, T.condMeanLoss S hq x ≤ Lm) (τ : N) :
    T.condMeanLoss S hq τ ≤ Lm := by
  by_cases hex : ∃ i : ℕ, T.desc S (T.par^[i] τ) ≠ 0
  · -- the deepest node of the path that has a descendant in `S`
    have hi : T.desc S (T.par^[Nat.find hex] τ) ≠ 0 := Nat.find_spec hex
    obtain ⟨x, hxS, hx⟩ := T.exists_mem_of_desc_ne_zero hi
    refine le_trans ?_ (hLm x hxS)
    have hsub : ((T.path τ).erase T.root).filter (fun y => T.desc S y ≠ 0)
        ⊆ (T.path x).erase T.root := by
      intro y hy
      rw [Finset.mem_filter, Finset.mem_erase] at hy
      obtain ⟨⟨hyr, hyp⟩, hyd⟩ := hy
      obtain ⟨j, hj⟩ := T.mem_path.1 hyp
      have hij : Nat.find hex ≤ j := Nat.find_min' hex (by rw [hj]; exact hyd)
      have hanc : T.Anc y (T.par^[Nat.find hex] τ) := by
        refine ⟨j - Nat.find hex, ?_⟩
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij, hj]
      exact Finset.mem_erase.2 ⟨hyr, T.mem_path.2 (T.condMean_anc_trans hanc hx)⟩
    have hfil : T.condMeanLoss S hq τ
        = ∑ y ∈ ((T.path τ).erase T.root).filter (fun y => T.desc S y ≠ 0),
            (1 - T.ρ y) * T.condMeanM S hq y := by
      unfold condMeanLoss
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : T.desc S y ≠ 0
      · rw [ite_eq_left hy]
      · rw [ite_eq_right hy, T.condMeanM_eq_zero hq (not_not.1 hy), mul_zero]
    rw [hfil]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun y _ _ => T.condMeanLoss_term_nonneg hw y)
  · have hall : ∀ i : ℕ, T.desc S (T.par^[i] τ) = 0 := fun i => by
      by_contra hne
      exact hex ⟨i, hne⟩
    have hzero : T.condMeanLoss S hq τ = 0 := Finset.sum_eq_zero fun y hy => by
      obtain ⟨j, hj⟩ := T.mem_path.1 (Finset.mem_of_mem_erase hy)
      rw [T.condMeanM_eq_zero hq (by rw [← hj]; exact hall j), mul_zero]
    rw [hzero]
    exact hLm0

/-- For every node `τ`, `E[X | τ retained] ≤ μ + L_m`, where `L_m ≥ 0` bounds the weighted loss of
the root paths of the nodes of `S`. -/
theorem condMean_le {S : Finset N} {hq Lm : ℝ} (hw : ∀ x ∈ S, T.w x = hq)
    (hLm0 : 0 ≤ Lm) (hLm : ∀ x ∈ S, T.condMeanLoss S hq x ≤ Lm) (τ : N) :
    T.condMean S τ ≤ (S.card : ℝ) * T.w T.root / hq + Lm := by
  rw [T.condMean_eq hw]
  exact add_le_add le_rfl (T.condMeanLoss_le_of_mem hw hLm0 hLm τ)

/-- The same bound in integral form: `E[X ; τ retained] ≤ Pr[τ retained] · (μ + L_m)`. -/
theorem setIntegral_count_retained_le {S : Finset N} {hq Lm : ℝ} (hw : ∀ x ∈ S, T.w x = hq)
    (hLm0 : 0 ≤ Lm) (hLm : ∀ x ∈ S, T.condMeanLoss S hq x ≤ Lm) (τ : N) :
    ∫ ω in {ω | T.Retained ω τ}, (T.count S ω : ℝ) ∂T.coins
      ≤ T.coins.real {ω | T.Retained ω τ} * ((S.card : ℝ) * T.w T.root / hq + Lm) := by
  rw [T.setIntegral_count_retained hw τ, T.attMass_path_div]
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (T.condMeanLoss_le_of_mem hw hLm0 hLm τ)) measureReal_nonneg

/-- The bound `μ + L_m` is attained at a node of `S` whose weighted loss is `L_m`. -/
theorem condMean_eq_of_max {S : Finset N} {hq Lm : ℝ} (hw : ∀ x ∈ S, T.w x = hq) {x : N}
    (hx : T.condMeanLoss S hq x = Lm) :
    T.condMean S x = (S.card : ℝ) * T.w T.root / hq + Lm := by
  rw [T.condMean_eq hw, hx]

/-- **`B* = max_τ E[X | τ retained]`** (Lemma `lem:condmean`). With
`L_m = max_{x ∈ S} loss(x)`, the number `B* = μ + L_m` is the greatest value of the conditional
mean `E[X | τ retained]` over all nodes `τ`; it is attained at a node of `S`. -/
theorem isGreatest_condMean {S : Finset N} {hq : ℝ} (hw : ∀ x ∈ S, T.w x = hq)
    (hS : S.Nonempty) :
    IsGreatest (Set.range (T.condMean S))
      ((S.card : ℝ) * T.w T.root / hq + S.sup' hS (T.condMeanLoss S hq)) := by
  constructor
  · obtain ⟨x, -, hxe⟩ := Finset.exists_mem_eq_sup' hS (T.condMeanLoss S hq)
    exact ⟨x, T.condMean_eq_of_max hw hxe.symm⟩
  · rintro _ ⟨τ, rfl⟩
    obtain ⟨x₀, hx₀⟩ := hS
    exact T.condMean_le hw
      ((T.condMeanLoss_nonneg hw x₀).trans (Finset.le_sup' (T.condMeanLoss S hq) hx₀))
      (fun x hx => Finset.le_sup' (T.condMeanLoss S hq) hx) τ

/-- The maximum is attained at a node of `S`. -/
theorem exists_mem_condMean_eq_max {S : Finset N} {hq : ℝ} (hw : ∀ x ∈ S, T.w x = hq)
    (hS : S.Nonempty) :
    ∃ x ∈ S, T.condMean S x
      = (S.card : ℝ) * T.w T.root / hq + S.sup' hS (T.condMeanLoss S hq) := by
  obtain ⟨x, hxS, hxe⟩ := Finset.exists_mem_eq_sup' hS (T.condMeanLoss S hq)
  exact ⟨x, hxS, T.condMean_eq_of_max hw hxe.symm⟩

/-! ### `B* ≤ B` -/

variable {T}

/-- `m(y) ≤ Λ`. -/
theorem Spread.condMeanM_le {S : Finset N} {hq Λ L : ℝ} (h : T.Spread S hq Λ L) (y : N) :
    T.condMeanM S hq y ≤ Λ := by
  unfold condMeanM
  rw [div_le_iff₀ h.hq_pos]
  exact h.spread y

/-- `L_m ≤ Λ · L`: the weighted loss of every root path is at most `Λ · L`. -/
theorem Spread.condMeanLoss_le {S : Finset N} {hq Λ L : ℝ} (h : T.Spread S hq Λ L) (p : N) :
    T.condMeanLoss S hq p ≤ Λ * L := by
  have hset : (T.path p).filter (fun y => y ≠ T.root ∧ T.desc S y ≠ 0)
      = ((T.path p).erase T.root).filter (fun y => T.desc S y ≠ 0) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  have hfil : T.condMeanLoss S hq p
      = ∑ y ∈ (T.path p).filter (fun y => y ≠ T.root ∧ T.desc S y ≠ 0),
          (1 - T.ρ y) * T.condMeanM S hq y := by
    unfold condMeanLoss
    rw [hset, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : T.desc S y ≠ 0
    · rw [ite_eq_left hy]
    · rw [ite_eq_right hy, T.condMeanM_eq_zero hq (not_not.1 hy), mul_zero]
  calc T.condMeanLoss S hq p
      = ∑ y ∈ (T.path p).filter (fun y => y ≠ T.root ∧ T.desc S y ≠ 0),
          (1 - T.ρ y) * T.condMeanM S hq y := hfil
    _ ≤ ∑ y ∈ (T.path p).filter (fun y => y ≠ T.root ∧ T.desc S y ≠ 0), (1 - T.ρ y) * Λ :=
        Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (h.condMeanM_le y) (sub_nonneg.2 (T.ρ_mem y).2)
    _ = Λ * ∑ y ∈ (T.path p).filter (fun y => y ≠ T.root ∧ T.desc S y ≠ 0), (1 - T.ρ y) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => mul_comm _ _
    _ ≤ Λ * L := mul_le_mul_of_nonneg_left (h.loss p) h.Λ_nonneg

/-- **`B* ≤ B`**, pathwise: `μ + loss(p) ≤ B = μ + Λ · L` for every node `p`. -/
theorem Spread.bstar_le_bound {S : Finset N} {hq Λ L : ℝ} (h : T.Spread S hq Λ L) (p : N) :
    (S.card : ℝ) * T.w T.root / hq + T.condMeanLoss S hq p ≤ T.bound S hq Λ L := by
  unfold bound
  exact add_le_add le_rfl (h.condMeanLoss_le p)

/-- **`B* ≤ B`**, with `B* = μ + max_{x ∈ S} loss(x)`. -/
theorem Spread.sup_bstar_le_bound {S : Finset N} {hq Λ L : ℝ} (h : T.Spread S hq Λ L)
    (hS : S.Nonempty) :
    (S.card : ℝ) * T.w T.root / hq + S.sup' hS (T.condMeanLoss S hq) ≤ T.bound S hq Λ L := by
  unfold bound
  exact add_le_add le_rfl (Finset.sup'_le hS _ fun x _ => h.condMeanLoss_le x)

/-- Under the hypotheses of the moment bound, `E[X | τ retained] ≤ B* ≤ B` for every `τ`. -/
theorem Spread.condMean_le_bound {S : Finset N} {hq Λ L : ℝ} (h : T.Spread S hq Λ L) (τ : N) :
    T.condMean S τ ≤ T.bound S hq Λ L := by
  rw [T.condMean_eq h.weight]
  exact h.bstar_le_bound τ

end WTree

end CountingToSampling

#print axioms CountingToSampling.WTree.attMass_path_eq
#print axioms CountingToSampling.WTree.setIntegral_count_retained_eq
#print axioms CountingToSampling.WTree.condMean_eq
#print axioms CountingToSampling.WTree.condMeanLoss_eq_depth
#print axioms CountingToSampling.WTree.condMeanLoss_le_of_mem
#print axioms CountingToSampling.WTree.condMean_le
#print axioms CountingToSampling.WTree.setIntegral_count_retained_le
#print axioms CountingToSampling.WTree.isGreatest_condMean
#print axioms CountingToSampling.WTree.exists_mem_condMean_eq_max
#print axioms CountingToSampling.WTree.Spread.condMeanLoss_le
#print axioms CountingToSampling.WTree.Spread.sup_bstar_le_bound
#print axioms CountingToSampling.WTree.Spread.condMean_le_bound
