import CountingToSampling.Sharp

/-!
# The subtree mean `μ_a` is a mean

The paper introduces `μ_a = h(st(a)) D(a) / h(q)` as "the conditional mean number of retained
target descendants of `a`" (Section "Sharper constants"), uses "`E X_a = μ_a`" in the
subsection on subtree generating functions, and says after Definition `def:const` that "the
spread bounds the expected number of target nodes below a retained node".  In `Sharp.lean` the
number `WTree.subMean S hq a = w(a) D(a) / hq` is only a definition.  This file proves the
three statements, for an abstract weighted tree `T`, a target set `S` of nodes of common weight
`hq > 0`, and every node `a`.

## What is proved

* `WTree.ρ_pos`, `WTree.ρ_le_one`, `WTree.ρ_mem_Ioc`: `ρ(x) ∈ (0, 1]`
  (Definition `def:weights`; `Tree.lean` has `ρ x ∈ [0, 1]`).
* **`WTree.integral_sub_eq_subMean`**: `E X_a = μ_a`, that is,
  `∫ ω, (T.sub S a ω : ℝ) ∂T.coins = T.subMean S hq a`, where `X_a = T.sub S a` is the number
  of nodes of `S` below `a` whose coins strictly below `a` are all `true`.
* `WTree.retained_iff_kept`: for `x` below `a`, `x` is retained iff `a` is retained and the
  coins strictly below `a` on the path to `x` are `true`; `WTree.card_retained_below`: on the
  event that `a` is retained, the number of retained nodes of `S` below `a` is `X_a`.
* **`WTree.setIntegral_retained_below`**: the conditional form,
  `E[#{x ∈ S : a ≼ x, x ∈ R} ; a ∈ R] = Pr[a ∈ R] · μ_a`, and
  **`WTree.condMean_retained_below`**: the same divided by `Pr[a ∈ R] > 0`, that is,
  `E[#{x ∈ S : a ≼ x, x ∈ R} | a ∈ R] = μ_a`.
* `WTree.Spread.subMean_le` and `WTree.Spread.condMean_retained_below_le`: under the
  hypotheses of the moment bound, `μ_a ≤ Λ`, so the spread bounds the expected number of
  target nodes below a retained node.

## Deviations from the paper

* The paper assumes that the target nodes `N_q` lie at one depth and states `E X_a = μ_a` for
  nodes `a` of depth at most that depth.  Here `S` is any set of nodes of common weight `hq`
  and `a` is any node (for `a` with no node of `S` below it both sides are `0`).
* Conditional expectations are stated in the form `E[Y ; a ∈ R] = Pr[a ∈ R] · μ_a` and also as
  the quotient `E[Y ; a ∈ R] / Pr[a ∈ R] = μ_a`; `Pr[a ∈ R] = w(root) / w(a) > 0`.
* No hypothesis is added: `0 < hq` and "all nodes of `S` have weight `hq`" are the standing
  assumptions of `Sharp.lean` (in the paper `hq = h(q)` and `S = N_q`).
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

namespace CountingToSampling

namespace WTree

open Classical

variable {N : Type*} (T : WTree N)

/-! ## The retention probability lies in `(0, 1]` -/

/-- The retention probability is positive. -/
theorem ρ_pos (x : N) : 0 < T.ρ x := div_pos (T.w_pos _) (T.w_pos _)

/-- The retention probability is at most `1`. -/
theorem ρ_le_one (x : N) : T.ρ x ≤ 1 := (T.ρ_mem x).2

/-- **`ρ(x) ∈ (0, 1]`** (Definition `def:weights`). -/
theorem ρ_mem_Ioc (x : N) : T.ρ x ∈ Set.Ioc (0 : ℝ) 1 := ⟨T.ρ_pos x, T.ρ_le_one x⟩

/-! ## Retained nodes below a retained node -/

/-- For `x` below `a`: `x` is retained iff `a` is retained and every coin on the path from `a`
(excluded) to `x` (included) is `true`. -/
lemma retained_iff_kept {a x : N} (hax : T.Anc a x) (ω : N → Bool) :
    T.Retained ω x ↔ T.Retained ω a ∧ T.Kept ω a x := by
  constructor
  · intro hR
    refine ⟨fun y hya hne => hR y (T.anc_trans hya hax) hne, hax, fun y hay _ hne => ?_⟩
    refine hR y ‹T.Anc y x› fun hyr => hne ?_
    rw [hyr] at hay ⊢
    exact (T.anc_root_iff.1 hay).symm
  · rintro ⟨hRa, -, hK⟩ y hyx hne
    rcases T.anc_total hyx hax with hya | hay
    · exact hRa y hya hne
    · by_cases hya' : y = a
      · rw [hya']
        refine hRa a (T.anc_refl a) fun har => hne ?_
        rw [hya', har]
      · exact hK y hay hyx hya'

/-- On the event that `a` is retained, the number of retained nodes of `S` below `a` is the
subtree count `X_a`. -/
lemma card_retained_below (S : Finset N) {a : N} {ω : N → Bool} (hR : T.Retained ω a) :
    (S.filter fun x => T.Anc a x ∧ T.Retained ω x).card = T.sub S a ω := by
  unfold sub
  congr 1
  refine Finset.filter_congr fun x _ => ⟨fun h => ((T.retained_iff_kept h.1 ω).1 h.2).2,
    fun h => ⟨h.1, (T.retained_iff_kept h.1 ω).2 ⟨hR, h⟩⟩⟩

variable [Fintype N]

/-- The indicator that `a` is retained reads only the coins of the root path of `a`. -/
lemma depOn_retained (a : N) :
    DepOn (fun ω : N → Bool => if T.Retained ω a then (1 : ℝ) else 0) (T.path a) := by
  intro ω ω' h
  have hiff : T.Retained ω a ↔ T.Retained ω' a := by
    unfold Retained
    refine forall_congr' fun y => imp_congr_right fun hya => imp_congr_right fun _ => ?_
    rw [h y (T.mem_path.2 hya)]
  show (if T.Retained ω a then (1 : ℝ) else 0) = if T.Retained ω' a then (1 : ℝ) else 0
  by_cases hR : T.Retained ω a
  · rw [ite_eq_left hR, ite_eq_left (hiff.1 hR)]
  · rw [ite_eq_right hR, ite_eq_right fun h' => hR (hiff.2 h')]

/-- The root path of `a` and the set of nodes strictly below `a` are disjoint. -/
lemma disjoint_path_sbelow (a : N) : Disjoint (T.path a) (T.sbelow a) := by
  rw [Finset.disjoint_left]
  intro y hy hy'
  obtain ⟨hne, hay⟩ := T.mem_sbelow.1 hy'
  exact hne (T.anc_antisymm (T.mem_path.1 hy) hay)

/-! ## `E X_a = μ_a` -/

/-- **The mean of the subtree count** (`E X_a = μ_a`).  If all nodes of `S` have weight
`hq > 0`, then for every node `a` the expected number of nodes of `S` below `a` whose coins
strictly below `a` are all `true` is `μ_a = w(a) D(a) / hq`. -/
theorem integral_sub_eq_subMean {S : Finset N} {hq : ℝ} (hq0 : 0 < hq)
    (hw : ∀ x ∈ S, T.w x = hq) (a : N) :
    ∫ ω, (T.sub S a ω : ℝ) ∂T.coins = T.subMean S hq a := by
  refine T.children_induction
    (P := fun a => ∫ ω, (T.sub S a ω : ℝ) ∂T.coins = T.subMean S hq a) ?_ a
  intro a ih
  have hrec : (fun ω => (T.sub S a ω : ℝ)) = fun ω => (if a ∈ S then (1 : ℝ) else 0)
      + ∑ c ∈ T.children a, (if ω c = true then (1 : ℝ) else 0) * (T.sub S c ω : ℝ) := by
    funext ω
    rw [T.sub_rec S a ω]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hω : ω c = true
    · simp [hω]
    · simp [hω]
  rw [T.subMean_rec hq0 hw a, hrec, integral_add (integrable_const _) Integrable.of_finite,
    integral_const, probReal_univ, one_smul,
    integral_finsetSum _ (fun c _ => Integrable.of_finite)]
  congr 1
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [T.integral_coin_mul (T.depOn_sub S c) (T.self_not_mem_sbelow c), ih c hc]

/-! ## The conditional form -/

/-- **`μ_a` is the conditional mean number of retained target descendants of `a`**, integral
form: `E[#{x ∈ S : a ≼ x, x ∈ R} ; a ∈ R] = Pr[a ∈ R] · μ_a`. -/
theorem setIntegral_retained_below {S : Finset N} {hq : ℝ} (hq0 : 0 < hq)
    (hw : ∀ x ∈ S, T.w x = hq) (a : N) :
    ∫ ω in {ω | T.Retained ω a},
        ((S.filter fun x => T.Anc a x ∧ T.Retained ω x).card : ℝ) ∂T.coins
      = T.coins.real {ω | T.Retained ω a} * T.subMean S hq a := by
  have hpt : ∀ ω : N → Bool, Set.indicator {ω | T.Retained ω a}
      (fun ω => ((S.filter fun x => T.Anc a x ∧ T.Retained ω x).card : ℝ)) ω
        = (if T.Retained ω a then (1 : ℝ) else 0) * (T.sub S a ω : ℝ) := by
    intro ω
    by_cases hR : T.Retained ω a
    · rw [Set.indicator_of_mem (by exact hR), T.card_retained_below S hR, ite_eq_left hR,
        one_mul]
    · rw [Set.indicator_of_notMem (by exact hR), ite_eq_right hR, zero_mul]
  have hP : ∫ ω, (if T.Retained ω a then (1 : ℝ) else 0) ∂T.coins
      = T.coins.real {ω | T.Retained ω a} := by
    rw [← integral_indicator_one MeasurableSet.of_discrete]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases hR : T.Retained ω a
    · simp [Set.indicator, hR]
    · simp [Set.indicator, hR]
  rw [← integral_indicator MeasurableSet.of_discrete,
    integral_congr_ae (ae_of_all _ hpt),
    T.integral_mul_of_depOn (T.disjoint_path_sbelow a) (T.depOn_retained a) (T.depOn_sub S a),
    hP, T.integral_sub_eq_subMean hq0 hw a]

/-- **`μ_a` is the conditional mean number of retained target descendants of `a`**:
`E[#{x ∈ S : a ≼ x, x ∈ R} | a ∈ R] = μ_a`, the conditional expectation being the quotient
of `E[· ; a ∈ R]` by `Pr[a ∈ R] = w(root) / w(a) > 0`. -/
theorem condMean_retained_below {S : Finset N} {hq : ℝ} (hq0 : 0 < hq)
    (hw : ∀ x ∈ S, T.w x = hq) (a : N) :
    (∫ ω in {ω | T.Retained ω a},
        ((S.filter fun x => T.Anc a x ∧ T.Retained ω x).card : ℝ) ∂T.coins)
        / T.coins.real {ω | T.Retained ω a}
      = T.subMean S hq a := by
  have hpos : 0 < T.coins.real {ω | T.Retained ω a} := by
    rw [T.coins_retained]
    exact div_pos (T.w_pos _) (T.w_pos _)
  rw [T.setIntegral_retained_below hq0 hw a, mul_div_cancel_left₀ _ hpos.ne']

/-! ## The spread bounds the subtree mean -/

variable {T}

/-- `μ_a ≤ Λ`: the spread constant bounds every subtree mean. -/
theorem Spread.subMean_le {S : Finset N} {hq Λ L : ℝ} (h : T.Spread S hq Λ L) (a : N) :
    T.subMean S hq a ≤ Λ := by
  unfold subMean
  rw [div_le_iff₀ h.hq_pos]
  exact h.spread a

/-- **The spread bounds the expected number of target nodes below a retained node**
(the sentence after Definition `def:const`):
`E[#{x ∈ S : a ≼ x, x ∈ R} | a ∈ R] ≤ Λ`. -/
theorem Spread.condMean_retained_below_le {S : Finset N} {hq Λ L : ℝ}
    (h : T.Spread S hq Λ L) (a : N) :
    (∫ ω in {ω | T.Retained ω a},
        ((S.filter fun x => T.Anc a x ∧ T.Retained ω x).card : ℝ) ∂T.coins)
        / T.coins.real {ω | T.Retained ω a}
      ≤ Λ := by
  rw [T.condMean_retained_below h.hq_pos h.weight a]
  exact h.subMean_le a

end WTree

end CountingToSampling

#print axioms CountingToSampling.WTree.ρ_mem_Ioc
#print axioms CountingToSampling.WTree.integral_sub_eq_subMean
#print axioms CountingToSampling.WTree.setIntegral_retained_below
#print axioms CountingToSampling.WTree.condMean_retained_below
#print axioms CountingToSampling.WTree.Spread.condMean_retained_below_le
