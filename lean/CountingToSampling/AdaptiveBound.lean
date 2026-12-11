import CountingToSampling.EndToEnd
import CountingToSampling.Sharp

/-!
# The logarithmic path loss and the weight-dependent constant `B̂`

This file formalizes the second bound on the path loss (the paragraph after Definition 5.1,
`def:const`), Corollary 6.4 (`cor:B`) with `L = min(ℓ, ln h(q))`, and the abort bounds of the
sampler (Theorem 8.2, `thm:bias`) with the weight-dependent constant
`B̂ = 1/(1-ε) + K (1+ε)/(1-ε) · min(n, ln h(qF))` in place of `Bbar ε K n`, both with the tails
of Corollary 5.5/5.6 (`4 e^{-M/(2B̂)}`) and with the sharp tails of Corollary 5.12
(`cor:sharptail`, `8 e^{-M/B̂}`).

## Results

* `WTree.w_le_of_anc`: the weights are nondecreasing from an ancestor to a descendant.
* **Path loss** `WTree.loss_le_log`: if every node of `S` has weight `hq` and
  `w(root) ≤ hq`, then for every node `p`
  `∑ y ∈ path p, y ≠ root, D(y) ≠ 0, (1 - ρ y) ≤ log (hq / w(root))`.
  `WTree.loss_le_log_of_nonempty`: the same for a nonempty `S` (then `w(root) ≤ hq` holds).
* `WTree.Spread.wloss_le`: under `Spread S hq Λ L`, the weighted path loss of Definition 5.8
  is at most `Λ L` (the remark `L_m ≤ Λ L` after `def:bstar`).
* **Corollary 6.4** `LNFA.canonTree_spread_log`: for valid weights that are `ε`-accurate at the
  reachable states and a reachable state `q`, the canonical tree satisfies
  `Spread (nodesAt q) (h q) (K (1+ε)/(1-ε)) (min (level q) (log (h q)))`.
* `Bhat ε K n hF = 1/(1-ε) + K (1+ε)/(1-ε) · min n (log hF)`; `Bhat_half`
  (`2 + 3 K min(n, ln hF)` for `ε = 1/2`), `Bhat_le_Bbar`, `Bhat_pos`.
  `LNFA.canonTree_bound_le_hat`: if `q` has a path to `qF`, the constant `B(q)` is at most
  `Bhat ε K n (h qF)`.
* `LNFA.coins_abort_le_of_tails`, `LNFA.coins_abort_le_of_spread`,
  `LNFA.coins_abort_le_sharp_of_spread`: the abort bound of the model for arbitrary spread
  data with `B(q) ≤ B` at every state: `4 e^{-M/(2B)}` and, with the sharp tails, `8 e^{-M/B}`.
* `LNFA.coins_abort_le_hat`, `LNFA.coins_abort_le_sharp`: the two abort bounds with `B̂`,
  when every state has a path to `qF`.
* `LNFA.alg_abort_hat`, `LNFA.alg_abort_sharp`: the same for the imperative procedure.
* `LNFA.alg_attempt_prob_bounds_of_abort`, `LNFA.alg_sampler_uniform_of_abort`: Theorem 8.2
  and Lemma 8.3 from an abstract conditional abort bound `η`.
* `LNFA.alg_attempt_prob_bounds_hat`, `LNFA.alg_sampler_uniform_hat` (hypothesis
  `4 e^{-M/(2B̂)} ≤ η`) and `LNFA.alg_attempt_prob_bounds_sharp`,
  `LNFA.alg_sampler_uniform_sharp` (hypothesis `8 e^{-M/B̂} ≤ η`).

There is no `sorry` and no axiom beyond `propext`, `Classical.choice`, `Quot.sound`.

## Deviations from the paper and added hypotheses

* `WTree.loss_le_log` needs `w(root) ≤ hq` (or `S ≠ ∅`): for an empty target set the sum is
  `0` but `log (hq / w(root))` may be negative.  For the same reason `canonTree_spread_log`
  is stated for a reachable state `q`.
* The versions with `B̂` assume that every state has a path to `qF`
  (`hco : ∀ q, ∃ v, A.Path q v qF`); this is step 1 of Algorithm 4 ("keep the states that
  reach `qF`"), and it is what gives `h(q) ≤ h(qF)`.
* The sharp abort bound takes the weighted path loss `Lm := Λ · L` (the bound `L_m ≤ Λ L`),
  so its constant is the same `B̂` as in the other bound.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

namespace CountingToSampling

/-! ## The path loss is at most `log (hq / w(root))` -/

namespace WTree

variable {N : Type*} (T : WTree N)

/-- The weights are nondecreasing from an ancestor to a descendant. -/
lemma w_le_of_anc {a x : N} (h : T.Anc a x) : T.w a ≤ T.w x := by
  obtain ⟨i, rfl⟩ := h
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (T.w_mono _).trans ih

/-- A node above a node with a descendant in `S` has a descendant in `S`. -/
lemma desc_par_ne_zero {S : Finset N} {y : N} (h : T.desc S y ≠ 0) :
    T.desc S (T.par y) ≠ 0 := by
  classical
  obtain ⟨x, hx, hyx⟩ := TreeAux.exists_of_desc_ne_zero T h
  exact Finset.card_ne_zero.2 ⟨x, Finset.mem_filter.2 ⟨hx, T.anc_par_left hyx⟩⟩

/-- A node with a descendant in `S` has weight at most the common weight of the nodes of
`S`. -/
lemma w_le_of_desc_ne_zero {S : Finset N} {hq : ℝ} (hw : ∀ x ∈ S, T.w x = hq) {y : N}
    (h : T.desc S y ≠ 0) : T.w y ≤ hq := by
  obtain ⟨x, hx, hyx⟩ := TreeAux.exists_of_desc_ne_zero T h
  exact (T.w_le_of_anc hyx).trans (hw x hx).le

variable [Fintype N]

/-- **The path loss is at most `ln (hq / w(root))`** (the paragraph after Definition 5.1).
If every node of `S` has weight `hq` and `w(root) ≤ hq`, then for every node `p` the sum of
`1 - ρ y` over the non-root nodes `y` of the root path of `p` that have a descendant in `S` is
at most `log (hq / w(root))`: these nodes form an initial segment of the path, `1 - ρ ≤ -ln ρ`,
the sum of `-ln ρ` telescopes to `ln (w(y*) / w(root))` for the last such node `y*`, and
`w(y*) ≤ hq` because `y*` is an ancestor of a node of `S`. -/
theorem loss_le_log (S : Finset N) {hq : ℝ} (hw : ∀ x ∈ S, T.w x = hq)
    (hroot : T.w T.root ≤ hq) (p : N)
    [DecidablePred fun y => y ≠ T.root ∧ T.desc S y ≠ 0] :
    ∑ y ∈ (T.path p).filter (fun y => y ≠ T.root ∧ T.desc S y ≠ 0), (1 - T.ρ y)
      ≤ Real.log (hq / T.w T.root) := by
  classical
  have hr : 0 < T.w T.root := T.w_pos T.root
  have hq0 : 0 < hq := hr.trans_le hroot
  have key : ∀ p,
      (∑ y ∈ (T.path p).filter (fun y => y ≠ T.root ∧ T.desc S y ≠ 0), (1 - T.ρ y)
          ≤ Real.log hq - Real.log (T.w T.root)) ∧
        (T.desc S p ≠ 0 →
          ∑ y ∈ (T.path p).filter (fun y => y ≠ T.root ∧ T.desc S y ≠ 0), (1 - T.ρ y)
            ≤ Real.log (T.w p) - Real.log (T.w T.root)) := by
    intro p
    refine T.tree_induction (P := fun p =>
      (∑ y ∈ (T.path p).filter (fun y => y ≠ T.root ∧ T.desc S y ≠ 0), (1 - T.ρ y)
          ≤ Real.log hq - Real.log (T.w T.root)) ∧
        (T.desc S p ≠ 0 →
          ∑ y ∈ (T.path p).filter (fun y => y ≠ T.root ∧ T.desc S y ≠ 0), (1 - T.ρ y)
            ≤ Real.log (T.w p) - Real.log (T.w T.root))) ?_ ?_ p
    · have h0 : (T.path T.root).filter (fun y => y ≠ T.root ∧ T.desc S y ≠ 0) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun y hy hcon => ?_
        rw [T.path_root, Finset.mem_singleton] at hy
        exact hcon.1 hy
      rw [h0, Finset.sum_empty]
      exact ⟨sub_nonneg.2 (Real.log_le_log hr hroot), fun _ => (sub_self _).ge⟩
    · intro p hp ih
      obtain ⟨ih1, ih2⟩ := ih
      have hp' := T.not_mem_path_par hp
      rw [T.path_eq_insert p, Finset.sum_filter, Finset.sum_insert hp', ← Finset.sum_filter]
      by_cases hd : T.desc S p = 0
      · have hc : ¬ (p ≠ T.root ∧ T.desc S p ≠ 0) := fun hcon => hcon.2 hd
        rw [ite_eq_right hc, zero_add]
        exact ⟨ih1, fun hne => absurd hd hne⟩
      · have hc : p ≠ T.root ∧ T.desc S p ≠ 0 := ⟨hp, hd⟩
        rw [ite_eq_left hc]
        have hwp : 0 < T.w p := T.w_pos p
        have hwpar : 0 < T.w (T.par p) := T.w_pos _
        have hρ : 1 - T.ρ p ≤ Real.log (T.w p) - Real.log (T.w (T.par p)) := by
          have h1 := Real.log_le_sub_one_of_pos (div_pos hwpar hwp)
          rw [Real.log_div hwpar.ne' hwp.ne'] at h1
          unfold ρ
          linarith
        have h2 := ih2 (T.desc_par_ne_zero hd)
        have h3 : Real.log (T.w p) ≤ Real.log hq :=
          Real.log_le_log hwp (T.w_le_of_desc_ne_zero hw hd)
        exact ⟨by linarith, fun _ => by linarith⟩
  rw [Real.log_div hq0.ne' hr.ne']
  exact (key p).1

/-- The path loss is at most `ln (hq / w(root))` for a nonempty target set of common weight
`hq`. -/
theorem loss_le_log_of_nonempty {S : Finset N} (hS : S.Nonempty) {hq : ℝ}
    (hw : ∀ x ∈ S, T.w x = hq) (p : N)
    [DecidablePred fun y => y ≠ T.root ∧ T.desc S y ≠ 0] :
    ∑ y ∈ (T.path p).filter (fun y => y ≠ T.root ∧ T.desc S y ≠ 0), (1 - T.ρ y)
      ≤ Real.log (hq / T.w T.root) := by
  obtain ⟨x, hx⟩ := hS
  exact T.loss_le_log S hw ((T.w_le_of_anc (T.anc_root x)).trans (hw x hx).le) p

variable {T}

open Classical in
/-- **`L_m ≤ Λ L`**: under the hypotheses of the moment bound, the weighted path loss
`∑ (1 - ρ v) m(v)`, `m(v) = w(v) D(v) / hq`, of every root path is at most `Λ L`, because
`m(v) ≤ Λ` and `m(v) = 0` when `v` has no descendant in `S`. -/
lemma Spread.wloss_le {S : Finset N} {hq Λ L : ℝ} (h : T.Spread S hq Λ L) (x : N) :
    ∑ v ∈ (T.path x).erase T.root, (1 - T.ρ v) * (T.w v * (T.desc S v : ℝ) / hq) ≤ Λ * L := by
  classical
  have hsub : (T.path x).filter (fun y => y ≠ T.root ∧ T.desc S y ≠ 0)
      ⊆ (T.path x).erase T.root := by
    intro v hv
    obtain ⟨hv1, hv2, -⟩ := Finset.mem_filter.1 hv
    exact Finset.mem_erase.2 ⟨hv2, hv1⟩
  have hzero : ∀ v ∈ (T.path x).erase T.root,
      v ∉ (T.path x).filter (fun y => y ≠ T.root ∧ T.desc S y ≠ 0) →
        (1 - T.ρ v) * (T.w v * (T.desc S v : ℝ) / hq) = 0 := by
    intro v hv hnot
    obtain ⟨hv1, hv2⟩ := Finset.mem_erase.1 hv
    have hd : T.desc S v = 0 := by
      by_contra hd
      exact hnot (Finset.mem_filter.2 ⟨hv2, hv1, hd⟩)
    rw [hd, Nat.cast_zero, mul_zero, zero_div, mul_zero]
  rw [← Finset.sum_subset hsub hzero]
  calc ∑ v ∈ (T.path x).filter (fun y => y ≠ T.root ∧ T.desc S y ≠ 0),
        (1 - T.ρ v) * (T.w v * (T.desc S v : ℝ) / hq)
      ≤ ∑ v ∈ (T.path x).filter (fun y => y ≠ T.root ∧ T.desc S y ≠ 0), Λ * (1 - T.ρ v) := by
        refine Finset.sum_le_sum fun v _ => ?_
        rw [mul_comm Λ]
        refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 (T.ρ_mem v).2)
        rw [div_le_iff₀ h.hq_pos]
        exact h.spread v
    _ = Λ * ∑ v ∈ (T.path x).filter (fun y => y ≠ T.root ∧ T.desc S y ≠ 0), (1 - T.ρ v) := by
        rw [Finset.mul_sum]
    _ ≤ Λ * L := mul_le_mul_of_nonneg_left (h.loss x) h.Λ_nonneg

end WTree

/-! ## The weight-dependent constant -/

/-- **The weight-dependent constant** `B̂ = 1/(1-ε) + K (1+ε)/(1-ε) · min(n, ln hF)`, where
`hF = h(qF)` is the weight of the final state (Corollary 6.4 and step 3 of Algorithm 4). -/
def Bhat (ε : ℝ) (K n : ℕ) (hF : ℝ) : ℝ :=
  1 / (1 - ε) + (K : ℝ) * (1 + ε) / (1 - ε) * min (n : ℝ) (Real.log hF)

/-- `B̂ ≤ B̄`: the adaptive constant is at most the non-adaptive one. -/
lemma Bhat_le_Bbar {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (K n : ℕ) (hF : ℝ) :
    Bhat ε K n hF ≤ Bbar ε K n := by
  have hε : 0 < 1 - ε := by linarith
  have hΛ : 0 ≤ (K : ℝ) * (1 + ε) / (1 - ε) := by positivity
  unfold Bhat Bbar
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (min_le_left _ _) hΛ)

/-- `1/(1-ε) ≤ B̂` when `hF ≥ 1`. -/
lemma one_div_le_Bhat {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (K n : ℕ) {hF : ℝ} (h1 : 1 ≤ hF) :
    1 / (1 - ε) ≤ Bhat ε K n hF := by
  have hε : 0 < 1 - ε := by linarith
  have hΛ : 0 ≤ (K : ℝ) * (1 + ε) / (1 - ε) := by positivity
  have hmin : 0 ≤ min (n : ℝ) (Real.log hF) := le_min (Nat.cast_nonneg n) (Real.log_nonneg h1)
  unfold Bhat
  linarith [mul_nonneg hΛ hmin]

lemma Bhat_pos {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (K n : ℕ) {hF : ℝ} (h1 : 1 ≤ hF) :
    0 < Bhat ε K n hF := by
  have hε : 0 < 1 - ε := by linarith
  exact lt_of_lt_of_le (by positivity) (one_div_le_Bhat hε0 hε1 K n h1)

/-- For `ε = 1/2`: `B̂ = 2 + 3 K min(n, ln hF)`. -/
lemma Bhat_half (K n : ℕ) (hF : ℝ) :
    Bhat (1 / 2) K n hF = 2 + 3 * K * min (n : ℝ) (Real.log hF) := by
  have h : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [Bhat, h]
  ring

namespace LNFA

section Model

variable {α Q : Type*} [Finite α] [Finite Q] {A : LNFA α Q} {I : Indep α} {h : Q → ℝ}
  {hpos : ∀ q, 0 < h q} {hmono : ∀ {p a q}, A.δ p a q → h p ≤ h q}

omit [Finite α] [Finite Q] in
/-- Monotone weights are nondecreasing along paths. -/
lemma h_le_of_path (hmono : ∀ {p a q}, A.δ p a q → h p ≤ h q) {p q : Q} {v : List α}
    (hv : A.Path p v q) : h p ≤ h q := by
  induction hv with
  | nil => exact le_rfl
  | snoc _ hδ ih => exact ih.trans (hmono hδ)

omit [Finite α] [Finite Q] in
/-- Monotone weights with `h init = 1` are at least `1` at every reachable state. -/
lemma one_le_h_of_nonempty (h_init : h A.init = 1) (hmono : ∀ {p a q}, A.δ p a q → h p ≤ h q)
    {q : Q} (hq : (A.traces I q).Nonempty) : 1 ≤ h q := by
  obtain ⟨t, w, hw, -⟩ := hq
  induction hw with
  | nil => exact h_init.ge
  | snoc _ hδ ih => exact ih.trans (hmono hδ)

/-- **Corollary 6.4 with the logarithmic path loss.**  Suppose `0 ≤ ε < 1`, the weights are
monotone with `h init = 1` and `(1 ± ε)`-accurate at every reachable state, and `K` is a
factorization bound for the traces of the reachable state `q`.  Then the canonical tree
satisfies the hypothesis `WTree.Spread` of the moment bound for the target set `nodesAt q`,
with `Λ = K (1 + ε) / (1 - ε)` and path loss `L = min (level q) (ln h(q))`. -/
theorem canonTree_spread_log (h : Q → ℝ) (hpos : ∀ q, 0 < h q)
    (hmono : ∀ {p a q}, A.δ p a q → h p ≤ h q) (h_init : h A.init = 1) (K : ℕ) (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (q : Q) (hq : (A.traces I q).Nonempty)
    (hh : ∀ q', (A.traces I q').Nonempty →
      (1 - ε) * (A.C I q' : ℝ) ≤ h q' ∧ h q' ≤ (1 + ε) * (A.C I q' : ℝ))
    (hK : ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t) :
    (A.canonTree I h hpos hmono).Spread (A.nodesAt I q) (h q) (K * (1 + ε) / (1 - ε))
      (min (A.level q : ℝ) (Real.log (h q))) := by
  have hs := canonTree_spread h hpos hmono K ε hε0 hε1 q hh hK
  refine ⟨hs.hq_pos, hs.weight, hs.spread, fun p => le_min (hs.loss p) ?_⟩
  classical
  have hroot : (A.canonTree I h hpos hmono).w (A.canonTree I h hpos hmono).root = 1 := by
    show h (A.root I).state = 1
    rw [root_state, h_init]
  have h1 : (A.canonTree I h hpos hmono).w (A.canonTree I h hpos hmono).root ≤ h q := by
    rw [hroot]
    exact one_le_h_of_nonempty h_init hmono hq
  have hloss := (A.canonTree I h hpos hmono).loss_le_log (A.nodesAt I q) hs.weight h1 p
  rw [hroot, div_one] at hloss
  exact hloss

/-- **The constant of every state that reaches `qF` is at most `B̂`** (Corollary 6.4 and the
proof of Theorem 10.1): `h(q) ≤ h(qF)` along a path, and `C(q)/h(q) ≤ 1/(1-ε)`. -/
lemma canonTree_bound_le_hat (h_init : h A.init = 1) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hh : ∀ q', (A.traces I q').Nonempty →
      (1 - ε) * (A.C I q' : ℝ) ≤ h q' ∧ h q' ≤ (1 + ε) * (A.C I q' : ℝ))
    (K : ℕ) {n : ℕ} (hn : ∀ q, A.level q ≤ n) {q qF : Q} {v : List α}
    (hv : A.Path q v qF) :
    (A.canonTree I h hpos hmono).bound (A.nodesAt I q) (h q) (K * (1 + ε) / (1 - ε))
      (min (A.level q : ℝ) (Real.log (h q))) ≤ Bhat ε K n (h qF) := by
  have hε : 0 < 1 - ε := by linarith
  have hΛ : 0 ≤ (K : ℝ) * (1 + ε) / (1 - ε) := by positivity
  have hlev : (A.level q : ℝ) ≤ n := by exact_mod_cast hn q
  have hlog : Real.log (h q) ≤ Real.log (h qF) :=
    Real.log_le_log (hpos q) (h_le_of_path hmono hv)
  rw [canonTree_bound, h_init, mul_one, Bhat]
  exact add_le_add (C_div_le hε1 (hpos q) hh)
    (mul_le_mul_of_nonneg_left (min_le_min hlev hlog) hΛ)

/-! ## The abort bound of the model, from the two tails -/

/-- **The two ways to abort.**  If, given that the target `t` is retained, the terminal set has
at least `M` elements with probability at most `c`, and the generation run needs at least
`|δ| M` queries with probability at most `c`, then the run aborts with probability at most
`2 c`. -/
lemma coins_abort_le_of_tails (h_init : h A.init = 1) (qF : Q) (M : ℕ) (t : A.Tgt I qF)
    {c : ℝ} (hc : 0 ≤ c)
    (h1 : (A.canonTree I h hpos hmono).coins.real
        ({ω | (A.canonTree I h hpos hmono).Retained ω t.1} ∩
          {ω | (M : ℝ) ≤ ((A.canonTree I h hpos hmono).count (A.nodesAt I qF) ω : ℝ)})
      ≤ c * (A.canonTree I h hpos hmono).coins.real
          {ω | (A.canonTree I h hpos hmono).Retained ω t.1})
    (h2 : Nonempty A.Trans → (A.canonTree I h hpos hmono).coins.real
        ({ω | (A.canonTree I h hpos hmono).Retained ω t.1} ∩
          {ω | (Fintype.card A.Trans : ℝ) * M
            ≤ ∑ j : A.Trans, ((A.canonTree I h hpos hmono).count (A.nodesAt I j.1.1) ω : ℝ)})
      ≤ c * (A.canonTree I h hpos hmono).coins.real
          {ω | (A.canonTree I h hpos hmono).Retained ω t.1}) :
    (A.canonTree I h hpos hmono).coins.real
        ({ω | t ∈ A.termSet I h hpos hmono qF ω} \ A.okSet I h hpos hmono qF M)
      ≤ 2 * c * (1 / h qF) := by
  classical
  have hset : {ω | t ∈ A.termSet I h hpos hmono qF ω}
      = {ω | (A.canonTree I h hpos hmono).Retained ω t.1} := by
    ext ω
    exact mem_termSet
  have hG : (A.canonTree I h hpos hmono).coins.real
      {ω | (A.canonTree I h hpos hmono).Retained ω t.1} = 1 / h qF := by
    rw [← hset, coins_mem_termSet, h_init]
  rw [hG] at h1 h2
  rw [hset]
  have hsub : {ω | (A.canonTree I h hpos hmono).Retained ω t.1} \ A.okSet I h hpos hmono qF M
      ⊆ ({ω | (A.canonTree I h hpos hmono).Retained ω t.1} ∩
          {ω | (M : ℝ) ≤ ((A.canonTree I h hpos hmono).count (A.nodesAt I qF) ω : ℝ)}) ∪
        ({ω | (A.canonTree I h hpos hmono).Retained ω t.1} ∩
          {ω | (Fintype.card A.Trans : ℝ) * M < A.queries I h hpos hmono ω}) := by
    rintro ω ⟨hω, hnok⟩
    by_cases hc' : (A.canonTree I h hpos hmono).count (A.nodesAt I qF) ω ≤ M
    · exact Or.inr ⟨hω, not_le.1 fun hq => hnok ⟨hc', hq⟩⟩
    · exact Or.inl ⟨hω, by exact_mod_cast (not_le.1 hc').le⟩
  have h2' : (A.canonTree I h hpos hmono).coins.real
      ({ω | (A.canonTree I h hpos hmono).Retained ω t.1} ∩
        {ω | (Fintype.card A.Trans : ℝ) * M < A.queries I h hpos hmono ω})
      ≤ c * (1 / h qF) := by
    rcases isEmpty_or_nonempty A.Trans with hJ | hJ
    · have hempty : {ω | (A.canonTree I h hpos hmono).Retained ω t.1} ∩
          {ω | (Fintype.card A.Trans : ℝ) * M < A.queries I h hpos hmono ω} = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.2 fun ω hω => ?_
        have hlt : (Fintype.card A.Trans : ℝ) * M < A.queries I h hpos hmono ω := hω.2
        rw [queries, Finset.univ_eq_empty, Finset.sum_empty, Fintype.card_eq_zero,
          Nat.cast_zero, zero_mul] at hlt
        exact lt_irrefl _ hlt
      rw [hempty, measureReal_empty]
      have := hpos qF
      positivity
    · refine (measureReal_mono (Set.inter_subset_inter_right _ fun ω hω => ?_)).trans (h2 hJ)
      exact le_of_lt
        (show (Fintype.card A.Trans : ℝ) * M < A.queries I h hpos hmono ω from hω)
  calc (A.canonTree I h hpos hmono).coins.real
        ({ω | (A.canonTree I h hpos hmono).Retained ω t.1} \ A.okSet I h hpos hmono qF M)
      ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ c * (1 / h qF) + c * (1 / h qF) := add_le_add h1 h2'
    _ = 2 * c * (1 / h qF) := by ring

/-- **Conditional abort probability from arbitrary spread data** (Corollaries 5.5 and 5.6).
If every state `q` satisfies the hypothesis of the moment bound with constants `Λ q`, `L q`
and `B(q) = μ(q) + Λ q · L q ≤ B`, then, given that the target `t` is retained, the run aborts
with probability at most `4 exp (-M / (2 B))`. -/
lemma coins_abort_le_of_spread (h_init : h A.init = 1) {Λ L : Q → ℝ}
    (hspread : ∀ q, (A.canonTree I h hpos hmono).Spread (A.nodesAt I q) (h q) (Λ q) (L q))
    {B : ℝ} (hB : 0 < B)
    (hbound : ∀ q, (A.canonTree I h hpos hmono).bound (A.nodesAt I q) (h q) (Λ q) (L q) ≤ B)
    (qF : Q) (M : ℕ) (t : A.Tgt I qF) :
    (A.canonTree I h hpos hmono).coins.real
        ({ω | t ∈ A.termSet I h hpos hmono qF ω} \ A.okSet I h hpos hmono qF M)
      ≤ 4 * Real.exp (-(M : ℝ) / (2 * B)) * (1 / h qF) := by
  have hc : 0 ≤ 2 * Real.exp (-(M : ℝ) / (2 * B)) := by positivity
  refine (coins_abort_le_of_tails h_init qF M t hc ?_ fun hJ => ?_).trans (le_of_eq (by ring))
  · have := (A.canonTree I h hpos hmono).total_tail_bound (J := Unit)
      (fun _ => A.nodesAt I qF) (fun _ => h qF) (fun _ => Λ qF) (fun _ => L qF)
      (fun _ => hspread qF) hB (fun _ => hbound qF) t.1 (M : ℝ)
    simpa only [Fintype.card_unit, Nat.cast_one, one_mul, Finset.univ_unique,
      Finset.sum_singleton] using this
  · exact (A.canonTree I h hpos hmono).total_tail_bound (J := A.Trans)
      (fun j => A.nodesAt I j.1.1) (fun j => h j.1.1) (fun j => Λ j.1.1) (fun j => L j.1.1)
      (fun j => hspread j.1.1) hB (fun j => hbound j.1.1) t.1 (M : ℝ)

/-- **Conditional abort probability with the sharp tails** (Corollary 5.12).  Under the
hypotheses of `coins_abort_le_of_spread`, given that the target `t` is retained, the run aborts
with probability at most `8 exp (-M / B)`: two terms `4 exp (-M / B)`, for the terminal set and
for the number of queries.  The weighted path loss is bounded by `Λ q · L q`. -/
lemma coins_abort_le_sharp_of_spread (h_init : h A.init = 1) {Λ L : Q → ℝ}
    (hspread : ∀ q, (A.canonTree I h hpos hmono).Spread (A.nodesAt I q) (h q) (Λ q) (L q))
    {B : ℝ} (hB : 0 < B)
    (hbound : ∀ q, (A.canonTree I h hpos hmono).bound (A.nodesAt I q) (h q) (Λ q) (L q) ≤ B)
    (qF : Q) (M : ℕ) (t : A.Tgt I qF) :
    (A.canonTree I h hpos hmono).coins.real
        ({ω | t ∈ A.termSet I h hpos hmono qF ω} \ A.okSet I h hpos hmono qF M)
      ≤ 8 * Real.exp (-(M : ℝ) / B) * (1 / h qF) := by
  have hc : 0 ≤ 4 * Real.exp (-(M : ℝ) / B) := by positivity
  refine (coins_abort_le_of_tails h_init qF M t hc ?_ fun hJ => ?_).trans (le_of_eq (by ring))
  · have := (A.canonTree I h hpos hmono).sharp_total_tail_bound (J := Unit)
      (fun _ => A.nodesAt I qF) (fun _ => h qF) (fun _ => Λ qF * L qF)
      (fun _ => (hspread qF).hq_pos) (fun _ => (hspread qF).weight)
      (fun _ => mul_nonneg (hspread qF).Λ_nonneg (hspread qF).L_nonneg)
      (fun _ x _ => (hspread qF).wloss_le x) hB (fun _ => hbound qF) t.1 (M : ℝ)
    simpa only [Fintype.card_unit, Nat.cast_one, one_mul, Finset.univ_unique,
      Finset.sum_singleton] using this
  · exact (A.canonTree I h hpos hmono).sharp_total_tail_bound (J := A.Trans)
      (fun j => A.nodesAt I j.1.1) (fun j => h j.1.1) (fun j => Λ j.1.1 * L j.1.1)
      (fun j => (hspread j.1.1).hq_pos) (fun j => (hspread j.1.1).weight)
      (fun j => mul_nonneg (hspread j.1.1).Λ_nonneg (hspread j.1.1).L_nonneg)
      (fun j x _ => (hspread j.1.1).wloss_le x) hB (fun j => hbound j.1.1) t.1 (M : ℝ)

/-! ## The abort bounds with `B̂` -/

omit [Finite Q] in
/-- Accuracy at every state and positivity of the weights force every state to be reachable. -/
lemma nonempty_of_accurate {ε : ℝ} (hpos : ∀ q, 0 < h q)
    (hh : ∀ q', (1 - ε) * (A.C I q' : ℝ) ≤ h q' ∧ h q' ≤ (1 + ε) * (A.C I q' : ℝ)) (q : Q) :
    (A.traces I q).Nonempty := by
  rcases Nat.eq_zero_or_pos (A.C I q) with h0 | h0
  · have h1 := (hh q).2
    rw [h0, Nat.cast_zero, mul_zero] at h1
    exact absurd (hpos q) (not_lt.2 h1)
  · exact (Set.ncard_pos (A.traces_finite I q)).1 h0

/-- **`coins_abort_le` with `B̂`.**  Let the weights be `(1 ± ε)`-accurate and suppose that
every state has a path to `qF`.  Given that the target `t` is retained, the run aborts with
probability at most `4 exp (-M / (2 B̂))`, `B̂ = 1/(1-ε) + K (1+ε)/(1-ε) min(n, ln h(qF))`. -/
lemma coins_abort_le_hat (h_init : h A.init = 1) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hh : ∀ q', (1 - ε) * (A.C I q' : ℝ) ≤ h q' ∧ h q' ≤ (1 + ε) * (A.C I q' : ℝ))
    {K : ℕ} (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t)
    {n : ℕ} (hn : ∀ q, A.level q ≤ n) {qF : Q} (hco : ∀ q, ∃ v, A.Path q v qF) (M : ℕ)
    (t : A.Tgt I qF) :
    (A.canonTree I h hpos hmono).coins.real
        ({ω | t ∈ A.termSet I h hpos hmono qF ω} \ A.okSet I h hpos hmono qF M)
      ≤ 4 * Real.exp (-(M : ℝ) / (2 * Bhat ε K n (h qF))) * (1 / h qF) := by
  have hne : ∀ q, (A.traces I q).Nonempty := nonempty_of_accurate hpos hh
  have hF1 : 1 ≤ h qF := one_le_h_of_nonempty h_init hmono (hne qF)
  refine coins_abort_le_of_spread h_init
    (Λ := fun _ => K * (1 + ε) / (1 - ε)) (L := fun q => min (A.level q : ℝ) (Real.log (h q)))
    (fun q => canonTree_spread_log h hpos hmono h_init K ε hε0 hε1 q (hne q)
      (fun q' _ => hh q') (hK q))
    (Bhat_pos hε0 hε1 K n hF1) (fun q => ?_) qF M t
  obtain ⟨v, hv⟩ := hco q
  exact canonTree_bound_le_hat h_init hε0 hε1 (fun q' _ => hh q') K hn hv

/-- **The abort bound with the sharp tails and `B̂`** (Corollary 5.12 and the sentence after
the proof of Theorem 10.1).  Under the hypotheses of `coins_abort_le_hat`, given that the
target `t` is retained, the run aborts with probability at most `8 exp (-M / B̂)`. -/
lemma coins_abort_le_sharp (h_init : h A.init = 1) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hh : ∀ q', (1 - ε) * (A.C I q' : ℝ) ≤ h q' ∧ h q' ≤ (1 + ε) * (A.C I q' : ℝ))
    {K : ℕ} (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t)
    {n : ℕ} (hn : ∀ q, A.level q ≤ n) {qF : Q} (hco : ∀ q, ∃ v, A.Path q v qF) (M : ℕ)
    (t : A.Tgt I qF) :
    (A.canonTree I h hpos hmono).coins.real
        ({ω | t ∈ A.termSet I h hpos hmono qF ω} \ A.okSet I h hpos hmono qF M)
      ≤ 8 * Real.exp (-(M : ℝ) / Bhat ε K n (h qF)) * (1 / h qF) := by
  have hne : ∀ q, (A.traces I q).Nonempty := nonempty_of_accurate hpos hh
  have hF1 : 1 ≤ h qF := one_le_h_of_nonempty h_init hmono (hne qF)
  refine coins_abort_le_sharp_of_spread h_init
    (Λ := fun _ => K * (1 + ε) / (1 - ε)) (L := fun q => min (A.level q : ℝ) (Real.log (h q)))
    (fun q => canonTree_spread_log h hpos hmono h_init K ε hε0 hε1 q (hne q)
      (fun q' _ => hh q') (hK q))
    (Bhat_pos hε0 hε1 K n hF1) (fun q => ?_) qF M t
  obtain ⟨v, hv⟩ := hco q
  exact canonTree_bound_le_hat h_init hε0 hε1 (fun q' _ => hh q') K hn hv

end Model

/-! ## The imperative procedure -/

section Alg

variable {α Q : Type*} [Finite α] [Finite Q] {A : LNFA α Q} {I : Indep α}

omit [Finite α] [Finite Q] in
/-- Valid weights are at least `1` at the end of a path from the initial state. -/
lemma ValidW.one_le_of_path (W : ValidW A) {q : Q} {v : List α} (hv : A.Path A.init v q) :
    1 ≤ W.h q := by
  have h := h_le_of_path (h := W.h) W.mono hv
  rwa [W.init] at h

/-- The abort event of the imperative procedure has the probability of the abort event of the
model. -/
lemma alg_abort_eq_coins {n : ℕ} (hn : ∀ q, A.level q ≤ n) (W : ValidW A) (qF : Q) (M : ℕ)
    (t : A.Tgt I qF) :
    (A.tapeMeasure W.h W.pos W.mono n).real
        ({ω | canWordOf t ∈ A.algTermSet I qF ω} \ A.algOk I n qF M)
      = (A.canonTree I W.h W.pos W.mono).coins.real
          ({ξ | t ∈ A.termSet I W.h W.pos W.mono qF ξ} \ A.okSet I W.h W.pos W.mono qF M) := by
  have hset : {ω : A.Tape n | canWordOf t ∈ A.algTermSet I qF ω} \ A.algOk I n qF M
      = {ω | A.coinsOfTape I ω ∈ {ξ | t ∈ A.termSet I W.h W.pos W.mono qF ξ}
          \ A.okSet I W.h W.pos W.mono qF M} := by
    ext ω
    exact and_congr (canWordOf_mem_algTermSet_iff hn W ω t)
      (not_congr (mem_algOk_iff hn W qF M ω))
  rw [hset, tape_real_coinsOfTape hn W]

/-- **`alg_abort` with `B̂`.**  Let `W` be valid `(1 ± ε)`-accurate weights and suppose that
every state has a path to `qF`.  Given that the word `u` is in the sample set `S(qF)`, the run
of the generation procedure aborts with probability at most `4 exp (-M / (2 B̂))`. -/
lemma alg_abort_hat {n : ℕ} (hn : ∀ q, A.level q ≤ n) (W : ValidW A) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε < 1)
    (hh : ∀ q', (1 - ε) * (A.C I q' : ℝ) ≤ W.h q' ∧ W.h q' ≤ (1 + ε) * (A.C I q' : ℝ))
    {K : ℕ} (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t)
    {qF : Q} (hco : ∀ q, ∃ v, A.Path q v qF) (M : ℕ) (u : CanWord A I qF) :
    (A.tapeMeasure W.h W.pos W.mono n).real
        ({ω | u ∈ A.algTermSet I qF ω} \ A.algOk I n qF M)
      ≤ 4 * Real.exp (-(M : ℝ) / (2 * Bhat ε K n (W.h qF))) * (1 / W.h qF) := by
  obtain ⟨t, rfl⟩ := canWordOf_surjective qF u
  rw [alg_abort_eq_coins hn W qF M t]
  exact coins_abort_le_hat W.init hε0 hε1 hh hK hn hco M t

/-- **The abort bound of the imperative procedure with the sharp tails**:
`8 exp (-M / B̂)`. -/
lemma alg_abort_sharp {n : ℕ} (hn : ∀ q, A.level q ≤ n) (W : ValidW A) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε < 1)
    (hh : ∀ q', (1 - ε) * (A.C I q' : ℝ) ≤ W.h q' ∧ W.h q' ≤ (1 + ε) * (A.C I q' : ℝ))
    {K : ℕ} (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t)
    {qF : Q} (hco : ∀ q, ∃ v, A.Path q v qF) (M : ℕ) (u : CanWord A I qF) :
    (A.tapeMeasure W.h W.pos W.mono n).real
        ({ω | u ∈ A.algTermSet I qF ω} \ A.algOk I n qF M)
      ≤ 8 * Real.exp (-(M : ℝ) / Bhat ε K n (W.h qF)) * (1 / W.h qF) := by
  obtain ⟨t, rfl⟩ := canWordOf_surjective qF u
  rw [alg_abort_eq_coins hn W qF M t]
  exact coins_abort_le_sharp W.init hε0 hε1 hh hK hn hco M t

/-! ## Theorem 8.2 and Lemma 8.3 from an abstract abort bound -/

/-- **Output probabilities of one attempt, from an abort bound.**  If, given that the word `u`
is in the sample set, the run aborts with probability at most `η`, then one attempt outputs
`u` with probability between `(1 - η) / (M h(qF))` and `1 / (M h(qF))`.  The weights need not
be accurate. -/
theorem alg_attempt_prob_bounds_of_abort {n : ℕ} (hn : ∀ q, A.level q ≤ n) (W : ValidW A)
    (qF : Q) {M : ℕ} {η : ℝ} (u : CanWord A I qF)
    (habort : (A.tapeMeasure W.h W.pos W.mono n).real
        ({ω | u ∈ A.algTermSet I qF ω} \ A.algOk I n qF M) ≤ η * (1 / W.h qF)) :
    (1 - η) / (M * W.h qF) ≤ (algAttemptLaw I n W qF M).real {some u} ∧
      (algAttemptLaw I n W qF M).real {some u} ≤ 1 / (M * W.h qF) := by
  classical
  have hFT : Fintype (A.Tape n) := Fintype.ofFinite _
  have hq : 0 < W.h qF := W.pos qF
  have hp : 0 < 1 / W.h qF := one_div_pos.2 hq
  have ha0 : 0 ≤ (A.tapeMeasure W.h W.pos W.mono n).real
      ({ω | u ∈ A.algTermSet I qF ω} \ A.algOk I n qF M) / (1 / W.h qF) :=
    div_nonneg measureReal_nonneg hp.le
  have haη : (A.tapeMeasure W.h W.pos W.mono n).real
      ({ω | u ∈ A.algTermSet I qF ω} \ A.algOk I n qF M) / (1 / W.h qF) ≤ η :=
    (div_le_iff₀ hp).2 habort
  have hval : (algAttemptLaw I n W qF M).real {some u}
      = (1 / W.h qF / M) * (1 - (A.tapeMeasure W.h W.pos W.mono n).real
          ({ω | u ∈ A.algTermSet I qF ω} \ A.algOk I n qF M) / (1 / W.h qF)) :=
    attempt_some_of_inclusion (A.tapeMeasure W.h W.pos W.mono n) (A.algTermSet I qF)
      (A.algOk I n qF M) (fun ω hω => card_algTermSet_le_of_mem_algOk hω) hp u
      (alg_incl hn W qF u)
  have hc : 1 / W.h qF / (M : ℝ) = 1 / (M * W.h qF) := by rw [div_div, mul_comm]
  have hc0 : 0 ≤ 1 / ((M : ℝ) * W.h qF) := by positivity
  rw [hval, hc]
  constructor
  · rw [div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) hc0
  · exact mul_le_of_le_one_right hc0 (by linarith)

/-- **The repeated sampler, from an abort bound.**  Let `0 < C(qF)`, `h(qF) ≤ (1 + ε) C(qF)`,
`0 < M` and `0 ≤ η < 1`.  If, given that a word `u` is in the sample set, the run aborts with
probability at most `η`, then the output of `R` attempts is within total variation distance
`η + f ^ R` of the uniform law on the canonical words of `𝒯(qF)`, where `f` is the failure
probability of one attempt, and `f ≤ 1 - (1 - η) / ((1 + ε) M)`. -/
theorem alg_sampler_uniform_of_abort {n : ℕ} (hn : ∀ q, A.level q ≤ n) (W : ValidW A) {ε : ℝ}
    (hε0 : 0 ≤ ε) (qF : Q) (hC : 0 < A.C I qF) (hF : W.h qF ≤ (1 + ε) * (A.C I qF : ℝ))
    {M : ℕ} (hM0 : 0 < M) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1)
    (habort : ∀ u : CanWord A I qF, (A.tapeMeasure W.h W.pos W.mono n).real
        ({ω | u ∈ A.algTermSet I qF ω} \ A.algOk I n qF M) ≤ η * (1 / W.h qF)) (R : ℕ) :
    (1 / 2) * ((algSampleLaw I n W qF M R).real {none}
        + ∑ u : CanWord A I qF,
            |(algSampleLaw I n W qF M R).real {some u} - 1 / (A.C I qF : ℝ)|)
      ≤ η + (algAttemptLaw I n W qF M).real {none} ^ R ∧
    (algAttemptLaw I n W qF M).real {none} ≤ 1 - (1 - η) / ((1 + ε) * M) := by
  classical
  have hFT : Fintype (A.Tape n) := Fintype.ofFinite _
  have hq : 0 < W.h qF := W.pos qF
  have hp : 0 < 1 / W.h qF := one_div_pos.2 hq
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM0
  have hne : Nonempty (CanWord A I qF) := by
    rw [← Fintype.card_pos_iff, card_CanWord]
    exact hC
  have hM : ∀ ω ∈ A.algOk I n qF M, (A.algTermSet I qF ω).card ≤ M :=
    fun ω hω => card_algTermSet_le_of_mem_algOk hω
  have hincl : ∀ u : CanWord A I qF, (A.tapeMeasure W.h W.pos W.mono n).real
      {ω | u ∈ A.algTermSet I qF ω} = 1 / W.h qF := alg_incl hn W qF
  constructor
  · have htv := sampler_tv_le (A.tapeMeasure W.h W.pos W.mono n) (A.algTermSet I qF)
      (A.algOk I n qF M) hM0 hM hp hη0 hη1 hincl habort R
    rw [card_CanWord] at htv
    simp only [algSampleLaw_real]
    exact htv
  · have hnone := attempt_none_le (A.tapeMeasure W.h W.pos W.mono n) (A.algTermSet I qF)
      (A.algOk I n qF M) hM0 hM hp hincl habort
    rw [card_CanWord] at hnone
    refine hnone.trans (sub_le_sub_left ?_ 1)
    have hε' : (0 : ℝ) < 1 + ε := by linarith
    have hkey : 1 / ((1 + ε) * (M : ℝ)) ≤ 1 / W.h qF / M * (A.C I qF : ℝ) := by
      rw [div_div, div_mul_eq_mul_div, one_mul,
        div_le_div_iff₀ (mul_pos hε' hMpos) (mul_pos hq hMpos), one_mul]
      calc W.h qF * (M : ℝ) ≤ (1 + ε) * (A.C I qF : ℝ) * M :=
            mul_le_mul_of_nonneg_right hF hMpos.le
        _ = (A.C I qF : ℝ) * ((1 + ε) * M) := by ring
    calc (1 - η) / ((1 + ε) * (M : ℝ)) = 1 / ((1 + ε) * (M : ℝ)) * (1 - η) := by ring
      _ ≤ 1 / W.h qF / M * (A.C I qF : ℝ) * (1 - η) :=
          mul_le_mul_of_nonneg_right hkey (by linarith)

/-! ## Theorem 8.2 and Lemma 8.3 with `B̂` -/

/-- **`alg_attempt_prob_bounds` with `B̂`.**  Let `W` be valid `(1 ± ε)`-accurate weights,
`K` a factorization bound, every state with a path to `qF`, and `4 exp (-M / (2 B̂)) ≤ η`.
Then one attempt outputs every canonical word of `𝒯(qF)` with probability between
`(1 - η) / (M h(qF))` and `1 / (M h(qF))`. -/
theorem alg_attempt_prob_bounds_hat {n : ℕ} (hn : ∀ q, A.level q ≤ n) (W : ValidW A) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hh : ∀ q', (1 - ε) * (A.C I q' : ℝ) ≤ W.h q' ∧ W.h q' ≤ (1 + ε) * (A.C I q' : ℝ))
    {K : ℕ} (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t)
    {qF : Q} (hco : ∀ q, ∃ v, A.Path q v qF) {M : ℕ} {η : ℝ}
    (hη : 4 * Real.exp (-(M : ℝ) / (2 * Bhat ε K n (W.h qF))) ≤ η) (u : CanWord A I qF) :
    (1 - η) / (M * W.h qF) ≤ (algAttemptLaw I n W qF M).real {some u} ∧
      (algAttemptLaw I n W qF M).real {some u} ≤ 1 / (M * W.h qF) :=
  alg_attempt_prob_bounds_of_abort hn W qF u
    ((alg_abort_hat hn W hε0 hε1 hh hK hco M u).trans
      (mul_le_mul_of_nonneg_right hη (one_div_pos.2 (W.pos qF)).le))

/-- **`alg_sampler_uniform` with `B̂`.**  Under the hypotheses of
`alg_attempt_prob_bounds_hat`, with `0 < M` and `η < 1`: the output of `R` attempts is within
total variation distance `η + f ^ R` of the uniform law on the canonical words of `𝒯(qF)`,
and the failure probability `f` of one attempt is at most `1 - (1 - η) / ((1 + ε) M)`. -/
theorem alg_sampler_uniform_hat {n : ℕ} (hn : ∀ q, A.level q ≤ n) (W : ValidW A) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hh : ∀ q', (1 - ε) * (A.C I q' : ℝ) ≤ W.h q' ∧ W.h q' ≤ (1 + ε) * (A.C I q' : ℝ))
    {K : ℕ} (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t)
    {qF : Q} (hco : ∀ q, ∃ v, A.Path q v qF) {M : ℕ} (hM0 : 0 < M) {η : ℝ}
    (hη : 4 * Real.exp (-(M : ℝ) / (2 * Bhat ε K n (W.h qF))) ≤ η) (hη1 : η < 1) (R : ℕ) :
    (1 / 2) * ((algSampleLaw I n W qF M R).real {none}
        + ∑ u : CanWord A I qF,
            |(algSampleLaw I n W qF M R).real {some u} - 1 / (A.C I qF : ℝ)|)
      ≤ η + (algAttemptLaw I n W qF M).real {none} ^ R ∧
    (algAttemptLaw I n W qF M).real {none} ≤ 1 - (1 - η) / ((1 + ε) * M) :=
  alg_sampler_uniform_of_abort hn W hε0 qF
    (C_pos_of_nonempty (nonempty_of_accurate W.pos hh qF)) (hh qF).2 hM0
    (le_trans (by positivity) hη) hη1
    (fun u => (alg_abort_hat hn W hε0 hε1 hh hK hco M u).trans
      (mul_le_mul_of_nonneg_right hη (one_div_pos.2 (W.pos qF)).le)) R

/-- **One attempt with the halved cap** (Corollary 5.12): the conclusion of
`alg_attempt_prob_bounds_hat` under the hypothesis `8 exp (-M / B̂) ≤ η`. -/
theorem alg_attempt_prob_bounds_sharp {n : ℕ} (hn : ∀ q, A.level q ≤ n) (W : ValidW A) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hh : ∀ q', (1 - ε) * (A.C I q' : ℝ) ≤ W.h q' ∧ W.h q' ≤ (1 + ε) * (A.C I q' : ℝ))
    {K : ℕ} (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t)
    {qF : Q} (hco : ∀ q, ∃ v, A.Path q v qF) {M : ℕ} {η : ℝ}
    (hη : 8 * Real.exp (-(M : ℝ) / Bhat ε K n (W.h qF)) ≤ η) (u : CanWord A I qF) :
    (1 - η) / (M * W.h qF) ≤ (algAttemptLaw I n W qF M).real {some u} ∧
      (algAttemptLaw I n W qF M).real {some u} ≤ 1 / (M * W.h qF) :=
  alg_attempt_prob_bounds_of_abort hn W qF u
    ((alg_abort_sharp hn W hε0 hε1 hh hK hco M u).trans
      (mul_le_mul_of_nonneg_right hη (one_div_pos.2 (W.pos qF)).le))

/-- **The repeated sampler with the halved cap** (Corollary 5.12): the conclusion of
`alg_sampler_uniform_hat` under the hypothesis `8 exp (-M / B̂) ≤ η`. -/
theorem alg_sampler_uniform_sharp {n : ℕ} (hn : ∀ q, A.level q ≤ n) (W : ValidW A) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hh : ∀ q', (1 - ε) * (A.C I q' : ℝ) ≤ W.h q' ∧ W.h q' ≤ (1 + ε) * (A.C I q' : ℝ))
    {K : ℕ} (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t)
    {qF : Q} (hco : ∀ q, ∃ v, A.Path q v qF) {M : ℕ} (hM0 : 0 < M) {η : ℝ}
    (hη : 8 * Real.exp (-(M : ℝ) / Bhat ε K n (W.h qF)) ≤ η) (hη1 : η < 1) (R : ℕ) :
    (1 / 2) * ((algSampleLaw I n W qF M R).real {none}
        + ∑ u : CanWord A I qF,
            |(algSampleLaw I n W qF M R).real {some u} - 1 / (A.C I qF : ℝ)|)
      ≤ η + (algAttemptLaw I n W qF M).real {none} ^ R ∧
    (algAttemptLaw I n W qF M).real {none} ≤ 1 - (1 - η) / ((1 + ε) * M) :=
  alg_sampler_uniform_of_abort hn W hε0 qF
    (C_pos_of_nonempty (nonempty_of_accurate W.pos hh qF)) (hh qF).2 hM0
    (le_trans (by positivity) hη) hη1
    (fun u => (alg_abort_sharp hn W hε0 hε1 hh hK hco M u).trans
      (mul_le_mul_of_nonneg_right hη (one_div_pos.2 (W.pos qF)).le)) R

end Alg

end LNFA

end CountingToSampling

/-! ## Axiom audit -/

#print axioms CountingToSampling.WTree.loss_le_log
#print axioms CountingToSampling.WTree.loss_le_log_of_nonempty
#print axioms CountingToSampling.WTree.Spread.wloss_le
#print axioms CountingToSampling.Bhat_le_Bbar
#print axioms CountingToSampling.Bhat_half
#print axioms CountingToSampling.LNFA.canonTree_spread_log
#print axioms CountingToSampling.LNFA.canonTree_bound_le_hat
#print axioms CountingToSampling.LNFA.coins_abort_le_of_spread
#print axioms CountingToSampling.LNFA.coins_abort_le_sharp_of_spread
#print axioms CountingToSampling.LNFA.coins_abort_le_hat
#print axioms CountingToSampling.LNFA.coins_abort_le_sharp
#print axioms CountingToSampling.LNFA.alg_abort_hat
#print axioms CountingToSampling.LNFA.alg_abort_sharp
#print axioms CountingToSampling.LNFA.alg_attempt_prob_bounds_of_abort
#print axioms CountingToSampling.LNFA.alg_sampler_uniform_of_abort
#print axioms CountingToSampling.LNFA.alg_attempt_prob_bounds_hat
#print axioms CountingToSampling.LNFA.alg_sampler_uniform_hat
#print axioms CountingToSampling.LNFA.alg_attempt_prob_bounds_sharp
#print axioms CountingToSampling.LNFA.alg_sampler_uniform_sharp
