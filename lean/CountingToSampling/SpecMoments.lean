import CountingToSampling.PaperForms
import CountingToSampling.ProdFormula
import CountingToSampling.SharpCanon
import CountingToSampling.ZetaLoss
import CountingToSampling.SubtreeMean
import CountingToSampling.SeriesSubst
import CountingToSampling.GammaMoments
import CountingToSampling.RunningExampleMore
import CountingToSampling.FreshCoinsQueries

/-!
# The product formula, moments, tails and the sharp bound in the paper's form

This file closes the gap between the statements of the paper (version 2) and the existing
library for: Section 3.1 from "a subset of nodes `U` is closed" on (Lemma 3.3, the running
example), Section 4 (Definition 4.1, Lemmas 4.2 and 4.3, Theorem 4.4 with its recursion (1),
Corollaries 4.5 and 4.6), Section 4.1, and Appendix A.8–A.12 (Definition A.8, Lemma A.9,
equation (2), the order on power series, Lemmas A.10 and A.11, Theorem A.12, Corollary A.13).
No existing declaration is changed; every theorem here is proved from the library.

## Conventions

* Conditional statements use Mathlib's conditional measure, `T.coins[|G]`
  (`ProbabilityTheory.cond`).  `{ω | T.Retained ω τ}` is the event `τ ∈ R` and
  `{ω | ∀ y ∈ U, T.Retained ω y}` is the event `U ⊆ R`.
* Theorems in the namespace `WTree` are for an abstract weighted tree `T`, a target set `S`
  of common weight `hq`, `X = T.count S`, `μ = |S| w(root) / hq`.
* Theorems named `LNFA.paper_…` are the paper's statements for the canonical tree
  `W.tree I` of a layered automaton `A` with valid weights `W : ValidW A` (`h > 0`,
  `h(q_I) = 1`, `h` nondecreasing along transitions), the target set `N_q = A.nodesAt I q`,
  `X = |S(q)| = (W.tree I).count (A.nodesAt I q)`, `μ = C(q) / h(q)`.
* `W.AdmissibleSpreadLoss I q Λ L` is Definition 4.1 ("`Λ`, `L` admissible for `q`");
  `W.weightedPathLoss I q hS` is `L_m` and `W.bstar I q hS` is `B* = μ + L_m`
  (Definition A.8), for a state with `N_q ≠ ∅` (`nodesAt_nonempty_of_reachable`).
* `≼` is the coefficientwise order `PS.Le`; `T.Φ S T.root` is the moment series
  `E e^{sX}` and `T.condMomentSeries S τ` the conditional one, `E[e^{sX} | τ ∈ R]`
  (`Φ_root_le_iff`, `condMomentSeries_le_iff`: `E e^{sY} ≼ G` means `E Y^k ≤ k! g_k`).

## What is proved

* Part A: `WTree.cond_integral_eq_div`, `cond_real_eq_div`, `cond_integral_retained`,
  `cond_integral_count_eq_condMean`: the conditional measure against the quotients and the
  product forms used in the library.
* Part B (Section 3.1): `ancClosed_iff_paper`, `AncClosed.att_isDeepest`,
  `AncClosed.path_inter_eq`, `AncClosed.cond_integral_of_depOn`, `cond_retained_of_retained`.
* Part C (Section 4, abstract tree): `Spread.attMass_onepath` (Lemma 4.2),
  `AncClosed.cond_moment_eq_Mom`, `AncClosed.cond_moment_rec` (equation (1)),
  `Spread.cond_moment_le_prod` (the induction of Theorem 4.4), `Spread.cond_mgf_le`,
  `Spread.mgf_le`, `Spread.cond_tail_markov` (Corollary 4.5 with the range `0 ≤ s < 1/B`),
  `cond_total_tail_bound` (Corollary 4.6 as a conditional probability, without `B̄ > 0`).
* Part D (canonical tree): `paper_lemma_3_3_prod`, `paper_lemma_3_3_cond`,
  `paper_lemma_3_3_marginal`, `paper_lemma_3_3_mean`; `ValidW.AdmissibleSpreadLoss`,
  `ValidW.admissibleSpreadLoss_iff`, `ValidW.admissible_min_log`; `paper_lemma_4_2`,
  `paper_lemma_4_3`, `paper_attMass_cond_mean`; `paper_theorem_4_4_cond`,
  `paper_theorem_4_4_uncond`, `paper_equation_1`, `paper_theorem_4_4_induction`;
  `paper_corollary_4_5_mgf_cond`, `paper_corollary_4_5_mgf_uncond`,
  `paper_corollary_4_5_markov`, `paper_corollary_4_5_tail`,
  `paper_corollary_4_5_tail_second`; `paper_corollary_4_6`, `paper_corollary_4_6_queries`,
  `paper_queries_eq_sum_card`.
* Part E (running example): `RunningExample.cond_retained_xab_given_xbb` (`2/3`),
  `cond_retained_xaa_given_xbb`, `cond_retained_xab_given_xaa`, `cond_retained_xbb_given_xaa`
  (`1/3`), `cond_mean_given_xbb` (`2`), `cond_mean_given_xaa` (`5/3`), `bstar_eq_cond_mean`.
* Part F (Section 4.1, Lemma A.9, abstract tree): `cond_mean_eq`, `cond_mean_eq_sum_Icc`,
  `isGreatest_cond_mean`, `exists_mem_cond_mean_eq_max`, `cond_integral_retained_below`,
  `Spread.cond_integral_retained_below_le`, `Spread.sup_condMeanLoss_le`.
* Part G (Appendix A.9–A.13, abstract tree): `PS.geo_eq_mul_inv`, `PS.Q_eq_inv_sq`,
  `PS.coeff_inv_sq`, `PS.exp_geo_mul_inv_sq_le`; `ms_one_le_iff`, `Φ_root_le_iff`,
  `condMomentSeries`, `condMomentSeries_le_iff`; `sub_eq_sum_children`,
  `integral_exp_sub_rec`, `Φ_rec_of_notMem`, `subMean_eq_sum_children` (equation (2));
  `sharp_bounds_paper` (Theorem A.12), `sharp_uncond_moments_paper`, `Φ_le_zeta_paper`;
  `cond_sharp_mgf_bound`, `cond_sharp_tail_bound_theta`, `cond_sharp_tail_bound_large`,
  `cond_sharp_tail_bound`, `sharp_tail_theta_half`, `cond_sharp_total_tail_bound`
  (Corollary A.13).
* Part H (canonical tree): `ValidW.weightedPathLoss`, `ValidW.bstar`,
  `paper_bstar_le_bound`, `paper_lemma_A_9`, `paper_lemma_A_9_max`, `paper_equation_2`,
  `paper_theorem_A_12`, `paper_sharp_moment_le_gamma`, `paper_corollary_A_13_theta`,
  `paper_corollary_A_13_large`, `paper_corollary_A_13_half`, `paper_corollary_A_13_total`,
  `paper_corollary_A_13_queries`.
* Part I (steps of the paper's proofs): `exp_avg_le_avg_exp`, `Spread.cond_mgf_le_two`
  (Corollary 4.6); `Φ_of_mem_of_depth`; `PS.sum_parts_telescope_le`,
  `PS.coeff_path_series_le`, `PS.prod_E_le_G` (the summation by parts of the proof of
  Theorem A.12, with the paper's indices); `pathSeries` (the series `exp Φ`),
  `Ψ_le_pathSeries`, `condMomentSeries_le_pathSeries`, `pathSeries_le_G`,
  `cond_chain_pathSeries` (`E[e^{sX} | τ ∈ R] ≼ exp Φ ≼ exp (μs/(1-sζ)) / (1-sζ)²`).

## Deviations from the paper

* The paper assumes that every state is reachable.  Here reachability of `q`
  (`(A.traces I q).Nonempty`, or `(A.nodesAt I q).Nonempty`) is a hypothesis exactly where it
  is used: `ValidW.admissible_min_log`, the second tail of Corollary 4.5, and everything
  that mentions `L_m` or `B*`.
* Tails are stated for every real `M`, not only `M ≥ 0`; with Lean's convention `x / 0 = 0`
  the first tail of Corollary 4.5 and Corollaries 4.6, A.13 (total size) need no positivity
  of `B`, `B̄`.  The range `0 ≤ s < 1/B` is the paper's; for `B = 0` it is empty in Lean.
* `exp (μ s / (1 - s ζ))` is `(exp ℝ).subst (C μ * X * (1 - C ζ * X)⁻¹)` and
  `1 / (1 - s ζ)²` is `((1 - C ζ * X) ^ 2)⁻¹`, with Mathlib's inverse of power series.
* `pathSeries` takes the product over all nodes of the path of `τ`; the paper stops at depth
  `min(d, ℓ)`.  The factors of the nodes below depth `ℓ` are `1`, because `μ_a = 0` there.
  The paper's pointwise decomposition `X = T_rem + ∑ ξ_c X_c` is not stated; the proof uses
  the one-step recursion `Ψ_rec` of `Subtree.lean` instead.

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open MeasureTheory ProbabilityTheory PowerSeries
open scoped BigOperators

noncomputable section

namespace CountingToSampling

/-! ## Part A.  Conditional expectations on the coin space -/

namespace WTree

section CondBasics

open Classical

variable {N : Type*} [Fintype N] (T : WTree N)

/-- `E[f | G] = E[f ; G] / Pr[G]` for Mathlib's conditional measure `T.coins[|G]`. -/
theorem cond_integral_eq_div (G : Set (N → Bool)) (f : (N → Bool) → ℝ) :
    ∫ ω, f ω ∂(T.coins[|G]) = (∫ ω in G, f ω ∂T.coins) / T.coins.real G := by
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def,
    smul_eq_mul, inv_mul_eq_div]

/-- `Pr[A | G] = Pr[G ∩ A] / Pr[G]` for Mathlib's conditional measure `T.coins[|G]`. -/
theorem cond_real_eq_div (G A : Set (N → Bool)) :
    (T.coins[|G]).real A = T.coins.real (G ∩ A) / T.coins.real G := by
  rw [measureReal_def, cond_apply MeasurableSet.of_discrete, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, inv_mul_eq_div]

/-- The event `τ ∈ R` is the event `path(τ) ⊆ R`. -/
theorem setOf_retained_eq_path_subset (τ : N) :
    {ω : N → Bool | T.Retained ω τ} = {ω | ∀ y ∈ T.path τ, T.Retained ω y} := by
  rw [(T.ancClosed_path τ).setOf_subset_retained, T.retained_eq]

/-- `E[f | τ ∈ R]`, with Mathlib's conditional measure, is the quotient used in
`CondMean.lean` and `SubtreeMean.lean`. -/
theorem cond_integral_retained (τ : N) (f : (N → Bool) → ℝ) :
    ∫ ω, f ω ∂(T.coins[|{ω | T.Retained ω τ}])
      = (∫ ω in {ω | T.Retained ω τ}, f ω ∂T.coins) / T.coins.real {ω | T.Retained ω τ} :=
  T.cond_integral_eq_div _ f

/-- `E[X | τ ∈ R]`, with Mathlib's conditional measure, is `WTree.condMean`. -/
theorem cond_integral_count_eq_condMean (S : Finset N) (τ : N) :
    ∫ ω, (T.count S ω : ℝ) ∂(T.coins[|{ω | T.Retained ω τ}]) = T.condMean S τ :=
  T.cond_integral_retained τ _

end CondBasics

/-! ## Part B.  Section 3.1: closed sets, the attachment point, Lemma 3.3 -/

section Attachment

open Classical

variable {N : Type*} (T : WTree N)

/-- **Paper, Section 3.1 (closed sets)**: a set `U` is closed in the paper's sense (it contains
the root, and the parent of each non-root member) iff `T.AncClosed U`. -/
theorem ancClosed_iff_paper (U : Finset N) :
    T.AncClosed U ↔ T.root ∈ U ∧ ∀ y ∈ U, y ≠ T.root → T.par y ∈ U := by
  constructor
  · intro h
    exact ⟨h.root_mem, fun y hy _ => h.par_mem y hy⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun y hy => ?_⟩
    by_cases hy' : y = T.root
    · rw [hy', T.par_root]
      exact h1
    · exact h2 y hy hy'

/-- The attachment point of `x` lies on the root path of `x`. -/
theorem att_anc (U : Finset N) (x : N) : T.Anc (T.att U x) x := by
  refine T.tree_induction (P := fun x => T.Anc (T.att U x) x) ?_ ?_ x
  · rw [T.att_root]
    exact T.anc_refl _
  · intro x hx ih
    by_cases hxU : x ∈ U
    · rw [T.att_of_mem hxU]
      exact T.anc_refl _
    · rw [T.att_of_not_mem hx hxU]
      exact T.anc_par ih

/-- Every node of `U` on the root path of `x` is an ancestor of the attachment point. -/
theorem anc_att_of_mem {U : Finset N} {a : N} (ha : a ∈ U) (x : N) (hax : T.Anc a x) :
    T.Anc a (T.att U x) := by
  revert hax
  refine T.tree_induction (P := fun x => T.Anc a x → T.Anc a (T.att U x)) ?_ ?_ x
  · intro h
    rw [T.att_root]
    exact h
  · intro x hx ih h
    by_cases hxU : x ∈ U
    · rw [T.att_of_mem hxU]
      exact h
    · rw [T.att_of_not_mem hx hxU]
      rcases T.anc_iff.1 h with h' | h'
      · exact absurd (h' ▸ ha) hxU
      · exact ih h'

variable [Fintype N]

variable {T} in
/-- **Paper, Section 3.1 (attachment point)**: for a closed set `U`, `att(x; U)` is the deepest
node of `path(x)` that is in `U`: it lies in `path(x) ∩ U`, and every node of `path(x) ∩ U` is
one of its ancestors (in particular it is not deeper). -/
theorem AncClosed.att_isDeepest {U : Finset N} (hU : T.AncClosed U) (x : N) :
    T.att U x ∈ T.path x ∩ U ∧
      ∀ a ∈ T.path x ∩ U, T.Anc a (T.att U x) ∧ T.depth a ≤ T.depth (T.att U x) := by
  refine ⟨Finset.mem_inter.2 ⟨T.mem_path.2 (T.att_anc U x), hU.att_mem x⟩, fun a ha => ?_⟩
  obtain ⟨ha1, ha2⟩ := Finset.mem_inter.1 ha
  have h := T.anc_att_of_mem ha2 x (T.mem_path.1 ha1)
  exact ⟨h, T.anc_depth_le h⟩

variable {T} in
/-- **Paper, proof of Lemma 3.3**: for a closed set `U` and `a = att(x; U)`, the set
`path(x) ∩ U` is the path from the root to `a`. -/
theorem AncClosed.path_inter_eq {U : Finset N} (hU : T.AncClosed U) (x : N) :
    T.path x ∩ U = T.path (T.att U x) := by
  ext a
  rw [Finset.mem_inter, T.mem_path, T.mem_path]
  constructor
  · rintro ⟨h1, h2⟩
    exact T.anc_att_of_mem h2 x h1
  · intro h
    exact ⟨T.anc_trans h (T.att_anc U x), hU.anc_mem (hU.att_mem x) h⟩

variable {T} in
/-- **Paper, the sentence after Lemma 3.3** ("when conditioning on a closed set of retained
nodes, the corresponding coins are fixed, while the rest are independent and preserve their
original retention probability"), in conditional form: for a closed set `U` and a function `G`
of coins outside `U ∖ {root}`, `E[G | U ⊆ R] = E[G]`. -/
theorem AncClosed.cond_integral_of_depOn {U : Finset N} (hU : T.AncClosed U)
    {G : (N → Bool) → ℝ} {B : Finset N} (hG : DepOn G B)
    (hdisj : Disjoint (U.erase T.root) B) :
    ∫ ω, G ω ∂(T.coins[|{ω | ∀ y ∈ U, T.Retained ω y}]) = ∫ ω, G ω ∂T.coins := by
  have hpos := hU.coins_subset_retained_pos
  rw [hU.setOf_subset_retained] at hpos ⊢
  rw [T.cond_integral_eq_div, T.setIntegral_E_of_depOn U hG hdisj,
    mul_div_cancel_left₀ _ hpos.ne']

/-- **Paper, Lemma 3.3 with `U = path(τ)`**:
`Pr[x ∈ R | τ ∈ R] = w(att(x; path τ)) / w(x)`. -/
theorem cond_retained_of_retained (τ x : N) :
    (T.coins[|{ω | T.Retained ω τ}]).real {ω | T.Retained ω x}
      = T.w (T.att (T.path τ) x) / T.w x := by
  rw [T.setOf_retained_eq_path_subset τ]
  exact (T.ancClosed_path τ).cond_retained x

end Attachment

/-! ## Part C.  Section 4 on an abstract tree: Lemma 4.2, recursion (1), Corollaries 4.5, 4.6 -/

section Moments

open Classical

variable {N : Type*} [Fintype N] {T : WTree N}

/-- **Paper, Lemma 4.2 (one path)**: `A(path(p)) ≤ h(q) B` for every node `p`, and
`A({root}) = h(q) μ`. -/
theorem Spread.attMass_onepath {S : Finset N} {hq Λ L : ℝ} (h : T.Spread S hq Λ L) :
    (∀ p, T.attMass S (T.path p) ≤ hq * T.bound S hq Λ L) ∧
      T.attMass S {T.root} = hq * ((S.card : ℝ) * T.w T.root / hq) := by
  refine ⟨fun p => ?_, ?_⟩
  · rw [mul_comm]
    exact h.attMass_path_le p
  · rw [← T.path_root, T.attMass_path_root, mul_comm hq, div_mul_cancel₀ _ h.hq_pos.ne']

/-- **Paper, proof of Theorem 4.4**: the conditional moment `m_k(U) = E[X^k | U ⊆ R]` of a
closed set `U` is the number `T.Mom S hq k U` defined by the recursion (1). -/
theorem AncClosed.cond_moment_eq_Mom {S : Finset N} {hq : ℝ} (hw : ∀ x ∈ S, T.w x = hq)
    {U : Finset N} (hU : T.AncClosed U) (k : ℕ) :
    ∫ ω, (T.count S ω : ℝ) ^ k ∂(T.coins[|{ω | ∀ y ∈ U, T.Retained ω y}])
      = T.Mom S hq k U := by
  have hpos := hU.coins_subset_retained_pos
  rw [hU.setOf_subset_retained] at hpos ⊢
  rw [T.cond_integral_eq_div, T.integral_count_pow hw k hU, mul_div_cancel_left₀ _ hpos.ne']

/-- **Paper, equation (1)**: with `m_k(U) = E[X^k | U ⊆ R]` for a closed set `U`,
`m_{k+1}(U) = ∑_{x ∈ N_q} h(st(att(x; U))) / h(q) · m_k(U ∪ path(x))` and `m_0(U) = 1`. -/
theorem AncClosed.cond_moment_rec {S : Finset N} {hq : ℝ} (hw : ∀ x ∈ S, T.w x = hq)
    {U : Finset N} (hU : T.AncClosed U) :
    (∀ k : ℕ, ∫ ω, (T.count S ω : ℝ) ^ (k + 1) ∂(T.coins[|{ω | ∀ y ∈ U, T.Retained ω y}])
        = ∑ x ∈ S, T.w (T.att U x) / hq
            * ∫ ω, (T.count S ω : ℝ) ^ k
                ∂(T.coins[|{ω | ∀ y ∈ U ∪ T.path x, T.Retained ω y}])) ∧
      ∫ ω, (T.count S ω : ℝ) ^ 0 ∂(T.coins[|{ω | ∀ y ∈ U, T.Retained ω y}]) = 1 := by
  refine ⟨fun k => ?_, ?_⟩
  · rw [hU.cond_moment_eq_Mom hw, T.Mom_succ]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [(hU.union (T.ancClosed_path x)).cond_moment_eq_Mom hw]
  · rw [hU.cond_moment_eq_Mom hw, T.Mom_zero]

/-- **Paper, proof of Theorem 4.4 (the induction)**: for every closed set `U` and every number
`a` with `A(U) ≤ a h(q)`, `E[X^k | U ⊆ R] ≤ ∏_{i<k} (a + i B)`. -/
theorem Spread.cond_moment_le_prod {S : Finset N} {hq Λ L : ℝ} (h : T.Spread S hq Λ L)
    {U : Finset N} (hU : T.AncClosed U) {a : ℝ} (hA : T.attMass S U ≤ a * hq) (k : ℕ) :
    ∫ ω, (T.count S ω : ℝ) ^ k ∂(T.coins[|{ω | ∀ y ∈ U, T.Retained ω y}])
      ≤ ∏ i ∈ Finset.range k, (a + (i : ℝ) * T.bound S hq Λ L) := by
  rw [hU.cond_moment_eq_Mom h.weight]
  have ha : 0 ≤ a := by
    have h0 : 0 ≤ T.attMass S U := Finset.sum_nonneg fun x _ => (T.w_pos _).le
    by_contra hneg
    have := mul_neg_of_neg_of_pos (not_le.1 hneg) h.hq_pos
    linarith
  exact h.Mom_le k hU ha hA

/-- The range `0 ≤ s < 1/B` of Corollary 4.5 gives `s B < 1` (for `B = 0` the range is empty
with Lean's convention `1 / 0 = 0`). -/
theorem Spread.mul_bound_lt_one {S : Finset N} {hq Λ L : ℝ} (h : T.Spread S hq Λ L) {s : ℝ}
    (hs : 0 ≤ s) (hsB : s < 1 / T.bound S hq Λ L) : s * T.bound S hq Λ L < 1 := by
  rcases h.bound_nonneg.eq_or_lt with h0 | hpos
  · rw [← h0, div_zero] at hsB
    linarith
  · exact (lt_div_iff₀ hpos).1 hsB

/-- **Paper, Corollary 4.5 (tails), conditional generating function**: for every node `τ` and
`0 ≤ s < 1/B`, `E[e^{sX} | τ ∈ R] ≤ 1 / (1 - sB)`. -/
theorem Spread.cond_mgf_le {S : Finset N} {hq Λ L : ℝ} (h : T.Spread S hq Λ L) (τ : N) {s : ℝ}
    (hs : 0 ≤ s) (hsB : s < 1 / T.bound S hq Λ L) :
    ∫ ω, Real.exp (s * (T.count S ω : ℝ)) ∂(T.coins[|{ω | T.Retained ω τ}])
      ≤ 1 / (1 - s * T.bound S hq Λ L) := by
  rw [one_div]
  exact T.cond_mgf_bound h τ hs (h.mul_bound_lt_one hs hsB)

/-- **Paper, Corollary 4.5 (tails), unconditional generating function**: for `0 ≤ s < 1/B`,
`E[e^{sX}] ≤ (1 - sB)^{-μ/B}`. -/
theorem Spread.mgf_le {S : Finset N} {hq Λ L : ℝ} (h : T.Spread S hq Λ L) {s : ℝ}
    (hs : 0 ≤ s) (hsB : s < 1 / T.bound S hq Λ L) :
    ∫ ω, Real.exp (s * (T.count S ω : ℝ)) ∂T.coins
      ≤ (1 - s * T.bound S hq Λ L)
          ^ (-((S.card : ℝ) * T.w T.root / hq / T.bound S hq Λ L)) :=
  T.mgf_bound_uncond h hs (h.mul_bound_lt_one hs hsB)

/-- **Paper, proof of Corollary 4.5 (Markov's inequality)**: for every node `τ`,
`0 ≤ s < 1/B` and every `M`, `Pr[X ≥ M | τ ∈ R] ≤ e^{-sM} / (1 - sB)`. -/
theorem Spread.cond_tail_markov {S : Finset N} {hq Λ L : ℝ} (h : T.Spread S hq Λ L) (τ : N)
    {s : ℝ} (hs : 0 ≤ s) (hsB : s < 1 / T.bound S hq Λ L) (M : ℝ) :
    (T.coins[|{ω | T.Retained ω τ}]).real {ω | M ≤ (T.count S ω : ℝ)}
      ≤ Real.exp (-(s * M)) / (1 - s * T.bound S hq Λ L) := by
  refine T.cond_real_le (T.coins_retained_pos τ) ?_
  have h1 := T.markov_of_mgf hs (T.mgf_bound h τ hs (h.mul_bound_lt_one hs hsB)) M
  refine h1.trans (le_of_eq ?_)
  ring

/-- **Paper, Corollary 4.6 (total size)** on an abstract tree, as a conditional probability:
for a nonempty finite family of target sets with admissible constants and `B_j ≤ B̄`,
`Pr[∑_j X_j ≥ |J| M | τ ∈ R] ≤ 2 e^{-M/(2B̄)}`.  No hypothesis `B̄ > 0` is needed. -/
theorem cond_total_tail_bound (T : WTree N) {J : Type*} [Fintype J] [Nonempty J]
    (S : J → Finset N) (hq Λ L : J → ℝ) (h : ∀ j, T.Spread (S j) (hq j) (Λ j) (L j)) {B : ℝ}
    (hBj : ∀ j, T.bound (S j) (hq j) (Λ j) (L j) ≤ B) (τ : N) (M : ℝ) :
    (T.coins[|{ω | T.Retained ω τ}]).real
        {ω | (Fintype.card J : ℝ) * M ≤ ∑ j, (T.count (S j) ω : ℝ)}
      ≤ 2 * Real.exp (-M / (2 * B)) := by
  have hB0 : 0 ≤ B := (h (Classical.arbitrary J)).bound_nonneg.trans (hBj _)
  refine T.cond_real_le (T.coins_retained_pos τ) ?_
  rcases hB0.eq_or_lt with hB | hB
  · rw [← hB, mul_zero, div_zero, Real.exp_zero, mul_one]
    have h1 : T.coins.real ({ω | T.Retained ω τ} ∩
        {ω | (Fintype.card J : ℝ) * M ≤ ∑ j, (T.count (S j) ω : ℝ)})
        ≤ T.coins.real {ω | T.Retained ω τ} := measureReal_mono Set.inter_subset_left
    have h2 : 0 ≤ T.coins.real {ω | T.Retained ω τ} := measureReal_nonneg
    linarith
  · exact T.total_tail_bound S hq Λ L h hB hBj τ M

end Moments

end WTree

/-! ## Part D.  The canonical tree with valid weights: Lemma 3.3 and Section 4 -/

namespace LNFA

section Canon

open Classical

variable {α Q : Type*} [Finite α] [Finite Q] {A : LNFA α Q} {I : Indep α}

/-- The root of the canonical tree with valid weights has weight `h(q_I) = 1`. -/
lemma ValidW.tree_w_root (W : ValidW A) : (W.tree I).w (W.tree I).root = 1 := W.init

/-- The nodes of `N_q` have weight `h(q)`. -/
lemma ValidW.tree_weight (W : ValidW A) (q : Q) :
    ∀ x ∈ A.nodesAt I q, (W.tree I).w x = W.h q := fun x hx => by
  show W.h x.state = W.h q
  rw [mem_nodesAt.1 hx]

/-- `μ = C(q) / h(q)` for valid weights. -/
lemma ValidW.tree_mean (W : ValidW A) (q : Q) :
    ((A.nodesAt I q).card : ℝ) * (W.tree I).w (W.tree I).root / W.h q
      = (A.C I q : ℝ) / W.h q := by
  rw [W.tree_w_root, mul_one, card_nodesAt]

/-- `B = μ + Λ L = C(q) / h(q) + Λ L` for valid weights. -/
lemma ValidW.tree_bound (W : ValidW A) (q : Q) (Λ L : ℝ) :
    (W.tree I).bound (A.nodesAt I q) (W.h q) Λ L = (A.C I q : ℝ) / W.h q + Λ * L := by
  unfold WTree.bound
  rw [W.tree_mean]

/-- A reachable state has a node: `N_q ≠ ∅`. -/
lemma nodesAt_nonempty_of_reachable {q : Q} (hq : (A.traces I q).Nonempty) :
    (A.nodesAt I q).Nonempty := by
  obtain ⟨t, ht⟩ := hq
  exact ⟨⟨(q, t), ht⟩, mem_nodesAt.2 rfl⟩

/-! ### Lemma 3.3 -/

/-- **Paper, Lemma 3.3 (product formula), first claim**: for a closed set `U`,
`Pr[U ⊆ R] = ∏_{y ∈ U ∖ {root}} ρ(y)` with `ρ(y) = h(st(par(y))) / h(st(y))`. -/
theorem paper_lemma_3_3_prod (W : ValidW A) {U : Finset (A.Node I)}
    (hU : (W.tree I).AncClosed U) :
    (W.tree I).coins.real {ω | ∀ y ∈ U, (W.tree I).Retained ω y}
      = ∏ y ∈ U.erase (A.root I), W.h y.par.state / W.h y.state :=
  hU.coins_subset_retained

/-- **Paper, Lemma 3.3 (product formula), second claim**: for a closed set `U` and a node `x`,
`Pr[x ∈ R | U ⊆ R] = h(st(att(x; U))) / h(st(x))`. -/
theorem paper_lemma_3_3_cond (W : ValidW A) {U : Finset (A.Node I)}
    (hU : (W.tree I).AncClosed U) (x : A.Node I) :
    ((W.tree I).coins[|{ω | ∀ y ∈ U, (W.tree I).Retained ω y}]).real
        {ω | (W.tree I).Retained ω x}
      = W.h ((W.tree I).att U x).state / W.h x.state :=
  hU.cond_retained x

/-- **Paper, Lemma 3.3 (product formula), "in particular"**: `Pr[x ∈ R] = 1 / h(st(x))`. -/
theorem paper_lemma_3_3_marginal (W : ValidW A) (x : A.Node I) :
    (W.tree I).coins.real {ω | (W.tree I).Retained ω x} = 1 / W.h x.state := by
  rw [WTree.coins_retained, W.tree_w_root]
  rfl

/-- **Paper, Lemma 3.3 (product formula), "in particular"**: `E|S(q)| = C(q) / h(q)`, where
`|S(q)| = |R ∩ N_q|`. -/
theorem paper_lemma_3_3_mean (W : ValidW A) (q : Q) :
    ∫ ω, ((W.tree I).count (A.nodesAt I q) ω : ℝ) ∂(W.tree I).coins
      = (A.C I q : ℝ) / W.h q := by
  rw [(W.tree I).integral_count (W.tree_weight q), W.tree_mean]

/-! ### Definition 4.1 -/

/-- **Paper, Definition 4.1**: the numbers `Λ` (spread) and `L` (path loss) are admissible for
the state `q`:  `h(st(a)) D(a) ≤ Λ h(q)` for every node `a`, and
`∑_{y ∈ path(p), y ≠ root, D(y) > 0} (1 - ρ(y)) ≤ L` for every node `p`.  Here
`D(a) = (W.tree I).desc (A.nodesAt I q) a` is the number of nodes of `N_q` in the subtree of
`a`. -/
def ValidW.AdmissibleSpreadLoss (W : ValidW A) (I : Indep α) (q : Q) (Λ L : ℝ) : Prop :=
  (∀ a : A.Node I, W.h a.state * ((W.tree I).desc (A.nodesAt I q) a : ℝ) ≤ Λ * W.h q) ∧
    ∀ p : A.Node I,
      ∑ y ∈ ((W.tree I).path p).filter
          (fun y => y ≠ A.root I ∧ (W.tree I).desc (A.nodesAt I q) y ≠ 0),
        (1 - W.h y.par.state / W.h y.state) ≤ L

/-- Definition 4.1 is the hypothesis `WTree.Spread` of the abstract theorems, for the canonical
tree, the target set `N_q` and the weight `h(q)`. -/
theorem ValidW.admissibleSpreadLoss_iff (W : ValidW A) (q : Q) (Λ L : ℝ) :
    W.AdmissibleSpreadLoss I q Λ L ↔ (W.tree I).Spread (A.nodesAt I q) (W.h q) Λ L :=
  ⟨fun h => ⟨W.pos q, W.tree_weight q, h.1, h.2⟩, fun h => ⟨h.spread, h.loss⟩⟩

/-- **Paper, the paragraph after Definition 4.1**: "the path loss can be taken as
`L = min(ℓ, ln h(q))`".  For valid weights, a reachable state `q` of level `ℓ` and any spread
constant `Λ`, the pair `(Λ, min(ℓ, ln h(q)))` is admissible. -/
theorem ValidW.admissible_min_log (W : ValidW A) {q : Q} (hq : (A.traces I q).Nonempty)
    {Λ : ℝ}
    (hΛ : ∀ a : A.Node I, W.h a.state * ((W.tree I).desc (A.nodesAt I q) a : ℝ) ≤ Λ * W.h q) :
    W.AdmissibleSpreadLoss I q Λ (min (A.level q : ℝ) (Real.log (W.h q))) :=
  ⟨hΛ, fun p => canonTree_loss_le_min W.h W.pos W.mono W.init q hq p⟩

/-- **Paper, Lemma 4.2 (one path)**: `A(path(p)) ≤ h(q) B` for every node `p`, and
`A({root}) = h(q) μ`, with `μ = C(q)/h(q)` and `B = μ + Λ L`. -/
theorem paper_lemma_4_2 (W : ValidW A) {q : Q} {Λ L : ℝ}
    (hadm : W.AdmissibleSpreadLoss I q Λ L) :
    (∀ p : A.Node I, (W.tree I).attMass (A.nodesAt I q) ((W.tree I).path p)
        ≤ W.h q * ((A.C I q : ℝ) / W.h q + Λ * L)) ∧
      (W.tree I).attMass (A.nodesAt I q) {A.root I} = W.h q * ((A.C I q : ℝ) / W.h q) := by
  have h := ((W.admissibleSpreadLoss_iff q Λ L).1 hadm).attMass_onepath
  rw [W.tree_bound, W.tree_mean] at h
  exact h

/-- **Paper, Lemma 4.3 (several paths)**: `A(U ∪ V) ≤ A(U) + A(V)`. -/
theorem paper_lemma_4_3 (W : ValidW A) (q : Q) (U V : Finset (A.Node I)) :
    (W.tree I).attMass (A.nodesAt I q) (U ∪ V)
      ≤ (W.tree I).attMass (A.nodesAt I q) U + (W.tree I).attMass (A.nodesAt I q) V :=
  (W.tree I).attMass_union_le _ U V

/-- **Paper, the sentence before Lemma 4.2**: for a closed set `U`,
`E[X | U ⊆ R] = A(U) / h(q)`. -/
theorem paper_attMass_cond_mean (W : ValidW A) (q : Q) {U : Finset (A.Node I)}
    (hU : (W.tree I).AncClosed U) :
    ∫ ω, ((W.tree I).count (A.nodesAt I q) ω : ℝ)
        ∂((W.tree I).coins[|{ω | ∀ y ∈ U, (W.tree I).Retained ω y}])
      = (W.tree I).attMass (A.nodesAt I q) U / W.h q :=
  hU.integral_count_cond (W.tree_weight q)

/-! ### Theorem 4.4 -/

/-- **Paper, Theorem 4.4 (moment bound), conditional part**: for valid weights, a state `q`
with admissible `Λ`, `L`, every node `τ` and every integer `k ≥ 0`,
`E[X^k | τ ∈ R] ≤ k! B^k`, where `X = |S(q)|`, `μ = C(q)/h(q)` and `B = μ + Λ L`. -/
theorem paper_theorem_4_4_cond (W : ValidW A) {q : Q} {Λ L : ℝ}
    (hadm : W.AdmissibleSpreadLoss I q Λ L) (τ : A.Node I) (k : ℕ) :
    ∫ ω, ((W.tree I).count (A.nodesAt I q) ω : ℝ) ^ k
        ∂((W.tree I).coins[|{ω | (W.tree I).Retained ω τ}])
      ≤ (k.factorial : ℝ) * ((A.C I q : ℝ) / W.h q + Λ * L) ^ k := by
  have h := (W.tree I).cond_moment_bound ((W.admissibleSpreadLoss_iff q Λ L).1 hadm) τ k
  rwa [W.tree_bound] at h

/-- **Paper, Theorem 4.4 (moment bound), unconditional part**:
`E[X^k] ≤ ∏_{i=0}^{k-1} (μ + i B)`. -/
theorem paper_theorem_4_4_uncond (W : ValidW A) {q : Q} {Λ L : ℝ}
    (hadm : W.AdmissibleSpreadLoss I q Λ L) (k : ℕ) :
    ∫ ω, ((W.tree I).count (A.nodesAt I q) ω : ℝ) ^ k ∂(W.tree I).coins
      ≤ ∏ i ∈ Finset.range k,
          ((A.C I q : ℝ) / W.h q + (i : ℝ) * ((A.C I q : ℝ) / W.h q + Λ * L)) := by
  have h := (W.tree I).moment_bound_uncond ((W.admissibleSpreadLoss_iff q Λ L).1 hadm) k
  rwa [W.tree_bound, W.tree_mean] at h

/-- **Paper, proof of Theorem 4.4, equation (1)**: with `m_k(U) = E[X^k | U ⊆ R]` for a closed
set `U`, `m_{k+1}(U) = ∑_{x ∈ N_q} h(st(att(x; U))) / h(q) · m_k(U ∪ path(x))` and
`m_0(U) = 1`. -/
theorem paper_equation_1 (W : ValidW A) (q : Q) {U : Finset (A.Node I)}
    (hU : (W.tree I).AncClosed U) :
    (∀ k : ℕ, ∫ ω, ((W.tree I).count (A.nodesAt I q) ω : ℝ) ^ (k + 1)
          ∂((W.tree I).coins[|{ω | ∀ y ∈ U, (W.tree I).Retained ω y}])
        = ∑ x ∈ A.nodesAt I q, W.h ((W.tree I).att U x).state / W.h q
            * ∫ ω, ((W.tree I).count (A.nodesAt I q) ω : ℝ) ^ k
                ∂((W.tree I).coins[|{ω | ∀ y ∈ U ∪ (W.tree I).path x,
                    (W.tree I).Retained ω y}])) ∧
      ∫ ω, ((W.tree I).count (A.nodesAt I q) ω : ℝ) ^ 0
          ∂((W.tree I).coins[|{ω | ∀ y ∈ U, (W.tree I).Retained ω y}]) = 1 :=
  hU.cond_moment_rec (W.tree_weight q)

/-- **Paper, proof of Theorem 4.4, the induction**: for a closed set `U` and a number `a` with
`A(U) ≤ a h(q)`, `E[X^k | U ⊆ R] ≤ ∏_{i=0}^{k-1} (a + i B)`. -/
theorem paper_theorem_4_4_induction (W : ValidW A) {q : Q} {Λ L : ℝ}
    (hadm : W.AdmissibleSpreadLoss I q Λ L) {U : Finset (A.Node I)}
    (hU : (W.tree I).AncClosed U) {a : ℝ}
    (hA : (W.tree I).attMass (A.nodesAt I q) U ≤ a * W.h q) (k : ℕ) :
    ∫ ω, ((W.tree I).count (A.nodesAt I q) ω : ℝ) ^ k
        ∂((W.tree I).coins[|{ω | ∀ y ∈ U, (W.tree I).Retained ω y}])
      ≤ ∏ i ∈ Finset.range k, (a + (i : ℝ) * ((A.C I q : ℝ) / W.h q + Λ * L)) := by
  have h := ((W.admissibleSpreadLoss_iff q Λ L).1 hadm).cond_moment_le_prod hU hA k
  rwa [W.tree_bound] at h

/-! ### Corollary 4.5 -/

/-- **Paper, Corollary 4.5 (tails), first display, conditional part**: for every node `τ` and
`0 ≤ s < 1/B`, `E[e^{sX} | τ ∈ R] ≤ 1 / (1 - sB)`. -/
theorem paper_corollary_4_5_mgf_cond (W : ValidW A) {q : Q} {Λ L : ℝ}
    (hadm : W.AdmissibleSpreadLoss I q Λ L) (τ : A.Node I) {s : ℝ} (hs : 0 ≤ s)
    (hsB : s < 1 / ((A.C I q : ℝ) / W.h q + Λ * L)) :
    ∫ ω, Real.exp (s * ((W.tree I).count (A.nodesAt I q) ω : ℝ))
        ∂((W.tree I).coins[|{ω | (W.tree I).Retained ω τ}])
      ≤ 1 / (1 - s * ((A.C I q : ℝ) / W.h q + Λ * L)) := by
  have h := ((W.admissibleSpreadLoss_iff q Λ L).1 hadm).cond_mgf_le τ hs
    (by rw [W.tree_bound]; exact hsB)
  rwa [W.tree_bound] at h

/-- **Paper, Corollary 4.5 (tails), first display, unconditional part**: for `0 ≤ s < 1/B`,
`E[e^{sX}] ≤ (1 - sB)^{-μ/B}`. -/
theorem paper_corollary_4_5_mgf_uncond (W : ValidW A) {q : Q} {Λ L : ℝ}
    (hadm : W.AdmissibleSpreadLoss I q Λ L) {s : ℝ} (hs : 0 ≤ s)
    (hsB : s < 1 / ((A.C I q : ℝ) / W.h q + Λ * L)) :
    ∫ ω, Real.exp (s * ((W.tree I).count (A.nodesAt I q) ω : ℝ)) ∂(W.tree I).coins
      ≤ (1 - s * ((A.C I q : ℝ) / W.h q + Λ * L))
          ^ (-((A.C I q : ℝ) / W.h q / ((A.C I q : ℝ) / W.h q + Λ * L))) := by
  have h := ((W.admissibleSpreadLoss_iff q Λ L).1 hadm).mgf_le hs
    (by rw [W.tree_bound]; exact hsB)
  rwa [W.tree_bound, W.tree_mean] at h

/-- **Paper, proof of Corollary 4.5 (Markov's inequality)**: for `0 ≤ s < 1/B` and every `M`,
`Pr[X ≥ M | τ ∈ R] ≤ e^{-sM} / (1 - sB)`. -/
theorem paper_corollary_4_5_markov (W : ValidW A) {q : Q} {Λ L : ℝ}
    (hadm : W.AdmissibleSpreadLoss I q Λ L) (τ : A.Node I) {s : ℝ} (hs : 0 ≤ s)
    (hsB : s < 1 / ((A.C I q : ℝ) / W.h q + Λ * L)) (M : ℝ) :
    ((W.tree I).coins[|{ω | (W.tree I).Retained ω τ}]).real
        {ω | M ≤ ((W.tree I).count (A.nodesAt I q) ω : ℝ)}
      ≤ Real.exp (-(s * M)) / (1 - s * ((A.C I q : ℝ) / W.h q + Λ * L)) := by
  have h := ((W.admissibleSpreadLoss_iff q Λ L).1 hadm).cond_tail_markov τ hs
    (by rw [W.tree_bound]; exact hsB) M
  rwa [W.tree_bound] at h

/-- **Paper, Corollary 4.5 (tails), first tail**: for every node `τ` and every `M` (in
particular `M ≥ 0`), `Pr[X ≥ M | τ ∈ R] ≤ 2 e^{-M/(2B)}`. -/
theorem paper_corollary_4_5_tail (W : ValidW A) {q : Q} {Λ L : ℝ}
    (hadm : W.AdmissibleSpreadLoss I q Λ L) (τ : A.Node I) (M : ℝ) :
    ((W.tree I).coins[|{ω | (W.tree I).Retained ω τ}]).real
        {ω | M ≤ ((W.tree I).count (A.nodesAt I q) ω : ℝ)}
      ≤ 2 * Real.exp (-M / (2 * ((A.C I q : ℝ) / W.h q + Λ * L))) := by
  have h := (W.tree I).cond_tail_bound ((W.admissibleSpreadLoss_iff q Λ L).1 hadm) τ M
  rwa [W.tree_bound] at h

/-- **Paper, Corollary 4.5 (tails), second tail**: for every node `τ` and `M ≥ B`,
`Pr[X ≥ M | τ ∈ R] ≤ (eM/B) e^{-M/B}`.  The state `q` is reachable (a standing assumption of
the paper), which gives `B > 0`. -/
theorem paper_corollary_4_5_tail_second (W : ValidW A) {q : Q}
    (hq : (A.traces I q).Nonempty) {Λ L : ℝ} (hadm : W.AdmissibleSpreadLoss I q Λ L)
    (τ : A.Node I) {M : ℝ} (hM : (A.C I q : ℝ) / W.h q + Λ * L ≤ M) :
    ((W.tree I).coins[|{ω | (W.tree I).Retained ω τ}]).real
        {ω | M ≤ ((W.tree I).count (A.nodesAt I q) ω : ℝ)}
      ≤ Real.exp 1 * M / ((A.C I q : ℝ) / W.h q + Λ * L)
        * Real.exp (-M / ((A.C I q : ℝ) / W.h q + Λ * L)) := by
  have hsp := (W.admissibleSpreadLoss_iff q Λ L).1 hadm
  have hM' : (W.tree I).bound (A.nodesAt I q) (W.h q) Λ L ≤ M := by
    rw [W.tree_bound]
    exact hM
  have h := (W.tree I).cond_tail_bound_second hsp τ
    ((W.tree I).bound_pos_of_nonempty hsp (nodesAt_nonempty_of_reachable hq)) hM'
  rwa [W.tree_bound] at h

/-! ### Corollary 4.6 -/

/-- **Paper, Corollary 4.6 (total size)**: let `(q_j)_{j ∈ J}` be a nonempty finite family of
states, with possible repetitions, and suppose each `q_j` has admissible `Λ_j`, `L_j`
(Definition 4.1) with `B_j = μ_j + Λ_j L_j ≤ B̄` for all `j`.  Then for every node `τ` and every
`M` (in particular `M ≥ 0`),
`Pr[∑_{j ∈ J} |S(q_j)| ≥ |J| M | τ ∈ R] ≤ 2 e^{-M/(2B̄)}`. -/
theorem paper_corollary_4_6 (W : ValidW A) {J : Type*} [Fintype J] [Nonempty J] (q : J → Q)
    (Λ L : J → ℝ) (hadm : ∀ j, W.AdmissibleSpreadLoss I (q j) (Λ j) (L j)) {B : ℝ}
    (hB : ∀ j, (A.C I (q j) : ℝ) / W.h (q j) + Λ j * L j ≤ B) (τ : A.Node I) (M : ℝ) :
    ((W.tree I).coins[|{ω | (W.tree I).Retained ω τ}]).real
        {ω | (Fintype.card J : ℝ) * M
          ≤ ∑ j, ((W.tree I).count (A.nodesAt I (q j)) ω : ℝ)}
      ≤ 2 * Real.exp (-M / (2 * B)) :=
  (W.tree I).cond_total_tail_bound (fun j => A.nodesAt I (q j)) (fun j => W.h (q j)) Λ L
    (fun j => (W.admissibleSpreadLoss_iff (q j) (Λ j) (L j)).1 (hadm j))
    (fun j => by rw [W.tree_bound]; exact hB j) τ M

/-- **Paper, the sentence after Corollary 4.6** ("with `J = T` and `q_e = src e` the sum is the
number of membership queries made in an untruncated generation; no union bound is necessary"),
for the model: if the source of every transition has admissible constants with `B ≤ B̄`, then
`Pr[W ≥ |T| M | τ ∈ R] ≤ 2 e^{-M/(2B̄)}`, where `W = A.queries` is the number of membership
queries `∑_{e ∈ T} |S(src e)|`. -/
theorem paper_corollary_4_6_queries (W : ValidW A) [Nonempty A.Trans] (Λ L : Q → ℝ)
    (hadm : ∀ e : A.Trans, W.AdmissibleSpreadLoss I e.src (Λ e.src) (L e.src)) {B : ℝ}
    (hB : ∀ e : A.Trans, (A.C I e.src : ℝ) / W.h e.src + Λ e.src * L e.src ≤ B)
    (τ : A.Node I) (M : ℝ) :
    ((W.tree I).coins[|{ω | (W.tree I).Retained ω τ}]).real
        {ω | (Fintype.card A.Trans : ℝ) * M ≤ A.queries I W.h W.pos W.mono ω}
      ≤ 2 * Real.exp (-M / (2 * B)) :=
  paper_corollary_4_6 W (fun e : A.Trans => e.src) (fun e => Λ e.src) (fun e => L e.src) hadm
    hB τ M

/-- **Paper, the sentence after Corollary 4.6**, for Algorithm 1: on every tape, the number of
membership queries counted by the instrumented procedure `algRunQ` (one for every pair `(e, w)`
with `w ∈ S(src e)`) is `∑_{e ∈ T} |S(src e)|`, where `S` is the family of sample sets that the
run returns. -/
theorem paper_queries_eq_sum_card {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    {pairs : List (A.Trans × WordsLE α n)} (hp : A.LevelOrdered pairs) (ω : A.Tape n) :
    (A.algRunQ I ω pairs).2 = ∑ e : A.Trans, ((A.algRunQ I ω pairs).1 e.src).card := by
  rw [algRunQ_eq hn hp ω]
  exact genQueries_eq hn ω

end Canon

end LNFA

/-! ## Part E.  The running example: conditional statements with the conditional measure -/

namespace RunningExample

open Classical

/-- **Paper, "Running example conditional means"**: given `([bb], q_2) ∈ R`, the leaf
`([ab], q_2)` has conditional inclusion probability `2/3`. -/
theorem cond_retained_xab_given_xbb :
    (T.coins[|{ω | T.Retained ω xbb}]).real {ω | T.Retained ω xab} = 2 / 3 := by
  rw [T.cond_real_eq_div]
  exact condProb_xab_given_xbb

/-- **Paper, "Running example conditional means"**: given `([bb], q_2) ∈ R`, the leaf
`([aa], q_2)` has conditional inclusion probability `1/3`. -/
theorem cond_retained_xaa_given_xbb :
    (T.coins[|{ω | T.Retained ω xbb}]).real {ω | T.Retained ω xaa} = 1 / 3 := by
  rw [T.cond_real_eq_div]
  exact condProb_xaa_given_xbb

/-- **Paper, "Running example conditional means"**: given `([aa], q_2) ∈ R`, the leaf
`([ab], q_2)` has conditional inclusion probability `1/3`. -/
theorem cond_retained_xab_given_xaa :
    (T.coins[|{ω | T.Retained ω xaa}]).real {ω | T.Retained ω xab} = 1 / 3 := by
  rw [T.cond_real_eq_div]
  exact condProb_xab_given_xaa

/-- **Paper, "Running example conditional means"**: given `([aa], q_2) ∈ R`, the leaf
`([bb], q_2)` has conditional inclusion probability `1/3`. -/
theorem cond_retained_xbb_given_xaa :
    (T.coins[|{ω | T.Retained ω xaa}]).real {ω | T.Retained ω xbb} = 1 / 3 := by
  rw [T.cond_real_eq_div]
  exact condProb_xbb_given_xaa

/-- **Paper, "Running example conditional means"**: `E[|S(q_2)| | ([bb], q_2) ∈ R] = 2`
(`= 1 + 2/3 + 1/3`). -/
theorem cond_mean_given_xbb :
    ∫ ω, (T.count (A.nodesAt I 2) ω : ℝ) ∂(T.coins[|{ω | T.Retained ω xbb}]) = 2 := by
  rw [T.cond_integral_count_eq_condMean]
  exact condMean_xbb

/-- **Paper, "Running example conditional means"**: `E[|S(q_2)| | ([aa], q_2) ∈ R] = 5/3`
(`= 1 + 1/3 + 1/3`). -/
theorem cond_mean_given_xaa :
    ∫ ω, (T.count (A.nodesAt I 2) ω : ℝ) ∂(T.coins[|{ω | T.Retained ω xaa}]) = 5 / 3 := by
  rw [T.cond_integral_count_eq_condMean]
  exact condMean_xaa

/-- **Paper, "Running example, continued"**: `B* = 2` is the conditional mean of `|S(q_2)|`
given `([bb], q_2) ∈ R`, and it is the maximum of `E[|S(q_2)| | τ ∈ R]` over all nodes `τ`. -/
theorem bstar_eq_cond_mean :
    ((A.nodesAt I 2).card : ℝ) * T.w T.root / 3
        + (A.nodesAt I 2).sup' nodesAt_two_nonempty (T.condMeanLoss (A.nodesAt I 2) 3)
      = ∫ ω, (T.count (A.nodesAt I 2) ω : ℝ) ∂(T.coins[|{ω | T.Retained ω xbb}]) := by
  rw [cond_mean_given_xbb, bstar_eq]

end RunningExample

/-! ## Part F.  Section 4.1 and Appendix A.8: the conditional mean (Lemma A.9) -/

namespace WTree

section CondMeanForms

open Classical

variable {N : Type*} [Fintype N] (T : WTree N)

omit [Fintype N] in
/-- If the root has depth `0`, the parent of a node of depth `m` has depth `m - 1`. -/
lemma depth_par_eq_sub_one (hroot : T.depth T.root = 0) (y : N) :
    T.depth (T.par y) = T.depth y - 1 := by
  by_cases hy : y = T.root
  · rw [hy, T.par_root, hroot]
  · have := T.depth_par y hy
    omega

omit [Fintype N] in
/-- If the root has depth `0`, the `j`-th ancestor of `x` has depth `depth x - j`. -/
lemma depth_iterate_par (hroot : T.depth T.root = 0) (j : ℕ) (x : N) :
    T.depth (T.par^[j] x) = T.depth x - j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', T.depth_par_eq_sub_one hroot, ih]
    omega

/-- The weighted loss of the root path `root = a_0, …, a_d = τ`, as the sum over
`i = 1, …, min(d, ℓ)` of `(1 - ρ(a_i)) μ_{a_i}`; here `a_i = par^[d - i] τ`, the root has depth
`0` and the target nodes have depth `ℓ`. -/
theorem condMeanLoss_eq_sum_Icc {S : Finset N} (hq : ℝ) {ℓ : ℕ} (hroot : T.depth T.root = 0)
    (hd : ∀ x ∈ S, T.depth x = ℓ) (τ : N) :
    T.condMeanLoss S hq τ
      = ∑ i ∈ Finset.Icc 1 (min (T.depth τ) ℓ),
          (1 - T.ρ (T.par^[T.depth τ - i] τ))
            * T.condMeanM S hq (T.par^[T.depth τ - i] τ) := by
  rw [T.condMeanLoss_eq_depth hq hd τ]
  have himg : ((T.path τ).erase T.root).filter (fun y => T.depth y ≤ ℓ)
      = (Finset.Icc 1 (min (T.depth τ) ℓ)).image (fun i => T.par^[T.depth τ - i] τ) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_image, Finset.mem_Icc,
      T.mem_path]
    constructor
    · rintro ⟨⟨hne, j, hj⟩, hyl⟩
      have hdy : T.depth y = T.depth τ - j := by
        rw [← hj, T.depth_iterate_par hroot]
      have hpos : 1 ≤ T.depth y := by
        have := T.depth_par y hne
        omega
      refine ⟨T.depth y, ⟨hpos, by omega⟩, ?_⟩
      have hj' : T.depth τ - T.depth y = j := by omega
      rw [hj', hj]
    · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩
      have hdep : T.depth (T.par^[T.depth τ - i] τ) = i := by
        rw [T.depth_iterate_par hroot]
        omega
      refine ⟨⟨fun hr => ?_, T.depth τ - i, rfl⟩, ?_⟩
      · rw [hr, hroot] at hdep
        omega
      · rw [hdep]
        omega
  rw [himg, Finset.sum_image]
  intro i hi i' hi' heq
  have hi1 := Finset.mem_Icc.1 (Finset.mem_coe.1 hi)
  have hi1' := Finset.mem_Icc.1 (Finset.mem_coe.1 hi')
  have h1 := T.depth_iterate_par hroot (T.depth τ - i) τ
  have h2 := T.depth_iterate_par hroot (T.depth τ - i') τ
  have heq' : T.par^[T.depth τ - i] τ = T.par^[T.depth τ - i'] τ := heq
  rw [heq'] at h1
  omega

/-- **Paper, Lemma A.9 (conditional mean)** in the form `E[X | τ ∈ R] = μ + loss(τ)`, with
Mathlib's conditional measure. -/
theorem cond_mean_eq {S : Finset N} {hq : ℝ} (hw : ∀ x ∈ S, T.w x = hq) (τ : N) :
    ∫ ω, (T.count S ω : ℝ) ∂(T.coins[|{ω | T.Retained ω τ}])
      = (S.card : ℝ) * T.w T.root / hq + T.condMeanLoss S hq τ := by
  rw [T.cond_integral_count_eq_condMean, T.condMean_eq hw]

/-- **Paper, Lemma A.9 (conditional mean)**, the displayed formula (also displayed in
Section 4.1): for a node `τ` with path `root = a_0, …, a_d = τ`,
`E[X | τ ∈ R] = μ + ∑_{i=1}^{min(d, ℓ)} (1 - ρ(a_i)) μ_{a_i}`, where `a_i = par^[d - i] τ`
and `μ_a = w(a) D(a) / h(q)`.  The root has depth `0` and the target nodes have depth `ℓ`. -/
theorem cond_mean_eq_sum_Icc {S : Finset N} {hq : ℝ} (hw : ∀ x ∈ S, T.w x = hq) {ℓ : ℕ}
    (hroot : T.depth T.root = 0) (hd : ∀ x ∈ S, T.depth x = ℓ) (τ : N) :
    ∫ ω, (T.count S ω : ℝ) ∂(T.coins[|{ω | T.Retained ω τ}])
      = (S.card : ℝ) * T.w T.root / hq
        + ∑ i ∈ Finset.Icc 1 (min (T.depth τ) ℓ),
            (1 - T.ρ (T.par^[T.depth τ - i] τ))
              * (T.w (T.par^[T.depth τ - i] τ) * (T.desc S (T.par^[T.depth τ - i] τ) : ℝ)
                / hq) := by
  rw [T.cond_mean_eq hw, T.condMeanLoss_eq_sum_Icc hq hroot hd τ]
  rfl

/-- **Paper, Lemma A.9, "consequently `B* = max_τ E[X | τ ∈ R]`"** (also Section 4.1: "`B*` is
the maximum conditional mean over all `τ`"), with Mathlib's conditional measure. -/
theorem isGreatest_cond_mean {S : Finset N} {hq : ℝ} (hw : ∀ x ∈ S, T.w x = hq)
    (hS : S.Nonempty) :
    IsGreatest
      (Set.range fun τ : N => ∫ ω, (T.count S ω : ℝ) ∂(T.coins[|{ω | T.Retained ω τ}]))
      ((S.card : ℝ) * T.w T.root / hq + S.sup' hS (T.condMeanLoss S hq)) := by
  have he : (fun τ : N => ∫ ω, (T.count S ω : ℝ) ∂(T.coins[|{ω | T.Retained ω τ}]))
      = T.condMean S := funext fun τ => T.cond_integral_count_eq_condMean S τ
  rw [he]
  exact T.isGreatest_condMean hw hS

/-- **Paper, proof of Lemma A.9**: the maximum of `E[X | τ ∈ R]` is attained at a node of
`N_q`. -/
theorem exists_mem_cond_mean_eq_max {S : Finset N} {hq : ℝ} (hw : ∀ x ∈ S, T.w x = hq)
    (hS : S.Nonempty) :
    ∃ x ∈ S, ∫ ω, (T.count S ω : ℝ) ∂(T.coins[|{ω | T.Retained ω x}])
      = (S.card : ℝ) * T.w T.root / hq + S.sup' hS (T.condMeanLoss S hq) := by
  obtain ⟨x, hx, he⟩ := T.exists_mem_condMean_eq_max hw hS
  exact ⟨x, hx, by rw [T.cond_integral_count_eq_condMean, he]⟩

/-- **Paper, Section 4.1**: `μ_a = w(a) D(a) / h(q)` is the conditional mean number of retained
target descendants of `a`: `E[#{x ∈ N_q : a ⪯ x, x ∈ R} | a ∈ R] = μ_a`. -/
theorem cond_integral_retained_below {S : Finset N} {hq : ℝ} (hq0 : 0 < hq)
    (hw : ∀ x ∈ S, T.w x = hq) (a : N) :
    ∫ ω, ((S.filter fun x => T.Anc a x ∧ T.Retained ω x).card : ℝ)
        ∂(T.coins[|{ω | T.Retained ω a}])
      = T.w a * (T.desc S a : ℝ) / hq := by
  rw [T.cond_integral_retained]
  exact T.condMean_retained_below hq0 hw a

variable {T} in
/-- **Paper, the sentence after Definition 4.1**: "the spread is a bound on the expected number
of target nodes below any node that we retain":
`E[#{x ∈ N_q : a ⪯ x, x ∈ R} | a ∈ R] ≤ Λ`. -/
theorem Spread.cond_integral_retained_below_le {S : Finset N} {hq Λ L : ℝ}
    (h : T.Spread S hq Λ L) (a : N) :
    ∫ ω, ((S.filter fun x => T.Anc a x ∧ T.Retained ω x).card : ℝ)
        ∂(T.coins[|{ω | T.Retained ω a}]) ≤ Λ := by
  rw [T.cond_integral_retained]
  exact h.condMean_retained_below_le a

variable {T} in
/-- **Paper, the sentence after Definition A.8**: `L_m ≤ Λ L` (and hence `B* ≤ B`,
`Spread.sup_bstar_le_bound`). -/
theorem Spread.sup_condMeanLoss_le {S : Finset N} {hq Λ L : ℝ} (h : T.Spread S hq Λ L)
    (hS : S.Nonempty) : S.sup' hS (T.condMeanLoss S hq) ≤ Λ * L :=
  Finset.sup'_le hS _ fun x _ => h.condMeanLoss_le x

end CondMeanForms

end WTree

/-! ## Part G.  Appendix A.9–A.13: generating functions, Theorem A.12, Corollary A.13 -/

namespace PS

lemma constantCoeff_one_sub_C_mul_X (c : ℝ) : constantCoeff (1 - C c * X : ℝ⟦X⟧) = 1 := by
  simp

/-- `PS.geo a ζ` is the power series `a s / (1 - ζ s)`, written with Mathlib's inverse. -/
theorem geo_eq_mul_inv (a ζ : ℝ) : geo a ζ = C a * X * (1 - C ζ * X)⁻¹ := by
  rw [PowerSeries.eq_mul_inv_iff_mul_eq
    (by rw [constantCoeff_one_sub_C_mul_X]; exact one_ne_zero)]
  exact geo_mul a ζ

/-- `PS.Q ζ` is the power series `1 / (1 - ζ s)²`, written with Mathlib's inverse. -/
theorem Q_eq_inv_sq (ζ : ℝ) : Q ζ = ((1 - C ζ * X) ^ 2)⁻¹ := by
  rw [PowerSeries.eq_inv_iff_mul_eq_one
    (by rw [map_pow, constantCoeff_one_sub_C_mul_X, one_pow]; exact one_ne_zero)]
  exact Q_mul ζ

/-- **Paper, proof of Theorem A.12**: "the coefficient of `s^k` in `(1 - s B*/2)^{-2}` is
`(k + 1) (B*/2)^k`". -/
theorem coeff_inv_sq (b : ℝ) (k : ℕ) :
    coeff k (((1 - C b * X) ^ 2)⁻¹ : ℝ⟦X⟧) = ((k : ℝ) + 1) * b ^ k := by
  rw [← Q_eq_inv_sq, Q, coeff_mk]

/-- **Paper, Theorem A.12, last inequality**, as an inequality of power series:
`exp (μ s / (1 - s ζ)) · 1 / (1 - s ζ)² ≼ 1 / (1 - s B*/2)²` with `B* = μ + 2 ζ`, for
`μ, ζ ≥ 0`. -/
theorem exp_geo_mul_inv_sq_le {μ ζ : ℝ} (hμ : 0 ≤ μ) (hζ : 0 ≤ ζ) :
    (exp ℝ).subst (C μ * X * (1 - C ζ * X)⁻¹) * ((1 - C ζ * X) ^ 2)⁻¹
      ≼ ((1 - C ((μ + 2 * ζ) / 2) * X) ^ 2)⁻¹ := by
  have h := G_le_Q hμ (by linarith : (0 : ℝ) ≤ 2 * ζ)
  rw [G_eq, mul_div_cancel_left₀ _ (two_ne_zero' ℝ), E_eq_subst, geo_eq_mul_inv, Q_eq_inv_sq,
    Q_eq_inv_sq, mul_comm] at h
  exact h

end PS

namespace WTree

section Series

open Classical PS

variable {N : Type*} [Fintype N] (T : WTree N)

/-- **Paper, Appendix A.10**: "for a bounded random variable `Y ≥ 0`, the statement
`E e^{sY} ≼ G` means `E Y^k ≤ k! g_k` for all `k`".  The left side is the moment series
`T.ms 1 Y = ∑_k E[Y^k] s^k / k!`. -/
theorem ms_one_le_iff (Y : (N → Bool) → ℝ) (G : ℝ⟦X⟧) :
    T.ms (fun _ => 1) Y ≼ G
      ↔ ∀ k : ℕ, ∫ ω, Y ω ^ k ∂T.coins ≤ (k.factorial : ℝ) * coeff k G := by
  have hk : ∀ k : ℕ, (0 : ℝ) < k.factorial := fun k => Nat.cast_pos.2 (Nat.factorial_pos k)
  constructor
  · intro h k
    have h1 := h k
    rw [coeff_ms] at h1
    simp only [one_mul] at h1
    exact (div_le_iff₀' (hk k)).1 h1
  · intro h k
    rw [coeff_ms]
    simp only [one_mul]
    exact (div_le_iff₀' (hk k)).2 (h k)

/-- `E e^{sX} ≼ G` for the number `X` of retained target nodes means `E X^k ≤ k! g_k` for all
`k`: the moment series of `X` is `T.Φ S T.root`. -/
theorem Φ_root_le_iff (S : Finset N) (G : ℝ⟦X⟧) :
    T.Φ S T.root ≼ G
      ↔ ∀ k : ℕ, ∫ ω, (T.count S ω : ℝ) ^ k ∂T.coins ≤ (k.factorial : ℝ) * coeff k G := by
  have h : ∀ k : ℕ, ∫ ω, (T.count S ω : ℝ) ^ k ∂T.coins
      = ∫ ω, (T.sub S T.root ω : ℝ) ^ k ∂T.coins := fun k => by
    simp_rw [T.count_eq_sub_root]
  simp_rw [h]
  exact T.ms_one_le_iff _ G

/-- The conditional moment series `E[e^{sX} | τ ∈ R] = ∑_k E[X^k | τ ∈ R] s^k / k!` of the
number `X` of retained nodes of `S`, with Mathlib's conditional measure. -/
def condMomentSeries (S : Finset N) (τ : N) : ℝ⟦X⟧ :=
  PowerSeries.mk fun k =>
    (∫ ω, (T.count S ω : ℝ) ^ k ∂(T.coins[|{ω | T.Retained ω τ}])) / (k.factorial : ℝ)

/-- `E[e^{sX} | τ ∈ R] ≼ G` means `E[X^k | τ ∈ R] ≤ k! g_k` for all `k`. -/
theorem condMomentSeries_le_iff (S : Finset N) (τ : N) (G : ℝ⟦X⟧) :
    T.condMomentSeries S τ ≼ G
      ↔ ∀ k : ℕ, ∫ ω, (T.count S ω : ℝ) ^ k ∂(T.coins[|{ω | T.Retained ω τ}])
          ≤ (k.factorial : ℝ) * coeff k G := by
  have hk : ∀ k : ℕ, (0 : ℝ) < k.factorial := fun k => Nat.cast_pos.2 (Nat.factorial_pos k)
  constructor
  · intro h k
    have h1 := h k
    rw [condMomentSeries, coeff_mk] at h1
    exact (div_le_iff₀' (hk k)).1 h1
  · intro h k
    rw [condMomentSeries, coeff_mk]
    exact (div_le_iff₀' (hk k)).2 (h k)

/-- The series `T.Ψ S root τ` of `Subtree.lean` (moments on the event `τ ∈ R`) is
`Pr[τ ∈ R]` times the conditional moment series. -/
theorem Ψ_root_eq_C_mul (S : Finset N) (τ : N) :
    T.Ψ S T.root τ = C (T.coins.real {ω | T.Retained ω τ}) * T.condMomentSeries S τ := by
  have hP := (T.coins_retained_pos τ).ne'
  ext k
  have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
  rw [coeff_C_mul, condMomentSeries, coeff_mk, T.cond_integral_retained,
    T.integral_retained_count_pow]
  field_simp

/-- A bound for `T.Ψ S root τ` with the factor `Pr[τ ∈ R]` is a bound for the conditional
moment series. -/
theorem condMomentSeries_le_of_Ψ_le {S : Finset N} {τ : N} {G : ℝ⟦X⟧}
    (h : T.Ψ S T.root τ ≼ C (T.coins.real {ω | T.Retained ω τ}) * G) :
    T.condMomentSeries S τ ≼ G := by
  intro k
  have hk := h k
  rw [T.Ψ_root_eq_C_mul, coeff_C_mul, coeff_C_mul] at hk
  exact le_of_mul_le_mul_left hk (T.coins_retained_pos τ)

/-! ### Appendix A.9: equation (2) -/

/-- **Paper, Appendix A.9**: for a node `a` that is not a target node (in the paper: `a` at
depth less than `ℓ`), `X_a = ∑_c ξ_c X_c` over the children `c` of `a`. -/
theorem sub_eq_sum_children (S : Finset N) {a : N} (ha : a ∉ S) (ω : N → Bool) :
    (T.sub S a ω : ℝ) = ∑ c ∈ T.children a, if ω c = true then (T.sub S c ω : ℝ) else 0 := by
  rw [T.sub_rec S a ω]
  simp only [ha, ↓reduceIte, zero_add]

/-- **Paper, equation (2), first identity**, for the generating functions as real functions:
for a node `a` that is not a target node and every real `s`,
`φ_a(s) = ∏_c (1 - ρ(c) + ρ(c) φ_c(s))`, where `φ_a(s) = E e^{s X_a}`. -/
theorem integral_exp_sub_rec (S : Finset N) {a : N} (ha : a ∉ S) (s : ℝ) :
    ∫ ω, Real.exp (s * (T.sub S a ω : ℝ)) ∂T.coins
      = ∏ c ∈ T.children a,
          (1 - T.ρ c + T.ρ c * ∫ ω, Real.exp (s * (T.sub S c ω : ℝ)) ∂T.coins) := by
  have hpt : ∀ ω : N → Bool, Real.exp (s * (T.sub S a ω : ℝ))
      = ∏ c ∈ T.children a,
          (if ω c = true then Real.exp (s * (T.sub S c ω : ℝ)) else 1) := by
    intro ω
    rw [T.sub_eq_sum_children S ha ω, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun c _ => ?_
    by_cases hω : ω c = true
    · simp [hω]
    · simp [hω]
  have hdep : ∀ c ∈ T.children a,
      DepOn (fun ω : N → Bool => if ω c = true then Real.exp (s * (T.sub S c ω : ℝ)) else 1)
        (T.below c) := fun c _ =>
    (DepOn.coin c (T.self_mem_below c)).comp₂
      ((T.depOn_sub S c).mono (T.sbelow_subset_below c))
      fun b y => if b = true then Real.exp (s * y) else 1
  simp_rw [hpt]
  rw [T.integral_prod_of_depOn (T.children a)
    (fun c ω => if ω c = true then Real.exp (s * (T.sub S c ω : ℝ)) else 1) T.below
    (fun c hc c' hc' hne => T.disjoint_below hc hc' hne) hdep]
  refine Finset.prod_congr rfl fun c _ => ?_
  have hH : DepOn (fun ω : N → Bool => Real.exp (s * (T.sub S c ω : ℝ)) - 1) (T.sbelow c) :=
    (T.depOn_sub S c).comp fun y => Real.exp (s * y) - 1
  have hpt2 : ∀ ω : N → Bool,
      (if ω c = true then Real.exp (s * (T.sub S c ω : ℝ)) else 1)
        = 1 + (if ω c = true then (1 : ℝ) else 0)
            * (Real.exp (s * (T.sub S c ω : ℝ)) - 1) := by
    intro ω
    by_cases hω : ω c = true
    · simp [hω]
    · simp [hω]
  simp_rw [hpt2]
  rw [integral_add (integrable_const _) Integrable.of_finite, integral_const, probReal_univ,
    one_smul, T.integral_coin_mul hH (T.self_not_mem_sbelow c),
    integral_sub Integrable.of_finite (integrable_const _), integral_const, probReal_univ,
    one_smul]
  ring

/-- **Paper, equation (2), first identity**, for the moment series: for a node `a` that is not
a target node, `φ_a = ∏_c (1 - ρ(c) + ρ(c) φ_c)`. -/
theorem Φ_rec_of_notMem (S : Finset N) {a : N} (ha : a ∉ S) :
    T.Φ S a = ∏ c ∈ T.children a, (C (1 - T.ρ c) + C (T.ρ c) * T.Φ S c) := by
  rw [T.Φ_rec S a]
  simp only [ha, ↓reduceIte, one_mul]

/-- **Paper, equation (2), second identity**: for a node `a` that is not a target node,
`μ_a = ∑_c ρ(c) μ_c`. -/
theorem subMean_eq_sum_children {S : Finset N} {hq : ℝ} (hq0 : 0 < hq)
    (hw : ∀ x ∈ S, T.w x = hq) {a : N} (ha : a ∉ S) :
    T.subMean S hq a = ∑ c ∈ T.children a, T.ρ c * T.subMean S hq c := by
  rw [T.subMean_rec hq0 hw a]
  simp only [ha, ↓reduceIte, zero_add]

/-! ### Theorem A.12 -/

/-- The standing facts for a nonempty target set of common weight `hq`: `hq > 0`, `L_m ≥ 0`
and `μ > 0`. -/
lemma sharp_basic {S : Finset N} {hq : ℝ} (hw : ∀ x ∈ S, T.w x = hq) (hS : S.Nonempty) :
    0 < hq ∧ 0 ≤ S.sup' hS (T.condMeanLoss S hq) ∧ 0 < (S.card : ℝ) * T.w T.root / hq := by
  obtain ⟨x₀, hx₀⟩ := hS
  have hq0 : 0 < hq := hw x₀ hx₀ ▸ T.w_pos x₀
  exact ⟨hq0, (T.condMeanLoss_nonneg hw x₀).trans (Finset.le_sup' (T.condMeanLoss S hq) hx₀),
    div_pos (mul_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨x₀, hx₀⟩)) (T.w_pos _)) hq0⟩

/-- **Paper, Theorem A.12 (sharp bounds)**.  With `μ = |N_q| w(root) / h(q)`, the weighted path
loss `L_m` (Definition A.8), `ζ = L_m / 2` and `B* = μ + L_m`, for every node `τ`:

* `E e^{sX} ≼ exp (μ s / (1 - s ζ))`;
* `E[e^{sX} | τ ∈ R] ≼ exp (μ s / (1 - s ζ)) · 1 / (1 - s ζ)² ≼ 1 / (1 - s B*/2)²`;
* in particular `E[X^k | τ ∈ R] ≤ (k + 1)! (B*/2)^k` for all `k ≥ 0`.

Here `≼` is the coefficientwise order `PS.Le`, `T.Φ S T.root` is the moment series of `X`
(`Φ_root_le_iff`), and `T.condMomentSeries S τ` the conditional one
(`condMomentSeries_le_iff`). -/
theorem sharp_bounds_paper {S : Finset N} {hq : ℝ} (hw : ∀ x ∈ S, T.w x = hq)
    (hS : S.Nonempty) (τ : N) :
    let μ := (S.card : ℝ) * T.w T.root / hq
    let Lm := S.sup' hS (T.condMeanLoss S hq)
    let ζ := Lm / 2
    let Bstar := μ + Lm
    T.Φ S T.root ≼ (exp ℝ).subst (C μ * X * (1 - C ζ * X)⁻¹) ∧
      T.condMomentSeries S τ
        ≼ (exp ℝ).subst (C μ * X * (1 - C ζ * X)⁻¹) * ((1 - C ζ * X) ^ 2)⁻¹ ∧
      (exp ℝ).subst (C μ * X * (1 - C ζ * X)⁻¹) * ((1 - C ζ * X) ^ 2)⁻¹
        ≼ ((1 - C (Bstar / 2) * X) ^ 2)⁻¹ ∧
      ∀ k : ℕ, ∫ ω, (T.count S ω : ℝ) ^ k ∂(T.coins[|{ω | T.Retained ω τ}])
        ≤ ((k + 1).factorial : ℝ) * (Bstar / 2) ^ k := by
  intro μ Lm ζ Bstar
  obtain ⟨hq0, hLm0, hμ0⟩ := T.sharp_basic hw hS
  have hζ : T.zeta S hq T.root = ζ := T.zeta_root hS
  have hζ0 : 0 ≤ ζ := div_nonneg hLm0 (by norm_num)
  refine ⟨?_, ?_, ?_, fun k => T.cond_sharp_moment_bound hw hS τ k⟩
  · rw [← geo_eq_mul_inv, ← E_eq_subst]
    exact T.Φ_root_le_Lm hq0 hw hS
  · rw [← geo_eq_mul_inv, ← E_eq_subst, ← Q_eq_inv_sq, mul_comm]
    have h := T.Ψ_root_le_zeta hq0 hw τ
    rw [hζ] at h
    exact T.condMomentSeries_le_of_Ψ_le h
  · have h := exp_geo_mul_inv_sq_le hμ0.le hζ0
    have e : (μ + 2 * ζ) / 2 = Bstar / 2 := by
      show (μ + 2 * (Lm / 2)) / 2 = (μ + Lm) / 2
      ring
    rwa [e] at h

/-- **Paper, Theorem A.12, first statement, as a bound on the moments**:
`E X^k ≤ k! [s^k] exp (μ s / (1 - s ζ))` for all `k`, with `ζ = L_m / 2`. -/
theorem sharp_uncond_moments_paper {S : Finset N} {hq : ℝ} (hw : ∀ x ∈ S, T.w x = hq)
    (hS : S.Nonempty) (k : ℕ) :
    ∫ ω, (T.count S ω : ℝ) ^ k ∂T.coins
      ≤ (k.factorial : ℝ) * coeff k ((exp ℝ).subst
          (C ((S.card : ℝ) * T.w T.root / hq) * X
            * (1 - C (S.sup' hS (T.condMeanLoss S hq) / 2) * X)⁻¹)) :=
  (T.Φ_root_le_iff S _).1 (T.sharp_bounds_paper hw hS T.root).1 k

/-- **Paper, proof of Theorem A.12, the unconditional induction**: for every node `a`,
`φ_a ≼ exp (μ_a s / (1 - s ζ(a)))` (for a node with `D(a) = 0` both sides are `1`). -/
theorem Φ_le_zeta_paper {S : Finset N} {hq : ℝ} (hq0 : 0 < hq) (hw : ∀ x ∈ S, T.w x = hq)
    (a : N) :
    T.Φ S a ≼ (exp ℝ).subst (C (T.subMean S hq a) * X * (1 - C (T.zeta S hq a) * X)⁻¹) := by
  rw [← geo_eq_mul_inv]
  exact T.Φ_le_zeta_subst hq0 hw a

/-! ### Corollary A.13 -/

/-- **Paper, proof of Corollary A.13** (the generating function behind "Markov's inequality for
`e^{sX}`"): for `0 ≤ s < 2/B*`, `E[e^{sX} | τ ∈ R] ≤ 1 / (1 - s B*/2)²`. -/
theorem cond_sharp_mgf_bound {S : Finset N} {hq : ℝ} (hw : ∀ x ∈ S, T.w x = hq)
    (hS : S.Nonempty) (τ : N) {s : ℝ} (hs : 0 ≤ s)
    (hsB : s < 2 / ((S.card : ℝ) * T.w T.root / hq + S.sup' hS (T.condMeanLoss S hq))) :
    ∫ ω, Real.exp (s * (T.count S ω : ℝ)) ∂(T.coins[|{ω | T.Retained ω τ}])
      ≤ 1 / (1 - s * (((S.card : ℝ) * T.w T.root / hq
          + S.sup' hS (T.condMeanLoss S hq)) / 2)) ^ 2 := by
  obtain ⟨hq0, hLm0, hμ0⟩ := T.sharp_basic hw hS
  have hB : 0 < (S.card : ℝ) * T.w T.root / hq + S.sup' hS (T.condMeanLoss S hq) := by
    linarith
  have hsB' : s * (((S.card : ℝ) * T.w T.root / hq
      + S.sup' hS (T.condMeanLoss S hq)) / 2) < 1 := by
    have h1 := (lt_div_iff₀ hB).1 hsB
    linarith
  rw [one_div]
  exact T.cond_integral_le (T.coins_retained_pos τ)
    (T.sharp_mgf_bound hq0 hw hLm0 (fun x hx => Finset.le_sup' (T.condMeanLoss S hq) hx) τ hs
      hsB')

/-- **Paper, Corollary A.13 (sharp tails), first bound**: for every node `τ`, `θ ∈ (0, 1)` and
every `M` (in particular `M ≥ 0`), `Pr[X ≥ M | τ ∈ R] ≤ e^{-2θM/B*} / (1 - θ)²`. -/
theorem cond_sharp_tail_bound_theta {S : Finset N} {hq : ℝ} (hw : ∀ x ∈ S, T.w x = hq)
    (hS : S.Nonempty) (τ : N) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (M : ℝ) :
    (T.coins[|{ω | T.Retained ω τ}]).real {ω | M ≤ (T.count S ω : ℝ)}
      ≤ Real.exp (-(2 * θ * M
          / ((S.card : ℝ) * T.w T.root / hq + S.sup' hS (T.condMeanLoss S hq))))
        / (1 - θ) ^ 2 := by
  obtain ⟨hq0, hLm0, hμ0⟩ := T.sharp_basic hw hS
  exact T.cond_real_le (T.coins_retained_pos τ)
    (T.sharp_tail_bound_theta hq0 hw hLm0
      (fun x hx => Finset.le_sup' (T.condMeanLoss S hq) hx) (by linarith) τ hθ0.le hθ1 M)

/-- **Paper, Corollary A.13 (sharp tails), second bound**: for every node `τ` and `M ≥ B*`,
`Pr[X ≥ M | τ ∈ R] ≤ (eM/B*)² e^{-2M/B*}`. -/
theorem cond_sharp_tail_bound_large {S : Finset N} {hq : ℝ} (hw : ∀ x ∈ S, T.w x = hq)
    (hS : S.Nonempty) (τ : N) {M : ℝ}
    (hM : (S.card : ℝ) * T.w T.root / hq + S.sup' hS (T.condMeanLoss S hq) ≤ M) :
    (T.coins[|{ω | T.Retained ω τ}]).real {ω | M ≤ (T.count S ω : ℝ)}
      ≤ (Real.exp 1 * M
          / ((S.card : ℝ) * T.w T.root / hq + S.sup' hS (T.condMeanLoss S hq))) ^ 2
        * Real.exp (-(2 * M
          / ((S.card : ℝ) * T.w T.root / hq + S.sup' hS (T.condMeanLoss S hq)))) := by
  obtain ⟨hq0, hLm0, hμ0⟩ := T.sharp_basic hw hS
  exact T.cond_real_le (T.coins_retained_pos τ)
    (T.sharp_tail_bound_large hq0 hw hLm0
      (fun x hx => Finset.le_sup' (T.condMeanLoss S hq) hx) (by linarith) τ hM)

/-- **Paper, Corollary A.13 (sharp tails), `θ = 1/2`** (also quoted in Section 4.1):
`Pr[X ≥ M | τ ∈ R] ≤ 4 e^{-M/B*}`. -/
theorem cond_sharp_tail_bound {S : Finset N} {hq : ℝ} (hw : ∀ x ∈ S, T.w x = hq)
    (hS : S.Nonempty) (τ : N) (M : ℝ) :
    (T.coins[|{ω | T.Retained ω τ}]).real {ω | M ≤ (T.count S ω : ℝ)}
      ≤ 4 * Real.exp
          (-M / ((S.card : ℝ) * T.w T.root / hq + S.sup' hS (T.condMeanLoss S hq))) := by
  obtain ⟨hq0, hLm0, hμ0⟩ := T.sharp_basic hw hS
  exact T.cond_real_le (T.coins_retained_pos τ)
    (T.sharp_tail_bound hq0 hw hLm0
      (fun x hx => Finset.le_sup' (T.condMeanLoss S hq) hx) τ M)

/-- **Paper, Corollary A.13, "with `θ = 1/2` the first bound is `4 e^{-M/B*}`"**: the
arithmetic identity. -/
theorem sharp_tail_theta_half (M B : ℝ) :
    Real.exp (-(2 * (1 / 2) * M / B)) / (1 - 1 / 2) ^ 2 = 4 * Real.exp (-M / B) := by
  have e : -(2 * (1 / 2) * M / B) = -M / B := by ring
  rw [e]
  norm_num
  ring

/-- **Paper, Corollary A.13, "Corollary 4.6 holds with `4 e^{-M/B̄}` on the right"**, on an
abstract tree: under the hypotheses of Corollary 4.6 (admissible constants with `B_j ≤ B̄`),
`Pr[∑_j X_j ≥ |J| M | τ ∈ R] ≤ 4 e^{-M/B̄}`.  No hypothesis `B̄ > 0` is needed. -/
theorem cond_sharp_total_tail_bound {J : Type*} [Fintype J] [Nonempty J]
    (S : J → Finset N) (hq Λ L : J → ℝ) (h : ∀ j, T.Spread (S j) (hq j) (Λ j) (L j)) {B : ℝ}
    (hBj : ∀ j, T.bound (S j) (hq j) (Λ j) (L j) ≤ B) (τ : N) (M : ℝ) :
    (T.coins[|{ω | T.Retained ω τ}]).real
        {ω | (Fintype.card J : ℝ) * M ≤ ∑ j, (T.count (S j) ω : ℝ)}
      ≤ 4 * Real.exp (-M / B) := by
  have hB0 : 0 ≤ B := (h (Classical.arbitrary J)).bound_nonneg.trans (hBj _)
  refine T.cond_real_le (T.coins_retained_pos τ) ?_
  rcases hB0.eq_or_lt with hB | hB
  · rw [← hB, div_zero, Real.exp_zero, mul_one]
    have h1 : T.coins.real ({ω | T.Retained ω τ} ∩
        {ω | (Fintype.card J : ℝ) * M ≤ ∑ j, (T.count (S j) ω : ℝ)})
        ≤ T.coins.real {ω | T.Retained ω τ} := measureReal_mono Set.inter_subset_left
    have h2 : 0 ≤ T.coins.real {ω | T.Retained ω τ} := measureReal_nonneg
    linarith
  · exact T.sharp_total_tail_bound S hq (fun j => Λ j * L j) (fun j => (h j).hq_pos)
      (fun j => (h j).weight) (fun j => mul_nonneg (h j).Λ_nonneg (h j).L_nonneg)
      (fun j x _ => (h j).condMeanLoss_le x) hB hBj τ M

end Series

end WTree

/-! ## Part H.  The canonical tree with valid weights: Section 4.1 and Appendix A.8–A.13 -/

namespace LNFA

section CanonSharp

open Classical PS

variable {α Q : Type*} [Finite α] [Finite Q] {A : LNFA α Q} {I : Indep α}

/-- **Paper, Definition A.8**: the weighted path loss
`L_m = max_{x ∈ N_q} ∑_{y ∈ path(x), y ≠ root} (1 - ρ(y)) μ_y`, for a state `q` with
`N_q ≠ ∅` (`weightedPathLoss_eq` spells the formula out). -/
def ValidW.weightedPathLoss (W : ValidW A) (I : Indep α) (q : Q)
    (hS : (A.nodesAt I q).Nonempty) : ℝ :=
  (A.nodesAt I q).sup' hS ((W.tree I).condMeanLoss (A.nodesAt I q) (W.h q))

/-- **Paper, Definition A.8**: `B* = μ + L_m`. -/
def ValidW.bstar (W : ValidW A) (I : Indep α) (q : Q) (hS : (A.nodesAt I q).Nonempty) : ℝ :=
  (A.C I q : ℝ) / W.h q + W.weightedPathLoss I q hS

/-- Definition A.8 spelled out, with `ρ(y) = h(st(par y)) / h(st(y))` and
`μ_y = h(st(y)) D(y) / h(q)`. -/
theorem ValidW.weightedPathLoss_eq (W : ValidW A) (q : Q) (hS : (A.nodesAt I q).Nonempty) :
    W.weightedPathLoss I q hS = (A.nodesAt I q).sup' hS fun x =>
      ∑ y ∈ ((W.tree I).path x).erase (A.root I),
        (1 - W.h y.par.state / W.h y.state)
          * (W.h y.state * ((W.tree I).desc (A.nodesAt I q) y : ℝ) / W.h q) :=
  rfl

/-- `B*` in the form used by the abstract theorems. -/
lemma ValidW.tree_bstar (W : ValidW A) (q : Q) (hS : (A.nodesAt I q).Nonempty) :
    ((A.nodesAt I q).card : ℝ) * (W.tree I).w (W.tree I).root / W.h q
        + (A.nodesAt I q).sup' hS ((W.tree I).condMeanLoss (A.nodesAt I q) (W.h q))
      = W.bstar I q hS := by
  rw [W.tree_mean]
  rfl

/-- `B* > 0`. -/
lemma ValidW.bstar_pos (W : ValidW A) (q : Q) (hS : (A.nodesAt I q).Nonempty) :
    0 < W.bstar I q hS := by
  obtain ⟨-, h2, h3⟩ := (W.tree I).sharp_basic (W.tree_weight q) hS
  rw [← W.tree_bstar q hS]
  linarith

/-- **Paper, Section 4.1 and the sentence after Definition A.8**: `L_m ≤ Λ L` and
`B* = μ + L_m ≤ B` for admissible `Λ`, `L`. -/
theorem paper_bstar_le_bound (W : ValidW A) {q : Q} {Λ L : ℝ}
    (hadm : W.AdmissibleSpreadLoss I q Λ L) (hS : (A.nodesAt I q).Nonempty) :
    W.weightedPathLoss I q hS ≤ Λ * L ∧
      W.bstar I q hS ≤ (A.C I q : ℝ) / W.h q + Λ * L := by
  have h1 : W.weightedPathLoss I q hS ≤ Λ * L :=
    ((W.admissibleSpreadLoss_iff q Λ L).1 hadm).sup_condMeanLoss_le hS
  exact ⟨h1, add_le_add le_rfl h1⟩

/-- **Paper, Lemma A.9 (conditional mean)**, and the display of Section 4.1: for a node `τ` of
depth `d` with path `root = a_0, …, a_d = τ` (`a_i = par^[d - i] τ`) and a state `q` of level
`ℓ`, `E[X | τ ∈ R] = μ + ∑_{i=1}^{min(d, ℓ)} (1 - ρ(a_i)) μ_{a_i}`, where
`μ_a = h(st(a)) D(a) / h(q)`. -/
theorem paper_lemma_A_9 (W : ValidW A) (q : Q) (τ : A.Node I) :
    ∫ ω, ((W.tree I).count (A.nodesAt I q) ω : ℝ)
        ∂((W.tree I).coins[|{ω | (W.tree I).Retained ω τ}])
      = (A.C I q : ℝ) / W.h q
        + ∑ i ∈ Finset.Icc 1 (min (A.level τ.state) (A.level q)),
            (1 - (W.tree I).ρ (Node.par^[A.level τ.state - i] τ))
              * (W.h (Node.par^[A.level τ.state - i] τ).state
                  * ((W.tree I).desc (A.nodesAt I q) (Node.par^[A.level τ.state - i] τ) : ℝ)
                / W.h q) := by
  have h := (W.tree I).cond_mean_eq_sum_Icc (W.tree_weight q) (ℓ := A.level q)
    (show A.level (A.root I).state = 0 from A.level_init)
    (fun x hx => by
      show A.level x.state = A.level q
      rw [mem_nodesAt.1 hx]) τ
  rw [W.tree_mean] at h
  exact h

/-- **Paper, Lemma A.9, "consequently"** (and Section 4.1): `B* = max_τ E[X | τ ∈ R]`. -/
theorem paper_lemma_A_9_max (W : ValidW A) (q : Q) (hS : (A.nodesAt I q).Nonempty) :
    IsGreatest
      (Set.range fun τ : A.Node I => ∫ ω, ((W.tree I).count (A.nodesAt I q) ω : ℝ)
        ∂((W.tree I).coins[|{ω | (W.tree I).Retained ω τ}]))
      (W.bstar I q hS) := by
  have h := (W.tree I).isGreatest_cond_mean (W.tree_weight q) hS
  rwa [W.tree_bstar] at h

/-- **Paper, equation (2)**: for a node `a` at depth less than `ℓ`, with `X_a` the number of
target nodes below `a` whose coins strictly below `a` succeed and `φ_a(s) = E e^{s X_a}`,
`φ_a(s) = ∏_c (1 - ρ(c) + ρ(c) φ_c(s))` for every real `s`, and `μ_a = ∑_c ρ(c) μ_c`; the
products and sums are over the children `c` of `a`. -/
theorem paper_equation_2 (W : ValidW A) (q : Q) {a : A.Node I}
    (ha : A.level a.state < A.level q) :
    (∀ s : ℝ, ∫ ω, Real.exp (s * ((W.tree I).sub (A.nodesAt I q) a ω : ℝ)) ∂(W.tree I).coins
        = ∏ c ∈ (W.tree I).children a,
            (1 - (W.tree I).ρ c + (W.tree I).ρ c
              * ∫ ω, Real.exp (s * ((W.tree I).sub (A.nodesAt I q) c ω : ℝ))
                  ∂(W.tree I).coins)) ∧
      (W.tree I).subMean (A.nodesAt I q) (W.h q) a
        = ∑ c ∈ (W.tree I).children a,
            (W.tree I).ρ c * (W.tree I).subMean (A.nodesAt I q) (W.h q) c := by
  have hna : a ∉ A.nodesAt I q := fun h => by
    rw [mem_nodesAt.1 h] at ha
    exact lt_irrefl _ ha
  exact ⟨fun s => (W.tree I).integral_exp_sub_rec _ hna s,
    (W.tree I).subMean_eq_sum_children (W.pos q) (W.tree_weight q) hna⟩

/-- **Paper, Theorem A.12 (sharp bounds)** for valid weights and a state `q` with `N_q ≠ ∅`.
With `μ = C(q)/h(q)`, `ζ = L_m / 2` and `B* = μ + L_m`, for every node `τ`:

* `E e^{sX} ≼ exp (μ s / (1 - s ζ))`;
* `E[e^{sX} | τ ∈ R] ≼ exp (μ s / (1 - s ζ)) · 1 / (1 - s ζ)² ≼ 1 / (1 - s B*/2)²`;
* in particular `E[X^k | τ ∈ R] ≤ (k + 1)! (B*/2)^k` for all `k ≥ 0`.

`≼` is the coefficientwise order; `E e^{sY} ≼ G` means `E Y^k ≤ k! g_k` for all `k`
(`WTree.Φ_root_le_iff`, `WTree.condMomentSeries_le_iff`). -/
theorem paper_theorem_A_12 (W : ValidW A) (q : Q) (hS : (A.nodesAt I q).Nonempty)
    (τ : A.Node I) :
    let μ := (A.C I q : ℝ) / W.h q
    let ζ := W.weightedPathLoss I q hS / 2
    let Bstar := W.bstar I q hS
    (W.tree I).Φ (A.nodesAt I q) (A.root I)
        ≼ (exp ℝ).subst (PowerSeries.C μ * X * (1 - PowerSeries.C ζ * X)⁻¹) ∧
      (W.tree I).condMomentSeries (A.nodesAt I q) τ
        ≼ (exp ℝ).subst (PowerSeries.C μ * X * (1 - PowerSeries.C ζ * X)⁻¹)
          * ((1 - PowerSeries.C ζ * X) ^ 2)⁻¹ ∧
      (exp ℝ).subst (PowerSeries.C μ * X * (1 - PowerSeries.C ζ * X)⁻¹)
          * ((1 - PowerSeries.C ζ * X) ^ 2)⁻¹
        ≼ ((1 - PowerSeries.C (Bstar / 2) * X) ^ 2)⁻¹ ∧
      ∀ k : ℕ, ∫ ω, ((W.tree I).count (A.nodesAt I q) ω : ℝ) ^ k
          ∂((W.tree I).coins[|{ω | (W.tree I).Retained ω τ}])
        ≤ ((k + 1).factorial : ℝ) * (Bstar / 2) ^ k := by
  intro μ ζ Bstar
  have h := (W.tree I).sharp_bounds_paper (W.tree_weight q) hS τ
  simp only [W.tree_mean] at h
  exact h

/-- **Paper, Section 4.1**: "`E[X^k | τ ∈ R] ≤ (k+1)! (B*/2)^k`, where the right-hand side
gives the moments of a Gamma distribution with shape parameter `2` and scale parameter
`B*/2`" (`gammaMeasure a r` has shape `a` and rate `r`, that is, scale `1/r`). -/
theorem paper_sharp_moment_le_gamma (W : ValidW A) (q : Q) (hS : (A.nodesAt I q).Nonempty)
    (τ : A.Node I) (k : ℕ) :
    ∫ ω, ((W.tree I).count (A.nodesAt I q) ω : ℝ) ^ k
        ∂((W.tree I).coins[|{ω | (W.tree I).Retained ω τ}])
      ≤ ∫ x, x ^ k ∂(gammaMeasure 2 (2 / W.bstar I q hS)) := by
  rw [GammaMoments.moment_gamma_two (W.bstar_pos q hS)]
  exact (paper_theorem_A_12 W q hS τ).2.2.2 k

/-- **Paper, Corollary A.13 (sharp tails), first bound**: for every node `τ`, `θ ∈ (0, 1)` and
every `M` (in particular `M ≥ 0`), `Pr[X ≥ M | τ ∈ R] ≤ e^{-2θM/B*} / (1 - θ)²`. -/
theorem paper_corollary_A_13_theta (W : ValidW A) (q : Q) (hS : (A.nodesAt I q).Nonempty)
    (τ : A.Node I) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (M : ℝ) :
    ((W.tree I).coins[|{ω | (W.tree I).Retained ω τ}]).real
        {ω | M ≤ ((W.tree I).count (A.nodesAt I q) ω : ℝ)}
      ≤ Real.exp (-(2 * θ * M / W.bstar I q hS)) / (1 - θ) ^ 2 := by
  have h := (W.tree I).cond_sharp_tail_bound_theta (W.tree_weight q) hS τ hθ0 hθ1 M
  rwa [W.tree_bstar] at h

/-- **Paper, Corollary A.13 (sharp tails), second bound**: for every node `τ` and `M ≥ B*`,
`Pr[X ≥ M | τ ∈ R] ≤ (eM/B*)² e^{-2M/B*}`. -/
theorem paper_corollary_A_13_large (W : ValidW A) (q : Q) (hS : (A.nodesAt I q).Nonempty)
    (τ : A.Node I) {M : ℝ} (hM : W.bstar I q hS ≤ M) :
    ((W.tree I).coins[|{ω | (W.tree I).Retained ω τ}]).real
        {ω | M ≤ ((W.tree I).count (A.nodesAt I q) ω : ℝ)}
      ≤ (Real.exp 1 * M / W.bstar I q hS) ^ 2 * Real.exp (-(2 * M / W.bstar I q hS)) := by
  have hM' : ((A.nodesAt I q).card : ℝ) * (W.tree I).w (W.tree I).root / W.h q
      + (A.nodesAt I q).sup' hS ((W.tree I).condMeanLoss (A.nodesAt I q) (W.h q)) ≤ M := by
    rw [W.tree_bstar]
    exact hM
  have h := (W.tree I).cond_sharp_tail_bound_large (W.tree_weight q) hS τ hM'
  rwa [W.tree_bstar] at h

/-- **Paper, Corollary A.13, `θ = 1/2`** (also Section 4.1):
`Pr[X ≥ M | τ ∈ R] ≤ 4 e^{-M/B*}`. -/
theorem paper_corollary_A_13_half (W : ValidW A) (q : Q) (hS : (A.nodesAt I q).Nonempty)
    (τ : A.Node I) (M : ℝ) :
    ((W.tree I).coins[|{ω | (W.tree I).Retained ω τ}]).real
        {ω | M ≤ ((W.tree I).count (A.nodesAt I q) ω : ℝ)}
      ≤ 4 * Real.exp (-M / W.bstar I q hS) := by
  have h := (W.tree I).cond_sharp_tail_bound (W.tree_weight q) hS τ M
  rwa [W.tree_bstar] at h

/-- **Paper, Corollary A.13, "Corollary 4.6 holds with `4 e^{-M/B̄}` on the right"** (also
Section 4.1, "`4 e^{-M/B̄}` for total work"): under the hypotheses of Corollary 4.6,
`Pr[∑_{j ∈ J} |S(q_j)| ≥ |J| M | τ ∈ R] ≤ 4 e^{-M/B̄}`. -/
theorem paper_corollary_A_13_total (W : ValidW A) {J : Type*} [Fintype J] [Nonempty J]
    (q : J → Q) (Λ L : J → ℝ) (hadm : ∀ j, W.AdmissibleSpreadLoss I (q j) (Λ j) (L j))
    {B : ℝ} (hB : ∀ j, (A.C I (q j) : ℝ) / W.h (q j) + Λ j * L j ≤ B) (τ : A.Node I)
    (M : ℝ) :
    ((W.tree I).coins[|{ω | (W.tree I).Retained ω τ}]).real
        {ω | (Fintype.card J : ℝ) * M
          ≤ ∑ j, ((W.tree I).count (A.nodesAt I (q j)) ω : ℝ)}
      ≤ 4 * Real.exp (-M / B) :=
  (W.tree I).cond_sharp_total_tail_bound (fun j => A.nodesAt I (q j)) (fun j => W.h (q j)) Λ L
    (fun j => (W.admissibleSpreadLoss_iff (q j) (Λ j) (L j)).1 (hadm j))
    (fun j => by rw [W.tree_bound]; exact hB j) τ M

/-- **Paper, Section 4.1, "`4 e^{-M/B̄}` for total work"**: with `J = T` and `q_e = src e`,
`Pr[W ≥ |T| M | τ ∈ R] ≤ 4 e^{-M/B̄}` for the number `W = A.queries` of membership queries. -/
theorem paper_corollary_A_13_queries (W : ValidW A) [Nonempty A.Trans] (Λ L : Q → ℝ)
    (hadm : ∀ e : A.Trans, W.AdmissibleSpreadLoss I e.src (Λ e.src) (L e.src)) {B : ℝ}
    (hB : ∀ e : A.Trans, (A.C I e.src : ℝ) / W.h e.src + Λ e.src * L e.src ≤ B)
    (τ : A.Node I) (M : ℝ) :
    ((W.tree I).coins[|{ω | (W.tree I).Retained ω τ}]).real
        {ω | (Fintype.card A.Trans : ℝ) * M ≤ A.queries I W.h W.pos W.mono ω}
      ≤ 4 * Real.exp (-M / B) :=
  paper_corollary_A_13_total W (fun e : A.Trans => e.src) (fun e => Λ e.src)
    (fun e => L e.src) hadm hB τ M

end CanonSharp

end LNFA

/-! ## Part I.  Intermediate claims of the proofs of Corollary 4.6 and Theorem A.12 -/

namespace WTree

section ProofSteps

open Classical

variable {N : Type*} [Fintype N] {T : WTree N}

/-- **Paper, proof of Corollary 4.6 (convexity)**:
`exp ((s / |J|) ∑_j x_j) ≤ (1 / |J|) ∑_j exp (s x_j)`. -/
theorem exp_avg_le_avg_exp {J : Type*} [Fintype J] [Nonempty J] (s : ℝ) (x : J → ℝ) :
    Real.exp (s / (Fintype.card J : ℝ) * ∑ j, x j)
      ≤ 1 / (Fintype.card J : ℝ) * ∑ j, Real.exp (s * x j) := by
  have hc : (0 : ℝ) < Fintype.card J := Nat.cast_pos.2 Fintype.card_pos
  have hconv := convexOn_exp.map_sum_le (t := Finset.univ)
    (w := fun _ : J => 1 / (Fintype.card J : ℝ)) (p := fun j => s * x j)
    (fun _ _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp)
    (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hconv
  have e : s / (Fintype.card J : ℝ) * ∑ j, x j
      = ∑ j, 1 / (Fintype.card J : ℝ) * (s * x j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, Finset.mul_sum]
  exact hconv

/-- **Paper, proof of Corollary 4.6**: for `s = 1/(2B̄)` and `B ≤ B̄`, the conditional
expectation of each term `exp (s |S(q_j)|)` is at most `2`. -/
theorem Spread.cond_mgf_le_two {S : Finset N} {hq Λ L : ℝ} (h : T.Spread S hq Λ L) {B : ℝ}
    (hB : 0 < B) (hle : T.bound S hq Λ L ≤ B) (τ : N) :
    ∫ ω, Real.exp (1 / (2 * B) * (T.count S ω : ℝ)) ∂(T.coins[|{ω | T.Retained ω τ}])
      ≤ 2 := by
  have hs : 0 < 1 / (2 * B) := by positivity
  have hsB : 1 / (2 * B) * T.bound S hq Λ L ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hle hs.le
    rwa [show 1 / (2 * B) * B = 1 / 2 by field_simp] at this
  refine (T.cond_mgf_bound h τ hs.le (by linarith)).trans ?_
  rw [show (2 : ℝ) = (1 / 2)⁻¹ by norm_num]
  exact inv_anti₀ (by norm_num) (by linarith)

/-- **Paper, proof of Theorem A.12**: "for `a ∈ N_q` both sides are `e^s`": if all target
nodes have the same depth and `x` is a target node, then `φ_x = e^s`, `μ_x = 1` and
`ζ(x) = 0`. -/
theorem Φ_of_mem_of_depth (T : WTree N) {S : Finset N} {hq : ℝ} (hw : ∀ y ∈ S, T.w y = hq)
    {ℓ : ℕ} (hd : ∀ y ∈ S, T.depth y = ℓ) {x : N} (hx : x ∈ S) :
    T.Φ S x = exp ℝ ∧ T.subMean S hq x = 1 ∧ T.zeta S hq x = 0 := by
  have hfil : ∀ ω : N → Bool, (S.filter fun y => T.Kept ω x y) = {x} := by
    intro ω
    ext y
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hy, hk⟩
      exact (T.anc_eq_of_depth_eq hk.1 (by rw [hd x hx, hd y hy])).symm
    · intro hyx
      rw [hyx]
      exact ⟨hx, T.kept_self ω x⟩
  have hsub : ∀ ω : N → Bool, T.sub S x ω = 1 := fun ω => by
    unfold sub
    rw [hfil ω, Finset.card_singleton]
  refine ⟨?_, ?_, T.zeta_of_mem_of_depth hd hx⟩
  · have hfun : (fun ω : N → Bool => (T.sub S x ω : ℝ)) = fun _ => 1 := funext fun ω => by
      rw [hsub ω, Nat.cast_one]
    rw [Φ, hfun]
    exact T.ms_one_one
  · have hdesc : T.desc S x = 1 := by
      rw [← T.sub_allTrue S x, hsub]
    have hq0 : hq ≠ 0 := (hw x hx ▸ T.w_pos x).ne'
    rw [subMean, hdesc, hw x hx, Nat.cast_one, mul_one, div_self hq0]

end ProofSteps

end WTree

namespace PS

/-- **Paper, proof of Theorem A.12 (conditional bound), summation by parts and telescoping.**
Let `v_0, …, v_n ≥ 0`, `r_i ∈ [0, 1]`, `y_0 = L_m` and `y_i = y_{i-1} - (1 - r_i) v_i ≥ 0`
for `i ≤ n`.  Then for every `k ≥ 0`
`∑_{i=0}^{n} (v_i - r_{i+1} v_{i+1}) y_i^k ≤ v_0 y_0^k + y_0^{k+1} / (k + 1)`,
where the product `r_{n+1} v_{n+1}` is read as `0`.  The left side is `2^k [s^{k+1}] Φ`; the
proof is Lemma A.11 (`PS.tel`) and a telescoping sum. -/
theorem sum_parts_telescope_le {v r y : ℕ → ℝ} (hv : ∀ i, 0 ≤ v i) (hr0 : ∀ i, 0 ≤ r i)
    (hr1 : ∀ i, r i ≤ 1) (n : ℕ)
    (hstep : ∀ i < n, y (i + 1) = y i - (1 - r (i + 1)) * v (i + 1))
    (hy : ∀ i ≤ n, 0 ≤ y i) (k : ℕ) :
    ∑ i ∈ Finset.range n, (v i - r (i + 1) * v (i + 1)) * y i ^ k + v n * y n ^ k
      ≤ v 0 * y 0 ^ k + y 0 ^ (k + 1) / ((k : ℝ) + 1) := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have key : ∀ m ≤ n,
      ∑ i ∈ Finset.range m, (v i - r (i + 1) * v (i + 1)) * y i ^ k + v m * y m ^ k
        ≤ v 0 * y 0 ^ k + (y 0 ^ (k + 1) - y m ^ (k + 1)) / ((k : ℝ) + 1) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp
    | succ m ih =>
      intro hm
      have ih' := ih (Nat.le_of_succ_le hm)
      have hym : y m = y (m + 1) + v (m + 1) * (1 - r (m + 1)) := by
        rw [hstep m hm]
        ring
      have htel := tel (hv (m + 1)) (sub_nonneg.2 (hr1 (m + 1)))
        (by linarith [hr0 (m + 1)] : 1 - r (m + 1) ≤ 1) (hy (m + 1) hm) k
      rw [← hym, sub_sub_cancel] at htel
      have h3 : v (m + 1) * (y (m + 1) ^ k - r (m + 1) * y m ^ k)
          ≤ (y m ^ (k + 1) - y (m + 1) ^ (k + 1)) / ((k : ℝ) + 1) := by
        rw [le_div_iff₀ hk]
        refine le_of_eq_of_le ?_ htel
        ring
      have e1 : (v m - r (m + 1) * v (m + 1)) * y m ^ k + v (m + 1) * y (m + 1) ^ k
          = v m * y m ^ k + v (m + 1) * (y (m + 1) ^ k - r (m + 1) * y m ^ k) := by ring
      have e2 : (y 0 ^ (k + 1) - y (m + 1) ^ (k + 1)) / ((k : ℝ) + 1)
          = (y 0 ^ (k + 1) - y m ^ (k + 1)) / ((k : ℝ) + 1)
            + (y m ^ (k + 1) - y (m + 1) ^ (k + 1)) / ((k : ℝ) + 1) := by ring
      rw [Finset.sum_range_succ, add_assoc, e1, e2]
      linarith
  have h := key n le_rfl
  have h2 : (y 0 ^ (k + 1) - y n ^ (k + 1)) / ((k : ℝ) + 1)
      ≤ y 0 ^ (k + 1) / ((k : ℝ) + 1) :=
    div_le_div_of_nonneg_right (by linarith [pow_nonneg (hy n le_rfl) (k + 1)]) hk.le
  linarith

/-- **Paper, proof of Theorem A.12**: "`[s^{k+1}] Φ ≤ μ ζ^k + 2 ζ^{k+1} / (k + 1)` for all
`k ≥ 0`, that is, `Φ ≼ μ s / (1 - s ζ) - 2 ln (1 - s ζ)`".  Here
`Φ = ∑_{i=0}^{n} (v_i - r_{i+1} v_{i+1}) G_i` with `G_i = s / (1 - s y_i / 2)`, so that
`[s^{k+1}] Φ = ∑_i (v_i - r_{i+1} v_{i+1}) (y_i / 2)^k`; `μ = v_0` and `ζ = y_0 / 2`. -/
theorem coeff_path_series_le {v r y : ℕ → ℝ} (hv : ∀ i, 0 ≤ v i) (hr0 : ∀ i, 0 ≤ r i)
    (hr1 : ∀ i, r i ≤ 1) (n : ℕ)
    (hstep : ∀ i < n, y (i + 1) = y i - (1 - r (i + 1)) * v (i + 1))
    (hy : ∀ i ≤ n, 0 ≤ y i) (k : ℕ) :
    ∑ i ∈ Finset.range n, (v i - r (i + 1) * v (i + 1)) * (y i / 2) ^ k
        + v n * (y n / 2) ^ k
      ≤ v 0 * (y 0 / 2) ^ k + 2 * (y 0 / 2) ^ (k + 1) / ((k : ℝ) + 1) := by
  have h := sum_parts_telescope_le hv hr0 hr1 n hstep hy k
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have e1 : ∑ i ∈ Finset.range n, (v i - r (i + 1) * v (i + 1)) * (y i / 2) ^ k
        + v n * (y n / 2) ^ k
      = (∑ i ∈ Finset.range n, (v i - r (i + 1) * v (i + 1)) * y i ^ k + v n * y n ^ k)
        / 2 ^ k := by
    rw [add_div, Finset.sum_div]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [div_pow]
      ring
    · rw [div_pow]
      ring
  have e2 : v 0 * (y 0 / 2) ^ k + 2 * (y 0 / 2) ^ (k + 1) / ((k : ℝ) + 1)
      = (v 0 * y 0 ^ k + y 0 ^ (k + 1) / ((k : ℝ) + 1)) / 2 ^ k := by
    rw [div_pow, div_pow, pow_succ 2 k]
    field_simp
  rw [e1, e2]
  exact div_le_div_of_nonneg_right h h2.le

/-- **Paper, proof of Theorem A.12**: "exponentiating gives the first conditional bound".
With `exp ((v_i - r_{i+1} v_{i+1}) G_i) = PS.E (v_i - r_{i+1} v_{i+1}) (y_i / 2)`, the series
`exp Φ` is the product on the left, and
`exp Φ ≼ exp (μ s / (1 - s ζ)) · 1 / (1 - s ζ)² = PS.G μ L_m`, with `μ = v_0`, `L_m = y_0`
and `ζ = L_m / 2`.  The coefficients `v_i - r_{i+1} v_{i+1}` are assumed nonnegative (in the
paper they are sums of `ρ(c) μ_c` over off-path children). -/
theorem prod_E_le_G {v r y : ℕ → ℝ} (hv : ∀ i, 0 ≤ v i) (hr0 : ∀ i, 0 ≤ r i)
    (hr1 : ∀ i, r i ≤ 1) (n : ℕ)
    (hstep : ∀ i < n, y (i + 1) = y i - (1 - r (i + 1)) * v (i + 1))
    (hy : ∀ i ≤ n, 0 ≤ y i) (hc : ∀ i < n, 0 ≤ v i - r (i + 1) * v (i + 1)) :
    (∏ i ∈ Finset.range n, E (v i - r (i + 1) * v (i + 1)) (y i / 2)) * E (v n) (y n / 2)
      ≼ G (v 0) (y 0) := by
  unfold E G
  rw [← lexp_sum, ← lexp_add]
  refine lexp_mono ?_ ?_
  · refine nonneg_add (nonneg_iff.2 fun k => ?_)
      (nonneg_CQ (hv n) (div_nonneg (hy n le_rfl) (by norm_num)))
    rw [map_sum]
    exact Finset.sum_nonneg fun i hi => nonneg_iff.1
      (nonneg_CQ (hc i (Finset.mem_range.1 hi))
        (div_nonneg (hy i (Finset.mem_range.1 hi).le) (by norm_num))) k
  · intro k
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h := coeff_path_series_le hv hr0 hr1 n hstep hy k
    rw [map_add, map_add, map_sum, coeff_CQ, coeff_CQ, Jd, coeff_mk]
    simp_rw [coeff_CQ]
    have e1 : ∑ i ∈ Finset.range n,
          (v i - r (i + 1) * v (i + 1)) * (((k : ℝ) + 1) * (y i / 2) ^ k)
          + v n * (((k : ℝ) + 1) * (y n / 2) ^ k)
        = ((k : ℝ) + 1) * (∑ i ∈ Finset.range n,
            (v i - r (i + 1) * v (i + 1)) * (y i / 2) ^ k + v n * (y n / 2) ^ k) := by
      rw [mul_add, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by ring
      · ring
    have e2 : y 0 * (y 0 / 2) ^ k + v 0 * (((k : ℝ) + 1) * (y 0 / 2) ^ k)
        = ((k : ℝ) + 1)
          * (v 0 * (y 0 / 2) ^ k + 2 * (y 0 / 2) ^ (k + 1) / ((k : ℝ) + 1)) := by
      field_simp
      ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left h hk.le

end PS

namespace WTree

section PathSeries

open Classical PS

variable {N : Type*} [Fintype N] (T : WTree N)

/-- **Paper, proof of Theorem A.12 (conditional bound)**: the series `exp Φ`,
`Φ = ∑_i (v_i - r_{i+1} v_{i+1}) G_i`, for the part of the root path of `τ` from the `i`-th
ancestor `a = par^[i] τ` down to `τ`, with the budget `y` at `a` (`y = L_m` at the root).
The factor of `a` is `exp ((μ_a - ρ(c) μ_c) s / (1 - s y / 2))`, where `c` is the child of `a`
on the path, and the budget of `c` is `y - (1 - ρ(c)) μ_c`; the factor of `τ` is
`exp (μ_τ s / (1 - s y / 2))`. -/
def pathSeries (S : Finset N) (hq : ℝ) (τ : N) : ℕ → ℝ → ℝ⟦X⟧
  | 0, y => PS.E (T.subMean S hq τ) (y / 2)
  | i + 1, y =>
      PS.E (T.subMean S hq (T.par^[i + 1] τ)
          - T.ρ (T.par^[i] τ) * T.subMean S hq (T.par^[i] τ)) (y / 2)
        * pathSeries S hq τ i (y - (1 - T.ρ (T.par^[i] τ)) * T.subMean S hq (T.par^[i] τ))

omit [Fintype N] in
lemma pathSeries_zero (S : Finset N) (hq : ℝ) (τ : N) (y : ℝ) :
    T.pathSeries S hq τ 0 y = PS.E (T.subMean S hq τ) (y / 2) := rfl

omit [Fintype N] in
lemma pathSeries_succ (S : Finset N) (hq : ℝ) (τ : N) (i : ℕ) (y : ℝ) :
    T.pathSeries S hq τ (i + 1) y
      = PS.E (T.subMean S hq (T.par^[i + 1] τ)
            - T.ρ (T.par^[i] τ) * T.subMean S hq (T.par^[i] τ)) (y / 2)
          * T.pathSeries S hq τ i
              (y - (1 - T.ρ (T.par^[i] τ)) * T.subMean S hq (T.par^[i] τ)) := rfl

omit [Fintype N] in
/-- Above the root the series does not change. -/
lemma pathSeries_succ_of_root (S : Finset N) (hq : ℝ) (τ : N) {i : ℕ}
    (hroot : T.par^[i] τ = T.root) (y : ℝ) :
    T.pathSeries S hq τ (i + 1) y = T.pathSeries S hq τ i y := by
  have e : T.par^[i + 1] τ = T.root := by
    rw [Function.iterate_succ_apply', hroot, T.par_root]
  rw [T.pathSeries_succ, e, hroot, T.ρ_root, one_mul, sub_self, E_zero, one_mul, sub_self,
    zero_mul, sub_zero]

/-- **Paper, proof of Theorem A.12 (conditional bound)**: on the event that the path from
`a = par^[i] τ` down to `τ` is forced, `E e^{s X_a} ≼ Pr[forced] · exp Φ`; the coins off the
path keep their law and stay independent (`Ψ_rec`), and each off-path child contributes a
factor bounded by the unconditional induction. -/
theorem Ψ_le_pathSeries {S : Finset N} {hq : ℝ} (hq0 : 0 < hq) (hw : ∀ x ∈ S, T.w x = hq)
    (τ : N) (i : ℕ) :
    ∀ y : ℝ, 0 ≤ y →
      (∀ x ∈ S, T.Anc (T.par^[i] τ) x → T.wloss S hq (T.par^[i] τ) x ≤ y) →
      T.Ψ S (T.par^[i] τ) τ ≼ C (T.pp (T.par^[i] τ) τ) * T.pathSeries S hq τ i y := by
  induction i with
  | zero =>
    intro y hy hloss
    rw [Function.iterate_zero, id] at hloss ⊢
    rw [T.Ψ_self, T.pp_self, map_one, one_mul, T.pathSeries_zero]
    exact T.Φ_le hq0 hw τ y hy hloss
  | succ i ih =>
    intro y hy hloss
    by_cases hroot : T.par^[i] τ = T.root
    · have e : T.par^[i + 1] τ = T.par^[i] τ := by
        rw [Function.iterate_succ_apply', hroot, T.par_root]
      rw [T.pathSeries_succ_of_root S hq τ hroot]
      rw [e] at hloss ⊢
      exact ih y hy hloss
    · have e : T.par^[i + 1] τ = T.par (T.par^[i] τ) := Function.iterate_succ_apply' _ _ _
      rw [T.pathSeries_succ]
      rw [e] at hloss ⊢
      generalize hc₀ : T.par^[i] τ = c₀ at hroot hloss ih ⊢
      have hτ : T.Anc c₀ τ := ⟨i, hc₀⟩
      have hmem : c₀ ∈ T.children (T.par c₀) := T.mem_children.2 ⟨rfl, hroot⟩
      obtain ⟨hy', hloss'⟩ := T.child_budget hq0 hmem hy hloss
      have hIH := ih _ hy' hloss'
      have hρ := T.ρ_mem c₀
      have hprod : ∏ c ∈ (T.children (T.par c₀)).erase c₀,
            (C (1 - T.ρ c) + C (T.ρ c) * T.Φ S c)
          ≼ PS.E (∑ c ∈ (T.children (T.par c₀)).erase c₀, T.ρ c * T.subMean S hq c)
              (y / 2) := by
        rw [E_sum]
        exact Le.prod _ _ _ (fun c _ => T.factor_nonneg c) fun c hc =>
          T.child_factor_le hq0 (Finset.mem_of_mem_erase hc) hy hloss (T.Φ_le hq0 hw c)
      have hprod0 : (0 : ℝ⟦X⟧) ≼ ∏ c ∈ (T.children (T.par c₀)).erase c₀,
          (C (1 - T.ρ c) + C (T.ρ c) * T.Φ S c) :=
        nonneg_prod _ _ fun c _ => T.factor_nonneg c
      have hlast : C (T.ρ c₀) * T.Ψ S c₀ τ
          ≼ C (T.ρ c₀) * (C (T.pp c₀ τ) * T.pathSeries S hq τ i
              (y - (1 - T.ρ c₀) * T.subMean S hq c₀)) :=
        Le.mul (nonneg_C hρ.1) (nonneg_iff.2 (T.coeff_Ψ_nonneg S c₀ τ)) (Le.rfl' _) hIH
      have hlast0 : (0 : ℝ⟦X⟧) ≼ C (T.ρ c₀) * T.Ψ S c₀ τ :=
        nonneg_mul (nonneg_C hρ.1) (nonneg_iff.2 (T.coeff_Ψ_nonneg S c₀ τ))
      have h1 : T.Ψ S (T.par c₀) τ
          ≼ PS.E (if T.par c₀ ∈ S then (1 : ℝ) else 0) (y / 2)
            * (PS.E (∑ c ∈ (T.children (T.par c₀)).erase c₀, T.ρ c * T.subMean S hq c)
                (y / 2)
              * (C (T.ρ c₀) * (C (T.pp c₀ τ) * T.pathSeries S hq τ i
                  (y - (1 - T.ρ c₀) * T.subMean S hq c₀)))) := by
        rw [T.Ψ_rec S hmem hτ]
        exact Le.mul (K_nonneg (S := S) (T.par c₀)) (nonneg_mul hprod0 hlast0)
          (K_le (S := S) (T.par c₀) hy) (Le.mul hprod0 hlast0 hprod hlast)
      have hm : T.subMean S hq (T.par c₀) - T.ρ c₀ * T.subMean S hq c₀
          = (if T.par c₀ ∈ S then (1 : ℝ) else 0)
            + ∑ c ∈ (T.children (T.par c₀)).erase c₀, T.ρ c * T.subMean S hq c := by
        rw [T.subMean_rec hq0 hw (T.par c₀), ← Finset.add_sum_erase _ _ hmem]
        ring
      rw [T.pp_child hmem hτ, hm, E_add]
      refine h1.trans (Le.of_eq ?_)
      rw [map_mul]
      ring

/-- **Paper, proof of Theorem A.12 (conditional bound)**: `E[e^{sX} | τ ∈ R] ≼ exp Φ`, for a
node `τ` whose `d`-th ancestor is the root; `exp Φ = T.pathSeries S hq τ d L_m`. -/
theorem condMomentSeries_le_pathSeries {S : Finset N} {hq : ℝ} (hw : ∀ x ∈ S, T.w x = hq)
    (hS : S.Nonempty) (τ : N) {d : ℕ} (hd : T.par^[d] τ = T.root) :
    T.condMomentSeries S τ
      ≼ T.pathSeries S hq τ d (S.sup' hS (T.condMeanLoss S hq)) := by
  obtain ⟨hq0, hLm0, -⟩ := T.sharp_basic hw hS
  refine T.condMomentSeries_le_of_Ψ_le ?_
  have h := T.Ψ_le_pathSeries hq0 hw τ d _ hLm0 (by
    intro x hx _
    rw [hd, T.wloss_root_eq_condMeanLoss]
    exact Finset.le_sup' (T.condMeanLoss S hq) hx)
  rwa [hd, T.pp_root] at h

/-- **Paper, proof of Theorem A.12 (conditional bound)**: "exponentiating gives the first
conditional bound", for the part of the path below `a = par^[i] τ`: `exp Φ` has nonnegative
coefficients and `exp Φ ≼ exp (μ_a s / (1 - s y / 2)) · 1 / (1 - s y / 2)²`. -/
theorem pathSeries_le_G {S : Finset N} {hq : ℝ} (hq0 : 0 < hq) (hw : ∀ x ∈ S, T.w x = hq)
    (τ : N) (i : ℕ) :
    ∀ y : ℝ, 0 ≤ y →
      (∀ x ∈ S, T.Anc (T.par^[i] τ) x → T.wloss S hq (T.par^[i] τ) x ≤ y) →
      (0 : ℝ⟦X⟧) ≼ T.pathSeries S hq τ i y ∧
        T.pathSeries S hq τ i y ≼ G (T.subMean S hq (T.par^[i] τ)) y := by
  induction i with
  | zero =>
    intro y hy _
    rw [T.pathSeries_zero, Function.iterate_zero, id]
    exact ⟨E_nonneg (T.subMean_nonneg hq0 τ) (by positivity),
      E_le_G (T.subMean_nonneg hq0 τ) hy⟩
  | succ i ih =>
    intro y hy hloss
    by_cases hroot : T.par^[i] τ = T.root
    · have e : T.par^[i + 1] τ = T.par^[i] τ := by
        rw [Function.iterate_succ_apply', hroot, T.par_root]
      rw [T.pathSeries_succ_of_root S hq τ hroot]
      rw [e] at hloss ⊢
      exact ih y hy hloss
    · have e : T.par^[i + 1] τ = T.par (T.par^[i] τ) := Function.iterate_succ_apply' _ _ _
      rw [T.pathSeries_succ]
      rw [e] at hloss ⊢
      generalize hc₀ : T.par^[i] τ = c₀ at hroot hloss ih ⊢
      have hmem : c₀ ∈ T.children (T.par c₀) := T.mem_children.2 ⟨rfl, hroot⟩
      obtain ⟨hy', hloss'⟩ := T.child_budget hq0 hmem hy hloss
      obtain ⟨hIH0, hIH⟩ := ih _ hy' hloss'
      have hρ := T.ρ_mem c₀
      have hm0 : 0 ≤ T.subMean S hq c₀ := T.subMean_nonneg hq0 c₀
      have hm : T.subMean S hq (T.par c₀) - T.ρ c₀ * T.subMean S hq c₀
          = (if T.par c₀ ∈ S then (1 : ℝ) else 0)
            + ∑ c ∈ (T.children (T.par c₀)).erase c₀, T.ρ c * T.subMean S hq c := by
        rw [T.subMean_rec hq0 hw (T.par c₀), ← Finset.add_sum_erase _ _ hmem]
        ring
      have hc0 : 0 ≤ T.subMean S hq (T.par c₀) - T.ρ c₀ * T.subMean S hq c₀ := by
        rw [hm]
        exact add_nonneg (by split_ifs <;> norm_num)
          (Finset.sum_nonneg fun c _ => mul_nonneg (T.ρ_mem c).1 (T.subMean_nonneg hq0 c))
      have hE0 := E_nonneg hc0 (by positivity : (0 : ℝ) ≤ y / 2)
      refine ⟨nonneg_mul hE0 hIH0, ?_⟩
      have hstep := G_step
        (b := T.subMean S hq (T.par c₀) - T.ρ c₀ * T.subMean S hq c₀) hρ.1 hρ.2 hm0 hy' hc0
      have e1 : y - (1 - T.ρ c₀) * T.subMean S hq c₀ + (1 - T.ρ c₀) * T.subMean S hq c₀
          = y := by ring
      have e2 : T.subMean S hq (T.par c₀) - T.ρ c₀ * T.subMean S hq c₀
          + T.ρ c₀ * T.subMean S hq c₀ = T.subMean S hq (T.par c₀) := by ring
      rw [e1, e2] at hstep
      exact (Le.mul hE0 hIH0 (Le.rfl' _) hIH).trans hstep

/-- **Paper, proof of Theorem A.12 (conditional bound)**: the chain
`E[e^{sX} | τ ∈ R] ≼ exp Φ ≼ exp (μ s / (1 - s ζ)) · 1 / (1 - s ζ)²` with `ζ = L_m / 2`, for
a node `τ` whose `d`-th ancestor is the root. -/
theorem cond_chain_pathSeries {S : Finset N} {hq : ℝ} (hw : ∀ x ∈ S, T.w x = hq)
    (hS : S.Nonempty) (τ : N) {d : ℕ} (hd : T.par^[d] τ = T.root) :
    T.condMomentSeries S τ
        ≼ T.pathSeries S hq τ d (S.sup' hS (T.condMeanLoss S hq)) ∧
      T.pathSeries S hq τ d (S.sup' hS (T.condMeanLoss S hq))
        ≼ (exp ℝ).subst (C ((S.card : ℝ) * T.w T.root / hq) * X
              * (1 - C (S.sup' hS (T.condMeanLoss S hq) / 2) * X)⁻¹)
            * ((1 - C (S.sup' hS (T.condMeanLoss S hq) / 2) * X) ^ 2)⁻¹ := by
  obtain ⟨hq0, hLm0, -⟩ := T.sharp_basic hw hS
  refine ⟨T.condMomentSeries_le_pathSeries hw hS τ hd, ?_⟩
  have h := (T.pathSeries_le_G hq0 hw τ d _ hLm0 (by
    intro x hx _
    rw [hd, T.wloss_root_eq_condMeanLoss]
    exact Finset.le_sup' (T.condMeanLoss S hq) hx)).2
  rw [hd, T.subMean_root, G_eq, E_eq_subst, geo_eq_mul_inv, Q_eq_inv_sq, mul_comm] at h
  exact h

end PathSeries

end WTree

end CountingToSampling

#print axioms CountingToSampling.WTree.cond_integral_eq_div
#print axioms CountingToSampling.WTree.cond_real_eq_div
#print axioms CountingToSampling.WTree.setOf_retained_eq_path_subset
#print axioms CountingToSampling.WTree.cond_integral_retained
#print axioms CountingToSampling.WTree.cond_integral_count_eq_condMean
#print axioms CountingToSampling.WTree.ancClosed_iff_paper
#print axioms CountingToSampling.WTree.att_anc
#print axioms CountingToSampling.WTree.anc_att_of_mem
#print axioms CountingToSampling.WTree.AncClosed.att_isDeepest
#print axioms CountingToSampling.WTree.AncClosed.path_inter_eq
#print axioms CountingToSampling.WTree.AncClosed.cond_integral_of_depOn
#print axioms CountingToSampling.WTree.cond_retained_of_retained
#print axioms CountingToSampling.WTree.Spread.attMass_onepath
#print axioms CountingToSampling.WTree.AncClosed.cond_moment_eq_Mom
#print axioms CountingToSampling.WTree.AncClosed.cond_moment_rec
#print axioms CountingToSampling.WTree.Spread.cond_moment_le_prod
#print axioms CountingToSampling.WTree.Spread.mul_bound_lt_one
#print axioms CountingToSampling.WTree.Spread.cond_mgf_le
#print axioms CountingToSampling.WTree.Spread.mgf_le
#print axioms CountingToSampling.WTree.Spread.cond_tail_markov
#print axioms CountingToSampling.WTree.cond_total_tail_bound
#print axioms CountingToSampling.LNFA.ValidW.tree_w_root
#print axioms CountingToSampling.LNFA.ValidW.tree_weight
#print axioms CountingToSampling.LNFA.ValidW.tree_mean
#print axioms CountingToSampling.LNFA.ValidW.tree_bound
#print axioms CountingToSampling.LNFA.nodesAt_nonempty_of_reachable
#print axioms CountingToSampling.LNFA.paper_lemma_3_3_prod
#print axioms CountingToSampling.LNFA.paper_lemma_3_3_cond
#print axioms CountingToSampling.LNFA.paper_lemma_3_3_marginal
#print axioms CountingToSampling.LNFA.paper_lemma_3_3_mean
#print axioms CountingToSampling.LNFA.ValidW.AdmissibleSpreadLoss
#print axioms CountingToSampling.LNFA.ValidW.admissibleSpreadLoss_iff
#print axioms CountingToSampling.LNFA.ValidW.admissible_min_log
#print axioms CountingToSampling.LNFA.paper_lemma_4_2
#print axioms CountingToSampling.LNFA.paper_lemma_4_3
#print axioms CountingToSampling.LNFA.paper_attMass_cond_mean
#print axioms CountingToSampling.LNFA.paper_theorem_4_4_cond
#print axioms CountingToSampling.LNFA.paper_theorem_4_4_uncond
#print axioms CountingToSampling.LNFA.paper_equation_1
#print axioms CountingToSampling.LNFA.paper_theorem_4_4_induction
#print axioms CountingToSampling.LNFA.paper_corollary_4_5_mgf_cond
#print axioms CountingToSampling.LNFA.paper_corollary_4_5_mgf_uncond
#print axioms CountingToSampling.LNFA.paper_corollary_4_5_markov
#print axioms CountingToSampling.LNFA.paper_corollary_4_5_tail
#print axioms CountingToSampling.LNFA.paper_corollary_4_5_tail_second
#print axioms CountingToSampling.LNFA.paper_corollary_4_6
#print axioms CountingToSampling.LNFA.paper_corollary_4_6_queries
#print axioms CountingToSampling.LNFA.paper_queries_eq_sum_card
#print axioms CountingToSampling.RunningExample.cond_retained_xab_given_xbb
#print axioms CountingToSampling.RunningExample.cond_retained_xaa_given_xbb
#print axioms CountingToSampling.RunningExample.cond_retained_xab_given_xaa
#print axioms CountingToSampling.RunningExample.cond_retained_xbb_given_xaa
#print axioms CountingToSampling.RunningExample.cond_mean_given_xbb
#print axioms CountingToSampling.RunningExample.cond_mean_given_xaa
#print axioms CountingToSampling.RunningExample.bstar_eq_cond_mean
#print axioms CountingToSampling.WTree.depth_par_eq_sub_one
#print axioms CountingToSampling.WTree.depth_iterate_par
#print axioms CountingToSampling.WTree.condMeanLoss_eq_sum_Icc
#print axioms CountingToSampling.WTree.cond_mean_eq
#print axioms CountingToSampling.WTree.cond_mean_eq_sum_Icc
#print axioms CountingToSampling.WTree.isGreatest_cond_mean
#print axioms CountingToSampling.WTree.exists_mem_cond_mean_eq_max
#print axioms CountingToSampling.WTree.cond_integral_retained_below
#print axioms CountingToSampling.WTree.Spread.cond_integral_retained_below_le
#print axioms CountingToSampling.WTree.Spread.sup_condMeanLoss_le
#print axioms CountingToSampling.PS.constantCoeff_one_sub_C_mul_X
#print axioms CountingToSampling.PS.geo_eq_mul_inv
#print axioms CountingToSampling.PS.Q_eq_inv_sq
#print axioms CountingToSampling.PS.coeff_inv_sq
#print axioms CountingToSampling.PS.exp_geo_mul_inv_sq_le
#print axioms CountingToSampling.WTree.ms_one_le_iff
#print axioms CountingToSampling.WTree.Φ_root_le_iff
#print axioms CountingToSampling.WTree.condMomentSeries
#print axioms CountingToSampling.WTree.condMomentSeries_le_iff
#print axioms CountingToSampling.WTree.Ψ_root_eq_C_mul
#print axioms CountingToSampling.WTree.condMomentSeries_le_of_Ψ_le
#print axioms CountingToSampling.WTree.sub_eq_sum_children
#print axioms CountingToSampling.WTree.integral_exp_sub_rec
#print axioms CountingToSampling.WTree.Φ_rec_of_notMem
#print axioms CountingToSampling.WTree.subMean_eq_sum_children
#print axioms CountingToSampling.WTree.sharp_basic
#print axioms CountingToSampling.WTree.sharp_bounds_paper
#print axioms CountingToSampling.WTree.sharp_uncond_moments_paper
#print axioms CountingToSampling.WTree.Φ_le_zeta_paper
#print axioms CountingToSampling.WTree.cond_sharp_mgf_bound
#print axioms CountingToSampling.WTree.cond_sharp_tail_bound_theta
#print axioms CountingToSampling.WTree.cond_sharp_tail_bound_large
#print axioms CountingToSampling.WTree.cond_sharp_tail_bound
#print axioms CountingToSampling.WTree.sharp_tail_theta_half
#print axioms CountingToSampling.WTree.cond_sharp_total_tail_bound
#print axioms CountingToSampling.LNFA.ValidW.weightedPathLoss
#print axioms CountingToSampling.LNFA.ValidW.bstar
#print axioms CountingToSampling.LNFA.ValidW.weightedPathLoss_eq
#print axioms CountingToSampling.LNFA.ValidW.tree_bstar
#print axioms CountingToSampling.LNFA.ValidW.bstar_pos
#print axioms CountingToSampling.LNFA.paper_bstar_le_bound
#print axioms CountingToSampling.LNFA.paper_lemma_A_9
#print axioms CountingToSampling.LNFA.paper_lemma_A_9_max
#print axioms CountingToSampling.LNFA.paper_equation_2
#print axioms CountingToSampling.LNFA.paper_theorem_A_12
#print axioms CountingToSampling.LNFA.paper_sharp_moment_le_gamma
#print axioms CountingToSampling.LNFA.paper_corollary_A_13_theta
#print axioms CountingToSampling.LNFA.paper_corollary_A_13_large
#print axioms CountingToSampling.LNFA.paper_corollary_A_13_half
#print axioms CountingToSampling.LNFA.paper_corollary_A_13_total
#print axioms CountingToSampling.LNFA.paper_corollary_A_13_queries
#print axioms CountingToSampling.WTree.exp_avg_le_avg_exp
#print axioms CountingToSampling.WTree.Spread.cond_mgf_le_two
#print axioms CountingToSampling.WTree.Φ_of_mem_of_depth
#print axioms CountingToSampling.PS.sum_parts_telescope_le
#print axioms CountingToSampling.PS.coeff_path_series_le
#print axioms CountingToSampling.PS.prod_E_le_G
#print axioms CountingToSampling.WTree.pathSeries
#print axioms CountingToSampling.WTree.pathSeries_zero
#print axioms CountingToSampling.WTree.pathSeries_succ
#print axioms CountingToSampling.WTree.pathSeries_succ_of_root
#print axioms CountingToSampling.WTree.Ψ_le_pathSeries
#print axioms CountingToSampling.WTree.condMomentSeries_le_pathSeries
#print axioms CountingToSampling.WTree.pathSeries_le_G
#print axioms CountingToSampling.WTree.cond_chain_pathSeries
