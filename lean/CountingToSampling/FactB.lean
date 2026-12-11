import CountingToSampling.Width

/-!
# Proposition `prop:fact`(b): the factorization bound `ω · ℓ^ω`

`Width.lean` proves the antichain bound with the constant `∑ k ≤ ω, C(n, k)`
(`Indep.factBound_antichain`).  This file proves the form printed in the paper.

* `Indep.factBound_omega_pow`: if the width is at most `ω ≥ 1`, a trace of length at most `n`,
  with `n ≥ 1`, has at most `ω · n^ω` factorizations `t = t₁ · t₂` with `|t₁| = j`, for every
  `j`.
* `Indep.factBound_omega_pow_length`: the statement of the paper, `K = ω · ℓ^ω` for a trace of
  length `ℓ ≥ 1`.
* `Indep.factBound_antichain_pos`: the sharper intermediate bound `∑_{k=1}^{ω} C(n, k)` for
  `j ≥ 1`.
* `LNFA.canonTree_spread_omega_pow`: the resulting instance of the hypothesis `WTree.Spread` of
  the moment bound, with `K = ω · (level q)^ω`, for a state `q` of level at least `1`.

Proof, as in the paper: the factorizations inject into the down-sets of size `j` of the positions
of a representative (`Width.factBound_of_card_downsets`).  A down-set is determined by the
antichain of its maximal elements (`Width.eq_of_maxOf_eq`), which is nonempty for `j ≥ 1`
(`Width.maxOf_nonempty`) and has at most `ω` elements, so there are at most
`∑_{k=1}^{ω} C(ℓ, k) ≤ ω · ℓ^ω` of them (`Width.card_downsets_le_sum_choose_pos`,
`Width.sum_Icc_choose_le`).  For `j = 0` there is one down-set, and `1 ≤ ω · ℓ^ω`.

The hypothesis `ℓ ≥ 1` is necessary: the empty trace has one factorization and `ω · 0^ω = 0`.
-/

open scoped BigOperators

noncomputable section

namespace CountingToSampling

variable {α : Type*}

namespace Width

variable {ι : Type*}

/-- A nonempty finite set has a maximal element for a relation whose converse is well founded. -/
lemma maxOf_nonempty {r : ι → ι → Prop} (hwf : WellFounded (Function.swap r)) {J : Finset ι}
    (hJ : J.Nonempty) : (maxOf r J).Nonempty := by
  obtain ⟨m, hm, hmin⟩ := hwf.has_min (↑J : Set ι) hJ
  exact ⟨m, mem_maxOf.2 ⟨hm, fun b hb hmb => hmin b hb hmb⟩⟩

/-- **Antichain bound for nonempty down-sets.**  If every antichain has at most `ω` elements,
then the number of nonempty down-sets is at most the number of subsets with between `1` and `ω`
elements. -/
theorem card_downsets_le_sum_choose_pos [Fintype ι] (r : ι → ι → Prop)
    (hwf : WellFounded (Function.swap r)) (ω : ℕ)
    (hω : ∀ A : Finset ι, IsAC r A → A.card ≤ ω)
    (𝒟 : Finset (Finset ι)) (h𝒟 : ∀ J ∈ 𝒟, IsDownSet r J ∧ J.Nonempty) :
    𝒟.card ≤ ∑ k ∈ Finset.Icc 1 ω, (Fintype.card ι).choose k := by
  classical
  calc 𝒟.card
      ≤ ((Finset.Icc 1 ω).biUnion fun k =>
          Finset.powersetCard k (Finset.univ : Finset ι)).card := by
        refine Finset.card_le_card_of_injOn (maxOf r) ?_ ?_
        · intro J hJ
          refine Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨(maxOf r J).card, ?_, ?_⟩)
          · exact Finset.mem_Icc.2 ⟨Finset.card_pos.2 (maxOf_nonempty hwf (h𝒟 J hJ).2),
              hω _ (isAC_maxOf r J)⟩
          · exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, rfl⟩
        · intro J hJ J' hJ' h
          exact eq_of_maxOf_eq hwf (h𝒟 J hJ).1 (h𝒟 J' hJ').1 h
    _ ≤ ∑ k ∈ Finset.Icc 1 ω,
          (Finset.powersetCard k (Finset.univ : Finset ι)).card := Finset.card_biUnion_le
    _ = ∑ k ∈ Finset.Icc 1 ω, (Fintype.card ι).choose k := by
        simp only [Finset.card_powersetCard, Finset.card_univ]

/-- `∑_{k=1}^{ω} C(N, k) ≤ ω · n^ω` for `N ≤ n` and `n ≥ 1`. -/
lemma sum_Icc_choose_le (N n ω : ℕ) (hN : N ≤ n) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 ω, N.choose k ≤ ω * n ^ ω := by
  calc ∑ k ∈ Finset.Icc 1 ω, N.choose k
      ≤ ∑ _k ∈ Finset.Icc 1 ω, n ^ ω := Finset.sum_le_sum fun k hk =>
        (Nat.choose_le_choose k hN).trans
          ((Nat.choose_le_pow n k).trans (Nat.pow_le_pow_right hn (Finset.mem_Icc.1 hk).2))
    _ = ω * n ^ ω := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]

end Width

namespace Indep

variable {I : Indep α}

/-- The antichain bound without the empty antichain: if the width is at most `ω`, a trace of
length at most `n` has at most `∑_{k=1}^{ω} C(n, k)` factorizations `t = t₁ · t₂` with
`|t₁| = j`, for `j ≥ 1`. -/
theorem factBound_antichain_pos {ω : ℕ} (hI : I.WidthLE ω) (n : ℕ) {j : ℕ} (hj : 1 ≤ j)
    (t : Trace I) (ht : t.length ≤ n) :
    I.FactBound (∑ k ∈ Finset.Icc 1 ω, n.choose k) j t := by
  induction t using Trace.ind with | _ w
  refine (Width.factBound_of_card_downsets w j
    (∑ k ∈ Finset.Icc 1 ω, w.length.choose k) fun 𝒟 h𝒟 => ?_).mono
    (Finset.sum_le_sum fun k _ => Nat.choose_le_choose k ht)
  have := Width.card_downsets_le_sum_choose_pos (Width.posRel I w) (Width.posRel_wf I w) ω
    (fun A hA => Width.card_le_of_isAC hI w A hA) 𝒟
    (fun J hJ => ⟨(h𝒟 J hJ).1, Finset.card_pos.1 (by rw [(h𝒟 J hJ).2]; exact hj)⟩)
  rwa [Fintype.card_fin] at this

/-- **Proposition `prop:fact`(b).**  If the width is at most `ω ≥ 1`, a trace of length at most
`n`, where `n ≥ 1`, has at most `ω · n^ω` factorizations `t = t₁ · t₂` with `|t₁| = j`. -/
theorem factBound_omega_pow {ω : ℕ} (hω : 1 ≤ ω) (hI : I.WidthLE ω) {n : ℕ} (hn : 1 ≤ n)
    (j : ℕ) (t : Trace I) (ht : t.length ≤ n) : I.FactBound (ω * n ^ ω) j t := by
  rcases Nat.eq_zero_or_pos j with hj | hj
  · -- `j = 0`: the only down-set of size `0` is the empty one
    induction t using Trace.ind with | _ w
    refine Width.factBound_of_card_downsets w j (ω * n ^ ω) fun 𝒟 h𝒟 => ?_
    have hsub : 𝒟 ⊆ {∅} := fun J hJ =>
      Finset.mem_singleton.2 (Finset.card_eq_zero.1 ((h𝒟 J hJ).2.trans hj))
    have h1 : 𝒟.card ≤ 1 := by
      have := Finset.card_le_card hsub
      rwa [Finset.card_singleton] at this
    exact h1.trans (Nat.mul_pos hω (Nat.pow_pos hn))
  · exact (factBound_antichain_pos hI n hj t ht).mono
      (Width.sum_Icc_choose_le n n ω le_rfl hn)

/-- **Proposition `prop:fact`(b)**, as stated in the paper: a trace of length `ℓ ≥ 1` has at most
`ω · ℓ^ω` factorizations `t = t₁ · t₂` with `|t₁| = j`. -/
theorem factBound_omega_pow_length {ω : ℕ} (hω : 1 ≤ ω) (hI : I.WidthLE ω) (j : ℕ)
    (t : Trace I) (ht : 1 ≤ t.length) : I.FactBound (ω * t.length ^ ω) j t :=
  factBound_omega_pow hω hI ht j t le_rfl

end Indep

namespace LNFA

variable {Q : Type*} {A : LNFA α Q} {I : Indep α}

/-- The hypothesis `WTree.Spread` of the moment bound for the canonical tree, with the bound (b)
of Proposition `prop:fact` for the factorization number: `K = ω · (level q)^ω`, for a state `q`
of level at least `1`. -/
theorem canonTree_spread_omega_pow [Finite α] [Finite Q] (h : Q → ℝ) (hpos : ∀ q, 0 < h q)
    (hmono : ∀ {p a q}, A.δ p a q → h p ≤ h q) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1) (q : Q)
    (hh : ∀ q', (A.traces I q').Nonempty →
      (1 - ε) * (A.C I q' : ℝ) ≤ h q' ∧ h q' ≤ (1 + ε) * (A.C I q' : ℝ))
    {ω : ℕ} (hω : 1 ≤ ω) (hI : I.WidthLE ω) (hq : 1 ≤ A.level q) :
    (A.canonTree I h hpos hmono).Spread (A.nodesAt I q) (h q)
      ((ω * A.level q ^ ω : ℕ) * (1 + ε) / (1 - ε)) (A.level q) :=
  canonTree_spread h hpos hmono _ ε hε0 hε1 q hh fun j _ t ht =>
    Indep.factBound_omega_pow hω hI hq j t (length_of_mem_traces ht).le

end LNFA

end CountingToSampling

#print axioms CountingToSampling.Width.card_downsets_le_sum_choose_pos
#print axioms CountingToSampling.Indep.factBound_antichain_pos
#print axioms CountingToSampling.Indep.factBound_omega_pow
#print axioms CountingToSampling.Indep.factBound_omega_pow_length
#print axioms CountingToSampling.LNFA.canonTree_spread_omega_pow
