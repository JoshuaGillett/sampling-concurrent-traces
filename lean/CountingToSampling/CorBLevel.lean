import CountingToSampling.AdaptiveBound
import CountingToSampling.FactNumber

/-!
# Corollary `cor:B` as stated: the constant of a state `q` in terms of its own level and weight

`AdaptiveBound.lean` proves the admissible spread and path loss of Corollary `cor:B`
(`LNFA.canonTree_spread_log`), but states the inequality for `B` only in the form used by the
sampler: `B(q) ≤ 1/(1-ε) + K(1+ε)/(1-ε) · min(n, ln h(q_F))` for a state `q` with a path to the
final state `q_F` (`LNFA.canonTree_bound_le_hat`).  The paper's corollary is about **every
state `q` at level `ℓ`**, with `ℓ` and `h(q)` on the right-hand side.  This file proves that
statement.

Setting: `A` is a layered automaton over a finite alphabet with finitely many states, `I` an
independence relation, `h` positive weights that are monotone along transitions with
`h init = 1` (valid weights) and `(1 ± ε)`-accurate at the reachable states, `0 ≤ ε < 1`.
`T = A.canonTree I h hpos hmono` is the canonical tree, the target set is `A.nodesAt I q`, and
`B = T.bound (nodesAt q) (h q) Λ L = C(q)/h(q) + Λ L` is the constant of Definition `def:const`.

## What is proved

* `LNFA.canonTree_bound_le_level`: with `Λ = (1+ε)/(1-ε) · K` and `L = min(ℓ, ln h(q))`,
  `B ≤ 1/(1-ε) + (1+ε)/(1-ε) · K · min(ℓ, ln h(q))`, where `ℓ = level q`.  (This inequality
  needs neither reachability of `q` nor the factorization bound.)
* `LNFA.cor_B` (**Corollary `cor:B`**): for a reachable state `q` and a factorization bound `K`
  for the traces of `q`, the pair `Λ = (1+ε)/(1-ε) · K`, `L = min(ℓ, ln h(q))` is admissible
  (`WTree.Spread`), and `B ≤ 1/(1-ε) + (1+ε)/(1-ε) · K · min(ℓ, ln h(q))`.
* `LNFA.cor_B_factNumber`: the same with the hypothesis on `K` as in the paper: `K` is an upper
  bound on the factorization numbers `K_{j,ℓ'}` for `0 ≤ j ≤ ℓ' ≤ n`, and `ℓ ≤ n`.
* `LNFA.cor_B_half` (**the case `ε = 1/2`**): `Λ = 3K` and `L = min(ℓ, ln h(q))` are admissible
  and `B ≤ 2 + 3K · min(n, ln h(q))` when `ℓ ≤ n`.
* `LNFA.canonTree_bound_le_Bhat_level`: `B ≤ Bhat ε K ℓ (h q)`, the constant of
  `AdaptiveBound.lean` evaluated at the state's own level and weight.

## Deviations from the paper and hypotheses

* The paper assumes `0 < ε < 1`; `ε = 0` is allowed here.
* `K` is a natural number.
* The paper assumes throughout that every state is reachable.  Here reachability of `q` is the
  hypothesis `hq : ∃ w, A.Reach q w`, and accuracy of `h` is only required at the reachable
  states.  Reachability is needed for the admissibility of `L`: for an unreachable state the
  target set is empty and `ln h(q)` may be negative.
* In `cor_B` the hypothesis on `K` is only about the traces of `q`
  (`∀ j ≤ ℓ, ∀ t ∈ 𝒯(q), I.FactBound K j t`), which is weaker than the paper's
  "`K` bounds all `K_{j,ℓ'}`"; `cor_B_factNumber` is the paper's form.

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

noncomputable section

namespace CountingToSampling

namespace LNFA

variable {α Q : Type*} [Finite α] [Finite Q] {A : LNFA α Q} {I : Indep α} {h : Q → ℝ}
  {hpos : ∀ q, 0 < h q} {hmono : ∀ {p a q}, A.δ p a q → h p ≤ h q}

/-- **The inequality of Corollary `cor:B`.**  For weights with `h init = 1` that are
`(1 ± ε)`-accurate at the reachable states, the constant `B = μ + Λ L` of a state `q` with
`Λ = (1+ε)/(1-ε) · K` and `L = min(level q, ln h(q))` is at most
`1/(1-ε) + (1+ε)/(1-ε) · K · min(level q, ln h(q))`. -/
theorem canonTree_bound_le_level (h_init : h A.init = 1) {ε : ℝ} (hε1 : ε < 1)
    (hh : ∀ q', (A.traces I q').Nonempty →
      (1 - ε) * (A.C I q' : ℝ) ≤ h q' ∧ h q' ≤ (1 + ε) * (A.C I q' : ℝ))
    (K : ℕ) (q : Q) :
    (A.canonTree I h hpos hmono).bound (A.nodesAt I q) (h q) ((1 + ε) / (1 - ε) * K)
        (min (A.level q : ℝ) (Real.log (h q)))
      ≤ 1 / (1 - ε) + (1 + ε) / (1 - ε) * K * min (A.level q : ℝ) (Real.log (h q)) := by
  rw [canonTree_bound, h_init, mul_one]
  exact add_le_add (C_div_le hε1 (hpos q) hh) le_rfl

/-- **Corollary `cor:B`** (the constant for accurate weights).  Let `h` be valid weights
(positive, monotone along transitions, `h init = 1`) that are `(1 ± ε)`-accurate at the
reachable states, `0 ≤ ε < 1`, let `q` be a reachable state at level `ℓ = level q`, and let `K`
bound the number of factorizations with left length `j ≤ ℓ` of the traces of `q`.  Then

* `Λ = (1+ε)/(1-ε) · K` and `L = min(ℓ, ln h(q))` are an admissible spread and path loss
  (Definition `def:const`), and
* `B = μ + Λ L ≤ 1/(1-ε) + (1+ε)/(1-ε) · K · min(ℓ, ln h(q))`. -/
theorem cor_B (h : Q → ℝ) (hpos : ∀ q, 0 < h q) (hmono : ∀ {p a q}, A.δ p a q → h p ≤ h q)
    (h_init : h A.init = 1) (K : ℕ) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hh : ∀ q', (A.traces I q').Nonempty →
      (1 - ε) * (A.C I q' : ℝ) ≤ h q' ∧ h q' ≤ (1 + ε) * (A.C I q' : ℝ))
    (q : Q) (hq : ∃ w, A.Reach q w)
    (hK : ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t) :
    (A.canonTree I h hpos hmono).Spread (A.nodesAt I q) (h q) ((1 + ε) / (1 - ε) * K)
        (min (A.level q : ℝ) (Real.log (h q))) ∧
      (A.canonTree I h hpos hmono).bound (A.nodesAt I q) (h q) ((1 + ε) / (1 - ε) * K)
          (min (A.level q : ℝ) (Real.log (h q)))
        ≤ 1 / (1 - ε) + (1 + ε) / (1 - ε) * K * min (A.level q : ℝ) (Real.log (h q)) := by
  obtain ⟨w, hw⟩ := hq
  have hne : (A.traces I q).Nonempty := ⟨Trace.mk I w, mk_mem_traces hw⟩
  have hs := canonTree_spread_log h hpos hmono h_init K ε hε0 hε1 q hne hh hK
  have e : (K : ℝ) * (1 + ε) / (1 - ε) = (1 + ε) / (1 - ε) * K := by ring
  rw [e] at hs
  exact ⟨hs, canonTree_bound_le_level h_init hε1 hh K q⟩

/-- **Corollary `cor:B`** with the hypothesis on `K` as in the paper: `K` is an upper bound on
the factorization numbers `K_{j,ℓ'}` (`Indep.factNumber`) for `0 ≤ j ≤ ℓ' ≤ n`, and the state
`q` has level `ℓ ≤ n`. -/
theorem cor_B_factNumber (h : Q → ℝ) (hpos : ∀ q, 0 < h q)
    (hmono : ∀ {p a q}, A.δ p a q → h p ≤ h q) (h_init : h A.init = 1) (K n : ℕ) (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hh : ∀ q', (A.traces I q').Nonempty →
      (1 - ε) * (A.C I q' : ℝ) ≤ h q' ∧ h q' ≤ (1 + ε) * (A.C I q' : ℝ))
    (hK : ∀ j ℓ', j ≤ ℓ' → ℓ' ≤ n → I.factNumber j ℓ' ≤ K)
    (q : Q) (hq : ∃ w, A.Reach q w) (hn : A.level q ≤ n) :
    (A.canonTree I h hpos hmono).Spread (A.nodesAt I q) (h q) ((1 + ε) / (1 - ε) * K)
        (min (A.level q : ℝ) (Real.log (h q))) ∧
      (A.canonTree I h hpos hmono).bound (A.nodesAt I q) (h q) ((1 + ε) / (1 - ε) * K)
          (min (A.level q : ℝ) (Real.log (h q)))
        ≤ 1 / (1 - ε) + (1 + ε) / (1 - ε) * K * min (A.level q : ℝ) (Real.log (h q)) :=
  cor_B h hpos hmono h_init K ε hε0 hε1 hh q hq fun j hj t ht =>
    Indep.factNumber_le_iff.1 (hK j (A.level q) hj hn) t (length_of_mem_traces ht)

/-- **Corollary `cor:B` for `ε = 1/2`.**  For valid weights that are `(1 ± 1/2)`-accurate at the
reachable states and a reachable state `q` of level `ℓ ≤ n`: `Λ = 3K` and
`L = min(ℓ, ln h(q))` are admissible, and `B ≤ 2 + 3K · min(n, ln h(q))`. -/
theorem cor_B_half (h : Q → ℝ) (hpos : ∀ q, 0 < h q) (hmono : ∀ {p a q}, A.δ p a q → h p ≤ h q)
    (h_init : h A.init = 1) (K : ℕ)
    (hh : ∀ q', (A.traces I q').Nonempty →
      (1 - 1 / 2) * (A.C I q' : ℝ) ≤ h q' ∧ h q' ≤ (1 + 1 / 2) * (A.C I q' : ℝ))
    (q : Q) (hq : ∃ w, A.Reach q w)
    (hK : ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t)
    {n : ℕ} (hn : A.level q ≤ n) :
    (A.canonTree I h hpos hmono).Spread (A.nodesAt I q) (h q) (3 * K)
        (min (A.level q : ℝ) (Real.log (h q))) ∧
      (A.canonTree I h hpos hmono).bound (A.nodesAt I q) (h q) (3 * K)
          (min (A.level q : ℝ) (Real.log (h q)))
        ≤ 2 + 3 * K * min (n : ℝ) (Real.log (h q)) := by
  obtain ⟨hs, hb⟩ := cor_B h hpos hmono h_init K (1 / 2) (by norm_num) (by norm_num) hh q hq hK
  have e : (1 + 1 / 2 : ℝ) / (1 - 1 / 2) * K = 3 * K := by norm_num
  rw [e] at hs hb
  refine ⟨hs, hb.trans ?_⟩
  have hlev : (A.level q : ℝ) ≤ n := by exact_mod_cast hn
  have hmin : min (A.level q : ℝ) (Real.log (h q)) ≤ min (n : ℝ) (Real.log (h q)) :=
    min_le_min hlev le_rfl
  have hK0 : (0 : ℝ) ≤ 3 * K := by positivity
  have e2 : (1 : ℝ) / (1 - 1 / 2) = 2 := by norm_num
  rw [e2]
  linarith [mul_le_mul_of_nonneg_left hmin hK0]

/-- The constant of a state is at most the weight-dependent constant `Bhat` of
`AdaptiveBound.lean` evaluated at the state's own level and weight:
`B(q) ≤ Bhat ε K (level q) (h q)`. -/
theorem canonTree_bound_le_Bhat_level (h_init : h A.init = 1) {ε : ℝ} (hε1 : ε < 1)
    (hh : ∀ q', (A.traces I q').Nonempty →
      (1 - ε) * (A.C I q' : ℝ) ≤ h q' ∧ h q' ≤ (1 + ε) * (A.C I q' : ℝ))
    (K : ℕ) (q : Q) :
    (A.canonTree I h hpos hmono).bound (A.nodesAt I q) (h q) (K * (1 + ε) / (1 - ε))
        (min (A.level q : ℝ) (Real.log (h q))) ≤ Bhat ε K (A.level q) (h q) := by
  rw [canonTree_bound, h_init, mul_one, Bhat]
  exact add_le_add (C_div_le hε1 (hpos q) hh) le_rfl

end LNFA

end CountingToSampling

/-! ## Axiom audit -/

section AxiomAudit

open CountingToSampling

#print axioms LNFA.canonTree_bound_le_level
#print axioms LNFA.cor_B
#print axioms LNFA.cor_B_factNumber
#print axioms LNFA.cor_B_half
#print axioms LNFA.canonTree_bound_le_Bhat_level

end AxiomAudit
