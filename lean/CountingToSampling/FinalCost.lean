import CountingToSampling.Unroll
import CountingToSampling.CostExponents

/-!
# The cost of the final algorithm in the parameters of its input

`CostSizes.lean` and `CostExponents.lean` bound the number of queries for a layered automaton
with at most `m` states per level (`hm : ∀ i, A.levelCard i ≤ m`).  The final theorems
(`final_uniform`, `nfa_final_uniform_tv`) run the pipeline on `finalAut`: the input automaton
with an end marker, restricted to the states that reach the new final state.  This file bounds
the states per level of `finalAut` and of an unrolled NFA, and states the cost of the first
sample in the parameters of the input.

* `FinalCost.finalAut_levelCard_le`: `finalAut` has at most `m` states per level if the input
  has, for `m ≥ 1`.
* `FinalCost.unroll_levelCard_le`: the unrolling of an NFA with state set `S` has at most `|S|`
  states per level.
* **`FinalCost.final_queries_le_exponents`**: for a layered automaton with levels `≤ n₀` and at
  most `m` states per level, on every sample point the algorithm of `final_uniform` asks at
  most
  `207360 · 2^(ω-1) (n₀+1)^(ω+2) m² (|Σ|+1) ln((n₀+2) m) ln(1/δ)
    + 1072 · 2^(ω-1) (n₀+1)^(ω+1) m² (|Σ|+1) ln²(1/δ)` queries, for `0 < δ ≤ 1/2`.
* **`FinalCost.nfa_queries_le_exponents`**: the same for an NFA, with `m = |S|`.

The depth is `n₀ + 1` and the alphabet is `Option α`, with `|Σ| + 1` letters
(`Finite.card_option`), because of the end marker.

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open MeasureTheory ProbabilityTheory CountingToSampling CountingToSampling.LNFA

noncomputable section

namespace CountingToSampling.FinalCost

section FinalAut

variable {α Q : Type*} [Finite α] [Finite Q] {A : LNFA α Q} {I : Indep α} {F : Set Q} {n₀ : ℕ}

/-- A state of `finalAut` whose level is not `n₀ + 1` is an old state. -/
def toOld (hne : (A.langTraces I F n₀).Nonempty) {i : ℕ} (hi : i ≠ n₀ + 1) :
    {q : (A.withMarker F n₀).CoState none // (A.finalAut F n₀ hne).level q = i}
      → {q : Q // A.level q = i}
  | ⟨⟨some q0, _⟩, h⟩ => ⟨q0, h⟩
  | ⟨⟨none, _⟩, h⟩ => absurd h.symm hi

lemma toOld_injective (hne : (A.langTraces I F n₀).Nonempty) {i : ℕ} (hi : i ≠ n₀ + 1) :
    Function.Injective (toOld (A := A) (I := I) (F := F) hne hi) := by
  rintro ⟨⟨q, hq⟩, h⟩ ⟨⟨q', hq'⟩, h'⟩ heq
  cases q with
  | none => exact absurd h.symm hi
  | some q0 =>
    cases q' with
    | none => exact absurd h'.symm hi
    | some q0' =>
      have h0 : q0 = q0' := congrArg Subtype.val heq
      subst h0
      rfl

/-- `finalAut` has at most `m` states per level if `A` has (and `m ≥ 1`, for the
final state). -/
theorem finalAut_levelCard_le (hn : ∀ q, A.level q ≤ n₀) {m : ℕ} (hm : ∀ i, A.levelCard i ≤ m)
    (hm1 : 1 ≤ m) (hne : (A.langTraces I F n₀).Nonempty) (i : ℕ) :
    (A.finalAut F n₀ hne).levelCard i ≤ m := by
  by_cases hi : i = n₀ + 1
  · have hsub : Subsingleton
        {q : (A.withMarker F n₀).CoState none // (A.finalAut F n₀ hne).level q = i} := by
      refine ⟨?_⟩
      rintro ⟨⟨q, hq⟩, h⟩ ⟨⟨q', hq'⟩, h'⟩
      cases q with
      | some q0 =>
        have h1 : A.level q0 = i := h
        have := hn q0
        omega
      | none =>
        cases q' with
        | some q0' =>
          have h1 : A.level q0' = i := h'
          have := hn q0'
          omega
        | none => rfl
    unfold LNFA.levelCard
    exact (Finite.card_le_one_iff_subsingleton.2 hsub).trans hm1
  · unfold LNFA.levelCard
    exact (Nat.card_le_card_of_injective _ (toOld_injective hne hi)).trans (hm i)

/-- **The cost of the first sample for the algorithm of `final_uniform`, in the parameters of the
input automaton `A`** (levels `≤ n₀`, at most `m ≥ 1` states per level, alphabet `α`).  The depth
is `n₀ + 1` and the alphabet is `Option α` (`|Σ| + 1` letters). -/
theorem final_queries_le_exponents (hn : ∀ q, A.level q ≤ n₀) {m : ℕ}
    (hm : ∀ i, A.levelCard i ≤ m) (hm1 : 1 ≤ m) (hne : (A.langTraces I F n₀).Nonempty) {ω : ℕ}
    (hω : 1 ≤ ω) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
    (s : Fin (Alg4.κ δ) → CState (A.finalAut F n₀ hne))
    (x : Fin (Alg4.Rhat (Alg4.Kw ω (n₀ + 1)) (n₀ + 1) δ (finalState A F n₀)
          (medW fun i => budgetOut
            (Alg4.b (A.finalAut F n₀ hne) (Alg4.Kw ω (n₀ + 1)) (n₀ + 1)) (s i)))
      → (A.finalAut F n₀ hne).Tape (n₀ + 1)
        × Fin (Alg4.Mhat (Alg4.Kw ω (n₀ + 1)) (n₀ + 1) δ (finalState A F n₀)
          (medW fun i => budgetOut
            (Alg4.b (A.finalAut F n₀ hne) (Alg4.Kw ω (n₀ + 1)) (n₀ + 1)) (s i)))) :
    preQueries (Alg4.b (A.finalAut F n₀ hne) (Alg4.Kw ω (n₀ + 1)) (n₀ + 1)) s
        + ((A.finalAut F n₀ hne).budgetSampleQueries I.withMarker (n₀ + 1) (finalState A F n₀)
            (Alg4.Mhat (Alg4.Kw ω (n₀ + 1)) (n₀ + 1) δ (finalState A F n₀)
              (medW fun i => budgetOut
                (Alg4.b (A.finalAut F n₀ hne) (Alg4.Kw ω (n₀ + 1)) (n₀ + 1)) (s i)))
            (4 * Alg4.Rhat (Alg4.Kw ω (n₀ + 1)) (n₀ + 1) δ (finalState A F n₀)
                (medW fun i => budgetOut
                  (Alg4.b (A.finalAut F n₀ hne) (Alg4.Kw ω (n₀ + 1)) (n₀ + 1)) (s i))
              * Fintype.card (A.finalAut F n₀ hne).Trans) x : ℝ)
      ≤ 207360 * 2 ^ (ω - 1) * ((n₀ + 1 : ℕ) : ℝ) ^ (ω + 2) * m ^ 2 * Nat.card (Option α)
            * Real.log ((((n₀ + 1 : ℕ) : ℝ) + 1) * m) * Real.log (1 / δ)
        + 1072 * 2 ^ (ω - 1) * ((n₀ + 1 : ℕ) : ℝ) ^ (ω + 1) * m ^ 2 * Nat.card (Option α)
            * Real.log (1 / δ) ^ 2 :=
  adaptive_pipeline_queries_le_exponents (A := A.finalAut F n₀ hne) hω (Nat.succ_pos n₀)
    (finalAut_level_le hn hne) (finalAut_levelCard_le hn hm hm1 hne) hδ0 hδ
    (finalAut_two_le_card_states hne) s I.withMarker (finalState A F n₀) x


end FinalAut

section Unroll

variable {α S : Type*} [Finite α] [Finite S] (N : NFA α S)

/-- The unrolled automaton has at most `|S|` states per level. -/
theorem unroll_levelCard_le (n₀ i : ℕ) : (N.unroll n₀).levelCard i ≤ Nat.card S := by
  unfold LNFA.levelCard
  refine Nat.card_le_card_of_injective
    (fun x : {x : N.UState n₀ // (N.unroll n₀).level x = i} => x.1.st) ?_
  rintro ⟨x, hx⟩ ⟨y, hy⟩ h
  exact Subtype.ext (NFA.UState.ext' h (hx.trans hy.symm))

/-- **The cost of the first sample for an NFA with `|S|` states**, in the parameters of the input:
`207360 · 2^(ω-1) (n₀+1)^(ω+2) |S|² (|Σ|+1) ln((n₀+2)|S|) ln(1/δ)
  + 1072 · 2^(ω-1) (n₀+1)^(ω+1) |S|² (|Σ|+1) ln²(1/δ)`. -/
theorem nfa_queries_le_exponents (I : Indep α) (n₀ : ℕ)
    (hne : ((N.unroll n₀).langTraces I (N.ufinal n₀) n₀).Nonempty) {ω : ℕ} (hω : 1 ≤ ω)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
    (s : Fin (Alg4.κ δ) → CState ((N.unroll n₀).finalAut (N.ufinal n₀) n₀ hne))
    (x : Fin (Alg4.Rhat (Alg4.Kw ω (n₀ + 1)) (n₀ + 1) δ (finalState (N.unroll n₀) (N.ufinal n₀) n₀)
          (medW fun i => budgetOut
            (Alg4.b ((N.unroll n₀).finalAut (N.ufinal n₀) n₀ hne) (Alg4.Kw ω (n₀ + 1)) (n₀ + 1))
            (s i)))
      → ((N.unroll n₀).finalAut (N.ufinal n₀) n₀ hne).Tape (n₀ + 1)
        × Fin (Alg4.Mhat (Alg4.Kw ω (n₀ + 1)) (n₀ + 1) δ
          (finalState (N.unroll n₀) (N.ufinal n₀) n₀)
          (medW fun i => budgetOut
            (Alg4.b ((N.unroll n₀).finalAut (N.ufinal n₀) n₀ hne) (Alg4.Kw ω (n₀ + 1)) (n₀ + 1))
            (s i)))) :
    preQueries (Alg4.b ((N.unroll n₀).finalAut (N.ufinal n₀) n₀ hne) (Alg4.Kw ω (n₀ + 1))
          (n₀ + 1)) s
        + (((N.unroll n₀).finalAut (N.ufinal n₀) n₀ hne).budgetSampleQueries I.withMarker
            (n₀ + 1) (finalState (N.unroll n₀) (N.ufinal n₀) n₀)
            (Alg4.Mhat (Alg4.Kw ω (n₀ + 1)) (n₀ + 1) δ
              (finalState (N.unroll n₀) (N.ufinal n₀) n₀)
              (medW fun i => budgetOut
                (Alg4.b ((N.unroll n₀).finalAut (N.ufinal n₀) n₀ hne) (Alg4.Kw ω (n₀ + 1))
                  (n₀ + 1)) (s i)))
            (4 * Alg4.Rhat (Alg4.Kw ω (n₀ + 1)) (n₀ + 1) δ
                (finalState (N.unroll n₀) (N.ufinal n₀) n₀)
                (medW fun i => budgetOut
                  (Alg4.b ((N.unroll n₀).finalAut (N.ufinal n₀) n₀ hne) (Alg4.Kw ω (n₀ + 1))
                    (n₀ + 1)) (s i))
              * Fintype.card ((N.unroll n₀).finalAut (N.ufinal n₀) n₀ hne).Trans) x : ℝ)
      ≤ 207360 * 2 ^ (ω - 1) * ((n₀ + 1 : ℕ) : ℝ) ^ (ω + 2) * (Nat.card S : ℝ) ^ 2
            * Nat.card (Option α)
            * Real.log ((((n₀ + 1 : ℕ) : ℝ) + 1) * (Nat.card S : ℝ)) * Real.log (1 / δ)
        + 1072 * 2 ^ (ω - 1) * ((n₀ + 1 : ℕ) : ℝ) ^ (ω + 1) * (Nat.card S : ℝ) ^ 2
            * Nat.card (Option α) * Real.log (1 / δ) ^ 2 := by
  have hS : 1 ≤ Nat.card S := Nat.card_pos_iff.2 ⟨⟨N.start⟩, inferInstance⟩
  exact final_queries_le_exponents (NFA.unroll_level_le n₀) (unroll_levelCard_le N n₀) hS hne hω
    hδ0 hδ s x

end Unroll

end CountingToSampling.FinalCost

#print axioms CountingToSampling.FinalCost.final_queries_le_exponents
#print axioms CountingToSampling.FinalCost.nfa_queries_le_exponents
