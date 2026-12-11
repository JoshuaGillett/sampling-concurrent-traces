import CountingToSampling.FinalReuse
import CountingToSampling.FinalPrune
import CountingToSampling.EndMarker
import CountingToSampling.FactB
import CountingToSampling.AdaptiveCost

/-!
# Theorem 10.1 for the original language

`AdaptivePipeline.lean` proves Theorem 10.1 (`thm:e2e`) for an automaton that is already in
the form produced by step 1 of Algorithm 4 (one final state `qF`, every state reachable and
with a path to `qF`) and for a given factorization bound `K`.  This file composes it with
step 1: the end marker of Remark `rem:final` (`EndMarker.lean`), the restriction to the states
that reach the final state (`FinalPrune.lean`) and the two width bounds for `K`
(`FactB.lean`, `Width.lean`).  The result is a statement about the language itself.

## Setting

`A : LNFA α Q` a layered automaton over finite `α`, `Q`, all levels at most `n₀`, every state
reachable; `I` an independence relation of width at most `ω ≥ 1`; `F` a set of final states;
the language slice `A.langTraces I F n₀` (the traces of the words of length `n₀` that reach a
state of `F`) is nonempty (`hne`).

## Definitions

* `A.finalAut F n₀ hne`: the automaton on which Algorithm 4 runs,
  `(A.withMarker F n₀).coPrune none _`: end marker `# = none`, final state `none` of level
  `n = n₀ + 1`, restricted to the states that reach the final state.  `finalState A F n₀` is
  its final state.
* `Alg4.Kw ω n = min (ω · n^ω) ⌊(n/ω + 1)^(ω-1)⌋`: the constant `K` of step 1.
* `finalDecode hne`: the bijection between the outputs of the sampler (the canonical words of
  the final state of `finalAut`) and the traces of the language slice, composed of
  `CanWord.trace_bijective`, `coPrune_traces_final` and `bijOn_addMarker`.
  `addMarker_finalDecode`: `finalDecode u · [#] = [u.word]`; `finalDecode_word`: the output
  word is `w#` for a word `w` of the language, and `finalDecode u = [w]`.
* `A.finalLaw I F n₀ ω δ hne`: **the output law of Algorithm 4**, a measure on
  `Option (A.langTraces I F n₀)`: the law `budgetPipelineLaw` of `finalAut` with the explicit
  adaptive parameters of Algorithm 4 (`Alg4.β`, `Alg4.γ`, `Alg4.b`, `Alg4.κ`, `Alg4.Mhat`,
  `Alg4.Rhat`, with `n = n₀ + 1` and `K = Alg4.Kw ω n`), transported along `finalDecode`.
* `A.finalReuseLaw I F n₀ ω δ hne k`: the joint law of `k` outputs from one preprocessing.

## Results

* `factBound_Kw`: `Alg4.Kw ω n` is a factorization bound for traces of length at most `n`,
  `n ≥ 1`, when the width is at most `ω ≥ 1`.
* `finalAut_level_le`, `finalAut_traces_nonempty`, `finalAut_factBound`, `finalAut_co`,
  `finalAut_C_final`: the hypotheses of `adaptive_pipeline_uniform_explicit` hold for
  `finalAut`, and `C(qF)` is the number of traces of the language slice.
* **Theorem 10.1 for the language** `final_uniform`: for `0 < δ < 1`,
  `(1/2) (Π {none} + ∑ t, |Π {some t} - 1 / |langTraces||) ≤ δ` for `Π = finalLaw`;
  `final_uniform_tv`: `tvDist (finalLaw …) (uniformSome (langTraces …)) ≤ δ`, the total
  variation distance to the uniform law on the traces of the language slice (`⊥ = none` has
  mass zero in the target).  `finalLaw_prob`: `finalLaw` is a probability measure.
* **Query bound** `final_queries_le`: on every sample point the algorithm makes at most
  `κ b + 4 r |δ|` membership queries, with `r = Alg4.R K n δ`, `b = Alg4.b`, `κ = Alg4.κ δ`
  and `|δ|` the number of transitions of `finalAut`.  `finalAut_card_trans_le`,
  `finalAut_card_states_le`: `finalAut` has at most as many transitions and states as the
  automaton with the end marker.
* `final_queries_le_bigO`: the same bound in closed form, for `0 < δ ≤ 1/2`:
  `207360 · K n² |δ| ln|Q| ln(1/δ) + 1072 · K n |δ| ln²(1/δ)` (the two `O(·)` terms of
  Theorem 10.1, from `AdaptiveCost.lean`; `Alg4.one_le_Kw`, `finalAut_two_le_card_states`
  discharge its side conditions `K ≥ 1` and `|Q| ≥ 2`).
* **`k` samples** `final_reuse_uniform`: the joint law of `k` outputs from one preprocessing is
  within `δ/4 + k · 3δ/4` of the law of `k` independent uniform traces of the language slice.
* The transport lemmas `tvQuantity_map_equiv`, `tvDist_map_bijective`, `uniformSome_map`.

There is no `sorry` and no axiom beyond `propext`, `Classical.choice`, `Quot.sound`.

## Deviations from the paper and added hypotheses

* The input is the unrolled automaton: `A` is layered, all its levels are at most `n₀` and
  every state is reachable (`hn`, `hreach`).  Unrolling an NFA is in `Unroll.lean`, which
  applies the theorems of this file to the unrolled automaton.
* The language slice is nonempty (`hne`).  Algorithm 4 returns `⊥` otherwise; that branch is
  not part of the law.
* `ω` is any number with `1 ≤ ω` and `I.WidthLE ω`; it need not be the exact width.
* `K = min (ω n^ω) ⌊(n/ω + 1)^(ω-1)⌋₊`: the second bound is rounded down, since `K` is a
  natural number in `AdaptivePipeline.lean`.
* The sampler outputs a canonical word `w#`; the output law is transported to the traces of
  the language along the bijection `finalDecode` (`finalDecode_word`).
* The query bound is a statement about every sample point, with `r` the non-adaptive
  `Alg4.R K n δ` (an upper bound for the number `Alg4.Rhat` of attempts that are made), as in
  `adaptive_pipeline_queries_le_explicit`.  The numbers `|Q|` and `|δ|` in `γ₀`, `b` and the
  budget of the sampling phase are those of `finalAut`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable section

namespace CountingToSampling

/-! ## Transport along a bijection -/

section Transport

variable {T T' : Type*}

lemma optionMap_preimage_none (e : T ≃ T') :
    Option.map e ⁻¹' ({none} : Set (Option T')) = {none} := by
  ext y
  cases y <;> simp

lemma optionMap_preimage_some (e : T ≃ T') (t : T') :
    Option.map e ⁻¹' ({some t} : Set (Option T')) = {some (e.symm t)} := by
  ext y
  cases y with
  | none => simp
  | some u => simp [Equiv.eq_symm_apply]

lemma map_optionMap_real_none (e : T ≃ T') (P : Measure (Option T)) :
    (P.map (Option.map e)).real {none} = P.real {none} := by
  rw [map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete,
    optionMap_preimage_none]

lemma map_optionMap_real_some (e : T ≃ T') (P : Measure (Option T)) (t : T') :
    (P.map (Option.map e)).real {some t} = P.real {some (e.symm t)} := by
  rw [map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete,
    optionMap_preimage_some]

/-- **The single-sample quantity is invariant under a bijection of the outputs.** -/
theorem tvQuantity_map_equiv [Fintype T] [Fintype T'] (e : T ≃ T') (P : Measure (Option T))
    (c : ℝ) :
    (1 / 2) * ((P.map (Option.map e)).real {none}
        + ∑ t : T', |(P.map (Option.map e)).real {some t} - c|)
      = (1 / 2) * (P.real {none} + ∑ u : T, |P.real {some u} - c|) := by
  rw [map_optionMap_real_none]
  simp_rw [map_optionMap_real_some]
  rw [Equiv.sum_comp e.symm fun u => |P.real {some u} - c|]

/-- **Total variation distance is invariant under a bijection.** -/
theorem tvDist_map_bijective {Y Z : Type*} [Fintype Y] [Fintype Z] [MeasurableSpace Y]
    [DiscreteMeasurableSpace Y] [MeasurableSpace Z] [MeasurableSingletonClass Z] {f : Y → Z}
    (hf : Function.Bijective f) (P Q : Measure Y) :
    tvDist (P.map f) (Q.map f) = tvDist P Q := by
  have hpre : ∀ z : Z, f ⁻¹' {z} = {(Equiv.ofBijective f hf).symm z} := by
    intro z
    ext y
    rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_singleton_iff, Equiv.eq_symm_apply]
    rfl
  have hreal : ∀ (μ : Measure Y) (z : Z),
      (μ.map f).real {z} = μ.real {(Equiv.ofBijective f hf).symm z} := by
    intro μ z
    rw [map_measureReal_apply Measurable.of_discrete (measurableSet_singleton z), hpre]
  unfold tvDist
  simp_rw [hreal]
  rw [Equiv.sum_comp (Equiv.ofBijective f hf).symm fun y => |P.real {y} - Q.real {y}|]

/-- The image of the uniform law on the `some`-values under a bijection of the values is the
uniform law on the `some`-values. -/
theorem uniformSome_map [Fintype T] [Fintype T'] [Nonempty T] (e : T ≃ T') :
    (uniformSome T).map (Option.map e) = uniformSome T' := by
  have hne : Nonempty T' := ⟨e (Classical.arbitrary T)⟩
  refine Measure.ext_of_singleton fun y => ?_
  have hreal : ((uniformSome T).map (Option.map e)).real {y} = (uniformSome T').real {y} := by
    cases y with
    | none => rw [map_optionMap_real_none, uniformSome_real_none, uniformSome_real_none]
    | some t =>
      rw [map_optionMap_real_some, uniformSome_real_some, uniformSome_real_some,
        Fintype.card_congr e]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 hreal

end Transport

namespace LNFA

section Basics

variable {α Q : Type*}

/-- A word reaching `q` labels a path from the initial state to `q`. -/
private lemma reach_path_init {A : LNFA α Q} {q : Q} {w : List α} (hw : A.Reach q w) :
    A.Path A.init w q := by
  induction hw with
  | nil => exact Path.nil _
  | snoc _ hδ ih => exact ih.snoc hδ

/-- The language slice is finite. -/
instance finalLangTracesFinite [Finite α] (A : LNFA α Q) (I : Indep α)
    (F : Set Q) (n : ℕ) : Finite (A.langTraces I F n) := by
  have hfin : (A.langTraces I F n).Finite := by
    refine ((List.finite_length_eq α n).image (Trace.mk I)).subset ?_
    rintro t ⟨f, -, hfn, w, hw, rfl⟩
    exact ⟨w, hw.length_eq.trans hfn, rfl⟩
  exact hfin.to_subtype

instance finalLangTracesFintype [Finite α] (A : LNFA α Q) (I : Indep α)
    (F : Set Q) (n : ℕ) : Fintype (A.langTraces I F n) := Fintype.ofFinite _

/-- The number of elements of the type of the traces of the language slice. -/
lemma card_langTraces [Finite α] (A : LNFA α Q) (I : Indep α) (F : Set Q)
    (n : ℕ) : Fintype.card (A.langTraces I F n) = (A.langTraces I F n).ncard := by
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

namespace Alg4

/-- **The constant `K` of step 1 of Algorithm 4**: `min (ω n^ω) ⌊(n/ω + 1)^(ω-1)⌋`. -/
def Kw (ω n : ℕ) : ℕ := min (ω * n ^ ω) ⌊((n : ℝ) / ω + 1) ^ (ω - 1)⌋₊

end Alg4

/-- **`K = min (ω n^ω) ⌊(n/ω + 1)^(ω-1)⌋` is a factorization bound** (Proposition
`prop:fact` (b) and (c)): if the width is at most `ω ≥ 1`, a trace of length at most `n`,
`n ≥ 1`, has at most `K` factorizations `t = t₁ · t₂` with `|t₁| = j`. -/
theorem factBound_Kw {I : Indep α} {ω : ℕ} (hω : 1 ≤ ω) (hI : I.WidthLE ω) {n : ℕ}
    (hn : 1 ≤ n) (j : ℕ) (t : Trace I) (ht : t.length ≤ n) :
    I.FactBound (Alg4.Kw ω n) j t :=
  ⟨(Indep.factBound_omega_pow hω hI hn j t ht).1,
    le_min (Indep.factBound_omega_pow hω hI hn j t ht).2
      (Indep.factBound_width hω hI n j t ht).2⟩

end Basics

/-! ## The automaton on which Algorithm 4 runs -/

section Final

variable {α Q : Type*} [Finite α] [Finite Q]

/-- If the language slice is nonempty, the final state of the automaton with the end marker
is reachable from the initial state. -/
lemma withMarker_path_none {A : LNFA α Q} {I : Indep α} {F : Set Q} {n₀ : ℕ}
    (hne : (A.langTraces I F n₀).Nonempty) :
    ∃ v, (A.withMarker F n₀).Path (A.withMarker F n₀).init v none := by
  obtain ⟨t, f, hfF, hfn, w, hw, -⟩ := hne
  exact ⟨_, reach_path_init (reach_withMarker_none.2 ⟨f, w, hfF, hfn, hw, rfl⟩)⟩

/-- **The automaton on which Algorithm 4 runs** (step 1): the automaton with the end marker
`#` and the final state `none` of level `n₀ + 1` (Remark `rem:final`), restricted to the
states that reach the final state. -/
def finalAut (A : LNFA α Q) {I : Indep α} (F : Set Q) (n₀ : ℕ)
    (hne : (A.langTraces I F n₀).Nonempty) :
    LNFA (Option α) ((A.withMarker F n₀).CoState none) :=
  (A.withMarker F n₀).coPrune none (withMarker_path_none hne)

/-- The final state of `finalAut`. -/
abbrev finalState (A : LNFA α Q) (F : Set Q) (n₀ : ℕ) : (A.withMarker F n₀).CoState none :=
  (A.withMarker F n₀).coFinal none

variable {A : LNFA α Q} {I : Indep α} {F : Set Q} {n₀ : ℕ}

/-- The levels of `finalAut` are at most `n = n₀ + 1`. -/
theorem finalAut_level_le (hn : ∀ q, A.level q ≤ n₀) (hne : (A.langTraces I F n₀).Nonempty) :
    ∀ q, (A.finalAut F n₀ hne).level q ≤ n₀ + 1 :=
  coPrune_level_le (withMarker_level_le hn)

/-- Every state of `finalAut` is reachable. -/
theorem finalAut_traces_nonempty (hreach : ∀ q, ∃ w, A.Reach q w)
    (hne : (A.langTraces I F n₀).Nonempty) :
    ∀ q, ((A.finalAut F n₀ hne).traces I.withMarker q).Nonempty := by
  have hF : ∃ f ∈ F, A.level f = n₀ := by
    obtain ⟨t, f, hfF, hfn, -⟩ := hne
    exact ⟨f, hfF, hfn⟩
  refine coPrune_traces_nonempty _ fun q => ?_
  obtain ⟨w, hw⟩ := withMarker_reachable hreach hF q
  exact ⟨_, mk_mem_traces hw⟩

/-- `K = Alg4.Kw ω (n₀ + 1)` is a factorization bound for `finalAut`: the width does not
change with the end marker, and the restriction has the same traces. -/
theorem finalAut_factBound (hn : ∀ q, A.level q ≤ n₀) {ω : ℕ} (hω : 1 ≤ ω)
    (hI : I.WidthLE ω) (hne : (A.langTraces I F n₀).Nonempty) :
    ∀ q, ∀ j ≤ (A.finalAut F n₀ hne).level q,
      ∀ t ∈ (A.finalAut F n₀ hne).traces I.withMarker q,
        I.withMarker.FactBound (Alg4.Kw ω (n₀ + 1)) j t :=
  coPrune_factBound fun q j _ t ht =>
    factBound_Kw hω (Indep.withMarker_widthLE hω hI) (Nat.succ_pos n₀) j t
      ((length_of_mem_traces ht).le.trans (withMarker_level_le hn q))

/-- Every state of `finalAut` has a path to the final state. -/
theorem finalAut_co (hne : (A.langTraces I F n₀).Nonempty) :
    ∀ q, ∃ v, (A.finalAut F n₀ hne).Path q v (finalState A F n₀) :=
  coPrune_co

/-- `t ↦ t · [#]` is a bijection from the traces of the language slice onto `𝒯(qF)` of
`finalAut`. -/
theorem finalAut_bijOn_addMarker (hne : (A.langTraces I F n₀).Nonempty) :
    Set.BijOn (addMarker I) (A.langTraces I F n₀)
      ((A.finalAut F n₀ hne).traces I.withMarker (finalState A F n₀)) := by
  unfold finalAut
  rw [coPrune_traces_final]
  exact bijOn_addMarker

/-- `C(qF)` of `finalAut` is the number of traces of the language slice. -/
theorem finalAut_C_final (hne : (A.langTraces I F n₀).Nonempty) :
    (A.finalAut F n₀ hne).C I.withMarker (finalState A F n₀) = (A.langTraces I F n₀).ncard := by
  unfold finalAut
  rw [coPrune_C_final, C_withMarker_none]

/-- `finalAut` has at most as many transitions as the automaton with the end marker. -/
theorem finalAut_card_trans_le (hne : (A.langTraces I F n₀).Nonempty) :
    Fintype.card (A.finalAut F n₀ hne).Trans ≤ Fintype.card (A.withMarker F n₀).Trans :=
  coPrune_card_trans_le

/-- `finalAut` has at most `|Q| + 1` states. -/
theorem finalAut_card_states_le (A : LNFA α Q) (F : Set Q) (n₀ : ℕ) :
    Nat.card ((A.withMarker F n₀).CoState none) ≤ Nat.card Q + 1 := by
  exact (coPrune_card_states_le (A.withMarker F n₀) none).trans (le_of_eq Finite.card_option)

/-! ## The outputs and the traces of the language -/

/-- **The bijection between the outputs of the sampler and the traces of the language
slice**: the canonical words of the final state of `finalAut` represent `𝒯(qF)` bijectively
(`CanWord.trace_bijective`), and `t ↦ t · [#]` is a bijection from the traces of the language
slice onto `𝒯(qF)` (`bijOn_addMarker`, `coPrune_traces_final`). -/
def finalDecode (hne : (A.langTraces I F n₀).Nonempty) :
    CanWord (A.finalAut F n₀ hne) I.withMarker (finalState A F n₀) ≃ A.langTraces I F n₀ :=
  (Equiv.ofBijective _ (CanWord.trace_bijective (finalState A F n₀))).trans
    ((finalAut_bijOn_addMarker hne).equiv (addMarker I)).symm

/-- The decoded trace `t` of an output word `u` is the trace of the language with
`t · [#] = [u]`. -/
theorem addMarker_finalDecode (hne : (A.langTraces I F n₀).Nonempty)
    (u : CanWord (A.finalAut F n₀ hne) I.withMarker (finalState A F n₀)) :
    addMarker I (finalDecode hne u : Trace I) = Trace.mk I.withMarker u.word := by
  have h := ((finalAut_bijOn_addMarker hne).equiv (addMarker I)).apply_symm_apply
    (CanWord.trace u)
  exact congrArg Subtype.val h

/-- **The output word is a word of the language followed by the end marker**, and its decoded
trace is the trace of that word: `u = w#` with `w` reaching a state `f ∈ F` of level `n₀`, and
`finalDecode u = [w]`. -/
theorem finalDecode_word (hne : (A.langTraces I F n₀).Nonempty)
    (u : CanWord (A.finalAut F n₀ hne) I.withMarker (finalState A F n₀)) :
    ∃ f w, f ∈ F ∧ A.level f = n₀ ∧ A.Reach f w ∧ u.word = w.map some ++ [none]
      ∧ (finalDecode hne u : Trace I) = Trace.mk I w := by
  have hreach : (A.withMarker F n₀).Reach none u.word :=
    coPrune_reach_final_iff.1 u.reach
  obtain ⟨f, w, hfF, hfn, hw, hword⟩ := reach_withMarker_none.1 hreach
  refine ⟨f, w, hfF, hfn, hw, hword, addMarker_injective ?_⟩
  rw [addMarker_finalDecode, hword, addMarker_mk]

/-! ## The output law of Algorithm 4 -/

/-- **The output law of Algorithm 4** (`SAMPLE(A, n₀, δ)`), as a law on the traces of the
language slice and `none = ⊥`.  Step 1: `finalAut`, `n = n₀ + 1`,
`K = min (ω n^ω) ⌊(n/ω + 1)^(ω-1)⌋`.  Steps 2–4: the law `budgetPipelineLaw` with
`β = 48 K n`, `γ₀ = ⌈2 ln(8|Q|) / ln(16/7)⌉`, `b = 16 β γ₀ n |δ|`, `κ = ⌈7 ln(4/δ)⌉`,
`η = δ/4`, `B̂ = 2 + 3 K min(n, ln h(qF))`, `M = ⌈2 B̂ ln(4/η)⌉`,
`r = ⌈3M / (2 (1 - η)) · ln(4/δ)⌉` and a budget of `4 r |δ|` queries for the sampling phase.
The output word is decoded by `finalDecode`. -/
def finalLaw (A : LNFA α Q) (I : Indep α) (F : Set Q) (n₀ ω : ℕ) (δ : ℝ)
    (hne : (A.langTraces I F n₀).Nonempty) : Measure (Option (A.langTraces I F n₀)) :=
  ((A.finalAut F n₀ hne).budgetPipelineLaw I.withMarker (n₀ + 1)
      (Alg4.γ ((A.withMarker F n₀).CoState none)) (Alg4.β (Alg4.Kw ω (n₀ + 1)) (n₀ + 1))
      (Alg4.b (A.finalAut F n₀ hne) (Alg4.Kw ω (n₀ + 1)) (n₀ + 1)) (Alg4.κ δ)
      (finalState A F n₀)
      (Alg4.Mhat (Alg4.Kw ω (n₀ + 1)) (n₀ + 1) δ (finalState A F n₀))
      (Alg4.Rhat (Alg4.Kw ω (n₀ + 1)) (n₀ + 1) δ (finalState A F n₀))).map
    (Option.map (finalDecode hne))

/-- The caps of Algorithm 4 on `finalAut` are positive. -/
lemma finalAut_Mhat_pos (hne : (A.langTraces I F n₀).Nonempty) (ω : ℕ) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (W : ValidW (A.finalAut F n₀ hne)) :
    0 < Alg4.Mhat (Alg4.Kw ω (n₀ + 1)) (n₀ + 1) δ (finalState A F n₀) W := by
  obtain ⟨v, hv⟩ := finalAut_co hne (A.finalAut F n₀ hne).init
  have hM : 4 * Real.exp (-(Alg4.Mhat (Alg4.Kw ω (n₀ + 1)) (n₀ + 1) δ (finalState A F n₀) W : ℝ)
      / (2 * Bhat (1 / 2) (Alg4.Kw ω (n₀ + 1)) (n₀ + 1) (W.h (finalState A F n₀)))) ≤ δ / 4 :=
    cap_exp_le (Bhat_pos (by norm_num) (by norm_num) _ _ (W.one_le_of_path hv)) (by positivity)
      (Nat.le_ceil _)
  exact cap_pos_of_exp_le hM (by linarith)

/-- The output law of Algorithm 4 is a probability measure. -/
theorem finalLaw_prob (hne : (A.langTraces I F n₀).Nonempty) (ω : ℕ) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) : IsProbabilityMeasure (A.finalLaw I F n₀ ω δ hne) := by
  have := budgetPipelineLaw_prob I.withMarker (n₀ + 1)
    (Alg4.γ ((A.withMarker F n₀).CoState none)) (Alg4.β (Alg4.Kw ω (n₀ + 1)) (n₀ + 1))
    (Alg4.b (A.finalAut F n₀ hne) (Alg4.Kw ω (n₀ + 1)) (n₀ + 1)) (Alg4.κ δ)
    (finalState A F n₀) (finalAut_Mhat_pos hne ω hδ0 hδ1)
    (Alg4.Rhat (Alg4.Kw ω (n₀ + 1)) (n₀ + 1) δ (finalState A F n₀))
  unfold finalLaw
  infer_instance

/-- **Theorem 10.1 (almost-uniform sampler) for the language.**

Let `A` be a layered automaton over a finite alphabet with finitely many states, all of
level at most `n₀` and all reachable; let `I` be an independence relation of width at most
`ω ≥ 1`, `F` a set of final states such that the language slice `A.langTraces I F n₀` (the
traces of the words of length `n₀` accepted at a state of `F`) is nonempty, and `0 < δ < 1`.
The output law `Π = A.finalLaw I F n₀ ω δ hne` of Algorithm 4, a law on the traces of the
language slice and `⊥ = none`, satisfies
`(1/2) (Π {⊥} + ∑ t, |Π {t} - 1 / N|) ≤ δ`, where `N` is the number of traces of the language
slice. -/
theorem final_uniform (hn : ∀ q, A.level q ≤ n₀) (hreach : ∀ q, ∃ w, A.Reach q w) {ω : ℕ}
    (hω : 1 ≤ ω) (hI : I.WidthLE ω) (hne : (A.langTraces I F n₀).Nonempty) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (1 / 2) * ((A.finalLaw I F n₀ ω δ hne).real {none}
        + ∑ t : A.langTraces I F n₀,
            |(A.finalLaw I F n₀ ω δ hne).real {some t}
              - 1 / ((A.langTraces I F n₀).ncard : ℝ)|)
      ≤ δ := by
  unfold finalLaw
  rw [tvQuantity_map_equiv, ← finalAut_C_final hne]
  exact adaptive_pipeline_uniform_explicit (finalAut_level_le hn hne)
    (finalAut_traces_nonempty hreach hne) (finalAut_factBound hn hω hI hne) hδ0 hδ1
    (finalAut_co hne)

/-- **Theorem 10.1 for the language, as a total variation distance**: the output law of
Algorithm 4 is within total variation distance `δ` of the uniform law on the traces of the
language slice (the measure `uniformSome`, which gives mass `0` to `⊥ = none`). -/
theorem final_uniform_tv (hn : ∀ q, A.level q ≤ n₀) (hreach : ∀ q, ∃ w, A.Reach q w) {ω : ℕ}
    (hω : 1 ≤ ω) (hI : I.WidthLE ω) (hne : (A.langTraces I F n₀).Nonempty) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    tvDist (A.finalLaw I F n₀ ω δ hne) (uniformSome (A.langTraces I F n₀)) ≤ δ := by
  rw [tvDist_uniformSome, card_langTraces]
  exact final_uniform hn hreach hω hI hne hδ0 hδ1

/-- **Theorem 10.1 for the language, query bound.**  A sample point of Algorithm 4 consists of
the final states `s i` of the `κ` unbudgeted counter runs on `finalAut`, which determine the
weights `W`, and of the `r(W)` pairs (tape, index) `x` of the sampling phase.  On every sample
point the algorithm makes at most `κ b + 4 r |δ|` membership queries, where
`r = Alg4.R K n δ`, `n = n₀ + 1`, `K = Alg4.Kw ω n` and `|δ|` is the number of transitions of
`finalAut`. -/
theorem final_queries_le (hne : (A.langTraces I F n₀).Nonempty) (ω : ℕ) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (s : Fin (Alg4.κ δ) → CState (A.finalAut F n₀ hne))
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
      ≤ Alg4.κ δ * Alg4.b (A.finalAut F n₀ hne) (Alg4.Kw ω (n₀ + 1)) (n₀ + 1)
        + 4 * Alg4.R (Alg4.Kw ω (n₀ + 1)) (n₀ + 1) δ
          * Fintype.card (A.finalAut F n₀ hne).Trans :=
  adaptive_pipeline_queries_le_explicit (Alg4.Kw ω (n₀ + 1)) (n₀ + 1) hδ0 hδ1 s I.withMarker
    (finalState A F n₀) x

omit [Finite α] [Finite Q] in
/-- The constant `K` of step 1 is at least `1`. -/
lemma Alg4.one_le_Kw {ω n : ℕ} (hω : 1 ≤ ω) (hn : 1 ≤ n) : 1 ≤ Alg4.Kw ω n := by
  refine le_min (Nat.mul_pos hω (Nat.pow_pos hn)) (Nat.le_floor ?_)
  rw [Nat.cast_one]
  have h1 : (1 : ℝ) ≤ (n : ℝ) / ω + 1 := by
    have h0 : (0 : ℝ) ≤ (n : ℝ) / ω := by positivity
    linarith
  exact one_le_pow₀ h1

/-- `finalAut` has at least two states, the initial state and the final state. -/
lemma finalAut_two_le_card_states (hne : (A.langTraces I F n₀).Nonempty) :
    2 ≤ Nat.card ((A.withMarker F n₀).CoState none) := by
  have hnt : Nontrivial ((A.withMarker F n₀).CoState none) :=
    ⟨⟨⟨some A.init, withMarker_path_none hne⟩, finalState A F n₀, fun heq =>
      Option.some_ne_none A.init (congrArg Subtype.val heq)⟩⟩
  exact Finite.one_lt_card_iff_nontrivial.2 hnt

/-- **Theorem 10.1 for the language, the number of queries in closed form.**  For
`0 < δ ≤ 1/2`, on every sample point Algorithm 4 makes at most
`207360 · K n² |δ| ln|Q| ln(1/δ) + 1072 · K n |δ| ln²(1/δ)` membership queries, where
`n = n₀ + 1`, `K = Alg4.Kw ω n`, and `|Q|`, `|δ|` are the numbers of states and transitions of
`finalAut`. -/
theorem final_queries_le_bigO (hne : (A.langTraces I F n₀).Nonempty) {ω : ℕ} (hω : 1 ≤ ω)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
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
      ≤ 207360 * (Alg4.Kw ω (n₀ + 1) : ℕ) * ((n₀ + 1 : ℕ) : ℝ) ^ 2
          * Fintype.card (A.finalAut F n₀ hne).Trans
          * Real.log (Nat.card ((A.withMarker F n₀).CoState none)) * Real.log (1 / δ)
        + 1072 * (Alg4.Kw ω (n₀ + 1) : ℕ) * ((n₀ + 1 : ℕ) : ℝ)
          * Fintype.card (A.finalAut F n₀ hne).Trans * Real.log (1 / δ) ^ 2 :=
  adaptive_pipeline_queries_le_bigO (Alg4.one_le_Kw hω (Nat.succ_pos n₀)) (Nat.succ_pos n₀)
    hδ0 hδ (finalAut_two_le_card_states hne) s I.withMarker (finalState A F n₀) x

/-! ## `k` samples from one preprocessing -/

/-- **The joint law of `k` outputs of Algorithm 4 from one preprocessing**, as a law on
`k`-tuples of traces of the language slice or `none = ⊥`: the law `reuseLaw` of `finalAut`
with the explicit adaptive parameters of Algorithm 4, every output decoded by
`finalDecode`. -/
def finalReuseLaw (A : LNFA α Q) (I : Indep α) (F : Set Q) (n₀ ω : ℕ) (δ : ℝ)
    (hne : (A.langTraces I F n₀).Nonempty) (k : ℕ) :
    Measure (Fin k → Option (A.langTraces I F n₀)) :=
  ((A.finalAut F n₀ hne).reuseLaw I.withMarker (n₀ + 1)
      (Alg4.γ ((A.withMarker F n₀).CoState none)) (Alg4.β (Alg4.Kw ω (n₀ + 1)) (n₀ + 1))
      (Alg4.b (A.finalAut F n₀ hne) (Alg4.Kw ω (n₀ + 1)) (n₀ + 1)) (Alg4.κ δ)
      (finalState A F n₀)
      (Alg4.Mhat (Alg4.Kw ω (n₀ + 1)) (n₀ + 1) δ (finalState A F n₀))
      (Alg4.Rhat (Alg4.Kw ω (n₀ + 1)) (n₀ + 1) δ (finalState A F n₀)) k).map
    fun x i => Option.map (finalDecode hne) (x i)

/-- **`k` samples from one preprocessing, for the language** (Cost paragraph, "Further
samples").  Under the hypotheses of `final_uniform`, the joint law of `k` outputs of the
sampling phase of Algorithm 4, run with the weights of one preprocessing phase, is within
total variation distance `δ/4 + k · 3δ/4` of the law of `k` independent uniform traces of the
language slice. -/
theorem final_reuse_uniform (hn : ∀ q, A.level q ≤ n₀) (hreach : ∀ q, ∃ w, A.Reach q w)
    {ω : ℕ} (hω : 1 ≤ ω) (hI : I.WidthLE ω) (hne : (A.langTraces I F n₀).Nonempty) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (k : ℕ) :
    tvDist (A.finalReuseLaw I F n₀ ω δ hne k)
        (Measure.pi fun _ : Fin k => uniformSome (A.langTraces I F n₀))
      ≤ δ / 4 + k * (3 * δ / 4) := by
  have hC : Nonempty (CanWord (A.finalAut F n₀ hne) I.withMarker (finalState A F n₀)) :=
    ⟨(finalDecode hne).symm ⟨hne.some, hne.some_mem⟩⟩
  have hb : Function.Bijective (Option.map (finalDecode hne)) :=
    (Equiv.optionCongr (finalDecode hne)).bijective
  have hbij : Function.Bijective
      (fun (x : Fin k → Option (CanWord (A.finalAut F n₀ hne) I.withMarker (finalState A F n₀)))
        (i : Fin k) => Option.map (finalDecode hne) (x i)) := hb.comp_left
  have hU : (Measure.pi fun _ : Fin k => uniformSome (A.langTraces I F n₀))
      = (Measure.pi fun _ : Fin k =>
          uniformSome (CanWord (A.finalAut F n₀ hne) I.withMarker (finalState A F n₀))).map
        fun x i => Option.map (finalDecode hne) (x i) := by
    rw [Measure.pi_map_pi fun _ => Measurable.of_discrete.aemeasurable]
    simp_rw [uniformSome_map]
  unfold finalReuseLaw
  rw [hU, tvDist_map_bijective hbij]
  exact adaptive_reuse_uniform_explicit (finalAut_level_le hn hne)
    (finalAut_traces_nonempty hreach hne) (finalAut_factBound hn hω hI hne) hδ0 hδ1
    (finalAut_co hne) k

end Final

end LNFA

end CountingToSampling

/-! ## Axiom audit -/

#print axioms CountingToSampling.tvQuantity_map_equiv
#print axioms CountingToSampling.tvDist_map_bijective
#print axioms CountingToSampling.uniformSome_map
#print axioms CountingToSampling.LNFA.factBound_Kw
#print axioms CountingToSampling.LNFA.finalAut_level_le
#print axioms CountingToSampling.LNFA.finalAut_traces_nonempty
#print axioms CountingToSampling.LNFA.finalAut_factBound
#print axioms CountingToSampling.LNFA.finalAut_co
#print axioms CountingToSampling.LNFA.finalAut_bijOn_addMarker
#print axioms CountingToSampling.LNFA.finalAut_C_final
#print axioms CountingToSampling.LNFA.finalAut_card_trans_le
#print axioms CountingToSampling.LNFA.finalAut_card_states_le
#print axioms CountingToSampling.LNFA.addMarker_finalDecode
#print axioms CountingToSampling.LNFA.finalDecode_word
#print axioms CountingToSampling.LNFA.finalLaw_prob
#print axioms CountingToSampling.LNFA.final_uniform
#print axioms CountingToSampling.LNFA.final_uniform_tv
#print axioms CountingToSampling.LNFA.final_queries_le
#print axioms CountingToSampling.LNFA.final_queries_le_bigO
#print axioms CountingToSampling.LNFA.final_reuse_uniform
