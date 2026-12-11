import CountingToSampling.Traces

/-!
# Two remarks of the preliminaries

## Reachable states

The paper says (preliminaries, "Layered automata"): "Since every state is reachable, `C(q) ≥ 1`
for all `q`, and every state other than `q_I` has a predecessor."  A state `q` is reachable if
`∃ w, A.Reach q w`.

* `traces_nonempty_iff`: `𝒯(q)` is nonempty iff `q` is reachable (the main theorems state
  reachability as `∀ q, (A.traces I q).Nonempty`).
* `one_le_C`, `one_le_C_iff`: for a finite alphabet, `1 ≤ C(q)` iff `q` is reachable.
* `exists_pred`: a reachable state other than the initial one has a (reachable) predecessor.
* **`reachable_remark`**: if every state is reachable, then `1 ≤ C(q)` for every `q` and every
  state other than the initial one has a predecessor, `∃ p a, A.δ p a q`.

## Total variation of finite laws

The paper measures the distance of two laws on a finite set by `(1/2) ∑ v, |P v - Q v|`.

* **`tvDist_eq_sum_abs`**: on a finite type with measurable singletons, Mathlib's total variation
  distance `MeasureTheory.tvDist μ ν` of two finite measures is `∑ y, |μ {y} - ν {y}|`.  Mathlib
  uses the convention without the factor `1/2` (the distance of two probability measures is in
  `[0, 2]`), so the paper's distance is `(1/2) · MeasureTheory.tvDist μ ν`:
  `half_sum_abs_eq_tvDist`.
* `abs_measureReal_sub_le`, `exists_measureReal_sub_eq`, **`isGreatest_measureReal_sub`**: for
  probability measures on a finite type, `(1/2) ∑ y, |μ {y} - ν {y}|` is the greatest value of
  `μ A - ν A` over all events `A`, and `|μ A - ν A|` never exceeds it.  This is the definition of
  the total variation distance as a supremum over events.

**Not in this file.**  The identity between the quantity
`(1/2) (Π {none} + ∑ u, |Π {some u} - 1/|T||)` of the main theorems and
`(1/2) ∑ y : Option T, |Π {y} - U {y}|`, with `U` the uniform law on the `some`-values, is
`CountingToSampling.tvDist_uniformSome` in `FinalReuse.lean` (where `CountingToSampling.tvDist`
is defined as `(1/2) ∑ y, |P {y} - Q {y}|`), so it is not repeated here.  Together with
`half_sum_abs_eq_tvDist` it says that the quantity of the main theorems is half of Mathlib's
`MeasureTheory.tvDist Π U`.

## Deviations from the paper

* `one_le_C` needs a finite alphabet (`[Finite α]`), as everywhere in the development: `C(q)` is
  defined as `Set.ncard`, which is `0` for an infinite set.  The paper's alphabet is finite.
* `tvDist_eq_sum_abs` is stated for finite measures, the supremum over events for probability
  measures.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable section

namespace CountingToSampling

namespace Basics

/-! ## Reachable states -/

section Reach

variable {α Q : Type*} {A : LNFA α Q} {I : Indep α}

/-- `𝒯(q)` is nonempty iff the state `q` is reachable. -/
theorem traces_nonempty_iff (q : Q) : (A.traces I q).Nonempty ↔ ∃ w, A.Reach q w := by
  constructor
  · rintro ⟨t, w, hw, -⟩
    exact ⟨w, hw⟩
  · rintro ⟨w, hw⟩
    exact ⟨_, LNFA.mk_mem_traces hw⟩

/-- A reachable state has `C(q) ≥ 1`. -/
theorem one_le_C [Finite α] {q : Q} (hq : ∃ w, A.Reach q w) : 1 ≤ A.C I q := by
  unfold LNFA.C
  exact Nat.succ_le_of_lt
    ((Set.ncard_pos (A.traces_finite I q)).2 ((traces_nonempty_iff q).2 hq))

/-- For a finite alphabet, `C(q) ≥ 1` iff `q` is reachable. -/
theorem one_le_C_iff [Finite α] (q : Q) : 1 ≤ A.C I q ↔ ∃ w, A.Reach q w := by
  constructor
  · intro h
    unfold LNFA.C at h
    exact (traces_nonempty_iff q).1 ((Set.ncard_pos (A.traces_finite I q)).1 h)
  · exact one_le_C

/-- A reachable state other than the initial one has a reachable predecessor. -/
theorem exists_pred {q : Q} (hq : ∃ w, A.Reach q w) (hne : q ≠ A.init) :
    ∃ p a, (∃ w, A.Reach p w) ∧ A.δ p a q := by
  obtain ⟨w, hw⟩ := hq
  rcases hw.cases' with ⟨h, -⟩ | ⟨p, a, w', -, hw', hδ⟩
  · exact absurd h hne
  · exact ⟨p, a, ⟨w', hw'⟩, hδ⟩

/-- **Remark of the preliminaries.**  In a layered automaton in which every state is reachable,
`C(q) ≥ 1` for every state `q`, and every state other than the initial one has a predecessor. -/
theorem reachable_remark [Finite α] (hreach : ∀ q, ∃ w, A.Reach q w) :
    (∀ q, 1 ≤ A.C I q) ∧ ∀ q, q ≠ A.init → ∃ p a, A.δ p a q := by
  refine ⟨fun q => one_le_C (hreach q), fun q hq => ?_⟩
  obtain ⟨p, a, -, hδ⟩ := exists_pred (hreach q) hq
  exact ⟨p, a, hδ⟩

end Reach

/-! ## Total variation on a finite type -/

section Finite

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

omit [Fintype α] in
/-- On a finite set on which `μ ≤ ν` pointwise, `μ ≤ ν`. -/
lemma restrict_le_restrict_of_forall (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (G : Finset α) (hG : ∀ y ∈ G, μ.real {y} ≤ ν.real {y}) :
    μ.restrict (G : Set α) ≤ ν.restrict (G : Set α) := by
  classical
  rw [Measure.le_iff]
  intro t ht
  rw [Measure.restrict_apply ht, Measure.restrict_apply ht]
  have hset : t ∩ (G : Set α) = ((G.filter fun y => y ∈ t : Finset α) : Set α) := by
    ext y
    simp [and_comm]
  rw [hset, ← sum_measure_singleton, ← sum_measure_singleton]
  refine Finset.sum_le_sum fun y hy => ?_
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1
    (hG y (Finset.mem_filter.1 hy).1)

/-- **Total variation of finite laws.**  On a finite type with measurable singletons, Mathlib's
total variation distance of two finite measures is `∑ y, |μ {y} - ν {y}|`.  (Mathlib's `tvDist`
has no factor `1/2`.) -/
theorem tvDist_eq_sum_abs (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    MeasureTheory.tvDist μ ν = ∑ y, |μ.real {y} - ν.real {y}| := by
  classical
  set F : Finset α := Finset.univ.filter fun y => μ.real {y} ≤ ν.real {y} with hF
  have hmem : ∀ y ∈ F, μ.real {y} ≤ ν.real {y} := fun y hy => (Finset.mem_filter.1 hy).2
  have hnmem : ∀ y ∈ Fᶜ, ν.real {y} ≤ μ.real {y} := fun y hy => by
    have h : ¬ μ.real {y} ≤ ν.real {y} := fun h =>
      (Finset.mem_compl.1 hy) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    exact (not_le.1 h).le
  have hH : IsHahnDecomposition μ ν (F : Set α) := by
    refine ⟨F.measurableSet, restrict_le_restrict_of_forall μ ν F hmem, ?_⟩
    rw [← Finset.coe_compl]
    exact restrict_le_restrict_of_forall ν μ Fᶜ hnmem
  have h1 : ν.real (F : Set α) = ∑ y ∈ F, ν.real {y} := (sum_measureReal_singleton F).symm
  have h2 : μ.real (F : Set α) = ∑ y ∈ F, μ.real {y} := (sum_measureReal_singleton F).symm
  have h3 : μ.real ((Fᶜ : Finset α) : Set α) = ∑ y ∈ Fᶜ, μ.real {y} :=
    (sum_measureReal_singleton Fᶜ).symm
  have h4 : ν.real ((Fᶜ : Finset α) : Set α) = ∑ y ∈ Fᶜ, ν.real {y} :=
    (sum_measureReal_singleton Fᶜ).symm
  have e1 : ∑ y ∈ F, |μ.real {y} - ν.real {y}|
      = ∑ y ∈ F, ν.real {y} - ∑ y ∈ F, μ.real {y} := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [abs_of_nonpos (sub_nonpos.2 (hmem y hy)), neg_sub]
  have e2 : ∑ y ∈ Fᶜ, |μ.real {y} - ν.real {y}|
      = ∑ y ∈ Fᶜ, μ.real {y} - ∑ y ∈ Fᶜ, ν.real {y} := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [abs_of_nonneg (sub_nonneg.2 (hnmem y hy))]
  rw [hH.tvDist_eq, ← Finset.coe_compl, h1, h2, h3, h4, ← Finset.sum_add_sum_compl F, e1, e2]

/-- The paper's distance `(1/2) ∑ y, |μ {y} - ν {y}|` of two finite laws is half of Mathlib's
`MeasureTheory.tvDist`. -/
theorem half_sum_abs_eq_tvDist (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (1 / 2) * ∑ y, |μ.real {y} - ν.real {y}| = (1 / 2) * MeasureTheory.tvDist μ ν := by
  rw [tvDist_eq_sum_abs]

/-- For probability measures on a finite type and every event `A`,
`|μ A - ν A| ≤ (1/2) ∑ y, |μ {y} - ν {y}|`. -/
theorem abs_measureReal_sub_le (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (A : Set α) :
    |μ.real A - ν.real A| ≤ (1 / 2) * ∑ y, |μ.real {y} - ν.real {y}| := by
  classical
  set G : Finset α := Finset.univ.filter fun y => y ∈ A with hG
  have hGA : (G : Set α) = A := by
    ext y
    simp [hG]
  have hμ : μ.real A = ∑ y ∈ G, μ.real {y} := by rw [sum_measureReal_singleton, hGA]
  have hν : ν.real A = ∑ y ∈ G, ν.real {y} := by rw [sum_measureReal_singleton, hGA]
  have hμ1 : ∑ y, μ.real {y} = 1 := by
    rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  have hν1 : ∑ y, ν.real {y} = 1 := by
    rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  have hsplit := Finset.sum_add_sum_compl G fun y => μ.real {y} - ν.real {y}
  have hzero : ∑ y, (μ.real {y} - ν.real {y}) = 0 := by
    rw [Finset.sum_sub_distrib, hμ1, hν1, sub_self]
  have habs := Finset.sum_add_sum_compl G fun y => |μ.real {y} - ν.real {y}|
  have hA : μ.real A - ν.real A = ∑ y ∈ G, (μ.real {y} - ν.real {y}) := by
    rw [hμ, hν, Finset.sum_sub_distrib]
  have b1 := Finset.abs_sum_le_sum_abs (fun y => μ.real {y} - ν.real {y}) G
  have b2 := Finset.abs_sum_le_sum_abs (fun y => μ.real {y} - ν.real {y}) Gᶜ
  have hneg : ∑ y ∈ Gᶜ, (μ.real {y} - ν.real {y}) = -∑ y ∈ G, (μ.real {y} - ν.real {y}) := by
    linarith
  rw [hneg, abs_neg] at b2
  rw [hA]
  linarith

/-- For probability measures on a finite type, the bound of `abs_measureReal_sub_le` is attained
at the event `{y | ν {y} ≤ μ {y}}`. -/
theorem exists_measureReal_sub_eq (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    ∃ A : Set α, μ.real A - ν.real A = (1 / 2) * ∑ y, |μ.real {y} - ν.real {y}| := by
  classical
  set G : Finset α := Finset.univ.filter fun y => ν.real {y} ≤ μ.real {y} with hG
  refine ⟨(G : Set α), ?_⟩
  have hmem : ∀ y ∈ G, ν.real {y} ≤ μ.real {y} := fun y hy => (Finset.mem_filter.1 hy).2
  have hnmem : ∀ y ∈ Gᶜ, μ.real {y} ≤ ν.real {y} := fun y hy => by
    have h : ¬ ν.real {y} ≤ μ.real {y} := fun h =>
      (Finset.mem_compl.1 hy) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    exact (not_le.1 h).le
  have hμ : μ.real (G : Set α) = ∑ y ∈ G, μ.real {y} := (sum_measureReal_singleton G).symm
  have hν : ν.real (G : Set α) = ∑ y ∈ G, ν.real {y} := (sum_measureReal_singleton G).symm
  have hμ1 : ∑ y, μ.real {y} = 1 := by
    rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  have hν1 : ∑ y, ν.real {y} = 1 := by
    rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  have hsplit := Finset.sum_add_sum_compl G fun y => μ.real {y} - ν.real {y}
  have hzero : ∑ y, (μ.real {y} - ν.real {y}) = 0 := by
    rw [Finset.sum_sub_distrib, hμ1, hν1, sub_self]
  have habs := Finset.sum_add_sum_compl G fun y => |μ.real {y} - ν.real {y}|
  have e1 : ∑ y ∈ G, |μ.real {y} - ν.real {y}| = ∑ y ∈ G, (μ.real {y} - ν.real {y}) :=
    Finset.sum_congr rfl fun y hy => abs_of_nonneg (sub_nonneg.2 (hmem y hy))
  have e2 : ∑ y ∈ Gᶜ, |μ.real {y} - ν.real {y}| = -∑ y ∈ Gᶜ, (μ.real {y} - ν.real {y}) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun y hy => abs_of_nonpos (sub_nonpos.2 (hnmem y hy))
  rw [hμ, hν, ← Finset.sum_sub_distrib]
  linarith

/-- **Total variation as a supremum over events.**  For probability measures on a finite type,
`(1/2) ∑ y, |μ {y} - ν {y}|` is the greatest value of `μ A - ν A` over all events `A`. -/
theorem isGreatest_measureReal_sub (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    IsGreatest (Set.range fun A : Set α => μ.real A - ν.real A)
      ((1 / 2) * ∑ y, |μ.real {y} - ν.real {y}|) := by
  constructor
  · obtain ⟨A, hA⟩ := exists_measureReal_sub_eq μ ν
    exact ⟨A, hA⟩
  · rintro _ ⟨A, rfl⟩
    exact (le_abs_self _).trans (abs_measureReal_sub_le μ ν A)

end Finite

end Basics

end CountingToSampling

#print axioms CountingToSampling.Basics.traces_nonempty_iff
#print axioms CountingToSampling.Basics.one_le_C_iff
#print axioms CountingToSampling.Basics.exists_pred
#print axioms CountingToSampling.Basics.reachable_remark
#print axioms CountingToSampling.Basics.tvDist_eq_sum_abs
#print axioms CountingToSampling.Basics.half_sum_abs_eq_tvDist
#print axioms CountingToSampling.Basics.abs_measureReal_sub_le
#print axioms CountingToSampling.Basics.isGreatest_measureReal_sub
