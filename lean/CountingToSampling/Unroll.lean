import CountingToSampling.FinalTheorem

/-!
# Unrolling an NFA, and Theorem 10.1 for an NFA and a length

The development works with layered automata (the unrolled automaton of the paper).  This file
adds step 1 of Algorithm 4: unrolling an arbitrary nondeterministic automaton to a length `n₀`.

* `NFA α S`: a nondeterministic automaton with a start state, a transition relation and a set
  of accepting states.  `N.Run s w`: the word `w` labels a path from the start state to `s`;
  `N.Accepts w`.
* `N.unroll n₀ : LNFA α (N.UState n₀)`: the unrolled automaton.  Its states are the pairs
  `(s, i)`, `i ≤ n₀`, such that some word of length `i` reaches `s`.
* `reach_unroll`: a word reaches `(s, i)` in the unrolled automaton iff it has length `i` and
  reaches `s` in `N`.  `unroll_reachable`, `unroll_level_le`: every state is reachable and all
  levels are at most `n₀`.
* `N.sliceTraces I n₀`: the traces of the accepted words of length `n₀`, and
  `langTraces_unroll`: they are the language slice of the unrolled automaton with the final
  states `(s, n₀)`, `s` accepting.
* **`nfa_final_uniform_tv`** (Theorem 10.1 for an NFA): for an independence relation of width
  at most `ω ≥ 1`, a nonempty slice and `0 < δ < 1`, the output law of Algorithm 4 run on the
  unrolled automaton is within total variation distance `δ` of the uniform law on the traces
  of the accepted words of length `n₀`.  `nfa_final_reuse_uniform`: `k` samples from one
  preprocessing are within `δ/4 + k · 3δ/4` of `k` independent uniform traces.

The order of the transitions of the unrolled automaton is an arbitrary injective rank
(`Classical.choose`); every theorem of the development holds for any such order.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

namespace CountingToSampling

/-- A nondeterministic finite automaton. -/
structure NFA (α S : Type*) where
  /-- the start state -/
  start : S
  /-- the transition relation -/
  step : S → α → S → Prop
  /-- the accepting states -/
  accept : Set S

namespace NFA

variable {α S : Type*} (N : NFA α S)

/-- `N.Run s w`: the word `w` labels a path from the start state to `s`. -/
inductive Run : S → List α → Prop
  | nil : Run N.start []
  | snoc {s t : S} {w : List α} {a : α} : Run s w → N.step s a t → Run t (w ++ [a])

/-- The word `w` is accepted. -/
def Accepts (w : List α) : Prop := ∃ s ∈ N.accept, N.Run s w

variable {N}

lemma Run.eq_start {s : S} (h : N.Run s []) : s = N.start := by
  generalize hw : ([] : List α) = u at h
  cases h with
  | nil => rfl
  | snoc _ _ => exact absurd hw.symm (by simp)

lemma Run.of_append_singleton {t : S} {w : List α} {a : α} (h : N.Run t (w ++ [a])) :
    ∃ s, N.Run s w ∧ N.step s a t := by
  generalize hu : w ++ [a] = u at h
  cases h with
  | nil => exact absurd hu (by simp)
  | @snoc s' _ w' a' hrun hstep =>
    obtain ⟨h1, h2⟩ := List.append_inj' hu rfl
    have h3 : a = a' := by simpa using h2
    rw [h1, h3]
    exact ⟨s', hrun, hstep⟩

variable (N)

/-- The states of the unrolled automaton: the pairs `(s, i)`, `i ≤ n₀`, such that a word of
length `i` reaches `s`. -/
def UState (n₀ : ℕ) : Type _ :=
  {x : S × Fin (n₀ + 1) // ∃ w : List α, w.length = x.2.val ∧ N.Run x.1 w}

instance [Finite S] (n₀ : ℕ) : Finite (N.UState n₀) := Subtype.finite

instance [Countable S] (n₀ : ℕ) : Countable (N.UState n₀) :=
  inferInstanceAs (Countable {x : S × Fin (n₀ + 1) // ∃ w : List α, w.length = x.2.val ∧ N.Run x.1 w})

/-- The state and the level of a state of the unrolled automaton. -/
def UState.st {n₀ : ℕ} (x : N.UState n₀) : S := x.1.1

/-- The level of a state of the unrolled automaton. -/
def UState.lev {n₀ : ℕ} (x : N.UState n₀) : ℕ := x.1.2.val

variable {N} in
lemma UState.ext' {n₀ : ℕ} {x y : N.UState n₀} (h1 : x.st = y.st) (h2 : x.lev = y.lev) :
    x = y :=
  Subtype.ext (Prod.ext h1 (Fin.ext h2))

variable {N} in
lemma UState.lev_le {n₀ : ℕ} (x : N.UState n₀) : x.lev ≤ n₀ := Nat.lt_succ_iff.1 x.1.2.isLt

/-- The initial state of the unrolled automaton. -/
def uinit (n₀ : ℕ) : N.UState n₀ := ⟨(N.start, 0), [], rfl, Run.nil⟩

variable [Countable α] [Countable S]

/-- An injective rank on the transitions of the unrolled automaton. -/
def urank (n₀ : ℕ) : N.UState n₀ × α × N.UState n₀ → ℕ :=
  Classical.choose (exists_injective_nat (N.UState n₀ × α × N.UState n₀))

lemma urank_injective (n₀ : ℕ) : Function.Injective (N.urank n₀) :=
  Classical.choose_spec (exists_injective_nat (N.UState n₀ × α × N.UState n₀))

/-- **The unrolled automaton** of `N` up to the length `n₀`. -/
def unroll (n₀ : ℕ) : LNFA α (N.UState n₀) where
  init := N.uinit n₀
  level x := x.lev
  δ x a y := N.step x.st a y.st ∧ y.lev = x.lev + 1
  level_init := rfl
  level_δ h := h.2
  ord := N.urank n₀
  ord_inj := N.urank_injective n₀

variable {N}

/-- **Words of the unrolled automaton**: `w` reaches `(s, i)` iff `|w| = i` and `w` reaches `s`
in `N`. -/
theorem reach_unroll {n₀ : ℕ} {x : N.UState n₀} {w : List α} :
    (N.unroll n₀).Reach x w ↔ w.length = x.lev ∧ N.Run x.st w := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨rfl, Run.nil⟩
    | snoc _ hδ ih =>
      refine ⟨?_, Run.snoc ih.2 hδ.1⟩
      rw [List.length_append, List.length_singleton, ih.1]
      exact hδ.2.symm
  · intro h
    induction w using List.reverseRecOn generalizing x with
    | nil =>
      have h1 : x.st = N.start := h.2.eq_start
      have h2 : x.lev = 0 := h.1.symm
      have hx : x = (N.unroll n₀).init := UState.ext' h1 h2
      rw [hx]
      exact LNFA.Reach.nil
    | append_singleton w a ih =>
      obtain ⟨s, hrun, hstep⟩ := h.2.of_append_singleton
      have hlen : w.length + 1 = x.lev := by
        rw [← h.1, List.length_append, List.length_singleton]
      have hle : w.length < n₀ + 1 := by
        have := x.lev_le
        omega
      let p : N.UState n₀ := ⟨(s, ⟨w.length, hle⟩), w, rfl, hrun⟩
      have hp : (N.unroll n₀).Reach p w := ih ⟨rfl, hrun⟩
      exact LNFA.Reach.snoc hp ⟨hstep, hlen.symm⟩

/-- Every state of the unrolled automaton is reachable. -/
theorem unroll_reachable (n₀ : ℕ) : ∀ x : N.UState n₀, ∃ w, (N.unroll n₀).Reach x w := by
  intro x
  obtain ⟨w, hw, hrun⟩ := x.2
  exact ⟨w, reach_unroll.2 ⟨hw, hrun⟩⟩

/-- All levels of the unrolled automaton are at most `n₀`. -/
theorem unroll_level_le (n₀ : ℕ) : ∀ x : N.UState n₀, (N.unroll n₀).level x ≤ n₀ :=
  fun x => x.lev_le

variable (N)

/-- The final states of the unrolled automaton: the states `(s, i)` with `s` accepting. -/
def ufinal (n₀ : ℕ) : Set (N.UState n₀) := {x | x.st ∈ N.accept}

/-- **The language slice**: the traces of the accepted words of length `n₀`. -/
def sliceTraces (I : Indep α) (n₀ : ℕ) : Set (Trace I) :=
  {t | ∃ w : List α, w.length = n₀ ∧ N.Accepts w ∧ Trace.mk I w = t}

/-- The language slice of the unrolled automaton is the set of traces of the accepted words of
length `n₀`. -/
theorem langTraces_unroll (I : Indep α) (n₀ : ℕ) :
    (N.unroll n₀).langTraces I (N.ufinal n₀) n₀ = N.sliceTraces I n₀ := by
  ext t
  constructor
  · rintro ⟨f, hf, hlev, w, hw, rfl⟩
    obtain ⟨hlen, hrun⟩ := reach_unroll.1 hw
    exact ⟨w, hlen.trans hlev, ⟨f.st, hf, hrun⟩, rfl⟩
  · rintro ⟨w, hlen, ⟨s, hs, hrun⟩, rfl⟩
    let f : N.UState n₀ := ⟨(s, ⟨n₀, Nat.lt_succ_self n₀⟩), w, hlen, hrun⟩
    exact ⟨f, hs, rfl, w, reach_unroll.2 ⟨hlen, hrun⟩, rfl⟩

end NFA

/-! ## Theorem 10.1 for an NFA and a length -/

section Final

open LNFA

variable {α S : Type*} [Finite α] [Finite S] (N : NFA α S) (I : Indep α)

/-- **Theorem 10.1 for an NFA.**  Let `N` be a nondeterministic automaton over a finite
alphabet, `n₀` a length, `I` an independence relation of width at most `ω ≥ 1`, and suppose
that some word of length `n₀` is accepted.  Run Algorithm 4 on the unrolled automaton (end
marker, pruning, `κ` budgeted counter runs with medians, budgeted sampling phase with the
adaptive cap).  For `0 < δ < 1` its output law is within total variation distance `δ` of the
uniform law on the traces of the accepted words of length `n₀`. -/
theorem nfa_final_uniform_tv (n₀ : ℕ) {ω : ℕ} (hω : 1 ≤ ω) (hI : I.WidthLE ω)
    (hne : ((N.unroll n₀).langTraces I (N.ufinal n₀) n₀).Nonempty) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    tvDist ((N.unroll n₀).finalLaw I (N.ufinal n₀) n₀ ω δ hne)
      (uniformSome ((N.unroll n₀).langTraces I (N.ufinal n₀) n₀)) ≤ δ :=
  final_uniform_tv (NFA.unroll_level_le n₀) (NFA.unroll_reachable n₀) hω hI hne hδ0 hδ1

/-- The slice is nonempty iff some word of length `n₀` is accepted. -/
theorem nfa_slice_nonempty_iff (n₀ : ℕ) :
    ((N.unroll n₀).langTraces I (N.ufinal n₀) n₀).Nonempty
      ↔ ∃ w : List α, w.length = n₀ ∧ N.Accepts w := by
  rw [NFA.langTraces_unroll]
  constructor
  · rintro ⟨t, w, hlen, hacc, -⟩
    exact ⟨w, hlen, hacc⟩
  · rintro ⟨w, hlen, hacc⟩
    exact ⟨Trace.mk I w, w, hlen, hacc, rfl⟩

/-- **`k` samples for an NFA**: the joint law of `k` outputs from one preprocessing is within
`δ/4 + k · 3δ/4` of the law of `k` independent uniform traces of the slice. -/
theorem nfa_final_reuse_uniform (n₀ : ℕ) {ω : ℕ} (hω : 1 ≤ ω) (hI : I.WidthLE ω)
    (hne : ((N.unroll n₀).langTraces I (N.ufinal n₀) n₀).Nonempty) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (k : ℕ) :
    tvDist ((N.unroll n₀).finalReuseLaw I (N.ufinal n₀) n₀ ω δ hne k)
        (Measure.pi fun _ : Fin k =>
          uniformSome ((N.unroll n₀).langTraces I (N.ufinal n₀) n₀))
      ≤ δ / 4 + k * (3 * δ / 4) :=
  final_reuse_uniform (NFA.unroll_level_le n₀) (NFA.unroll_reachable n₀) hω hI hne hδ0 hδ1 k

end Final

end CountingToSampling

#print axioms CountingToSampling.NFA.reach_unroll
#print axioms CountingToSampling.NFA.langTraces_unroll
#print axioms CountingToSampling.nfa_final_uniform_tv
#print axioms CountingToSampling.nfa_slice_nonempty_iff
#print axioms CountingToSampling.nfa_final_reuse_uniform
