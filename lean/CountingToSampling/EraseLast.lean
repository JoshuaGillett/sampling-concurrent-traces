import CountingToSampling.Traces

/-!
# Lemma `lem:erase` in the paper's form: erasing the last occurrence of a letter

`Traces.lean` proves that erasing the *first* occurrence of a letter preserves trace equivalence
(`Indep.TraceEq.erase`, with `List.erase`) and obtains right cancellation by reversing words.
The paper states Lemma `lem:erase` for the *last* occurrence:

> If `x ∼ y` and `s` occurs in `x`, then `x ∖ s ∼ y ∖ s`,

where `x ∖ s` is `x` with the last occurrence of `s` removed.  This file proves that statement.

## What is proved

* `eraseLast x s`: the word `x` with the last occurrence of `s` removed, defined as
  `(x.reverse.erase s).reverse`.
* The definition is the intended one:
  `eraseLast_append_cons`: `eraseLast (u ++ s :: v) s = u ++ v` when `s ∉ v`;
  `exists_eraseLast_eq`: if `s ∈ x` then `x = u ++ s :: v` with `s ∉ v` and
  `eraseLast x s = u ++ v`; `eraseLast_of_notMem`: `eraseLast x s = x` when `s ∉ x`;
  `eraseLast_append_singleton`: `eraseLast (u ++ [s]) s = u`;
  `length_eraseLast`: one letter is removed when `s ∈ x`.
* `Indep.TraceEq.erase_last`: `x ∼ y → eraseLast x s ∼ eraseLast y s`, from
  `Indep.TraceEq.erase` and `Indep.TraceEq.reverse`.
* `Indep.lem_erase`: **Lemma `lem:erase`** with the paper's hypotheses.
* `Indep.TraceEq.append_singleton_cancel_of_erase_last`: the first claim of Lemma `lem:cancel`
  (`u s ∼ v s → u ∼ v`) derived from `lem_erase` as in the paper.

## Deviations from the paper

* The hypothesis "`s` occurs in `x`" is not needed: if `s` does not occur in `x` it does not
  occur in `y` either and both words are unchanged.  `Indep.TraceEq.erase_last` is the statement
  without it, `Indep.lem_erase` the statement with it (the hypothesis is unused).
* The paper proves the lemma by a case distinction on the position of the last occurrence;
  here it is the mirror image of the first-occurrence lemma of `Traces.lean`.

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace CountingToSampling

variable {α : Type*}

section EraseLast

variable [DecidableEq α]

/-- `eraseLast x s` is the word `x` with the **last** occurrence of the letter `s` removed (and
`x` itself if `s` does not occur in `x`).  The paper writes `x ∖ s`. -/
def eraseLast (x : List α) (s : α) : List α := (x.reverse.erase s).reverse

/-- If `s` does not occur in `x`, nothing is erased. -/
lemma eraseLast_of_notMem {x : List α} {s : α} (h : s ∉ x) : eraseLast x s = x := by
  have h' : s ∉ x.reverse := fun hm => h (List.mem_reverse.1 hm)
  unfold eraseLast
  rw [List.erase_of_not_mem h', List.reverse_reverse]

/-- **The definition removes the last occurrence**: if `s` does not occur in `v`, then erasing
the last occurrence of `s` in `u s v` gives `u v`. -/
theorem eraseLast_append_cons {u v : List α} {s : α} (hv : s ∉ v) :
    eraseLast (u ++ s :: v) s = u ++ v := by
  have hv' : s ∉ v.reverse := fun hm => hv (List.mem_reverse.1 hm)
  unfold eraseLast
  rw [List.reverse_append, List.reverse_cons, List.append_assoc,
    List.erase_append_right _ hv', List.singleton_append, List.erase_cons_head,
    List.reverse_append, List.reverse_reverse, List.reverse_reverse]

/-- Erasing the last occurrence of `s` in `u s` gives `u`. -/
lemma eraseLast_append_singleton (u : List α) (s : α) : eraseLast (u ++ [s]) s = u := by
  have h := eraseLast_append_cons (u := u) (v := []) (s := s) (List.not_mem_nil)
  rwa [List.append_nil] at h

/-- A word in which `s` occurs is `u s v` with no `s` in `v`, and erasing the last occurrence of
`s` gives `u v`. -/
theorem exists_eraseLast_eq {x : List α} {s : α} (h : s ∈ x) :
    ∃ u v, x = u ++ s :: v ∧ s ∉ v ∧ eraseLast x s = u ++ v := by
  induction x with
  | nil => exact absurd h List.not_mem_nil
  | cons a x ih =>
    by_cases hx : s ∈ x
    · obtain ⟨u, v, rfl, hv, -⟩ := ih hx
      exact ⟨a :: u, v, rfl, hv, eraseLast_append_cons (u := a :: u) hv⟩
    · have ha : s = a := by
        rcases List.mem_cons.1 h with h' | h'
        · exact h'
        · exact absurd h' hx
      subst ha
      exact ⟨[], x, rfl, hx, eraseLast_append_cons (u := []) hx⟩

/-- Erasing the last occurrence of a letter that occurs removes exactly one letter. -/
lemma length_eraseLast {x : List α} {s : α} (h : s ∈ x) :
    (eraseLast x s).length + 1 = x.length := by
  obtain ⟨u, v, rfl, -, he⟩ := exists_eraseLast_eq h
  rw [he]
  simp only [List.length_append, List.length_cons]
  omega

end EraseLast

namespace Indep

variable {I : Indep α} [DecidableEq α]

/-- Erasing the last occurrence of a letter preserves trace equivalence (Lemma `lem:erase`
without the hypothesis that the letter occurs). -/
theorem TraceEq.erase_last {x y : List α} (h : I.TraceEq x y) (s : α) :
    I.TraceEq (eraseLast x s) (eraseLast y s) :=
  (h.reverse.erase s).reverse

/-- **Lemma `lem:erase`.**  If `x ∼ y` and `s` occurs in `x`, then `x ∖ s ∼ y ∖ s`, where
`x ∖ s` is `x` with the last occurrence of `s` erased. -/
theorem lem_erase {x y : List α} {s : α} (h : I.TraceEq x y) (_hs : s ∈ x) :
    I.TraceEq (eraseLast x s) (eraseLast y s) :=
  h.erase_last s

/-- The first claim of Lemma `lem:cancel`, proved as in the paper: `(u s) ∖ s = u` and
`(v s) ∖ s = v`, so `u s ∼ v s` gives `u ∼ v` by Lemma `lem:erase`. -/
theorem TraceEq.append_singleton_cancel_of_erase_last {s : α} {u v : List α}
    (h : I.TraceEq (u ++ [s]) (v ++ [s])) : I.TraceEq u v := by
  have h' := lem_erase h (List.mem_append_right u List.mem_cons_self)
  rwa [eraseLast_append_singleton, eraseLast_append_singleton] at h'

end Indep

end CountingToSampling

/-! ## Axiom audit -/

section AxiomAudit

open CountingToSampling

#print axioms eraseLast_append_cons
#print axioms exists_eraseLast_eq
#print axioms Indep.TraceEq.erase_last
#print axioms Indep.lem_erase
#print axioms Indep.TraceEq.append_singleton_cancel_of_erase_last

end AxiomAudit
