import CountingToSampling.AlgorithmEquiv

/-!
# Lemma `lem:child`, last sentence: every child arises from exactly one transition

Lemma `lem:child` of the paper: let `x' = (t', q')` be a node, `w ∈ L(q') ∩ t'` and
`e = (q', s, q)` a transition.  The node `x = (t' · [s], q)` has parent `x'` with canonical
transition `e` iff the child test succeeds for `(w, e)`.  **Every child of `x'` arises in this
way from exactly one `e`.**

`Traces.lean` proves the iff (`LNFA.child_test`).  For the last sentence there were only pieces
(`Node.childTest_ctrans`, `Node.exists_child` for the canonical word of `x'`,
`Node.IsCanon.unique`).  This file states and proves it as one theorem, for every representative
`w` of the trace of `x'` that reaches the state of `x'`.

## Definitions

* `LNFA.Node.IsChild x x'`: `x` is a child of `x'` in the canonical tree
  (`x ≠ root ∧ x.par = x'`).
* `LNFA.Node.childOf x' τ hs`: for a transition `τ = (st x', a, q)` leaving the state of `x'`
  (`hs : τ.src = x'.state`), the node `(q, t' · [a])`.  It is the node `(q, [w a])` for every
  word `w ∈ L(st x') ∩ t'` (`Node.childOf_eq_nodeOf`, `Node.childOf_trace_eq`).

## What is proved

Throughout, `hw : A.Reach x'.state w` and `hwx : Trace.mk I w = x'.trace` say that
`w ∈ L(q') ∩ t'`.

* `LNFA.childTest_congr`: the child test depends on the word only through its trace.
* `LNFA.Node.child_test_childOf`: the iff of Lemma `lem:child` for `childOf`:
  `(q, t'·[a])` has parent `x'` and canonical transition `τ` iff
  `A.ChildTest I w τ.src τ.letter τ.tgt`.
* `LNFA.Node.isChild_iff`: **the children of `x'` are exactly the nodes `(q, [w a])` for the
  transitions `(st x', a, q)` that pass the child test.**
* `LNFA.Node.existsUnique_trans_of_isChild`: **each child arises from exactly one such
  transition** (`∃!`).
* `LNFA.Node.childEquiv x' hw hwx`: the resulting bijection (an `Equiv`) between the transitions
  leaving `st x'` that pass the child test with `w`, and the children of `x'`; it sends `τ` to
  `childOf x' τ` (`childEquiv_apply`), and its inverse sends a child to its canonical transition
  (`childEquiv_symm_apply`).  `LNFA.Node.childEquivCan x'` is the case `w = can x'`, the word
  that the generation procedure holds for `x'`.
* `LNFA.Node.card_children`: the number of children of `x'` is the number of transitions leaving
  `st x'` that pass the child test.

## Deviations from the paper

None in content.  A transition is an element `τ : A.Trans` with source `τ.src`, letter
`τ.letter` and target `τ.tgt`; "`e` leaves the state of `x'`" is the hypothesis
`τ.src = x'.state`.  No finiteness is assumed.

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

noncomputable section

namespace CountingToSampling

namespace LNFA

variable {α Q : Type*} {A : LNFA α Q} {I : Indep α}

/-- The child test depends on the word only through its trace. -/
lemma childTest_congr {w w' : List α} (hww : I.TraceEq w w') (p : Q) (a : α) (q : Q) :
    A.ChildTest I w p a q ↔ A.ChildTest I w' p a q := by
  have key : ∀ u : List α, I.TraceEq u (w ++ [a]) ↔ I.TraceEq u (w' ++ [a]) := fun u =>
    ⟨fun h => h.trans (hww.append_right [a]), fun h => h.trans (hww.symm.append_right [a])⟩
  unfold ChildTest
  constructor
  · rintro h ⟨p'', a'', w'', h1, h2, h3, h4⟩
    exact h ⟨p'', a'', w'', h1, h2, h3, (key _).2 h4⟩
  · rintro h ⟨p'', a'', w'', h1, h2, h3, h4⟩
    exact h ⟨p'', a'', w'', h1, h2, h3, (key _).1 h4⟩

namespace Node

/-- `x` is a child of `x'` in the canonical tree: it is not the root and its parent is `x'`. -/
def IsChild (x x' : A.Node I) : Prop := x ≠ A.root I ∧ x.par = x'

lemma IsChild.ne_root {x x' : A.Node I} (h : x.IsChild x') : x ≠ A.root I := h.1

lemma IsChild.par_eq {x x' : A.Node I} (h : x.IsChild x') : x.par = x' := h.2

/-- The node `(q, t' · [a])` obtained from the node `x' = (t', q')` and a transition
`τ = (q', a, q)` leaving the state of `x'`. -/
def childOf (x' : A.Node I) (τ : A.Trans) (hs : τ.src = x'.state) : A.Node I :=
  ⟨(τ.tgt, x'.trace * Trace.mk I [τ.letter]), mul_letter_mem_traces (hs ▸ τ.δ) x'.trace_mem⟩

@[simp] lemma childOf_state (x' : A.Node I) (τ : A.Trans) (hs : τ.src = x'.state) :
    (childOf x' τ hs).state = τ.tgt := rfl

@[simp] lemma childOf_trace (x' : A.Node I) (τ : A.Trans) (hs : τ.src = x'.state) :
    (childOf x' τ hs).trace = x'.trace * Trace.mk I [τ.letter] := rfl

/-- A word reaching the state of `x'` reaches the source of a transition leaving that state. -/
lemma reach_src {x' : A.Node I} {w : List α} (hw : A.Reach x'.state w) {τ : A.Trans}
    (hs : τ.src = x'.state) : A.Reach τ.src w := by
  rw [hs]
  exact hw

/-- For `w ∈ L(st x') ∩ t'`, the trace of `childOf x' τ` is `[w a]`. -/
lemma childOf_trace_eq {x' : A.Node I} {w : List α} (hwx : Trace.mk I w = x'.trace)
    (τ : A.Trans) (hs : τ.src = x'.state) :
    (childOf x' τ hs).trace = Trace.mk I (w ++ [τ.letter]) := by
  rw [childOf_trace, Trace.mk_append, hwx]

/-- For `w ∈ L(st x') ∩ t'`, `childOf x' τ` is the node `(q, [w a])` of the word `w a`. -/
lemma childOf_eq_nodeOf {x' : A.Node I} {w : List α} (hw : A.Reach x'.state w)
    (hwx : Trace.mk I w = x'.trace) (τ : A.Trans) (hs : τ.src = x'.state) :
    childOf x' τ hs = nodeOf I ((reach_src hw hs).snoc τ.δ) :=
  Node.ext rfl (childOf_trace_eq hwx τ hs)

/-- The transition `τ` is canonical for `childOf x' τ` iff the child test succeeds. -/
lemma isCanon_childOf_iff {x' : A.Node I} {w : List α} (hw : A.Reach x'.state w)
    (hwx : Trace.mk I w = x'.trace) (τ : A.Trans) (hs : τ.src = x'.state) :
    (childOf x' τ hs).IsCanon τ.src τ.letter ↔ A.ChildTest I w τ.src τ.letter τ.tgt := by
  rw [childOf_eq_nodeOf hw hwx τ hs]
  exact isCanon_nodeOf_iff (reach_src hw hs) τ.δ

section Passing

variable {x' : A.Node I} {w : List α} (hw : A.Reach x'.state w) (hwx : Trace.mk I w = x'.trace)
  (τ : A.Trans) (hs : τ.src = x'.state) (ht : A.ChildTest I w τ.src τ.letter τ.tgt)

include hw hwx ht

lemma childOf_ne_root : childOf x' τ hs ≠ A.root I :=
  ((isCanon_childOf_iff hw hwx τ hs).2 ht).1.ne_root

/-- If the child test succeeds, the parent of `childOf x' τ` is `x'`. -/
lemma par_childOf : (childOf x' τ hs).par = x' := by
  have hcan := (isCanon_childOf_iff hw hwx τ hs).2 ht
  have h1 : (childOf x' τ hs).par = nodeOf I (reach_src hw hs) :=
    hcan.par_eq (reach_src hw hs) (childOf_trace_eq hwx τ hs).symm
  rw [h1]
  exact Node.ext hs hwx

/-- If the child test succeeds, `childOf x' τ` is a child of `x'`. -/
lemma isChild_childOf : (childOf x' τ hs).IsChild x' :=
  ⟨childOf_ne_root hw hwx τ hs ht, par_childOf hw hwx τ hs ht⟩

/-- If the child test succeeds, the canonical transition of `childOf x' τ` is `τ`. -/
lemma ctrans_childOf (hy : childOf x' τ hs ≠ A.root I) : (childOf x' τ hs).ctrans hy = τ := by
  have hcan := (isCanon_childOf_iff hw hwx τ hs).2 ht
  refine Subtype.ext ?_
  show ((childOf x' τ hs).par.state, ((childOf x' τ hs).canonTrans hy).2,
    (childOf x' τ hs).state) = τ.1
  rw [par_childOf hw hwx τ hs ht, hcan.canonTrans_eq hy, ← hs]
  rfl

end Passing

/-- The canonical transition does not depend on the proof that the node is not the root. -/
lemma ctrans_congr {x y : A.Node I} (h : x = y) (hx : x ≠ A.root I) (hy : y ≠ A.root I) :
    x.ctrans hx = y.ctrans hy := by
  subst h
  rfl

/-- The canonical transition of a child of `x'` leaves the state of `x'`. -/
lemma src_ctrans_of_par {x x' : A.Node I} (hne : x ≠ A.root I) (hpar : x.par = x') :
    (x.ctrans hne).src = x'.state := by
  rw [ctrans_src, hpar]

/-- The canonical transition of a child of `x'` passes the child test with every word
`w ∈ L(st x') ∩ t'`. -/
lemma childTest_ctrans_of_par {x x' : A.Node I} {w : List α} (hw : A.Reach x'.state w)
    (hwx : Trace.mk I w = x'.trace) (hne : x ≠ A.root I) (hpar : x.par = x') :
    A.ChildTest I w (x.ctrans hne).src (x.ctrans hne).letter (x.ctrans hne).tgt := by
  subst hpar
  have hww : I.TraceEq x.par.can w := Trace.mk_eq_mk.1 (x.par.mk_can.trans hwx.symm)
  exact (childTest_congr hww _ _ _).1 (x.childTest_ctrans hne)

/-- A child of `x'` is `childOf x' τ` for its canonical transition `τ`. -/
lemma childOf_ctrans {x x' : A.Node I} (hne : x ≠ A.root I) (hpar : x.par = x')
    (hs : (x.ctrans hne).src = x'.state) : childOf x' (x.ctrans hne) hs = x := by
  subst hpar
  exact Node.ext rfl (x.par_trace_mul hne)

/-- **Lemma `lem:child`**, the iff, for the node `childOf x' τ = (q, t' · [a])`: it has parent
`x'` and canonical transition `τ` iff the child test succeeds for `(w, τ)`. -/
theorem child_test_childOf {x' : A.Node I} {w : List α} (hw : A.Reach x'.state w)
    (hwx : Trace.mk I w = x'.trace) (τ : A.Trans) (hs : τ.src = x'.state) :
    ((childOf x' τ hs).par = x' ∧
        ∃ hy : childOf x' τ hs ≠ A.root I, (childOf x' τ hs).ctrans hy = τ) ↔
      A.ChildTest I w τ.src τ.letter τ.tgt := by
  constructor
  · rintro ⟨-, hy, hc⟩
    refine (isCanon_childOf_iff hw hwx τ hs).1 ?_
    have h1 : (childOf x' τ hs).par.state = τ.src := congrArg Trans.src hc
    have h2 : ((childOf x' τ hs).canonTrans hy).2 = τ.letter := congrArg Trans.letter hc
    have hcan := (childOf x' τ hs).isCanon_canonTrans hy
    rw [← (childOf x' τ hs).par_state hy, h1, h2] at hcan
    exact hcan
  · intro ht
    exact ⟨par_childOf hw hwx τ hs ht, childOf_ne_root hw hwx τ hs ht,
      ctrans_childOf hw hwx τ hs ht _⟩

/-- **Lemma `lem:child`, last sentence (uniqueness).**  Let `w ∈ L(st x') ∩ t'`.  Every child
`x` of `x'` is the node `(q, [w a])` for exactly one transition `τ = (st x', a, q)` that passes
the child test. -/
theorem existsUnique_trans_of_isChild {x' x : A.Node I} {w : List α}
    (hw : A.Reach x'.state w) (hwx : Trace.mk I w = x'.trace) (hx : x.IsChild x') :
    ∃! τ : A.Trans, τ.src = x'.state ∧ A.ChildTest I w τ.src τ.letter τ.tgt ∧
      x.state = τ.tgt ∧ x.trace = Trace.mk I (w ++ [τ.letter]) := by
  obtain ⟨hne, hpar⟩ := hx
  have hs0 := src_ctrans_of_par hne hpar
  refine ⟨x.ctrans hne, ⟨hs0, childTest_ctrans_of_par hw hwx hne hpar, rfl, ?_⟩, ?_⟩
  · have h := childOf_trace_eq hwx (x.ctrans hne) hs0
    rw [childOf_ctrans hne hpar hs0] at h
    exact h
  · rintro τ ⟨hs, ht, hst, htr⟩
    have hxe : x = childOf x' τ hs := Node.ext hst (htr.trans (childOf_trace_eq hwx τ hs).symm)
    have hy := childOf_ne_root hw hwx τ hs ht
    exact (ctrans_childOf hw hwx τ hs ht hy).symm.trans (ctrans_congr hxe.symm hy hne)

/-- **Lemma `lem:child`, last sentence (characterization of the children).**  Let
`w ∈ L(st x') ∩ t'`.  The children of `x'` are exactly the nodes `(q, [w a])` for the
transitions `τ = (st x', a, q)` that pass the child test. -/
theorem isChild_iff {x' x : A.Node I} {w : List α} (hw : A.Reach x'.state w)
    (hwx : Trace.mk I w = x'.trace) :
    x.IsChild x' ↔ ∃ τ : A.Trans, τ.src = x'.state ∧ A.ChildTest I w τ.src τ.letter τ.tgt ∧
      x.state = τ.tgt ∧ x.trace = Trace.mk I (w ++ [τ.letter]) := by
  constructor
  · intro hx
    exact (existsUnique_trans_of_isChild hw hwx hx).exists
  · rintro ⟨τ, hs, ht, hst, htr⟩
    have hxe : x = childOf x' τ hs := Node.ext hst (htr.trans (childOf_trace_eq hwx τ hs).symm)
    rw [hxe]
    exact isChild_childOf hw hwx τ hs ht

/-- **The bijection of Lemma `lem:child`.**  For `w ∈ L(st x') ∩ t'`: the transitions leaving
the state of `x'` that pass the child test with `w` correspond bijectively to the children of
`x'`, by `τ ↦ (τ.tgt, [w · τ.letter])`; the inverse sends a child to its canonical
transition. -/
def childEquiv (x' : A.Node I) {w : List α} (hw : A.Reach x'.state w)
    (hwx : Trace.mk I w = x'.trace) :
    {τ : A.Trans // τ.src = x'.state ∧ A.ChildTest I w τ.src τ.letter τ.tgt} ≃
      {x : A.Node I // x.IsChild x'} where
  toFun τ := ⟨childOf x' τ.1 τ.2.1, isChild_childOf hw hwx τ.1 τ.2.1 τ.2.2⟩
  invFun x := ⟨x.1.ctrans x.2.1, src_ctrans_of_par x.2.1 x.2.2,
    childTest_ctrans_of_par hw hwx x.2.1 x.2.2⟩
  left_inv τ := Subtype.ext (ctrans_childOf hw hwx τ.1 τ.2.1 τ.2.2 _)
  right_inv x := Subtype.ext (childOf_ctrans x.2.1 x.2.2 (src_ctrans_of_par x.2.1 x.2.2))

@[simp] lemma childEquiv_apply (x' : A.Node I) {w : List α} (hw : A.Reach x'.state w)
    (hwx : Trace.mk I w = x'.trace)
    (τ : {τ : A.Trans // τ.src = x'.state ∧ A.ChildTest I w τ.src τ.letter τ.tgt}) :
    (childEquiv x' hw hwx τ).1 = childOf x' τ.1 τ.2.1 := rfl

@[simp] lemma childEquiv_symm_apply (x' : A.Node I) {w : List α} (hw : A.Reach x'.state w)
    (hwx : Trace.mk I w = x'.trace) (x : {x : A.Node I // x.IsChild x'}) :
    ((childEquiv x' hw hwx).symm x).1 = x.1.ctrans x.2.1 := rfl

/-- The node that the bijection assigns to `τ` has state `τ.tgt` and trace `[w · τ.letter]`. -/
lemma childEquiv_apply_state_trace (x' : A.Node I) {w : List α} (hw : A.Reach x'.state w)
    (hwx : Trace.mk I w = x'.trace)
    (τ : {τ : A.Trans // τ.src = x'.state ∧ A.ChildTest I w τ.src τ.letter τ.tgt}) :
    (childEquiv x' hw hwx τ).1.state = τ.1.tgt ∧
      (childEquiv x' hw hwx τ).1.trace = Trace.mk I (w ++ [τ.1.letter]) :=
  ⟨rfl, childOf_trace_eq hwx τ.1 τ.2.1⟩

/-- The bijection for the canonical word of `x'`: the transitions leaving the state of `x'` that
pass `ChildTest I x'.can` correspond bijectively to the children of `x'`.  These are the pairs
`(τ, can x')` that the generation procedure tests for the word `can x'` of the sample set. -/
def childEquivCan (x' : A.Node I) :
    {τ : A.Trans // τ.src = x'.state ∧ A.ChildTest I x'.can τ.src τ.letter τ.tgt} ≃
      {x : A.Node I // x.IsChild x'} :=
  childEquiv x' x'.reach_can x'.mk_can

/-- The number of children of `x'` is the number of transitions leaving the state of `x'` that
pass the child test. -/
theorem card_children (x' : A.Node I) {w : List α} (hw : A.Reach x'.state w)
    (hwx : Trace.mk I w = x'.trace) :
    Nat.card {x : A.Node I // x.IsChild x'} =
      Nat.card {τ : A.Trans // τ.src = x'.state ∧ A.ChildTest I w τ.src τ.letter τ.tgt} :=
  (Nat.card_congr (childEquiv x' hw hwx)).symm

end Node

end LNFA

end CountingToSampling

/-! ## Axiom audit -/

section AxiomAudit

open CountingToSampling

#print axioms LNFA.childTest_congr
#print axioms LNFA.Node.child_test_childOf
#print axioms LNFA.Node.existsUnique_trans_of_isChild
#print axioms LNFA.Node.isChild_iff
#print axioms LNFA.Node.childEquiv
#print axioms LNFA.Node.childEquivCan
#print axioms LNFA.Node.card_children

end AxiomAudit
