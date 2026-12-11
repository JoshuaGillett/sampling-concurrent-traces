import CountingToSampling.TightWidth

/-!
# The case `ω = 1` of the tightness construction: the complete binary tree

Structural facts about the canonical tree `tree 1 n` of `aut 1 n` (two dependent letters, one
state per level, all transitions, exact weights), needed for Proposition 7.2 (`prop:binary`).
By `canonTree_eq_tree`, `tree 1 n` is `(aut 1 n).canonTree (ind 1) (fun q => (C q : ℝ)) _ _`.

## What is proved

* `binary_w`: `w x = 2 ^ depth x`, and `binary_ρ`: `ρ x = 1/2` for every node `x ≠ root`.
* `binary_children`: every node `x` at a level `< n` has exactly two children,
  `(univ.filter fun c => c.par = x ∧ c ≠ root).card = 2` (for any decidability instance);
  `binary_children'` is the same statement written with `(tree 1 n).par` and `(tree 1 n).root`.
  The children are `child x hx b`, `b : Bool` (`par_child`, `eq_child_of_par`,
  `child_injective`).
* `binary_card_nodesAt`: the last state has `2 ^ n` nodes.
* For every `ω ≥ 1` (in `TightWidth.lean`): `mem_nodesAt_last_iff`, `nodesAt_last_eq` (the nodes
  at the last state are exactly the nodes of depth `n`) and `tree_depth_le` (every node has
  depth at most `n`).

Proposition 7.2 itself is proved in `Binary.lean` (abstract tree) and
`TightBinaryMoments.lean` (this automaton).

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open scoped BigOperators

noncomputable section

namespace CountingToSampling

namespace Tight

variable {n : ℕ}

lemma cnt_one (i : ℕ) : cnt 1 i = 2 ^ i := by simp [cnt]

/-- In the binary tree the weight of a node is `2 ^ depth`. -/
theorem binary_w (x : (aut 1 n).Node (ind 1)) : (tree 1 n).w x = 2 ^ x.state.val := by
  rw [tree_w, cnt_one]
  push_cast
  rfl

/-- In the binary tree every retention probability is `1/2`. -/
theorem binary_ρ (x : (aut 1 n).Node (ind 1)) (hx : x ≠ (aut 1 n).root (ind 1)) :
    (tree 1 n).ρ x = 1 / 2 := by
  obtain ⟨i, hi⟩ : ∃ i, x.state.val = i + 1 := by
    have h0 : x.state.val ≠ 0 := fun h => hx (LNFA.Node.eq_root_of_level h)
    exact ⟨x.state.val - 1, by omega⟩
  rw [WTree.ρ, tree_w_par hi, tree_w, hi, cnt_one, cnt_one]
  push_cast
  rw [pow_succ]
  field_simp

theorem binary_card_nodesAt :
    ((aut 1 n).nodesAt (ind 1) (Fin.last n)).card = 2 ^ n := by
  rw [card_nodesAt_last, cnt_one]

/-! ## Children -/

/-- The child of `x` obtained by appending the letter `(0, b)`. -/
def child (x : (aut 1 n).Node (ind 1)) (hx : x.state.val < n) (b : Bool) :
    (aut 1 n).Node (ind 1) :=
  node ⟨x.state.val + 1, by omega⟩ (x.trace * Trace.mk (ind 1) [((0 : Fin 1), b)])
    (by rw [Trace.length_mul, ← state_val_eq]; rfl)

lemma child_state_val (x : (aut 1 n).Node (ind 1)) (hx : x.state.val < n) (b : Bool) :
    (child x hx b).state.val = x.state.val + 1 := rfl

lemma child_trace (x : (aut 1 n).Node (ind 1)) (hx : x.state.val < n) (b : Bool) :
    (child x hx b).trace = x.trace * Trace.mk (ind 1) [((0 : Fin 1), b)] := rfl

/-- The trace of a non-root node is the trace of its parent times one letter. -/
lemma trace_eq_par_mul (c : (aut 1 n).Node (ind 1)) (hc : c ≠ (aut 1 n).root (ind 1)) :
    c.trace = c.par.trace * Trace.mk (ind 1) [((0 : Fin 1), (c.canonTrans hc).2.2)] := by
  have h := c.par_trace_mul hc
  have ha : (c.canonTrans hc).2 = ((0 : Fin 1), (c.canonTrans hc).2.2) :=
    Prod.ext (Subsingleton.elim _ _) rfl
  rw [← ha]
  exact h.symm

lemma mul_letter_inj {s t : Trace (ind 1)} {b b' : Bool}
    (h : s * Trace.mk (ind 1) [((0 : Fin 1), b)] = t * Trace.mk (ind 1) [((0 : Fin 1), b')]) :
    s = t ∧ b = b' := by
  have h0 := congrArg (fun r => tproj r 0) h
  simp only [tproj_mul, tproj_mk, proj_singleton, ↓reduceIte] at h0
  obtain ⟨-, h2⟩ := List.append_inj' h0 rfl
  have hb : b = b' := by simpa using h2
  subst hb
  exact ⟨mul_right_cancel h, rfl⟩

lemma child_ne_root (x : (aut 1 n).Node (ind 1)) (hx : x.state.val < n) (b : Bool) :
    child x hx b ≠ (aut 1 n).root (ind 1) :=
  ne_root_of_state_val (child_state_val x hx b)

/-- The parent of `child x hx b` is `x`. -/
lemma par_child (x : (aut 1 n).Node (ind 1)) (hx : x.state.val < n) (b : Bool) :
    (child x hx b).par = x := by
  have h := trace_eq_par_mul (child x hx b) (child_ne_root x hx b)
  rw [child_trace] at h
  obtain ⟨h1, -⟩ := mul_letter_inj h
  exact LNFA.Node.ext (Fin.ext (par_state_val (child_state_val x hx b))) h1.symm

lemma child_injective (x : (aut 1 n).Node (ind 1)) (hx : x.state.val < n) :
    Function.Injective (child x hx) := by
  intro b b' h
  have h1 := congrArg LNFA.Node.trace h
  rw [child_trace, child_trace] at h1
  exact (mul_letter_inj h1).2

/-- Every non-root node with parent `x` is one of the two children of `x`. -/
lemma eq_child_of_par {c x : (aut 1 n).Node (ind 1)} (hx : x.state.val < n) (hpar : c.par = x)
    (hc : c ≠ (aut 1 n).root (ind 1)) : ∃ b, child x hx b = c := by
  subst hpar
  refine ⟨(c.canonTrans hc).2.2, LNFA.Node.ext (Fin.ext ?_) ?_⟩
  · rw [child_state_val]
    exact (c.level_par hc).symm
  · rw [child_trace]
    exact (trace_eq_par_mul c hc).symm

/-- **Two children.**  In the binary tree, every node at a level `< n` has exactly two
children. -/
theorem binary_children (x : (aut 1 n).Node (ind 1)) (hx : x.state.val < n)
    [DecidablePred fun c : (aut 1 n).Node (ind 1) => c.par = x ∧ c ≠ (aut 1 n).root (ind 1)] :
    (Finset.univ.filter fun c : (aut 1 n).Node (ind 1) =>
      c.par = x ∧ c ≠ (aut 1 n).root (ind 1)).card = 2 := by
  classical
  have himg : (Finset.univ.image (child x hx)).card = 2 := by
    rw [Finset.card_image_of_injective _ (child_injective x hx), Finset.card_univ,
      Fintype.card_bool]
  rw [← himg]
  congr 1
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨hpar, hc⟩
    exact eq_child_of_par hx hpar hc
  · rintro ⟨b, rfl⟩
    exact ⟨par_child x hx b, child_ne_root x hx b⟩

/-- `binary_children`, written with the parent map and the root of `tree 1 n`, and with the
hypothesis on the depth. -/
theorem binary_children' (x : (aut 1 n).Node (ind 1)) (hx : (tree 1 n).depth x < n)
    [inst : DecidablePred fun c : (aut 1 n).Node (ind 1) =>
      (tree 1 n).par c = x ∧ c ≠ (tree 1 n).root] :
    (Finset.univ.filter fun c : (aut 1 n).Node (ind 1) =>
      (tree 1 n).par c = x ∧ c ≠ (tree 1 n).root).card = 2 :=
  @binary_children n x hx inst

end Tight

end CountingToSampling

/-! ## Axiom audit -/

section AxiomAudit

open CountingToSampling

#print axioms Tight.binary_w
#print axioms Tight.binary_ρ
#print axioms Tight.binary_card_nodesAt
#print axioms Tight.par_child
#print axioms Tight.binary_children
#print axioms Tight.binary_children'

end AxiomAudit
