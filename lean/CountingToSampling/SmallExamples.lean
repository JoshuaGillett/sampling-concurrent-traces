import CountingToSampling.RunningExample

/-!
# Two small witnesses for remarks of Section "Canonical trees and frozen weights"

## 1. "Canonical words … depend on the state" (`SmallExamples.StateDep`)

The canonical word `can (t, q)` is defined on nodes, i.e. on pairs of a trace and a state.  The
witness: letters `a = false`, `b = true`, independent (the relation `RunningExample.I`); states
`0` (level 0), `1` (level 1) and `2`, `3` (both at level 2); transitions `0 → 1`, `1 → 2`,
`1 → 3` with both letters.  Among the transitions into the state `2` the letter `a` is ordered
first, among those into the state `3` the letter `b` is ordered first.  Both states of level 2
are reached by `ab` and by `ba`, so `([ab], 2)` and `([ab], 3)` are nodes with the same trace.

* `StateDep.can_n2`: `can ([ab], 2) = ba`; `StateDep.can_n3`: `can ([ab], 3) = ab`.
* `StateDep.can_depends_on_state`: the two nodes have the same trace, states of the same level,
  different states and different canonical words.
* `StateDep.exists_same_trace_ne_can`: the existential form.

## 2. "Approximate counts may fail monotonicity" (`SmallExamples.NonMono`, `SmallExamples.NonMonoHalf`)

Valid weights must satisfy `h(q') ≤ h(q)` along every transition (Definition `def:weights`).
Exact counts do (`LNFA.C_mono`); `ε`-accurate weights with `h(q_I) = 1` need not.

* `NonMono`: one letter, states `0 → 1 → 2`, so `C ≡ 1` (`NonMono.C_eq_one`).  For every
  `0 < ε < 1` the weights `h = (1, 1 + ε, 1 - ε)` are positive, have `h(q_I) = 1`, are
  `(1 ± ε)`-accurate at every state, and `h(1) > h(2)` although `(1, ·, 2)` is a transition:
  `NonMono.accurate_not_monotone`, `NonMono.not_valid`;
  `NonMono.exists_accurate_not_monotone` is the existential form with `ε = 1/10`.
* `NonMonoHalf`: on the running example (`C = 1, 2, 3`) with `ε = 1/2`, the accuracy used by the
  sampler, the weights `h = (1, 3, 2)` are `(1 ± 1/2)`-accurate with `h(q_0) = 1` and
  `h(q_1) > h(q_2)`: `NonMonoHalf.accurate_not_monotone`.

## Deviations from the paper

None; the paper states both remarks without an example.

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

noncomputable section

namespace CountingToSampling

namespace SmallExamples

/-! ## 1. Canonical words depend on the state -/

namespace StateDep

open RunningExample (I mk_ba)

/-- The rank of the letter `x` among the transitions into `q`: into the state `3` the letter
`b = true` comes first, into every other state the letter `a = false` comes first. -/
def bit (x : Bool) (q : Fin 4) : ℕ := if x = decide (q.val = 3) then 0 else 1

lemma bit_le (x : Bool) (q : Fin 4) : bit x q ≤ 1 := by
  unfold bit
  split_ifs <;> omega

lemma bit_inj {x x' : Bool} {q : Fin 4} (h : bit x q = bit x' q) : x = x' := by
  unfold bit at h
  by_cases h1 : x = decide (q.val = 3)
  · by_cases h2 : x' = decide (q.val = 3)
    · rw [h1, h2]
    · rw [ite_eq_left h1, ite_eq_right h2] at h
      exact absurd h (by norm_num)
  · by_cases h2 : x' = decide (q.val = 3)
    · rw [ite_eq_right h1, ite_eq_left h2] at h
      exact absurd h (by norm_num)
    · revert h1 h2
      cases x <;> cases x' <;> cases decide (q.val = 3) <;> simp

lemma bit_false_two : bit false 2 = 0 := by decide

lemma bit_true_three : bit true 3 = 0 := by decide

/-- The rank of a transition `(p, x, q)`. -/
def rank (t : Fin 4 × Bool × Fin 4) : ℕ := (t.1.val * 4 + t.2.2.val) * 2 + bit t.2.1 t.2.2

lemma rank_injective : Function.Injective rank := by
  rintro ⟨p, x, q⟩ ⟨p', x', q'⟩ h
  have hq := q.isLt
  have hq' := q'.isLt
  have h1 := bit_le x q
  have h2 := bit_le x' q'
  have h' : (p.val * 4 + q.val) * 2 + bit x q = (p'.val * 4 + q'.val) * 2 + bit x' q' := h
  have h3 : p.val = p'.val := by omega
  have h4 : q.val = q'.val := by omega
  have hpp : p = p' := Fin.ext h3
  have hqq : q = q' := Fin.ext h4
  subst hpp hqq
  have hx : x = x' := bit_inj (q := q) (by omega)
  rw [hx]

/-- A transition whose letter has rank `0` into its target is the least one with that source and
target. -/
lemma rank_le (p : Fin 4) (a a' : Bool) (q : Fin 4) (h : bit a q = 0) :
    rank (p, a, q) ≤ rank (p, a', q) := by
  show (p.val * 4 + q.val) * 2 + bit a q ≤ (p.val * 4 + q.val) * 2 + bit a' q
  rw [h]
  exact Nat.le_add_right _ _

/-- The automaton: state `0` at level 0, state `1` at level 1, states `2` and `3` at level 2;
both letters on `0 → 1`, `1 → 2` and `1 → 3`. -/
def A : LNFA Bool (Fin 4) where
  init := 0
  level q := min q.val 2
  δ p _ q := (p.val = 0 ∧ q.val = 1) ∨ (p.val = 1 ∧ 2 ≤ q.val)
  level_init := rfl
  level_δ := by
    intro p a q h
    show min q.val 2 = min p.val 2 + 1
    rcases h with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;> omega
  ord := rank
  ord_inj := rank_injective

lemma reach1 (x : Bool) : A.Reach 1 [x] :=
  LNFA.Reach.snoc LNFA.Reach.nil (Or.inl ⟨rfl, rfl⟩)

lemma reach2 (x y : Bool) (q : Fin 4) (hq : 2 ≤ q.val) : A.Reach q [x, y] :=
  LNFA.Reach.snoc (reach1 x) (Or.inr ⟨rfl, hq⟩)

/-- The node `([a], 1)`. -/
def ya : A.Node I := LNFA.nodeOf I (reach1 false)

/-- The node `([b], 1)`. -/
def yb : A.Node I := LNFA.nodeOf I (reach1 true)

/-- The node `([ab], 2)`. -/
def n2 : A.Node I := LNFA.nodeOf I (reach2 false true 2 le_rfl)

/-- The node `([ab], 3)`. -/
def n3 : A.Node I := LNFA.nodeOf I (reach2 false true 3 (by decide))

lemma cand_src_of_one {x : A.Node I} {p : Fin 4} {a : Bool} (hc : x.Cand p a)
    (hx : x.state.val = 1) : p = 0 := by
  have hδ : (p.val = 0 ∧ x.state.val = 1) ∨ (p.val = 1 ∧ 2 ≤ x.state.val) := hc.1
  rcases hδ with ⟨h1, -⟩ | ⟨-, h1⟩
  · exact Fin.ext h1
  · omega

lemma cand_src_of_two_le {x : A.Node I} {p : Fin 4} {a : Bool} (hc : x.Cand p a)
    (hx : 2 ≤ x.state.val) : p = 1 := by
  have hδ : (p.val = 0 ∧ x.state.val = 1) ∨ (p.val = 1 ∧ 2 ≤ x.state.val) := hc.1
  rcases hδ with ⟨-, h1⟩ | ⟨h1, -⟩
  · omega
  · exact Fin.ext h1

/-- The letter of a candidate occurs in every representative of the trace. -/
lemma cand_mem {x : A.Node I} {p : Fin 4} {a : Bool} (hc : x.Cand p a) {u : List Bool}
    (hu : x.trace = Trace.mk I u) : a ∈ u := by
  obtain ⟨-, w, -, hw⟩ := hc
  rw [hu] at hw
  exact (Trace.mk_eq_mk.1 hw).perm.subset (by simp)

lemma isCanon_ya : ya.IsCanon 0 false := by
  refine ⟨⟨Or.inl ⟨rfl, rfl⟩, [], LNFA.Reach.nil, rfl⟩, fun p' a' hc' => ?_⟩
  have hp : p' = 0 := cand_src_of_one hc' rfl
  have ha : a' = false := by
    have hm := cand_mem hc' (u := [false]) rfl
    simpa using hm
  subst hp ha
  exact le_rfl

lemma isCanon_yb : yb.IsCanon 0 true := by
  refine ⟨⟨Or.inl ⟨rfl, rfl⟩, [], LNFA.Reach.nil, rfl⟩, fun p' a' hc' => ?_⟩
  have hp : p' = 0 := cand_src_of_one hc' rfl
  have ha : a' = true := by
    have hm := cand_mem hc' (u := [true]) rfl
    simpa using hm
  subst hp ha
  exact le_rfl

/-- Into the state `2` the letter `a` is ordered first: the canonical transition of `([ab], 2)`
has the letter `a`. -/
lemma isCanon_n2 : n2.IsCanon 1 false := by
  refine ⟨⟨Or.inr ⟨rfl, le_rfl⟩, [true], reach1 true, mk_ba⟩, fun p' a' hc' => ?_⟩
  have hp : p' = 1 := cand_src_of_two_le hc' le_rfl
  subst hp
  exact rank_le 1 false a' 2 bit_false_two

/-- Into the state `3` the letter `b` is ordered first: the canonical transition of `([ab], 3)`
has the letter `b`. -/
lemma isCanon_n3 : n3.IsCanon 1 true := by
  refine ⟨⟨Or.inr ⟨rfl, by decide⟩, [false], reach1 false, rfl⟩, fun p' a' hc' => ?_⟩
  have hp : p' = 1 := cand_src_of_two_le hc' (by decide)
  subst hp
  exact rank_le 1 true a' 3 bit_true_three

lemma can_of_isCanon {x : A.Node I} {p : Fin 4} {a : Bool} (hc : x.IsCanon p a) :
    x.can = x.par.can ++ [a] := by
  rw [x.can_of_ne_root hc.1.ne_root, hc.canonTrans_eq]

lemma par_ya : ya.par = A.root I := isCanon_ya.par_eq LNFA.Reach.nil rfl

lemma par_yb : yb.par = A.root I := isCanon_yb.par_eq LNFA.Reach.nil rfl

/-- The parent of `([ab], 2)` is `([b], 1)`. -/
lemma par_n2 : n2.par = yb := isCanon_n2.par_eq (reach1 true) mk_ba

/-- The parent of `([ab], 3)` is `([a], 1)`. -/
lemma par_n3 : n3.par = ya := isCanon_n3.par_eq (reach1 false) rfl

theorem can_ya : ya.can = [false] := by
  rw [can_of_isCanon isCanon_ya, par_ya, LNFA.Node.can_root]
  rfl

theorem can_yb : yb.can = [true] := by
  rw [can_of_isCanon isCanon_yb, par_yb, LNFA.Node.can_root]
  rfl

/-- The canonical word of `([ab], 2)` is `ba`. -/
theorem can_n2 : n2.can = [true, false] := by
  rw [can_of_isCanon isCanon_n2, par_n2, can_yb]
  rfl

/-- The canonical word of `([ab], 3)` is `ab`. -/
theorem can_n3 : n3.can = [false, true] := by
  rw [can_of_isCanon isCanon_n3, par_n3, can_ya]
  rfl

/-- **Canonical words depend on the state**: the nodes `([ab], 2)` and `([ab], 3)` have the same
trace and states of the same level, but different states, and their canonical words `ba` and
`ab` differ. -/
theorem can_depends_on_state :
    n2.trace = n3.trace ∧ A.level n2.state = A.level n3.state ∧ n2.state ≠ n3.state ∧
      n2.can ≠ n3.can := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · show (2 : Fin 4) ≠ 3
    decide
  · rw [can_n2, can_n3]
    decide

/-- There are a layered automaton, an independence relation and two nodes with the same trace
whose canonical words differ. -/
theorem exists_same_trace_ne_can :
    ∃ (A : LNFA Bool (Fin 4)) (I : Indep Bool) (x y : A.Node I),
      x.trace = y.trace ∧ x.state ≠ y.state ∧ x.can ≠ y.can :=
  ⟨A, I, n2, n3, can_depends_on_state.1, can_depends_on_state.2.2.1, can_depends_on_state.2.2.2⟩

end StateDep

/-! ## 2. Accurate weights that are not monotone -/

namespace NonMono

/-- One letter, no independence. -/
def I : Indep Unit where
  rel _ _ := False
  symm h := h
  irrefl _ h := h

/-- The chain `0 → 1 → 2` with one letter. -/
def A : LNFA Unit (Fin 3) where
  init := 0
  level q := q.val
  δ p _ q := q.val = p.val + 1
  level_init := rfl
  level_δ h := h
  ord t := t.1.val * 3 + t.2.2.val
  ord_inj := by
    rintro ⟨p, x, q⟩ ⟨p', x', q'⟩ h
    have hq := q.isLt
    have hq' := q'.isLt
    have h' : p.val * 3 + q.val = p'.val * 3 + q'.val := h
    have h3 : p.val = p'.val := by omega
    have h4 : q.val = q'.val := by omega
    rw [Fin.ext h3, Fin.ext h4]

/-- A word reaches the state `i` iff its length is `i`. -/
lemma reach_iff {q : Fin 3} {w : List Unit} : A.Reach q w ↔ w.length = q.val := by
  constructor
  · exact fun h => h.length_eq
  · intro h
    induction w using List.reverseRecOn generalizing q with
    | nil =>
      have hq : q = 0 := Fin.ext h.symm
      rw [hq]
      exact LNFA.Reach.nil
    | append_singleton w x ih =>
      rw [List.length_append, List.length_singleton] at h
      have hq : q.val - 1 < 3 := by omega
      have hp : A.Reach ⟨q.val - 1, hq⟩ w := ih (by show w.length = q.val - 1; omega)
      exact LNFA.Reach.snoc hp (by show q.val = q.val - 1 + 1; omega)

lemma traces_eq (q : Fin 3) : A.traces I q = {Trace.mk I (List.replicate q.val ())} := by
  ext t
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hlen : w.length = q.val := reach_iff.1 hw
    have hw' : w = List.replicate q.val () := List.eq_replicate_iff.2 ⟨hlen, fun _ _ => rfl⟩
    rw [hw']
  · intro ht
    rw [ht]
    exact ⟨_, reach_iff.2 List.length_replicate, rfl⟩

/-- Every state of the chain has exactly one trace. -/
theorem C_eq_one (q : Fin 3) : A.C I q = 1 := by
  unfold LNFA.C
  rw [traces_eq, Set.ncard_singleton]

/-- The weights `h = (1, 1 + ε, 1 - ε)`. -/
def h (ε : ℝ) (q : Fin 3) : ℝ := if q.val = 0 then 1 else if q.val = 1 then 1 + ε else 1 - ε

lemma h_of_zero (ε : ℝ) {q : Fin 3} (hq : q.val = 0) : h ε q = 1 := by
  unfold h
  rw [ite_eq_left hq]

lemma h_of_one (ε : ℝ) {q : Fin 3} (hq : q.val = 1) : h ε q = 1 + ε := by
  have h0 : ¬ q.val = 0 := by omega
  unfold h
  rw [ite_eq_right h0, ite_eq_left hq]

lemma h_of_two (ε : ℝ) {q : Fin 3} (hq : q.val = 2) : h ε q = 1 - ε := by
  have h0 : ¬ q.val = 0 := by omega
  have h1 : ¬ q.val = 1 := by omega
  unfold h
  rw [ite_eq_right h0, ite_eq_right h1]

lemma h_cases (ε : ℝ) (q : Fin 3) : h ε q = 1 ∨ h ε q = 1 + ε ∨ h ε q = 1 - ε := by
  have hq := q.isLt
  rcases (by omega : q.val = 0 ∨ q.val = 1 ∨ q.val = 2) with h0 | h0 | h0
  · exact Or.inl (h_of_zero ε h0)
  · exact Or.inr (Or.inl (h_of_one ε h0))
  · exact Or.inr (Or.inr (h_of_two ε h0))

/-- **Approximate counts may fail monotonicity.**  For `0 < ε < 1` the weights
`h = (1, 1 + ε, 1 - ε)` on the chain `0 → 1 → 2` satisfy `h(q_I) = 1`, are positive and
`(1 ± ε)`-accurate at every state, and decrease along the transition `(1, ·, 2)`. -/
theorem accurate_not_monotone (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    h ε A.init = 1 ∧ (∀ q, 0 < h ε q) ∧
      (∀ q, (1 - ε) * (A.C I q : ℝ) ≤ h ε q ∧ h ε q ≤ (1 + ε) * (A.C I q : ℝ)) ∧
      A.δ 1 () 2 ∧ h ε 2 < h ε 1 := by
  refine ⟨h_of_zero ε rfl, fun q => ?_, fun q => ?_, rfl, ?_⟩
  · rcases h_cases ε q with e | e | e <;> rw [e] <;> linarith
  · rw [C_eq_one, Nat.cast_one, mul_one, mul_one]
    rcases h_cases ε q with e | e | e <;> rw [e] <;> constructor <;> linarith
  · rw [h_of_two ε (q := 2) rfl, h_of_one ε (q := 1) rfl]
    linarith

/-- These accurate weights are not valid: they are not monotone along transitions. -/
theorem not_valid (ε : ℝ) (hε0 : 0 < ε) :
    ¬ ∀ p a q, A.δ p a q → h ε p ≤ h ε q := by
  intro hm
  have h12 := hm 1 () 2 rfl
  rw [h_of_two ε (q := 2) rfl, h_of_one ε (q := 1) rfl] at h12
  linarith

/-- There are a layered automaton and weights with `h(q_I) = 1` that are `(1 ± 1/10)`-accurate
at every state and not monotone along a transition. -/
theorem exists_accurate_not_monotone :
    ∃ (A : LNFA Unit (Fin 3)) (I : Indep Unit) (h : Fin 3 → ℝ), h A.init = 1 ∧ (∀ q, 0 < h q) ∧
      (∀ q, (1 - 1 / 10) * (A.C I q : ℝ) ≤ h q ∧ h q ≤ (1 + 1 / 10) * (A.C I q : ℝ)) ∧
      ∃ p a q, A.δ p a q ∧ h q < h p := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := accurate_not_monotone (1 / 10) (by norm_num) (by norm_num)
  exact ⟨A, I, h (1 / 10), h1, h2, h3, 1, (), 2, h4, h5⟩

end NonMono

namespace NonMonoHalf

open RunningExample (A I C_eq)

/-- The weights `h = (1, 3, 2)` on the states of the running example. -/
def h (q : Fin 3) : ℝ := if q.val = 0 then 1 else if q.val = 1 then 3 else 2

lemma h_of_zero {q : Fin 3} (hq : q.val = 0) : h q = 1 := by
  unfold h
  rw [ite_eq_left hq]

lemma h_of_one {q : Fin 3} (hq : q.val = 1) : h q = 3 := by
  have h0 : ¬ q.val = 0 := by omega
  unfold h
  rw [ite_eq_right h0, ite_eq_left hq]

lemma h_of_two {q : Fin 3} (hq : q.val = 2) : h q = 2 := by
  have h0 : ¬ q.val = 0 := by omega
  have h1 : ¬ q.val = 1 := by omega
  unfold h
  rw [ite_eq_right h0, ite_eq_right h1]

/-- **Approximate counts may fail monotonicity, at the accuracy `ε = 1/2` of the sampler.**  On
the running example (`C = 1, 2, 3`) the weights `h = (1, 3, 2)` satisfy `h(q_0) = 1`, are
positive and `(1 ± 1/2)`-accurate at every state, and decrease along the transitions
`q_1 → q_2`. -/
theorem accurate_not_monotone :
    h A.init = 1 ∧ (∀ q, 0 < h q) ∧
      (∀ q, (1 - 1 / 2) * (A.C I q : ℝ) ≤ h q ∧ h q ≤ (1 + 1 / 2) * (A.C I q : ℝ)) ∧
      (∀ a, A.δ 1 a 2) ∧ h 2 < h 1 := by
  refine ⟨h_of_zero rfl, fun q => ?_, fun q => ?_, fun _ => rfl, ?_⟩
  · have hq := q.isLt
    rcases (by omega : q.val = 0 ∨ q.val = 1 ∨ q.val = 2) with h0 | h0 | h0
    · rw [h_of_zero h0]; norm_num
    · rw [h_of_one h0]; norm_num
    · rw [h_of_two h0]; norm_num
  · have hq := q.isLt
    rw [C_eq]
    rcases (by omega : q.val = 0 ∨ q.val = 1 ∨ q.val = 2) with h0 | h0 | h0
    · rw [h_of_zero h0, h0]; norm_num
    · rw [h_of_one h0, h0]; norm_num
    · rw [h_of_two h0, h0]; norm_num
  · rw [h_of_two (q := 2) rfl, h_of_one (q := 1) rfl]
    norm_num

end NonMonoHalf

end SmallExamples

end CountingToSampling

/-! ## Axiom audit -/

section AxiomAudit

open CountingToSampling

#print axioms SmallExamples.StateDep.can_n2
#print axioms SmallExamples.StateDep.can_n3
#print axioms SmallExamples.StateDep.can_depends_on_state
#print axioms SmallExamples.StateDep.exists_same_trace_ne_can
#print axioms SmallExamples.NonMono.C_eq_one
#print axioms SmallExamples.NonMono.accurate_not_monotone
#print axioms SmallExamples.NonMono.not_valid
#print axioms SmallExamples.NonMono.exists_accurate_not_monotone
#print axioms SmallExamples.NonMonoHalf.accurate_not_monotone

end AxiomAudit
