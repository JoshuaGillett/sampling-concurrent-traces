import CountingToSampling.EraseLast
import CountingToSampling.Oracle
import CountingToSampling.FreshCoins
import CountingToSampling.CorBOrders
import CountingToSampling.CostFurther
import CountingToSampling.ProdFormula
import CountingToSampling.Alg4RealK

/-!
# Paper forms of the foundations: traces, width, canonical tree, factorization numbers

This file closes the gaps between the statements of the paper (version 2) and the library for
Section 2, Section 3 up to the definition of closed sets and attachment points, Section 5 up to
"Tightness", Appendix A.1 to A.7, A.13, A.14, Remark B.1 and steps 1 to 3 of Algorithm 4.
Every theorem here is stated with the hypotheses and the conclusion of the paper and is proved
from the existing files; nothing is assumed.

## The width as a number (Section 2, "Traces")

The paper: "the width `ω` is the size of the largest set of pairwise independent letters".  The
library only has `Indep.WidthLE I ω` ("`ω` is an upper bound").

* `Indep.exactWidth I`: the width.  `Indep.isGreatest_exactWidth`: it is the largest size of a
  set of pairwise independent letters; `Indep.exactWidth_le_iff`: `I.WidthLE ω` holds iff
  `I.exactWidth ≤ ω`; `Indep.widthLE_exactWidth`; `Indep.one_le_exactWidth_iff`: `ω ≥ 1` iff
  the alphabet is not empty; `Indep.exactWidth_le_card`.

## Section 2

* `Indep.traceEq_smallest_equivalence`: trace equivalence is the smallest equivalence relation
  with `u ab v ∼ u ba v` for `(a, b) ∈ I`.
* `Indep.TraceEq.length_eq_and_count_eq`: equivalent words have the same length and the same
  number of occurrences of each letter.
* `LNFA.level_eq_zero_iff_of_reach`: `Q⁰ = {q_I}` among the reachable states.
* `LNFA.oracle_time_layered`: the arithmetic of "`O(ω M_A |w|^ω)` is `O(ω m n^(ω+1))` for the
  unrolled automaton", with `M_A = |Q|`.
* `Indep.traceEq_cancellation` (Lemma A.2 in one statement),
  `Indep.TraceEq.of_append_of_count_eq` (Lemma A.3 with Parikh vectors),
  `LNFA.mul_letter_mapsTo_injOn` (Lemma A.4: "adding a transition is an injection").

## Section 3 and Lemmas A.5, A.6

* `LNFA.Node.par_unique_spec`: the parent of Definition 3.1 is well defined (`t'` is unique).
* `LNFA.Node.iterate_par_level`: iterating `par` from a node of level `i` reaches the root after
  `i` steps (the nodes form a tree in which the depth of `x` is the level of `st(x)`).
* `LNFA.can_prefix_of_anc`: `can(x) = can(a) v` for an ancestor `a` of `x`, with `v` the label
  of a path from `st(a)` to `st(x)` (first step of the proof of Lemma 5.2);
  `LNFA.suffix_trace_of_anc`: a descendant is determined by its suffix trace, and every trace of
  the ancestor state can be put in front of it.
* `LNFA.below_δ_iff`: the restricted automaton `A_{<e}` is `A` without `e` and the `≺`-later
  transitions into the target of `e`; `LNFA.Node.child_iff_not_mem_below`: Lemma A.6 and the
  child test in one statement: `(t'·[s], q)` is a child of `x'` with canonical transition `e`
  iff the membership query `mem∼(A_{<e}, q, ws)` returns false.
* `WTree.ancClosed_iff_root_mem_and_par_mem`: the closed sets of the paper are the sets with
  `WTree.AncClosed`; `WTree.AncClosed.att_deepest_on_path`: the attachment point `att(x; U)` is
  the deepest node of `path(x)` that lies in `U`.
* `LNFA.exists_lnfa_of_total_order`: every total order `≺` on the transitions is the order of
  an injective rank `ord`, the form in which the library fixes `≺`.
* `LNFA.canonTree_retention_mem_Ioc`: `ρ(x) = h(st(par x)) / h(st x) ∈ (0, 1]`.

## Section 5, Appendix A.13 and A.14

* `LNFA.one_le_factNumber_of_reach`: "`K_{j,ℓ} ≥ 1`" for `0 ≤ j ≤ ℓ` in the setting of the
  paper (a reachable state of level at least `1` exists, so the alphabet is not empty);
  `Indep.factNumber_def_spec`: Definition 5.1 in one statement.
* `LNFA.card_mul_desc_le_level`: Lemma 5.2 with `j`, `ℓ` and `j ≤ ℓ` as in the paper;
  `LNFA.card_mul_desc_le_of_factNumber_le`: the same with any real upper bound `K`.
* `Indep.factNum_le_prod_count`, `Indep.factNum_le_omega_pow`, `Indep.factNum_le_width_real`:
  Proposition 5.3 (a), (b), (c) as inequalities for the number of factorizations; (c) is the
  real number `(ℓ/ω + 1)^(ω-1)`, not rounded.  `Indep.prop_fact_exactWidth`: the proposition as
  stated, with `ω` the width.
* `Indep.factNumber_le_width_real_of_le`, `Indep.factNumber_le_Kreal`: for `n ≥ 1` the bounds
  (b), (c) at `n`, and the constant `K = min(ω n^ω, (n/ω+1)^(ω-1))` of Algorithm 4, bound all
  `K_{j,ℓ}` with `0 ≤ j ≤ ℓ ≤ n`.  `LNFA.Alg4.Kreal_one`: for `ω = 1` this `K` is `1`.
* `LNFA.cor_B_half_real`: Corollary A.14 for `ε = 1/2` and a real `K`;
  `LNFA.cor_B_half_width_real`: its order `O(n^ω)` with the unrounded bound (c);
  `LNFA.cor_A14_validW`, `LNFA.cor_A14_half_validW`: the corollary as stated, with the
  predicates `ValidW` and `Accurate` for Definition 3.2 and a real `K`.
* `LNFA.factBoundR_of_factNumber_le`: an upper bound `K` on the `K_{j,ℓ}`, `0 ≤ j ≤ ℓ ≤ n`
  (Definition 5.1), satisfies the hypothesis on `K` of the theorems of the library.
* `LNFA.exactValidW_accurate`: exact counts are valid and `ε`-accurate.

## Remark B.1 and steps 1 to 3 of Algorithm 4

* `Indep.exactWidth_withMarker`: the width with the end marker is `max(1, ω)`, so it does not
  change when `ω ≥ 1` (`Indep.exactWidth_withMarker_of_nonempty`).
* `LNFA.isGreatest_withMarker_level`, `LNFA.isGreatest_finalAut_level`: the maximum level of
  the automaton with the end marker, and of the automaton of Algorithm 4, is `n = n₀ + 1`.
* `nfa_accepts_iff_final_reachable`: a word of length `n₀` is accepted iff a final state of
  level `n₀` of the unrolled automaton is reachable.
* `nfa_sample_uniform_tv_exactWidth`: the guarantee of Algorithm 4 when `ω` is computed as the
  width of a nonempty alphabet; `nfa_sample_uniform_tv_markerWidth`: the same for any finite
  alphabet with `ω` the width of the alphabet with the end marker.

## Deviations from the paper and hypotheses

* `Indep.exactWidth` is defined as a supremum in `ℕ`; the statements about it assume a finite
  alphabet, as the paper does.  In the statements with a parameter `ω` and the hypotheses
  `1 ≤ ω`, `I.WidthLE ω`, the number `ω` is any upper bound of the width; `ω = I.exactWidth`
  is allowed when the alphabet is not empty.
* "`K_{j,ℓ} ≥ 1`" is false over the empty alphabet for `ℓ ≥ 1` (there is no trace of length
  `ℓ`).  The statements here assume a nonempty alphabet, or derive it from a reachable state of
  level at least `1`, which exists in the setting of the paper (`n ≥ 1`).
* The paper assumes throughout that every state is reachable.  Here this is a hypothesis
  (`hreach`, or reachability of the state concerned) where it is needed.
* The hypothesis `0 ≤ j ≤ ℓ` of Lemma 5.2 and of Proposition 5.3 is kept in the statements that
  repeat the paper (`_hjℓ`, `_hj`) although the proofs do not use it.
* The membership oracle is the proposition `LNFA.Mem`; `oracle_time_layered` is the arithmetic
  of the cited time bound, not a statement about a machine.

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

namespace CountingToSampling

variable {α Q : Type*}

/-! ## Section 2: trace equivalence -/

namespace Indep

variable {I : Indep α}

/-- **Paper, Section 2, "Traces"**: trace equivalence is the smallest equivalence relation on
`Σ*` that satisfies `u ab v ∼ u ba v` for `(a, b) ∈ I` and `u, v ∈ Σ*`. -/
theorem traceEq_smallest_equivalence (I : Indep α) :
    Equivalence I.TraceEq ∧
      (∀ (u v : List α) (a b : α), I.rel a b →
        I.TraceEq (u ++ a :: b :: v) (u ++ b :: a :: v)) ∧
      ∀ r : List α → List α → Prop, Equivalence r →
        (∀ (u v : List α) (a b : α), I.rel a b → r (u ++ a :: b :: v) (u ++ b :: a :: v)) →
        ∀ x y, I.TraceEq x y → r x y := by
  refine ⟨⟨TraceEq.refl, TraceEq.symm, TraceEq.trans⟩,
    fun u v a b h => TraceEq.of_step (Step.swap u v h), ?_⟩
  intro r hr hstep x y hxy
  induction hxy with
  | rel x y h =>
    obtain ⟨u, v, hab⟩ := h
    exact hstep u v _ _ hab
  | refl x => exact hr.refl x
  | symm x y _ ih => exact hr.symm ih
  | trans x y z _ _ ih₁ ih₂ => exact hr.trans ih₁ ih₂

/-- **Paper, Section 2, "Traces"**: equivalent words are of the same length and have the same
frequency of occurrence of each letter (the same Parikh vector). -/
theorem TraceEq.length_eq_and_count_eq [DecidableEq α] {x y : List α} (h : I.TraceEq x y) :
    x.length = y.length ∧ ∀ c : α, x.count c = y.count c :=
  ⟨h.length_eq, fun c => h.perm.count_eq c⟩

/-- **Paper, Lemma A.2** (cancellation), in one statement: `us ∼ vs → u ∼ v`,
`su ∼ sv → u ∼ v`, and for every word `x`, `ux ∼ vx → u ∼ v` and `xu ∼ xv → u ∼ v`. -/
theorem traceEq_cancellation (I : Indep α) :
    (∀ (u v : List α) (s : α), I.TraceEq (u ++ [s]) (v ++ [s]) → I.TraceEq u v) ∧
      (∀ (u v : List α) (s : α), I.TraceEq (s :: u) (s :: v) → I.TraceEq u v) ∧
      (∀ u v x : List α, I.TraceEq (u ++ x) (v ++ x) → I.TraceEq u v) ∧
      ∀ u v x : List α, I.TraceEq (x ++ u) (x ++ v) → I.TraceEq u v :=
  ⟨fun _ _ _ h => h.append_singleton_cancel, fun _ _ _ h => h.cons_cancel,
    fun _ _ x h => TraceEq.append_right_cancel x h, fun _ _ x h => TraceEq.append_left_cancel x h⟩

/-- **Paper, Lemma A.3**: if `uv ∼ u'v'` and `u`, `u'` have the same Parikh vector, then
`u ∼ u'` and `v ∼ v'`. -/
theorem TraceEq.of_append_of_count_eq [DecidableEq α] {u v u' v' : List α}
    (h : I.TraceEq (u ++ v) (u' ++ v')) (hc : ∀ c : α, u.count c = u'.count c) :
    I.TraceEq u u' ∧ I.TraceEq v v' :=
  h.of_append_of_perm (List.perm_iff_count.2 hc)

/-! ## Section 2: the width -/

/-- **Paper, Section 2, "Traces"**: the width `ω`, the size of the largest set of pairwise
independent letters of the alphabet.  (For an infinite alphabet with arbitrarily large such
sets the value is `0`; the paper's alphabet is finite.) -/
def exactWidth (I : Indep α) : ℕ :=
  sSup {k : ℕ | ∃ s : Finset α, (∀ a ∈ s, ∀ b ∈ s, a ≠ b → I.rel a b) ∧ s.card = k}

lemma exactWidth_bddAbove [Finite α] (I : Indep α) :
    BddAbove {k : ℕ | ∃ s : Finset α, (∀ a ∈ s, ∀ b ∈ s, a ≠ b → I.rel a b) ∧ s.card = k} := by
  have : Fintype α := Fintype.ofFinite α
  refine ⟨Fintype.card α, ?_⟩
  rintro k ⟨s, -, rfl⟩
  exact Finset.card_le_univ s

/-- The width is the largest size of a set of pairwise independent letters (finite alphabet):
it is attained and it is an upper bound. -/
theorem isGreatest_exactWidth [Finite α] (I : Indep α) :
    IsGreatest {k : ℕ | ∃ s : Finset α, (∀ a ∈ s, ∀ b ∈ s, a ≠ b → I.rel a b) ∧ s.card = k}
      I.exactWidth := by
  have hne : {k : ℕ | ∃ s : Finset α,
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b → I.rel a b) ∧ s.card = k}.Nonempty :=
    ⟨0, ∅, fun a ha => absurd ha (Finset.notMem_empty a), Finset.card_empty⟩
  exact ⟨Nat.sSup_mem hne (exactWidth_bddAbove I),
    fun k hk => le_csSup (exactWidth_bddAbove I) hk⟩

/-- Some set of pairwise independent letters has exactly `ω` elements. -/
theorem exists_card_eq_exactWidth [Finite α] (I : Indep α) :
    ∃ s : Finset α, (∀ a ∈ s, ∀ b ∈ s, a ≠ b → I.rel a b) ∧ s.card = I.exactWidth :=
  (isGreatest_exactWidth I).1

/-- **The hypothesis `I.WidthLE ω` of the library says `width ≤ ω`**: the number `ω` of the
theorems of the library is any upper bound of the width of the paper. -/
theorem exactWidth_le_iff [Finite α] {ω : ℕ} : I.exactWidth ≤ ω ↔ I.WidthLE ω := by
  constructor
  · intro h s hs
    exact ((isGreatest_exactWidth I).2 ⟨s, hs, rfl⟩).trans h
  · intro h
    obtain ⟨s, hs, hcard⟩ := exists_card_eq_exactWidth I
    rw [← hcard]
    exact h s hs

/-- The width of the paper satisfies the hypothesis `WidthLE` of the library. -/
theorem widthLE_exactWidth [Finite α] (I : Indep α) : I.WidthLE I.exactWidth :=
  exactWidth_le_iff.1 le_rfl

/-- **Paper, Section 2, "`ω ≥ 1`"**: the width is at least `1` iff the alphabet is not empty. -/
theorem one_le_exactWidth_iff [Finite α] : 1 ≤ I.exactWidth ↔ Nonempty α := by
  constructor
  · intro h
    obtain ⟨s, -, hcard⟩ := exists_card_eq_exactWidth I
    have hpos : 0 < s.card := by rw [hcard]; exact h
    obtain ⟨a, -⟩ := Finset.card_pos.1 hpos
    exact ⟨a⟩
  · rintro ⟨a⟩
    refine (isGreatest_exactWidth I).2 ⟨{a}, fun x hx y hy hxy => ?_, Finset.card_singleton a⟩
    rw [Finset.mem_singleton] at hx hy
    exact absurd (hx.trans hy.symm) hxy

/-- For a nonempty finite alphabet the width is at least `1`. -/
theorem one_le_exactWidth [Finite α] [Nonempty α] (I : Indep α) : 1 ≤ I.exactWidth :=
  one_le_exactWidth_iff.2 inferInstance

/-- The width is at most the size of the alphabet. -/
theorem exactWidth_le_card [Finite α] (I : Indep α) : I.exactWidth ≤ Nat.card α := by
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨s, -, hcard⟩ := exists_card_eq_exactWidth I
  rw [← hcard, Nat.card_eq_fintype_card]
  exact Finset.card_le_univ s

end Indep

/-! ## Section 2: layered automata, the oracle, Lemma A.4 -/

namespace LNFA

variable {A : LNFA α Q} {I : Indep α}

/-- **Paper, Section 2, "`Q⁰ = {q_I}`"**: a reachable state has level `0` iff it is the initial
state. -/
theorem level_eq_zero_iff_of_reach {q : Q} (hq : ∃ w, A.Reach q w) :
    A.level q = 0 ↔ q = A.init := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := hq
    exact (hw.eq_init_of_level h).1
  · intro h
    rw [h]
    exact A.level_init

/-- **Paper, Section 2, "Membership oracle"**: the arithmetic of "for the unrolled automaton
this is `O(ω m n^(ω+1))`".  For a layered automaton with levels `0, …, n`, `n ≥ 1`, at most `m`
states per level, and a query word of length at most `n`, the cited bound `ω M_A |w|^ω` with
`M_A = |Q|` is at most `2 ω m n^(ω+1)`. -/
theorem oracle_time_layered [Finite Q] {n m ω : ℕ} (hn1 : 1 ≤ n) (hn : ∀ q, A.level q ≤ n)
    (hm : ∀ i, A.levelCard i ≤ m) {w : List α} (hw : w.length ≤ n) :
    ω * Nat.card Q * w.length ^ ω ≤ 2 * ω * m * n ^ (ω + 1) :=
  oracle_time_unrolled hn1 (card_states_le hn hm) hw

/-- **Paper, Lemma A.4, "adding a transition is an injection"**: for a transition `(q', s, q)`
the map `t ↦ t · [s]` sends `𝒯(q')` into `𝒯(q)` and is injective. -/
theorem mul_letter_mapsTo_injOn {p q : Q} {a : α} (hδ : A.δ p a q) :
    Set.MapsTo (fun t : Trace I => t * Trace.mk I [a]) (A.traces I p) (A.traces I q) ∧
      Set.InjOn (fun t : Trace I => t * Trace.mk I [a]) (A.traces I p) :=
  ⟨fun _ h => mul_letter_mem_traces hδ h, fun _ _ _ _ h => mul_right_cancel h⟩

end LNFA

/-! ## Section 3: the canonical tree (Definition 3.1, Lemmas A.5 and A.6) -/

namespace LNFA

variable {A : LNFA α Q} {I : Indep α}

namespace Node

/-- **Paper, Definition 3.1 and Lemma A.5, "the parent is well defined"**: for a non-root node
`x = (t, q)` with canonical transition `(q', s, q)`, the parent `par(x) = (t', q')` has
`t' ∈ 𝒯(q')` and `t' · [s] = t`, and `t'` is the unique trace with `t' · [s] = t`. -/
theorem par_unique_spec (x : A.Node I) (hx : x ≠ A.root I) :
    x.par.state = (x.canonTrans hx).1 ∧
      x.par.trace ∈ A.traces I (x.canonTrans hx).1 ∧
      x.par.trace * Trace.mk I [(x.canonTrans hx).2] = x.trace ∧
      ∀ t' : Trace I, t' * Trace.mk I [(x.canonTrans hx).2] = x.trace → t' = x.par.trace := by
  refine ⟨x.par_state hx, ?_, x.par_trace_mul hx, fun t' ht' => ?_⟩
  · have h := x.par.trace_mem
    rwa [x.par_state hx] at h
  · exact mul_right_cancel (ht'.trans (x.par_trace_mul hx).symm)

/-- **Paper, Lemma A.5, "the nodes form a tree rooted at `([λ], q_I)` in which the depth of `x`
is the level of `st(x)`"**: iterating `par` from a node `x` reaches the root after exactly
`level (st x)` steps. -/
theorem iterate_par_level (x : A.Node I) : Node.par^[A.level x.state] x = A.root I := by
  induction x using Node.induction with
  | hroot =>
    rw [root_state, A.level_init]
    rfl
  | hstep x hx ih =>
    rw [x.level_par hx, Function.iterate_succ_apply]
    exact ih

/-- Along the parent map, the canonical word of a node is the canonical word of any of its
ancestors followed by a word labelling a path between their states. -/
theorem exists_path_can_of_iterate (i : ℕ) (a x : A.Node I) (h : Node.par^[i] x = a) :
    ∃ v, A.Path a.state v x.state ∧ x.can = a.can ++ v := by
  induction i generalizing x with
  | zero =>
    obtain rfl : x = a := h
    exact ⟨[], Path.nil _, (List.append_nil _).symm⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply] at h
    obtain ⟨v, hv, hxv⟩ := ih x.par h
    by_cases hx : x = A.root I
    · rw [hx, Node.par_root] at hv hxv
      rw [hx]
      exact ⟨v, hv, hxv⟩
    · refine ⟨v ++ [(x.canonTrans hx).2], Path.snoc hv (x.δ_par hx), ?_⟩
      rw [x.can_of_ne_root hx, hxv, List.append_assoc]

end Node

/-- **Paper, proof of Lemma 5.2, "`can(x_i) = can(a) v_i`, where `v_i` labels a path from `q*`
to `q`"** (and Section 3: canonical words extend the words of the ancestors): if `a ⪯ x` in the
canonical tree, then `can(x) = can(a) v` for a word `v` labelling a path from `st(a)` to
`st(x)`. -/
theorem can_prefix_of_anc {h : Q → ℝ} {hpos : ∀ q, 0 < h q}
    {hmono : ∀ {p a q}, A.δ p a q → h p ≤ h q} {a x : A.Node I}
    (hax : (A.canonTree I h hpos hmono).Anc a x) :
    ∃ v, A.Path a.state v x.state ∧ x.can = a.can ++ v := by
  obtain ⟨i, hi⟩ := hax
  exact Node.exists_path_can_of_iterate i a x hi

/-- **Paper, Section 5, the paragraph after Lemma 5.2**: "every descendant is uniquely
represented by its suffix trace; prepending any trace ending in the ancestor state to the
suffix trace gives an accepted trace on the target state".  If `a ⪯ x`, there is a trace `s`
with `trace(x) = trace(a) · s`; every `t₁ ∈ 𝒯(st a)` gives `t₁ · s ∈ 𝒯(st x)`; and `x` is the
only node of its state with trace `trace(a) · s`. -/
theorem suffix_trace_of_anc {h : Q → ℝ} {hpos : ∀ q, 0 < h q}
    {hmono : ∀ {p a q}, A.δ p a q → h p ≤ h q} {a x : A.Node I}
    (hax : (A.canonTree I h hpos hmono).Anc a x) :
    ∃ s : Trace I, x.trace = a.trace * s ∧
      (∀ t₁ ∈ A.traces I a.state, t₁ * s ∈ A.traces I x.state) ∧
      ∀ y : A.Node I, y.state = x.state → y.trace = a.trace * s → y = x := by
  obtain ⟨v, hv, hxv⟩ := exists_path_of_anc hax
  exact ⟨Trace.mk I v, hxv, fun _ ht₁ => mul_path_mem_traces hv ht₁,
    fun y hy hyt => Node.ext hy (hyt.trans hxv.symm)⟩

/-- **Paper, Section 3, "the restricted automaton `A_{<e}` obtained by removing `e` and all
`≺`-later transitions into `q`"**: the transitions of `A.below e` are the transitions of `A`
except those into the target of `e` whose rank is at least the rank of `e`. -/
theorem below_δ_iff (A : LNFA α Q) (e : Q × α × Q) {p : Q} {a : α} {q : Q} :
    (A.below e).δ p a q ↔ A.δ p a q ∧ ¬ (q = e.2.2 ∧ A.ord e ≤ A.ord (p, a, q)) := by
  show A.δ p a q ∧ (q = e.2.2 → A.ord (p, a, q) < A.ord e) ↔ _
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun hq => absurd (h2 hq.1) (not_lt.2 hq.2)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun hq => not_le.1 fun hle => h2 ⟨hq, hle⟩⟩

/-- **Paper, Lemma A.6 with the child test of Section 3**: let `x' = (t', q')` be a node,
`w ∈ L(q') ∩ t'` and `e = (q', s, q)` a transition.  The node `(t' · [s], q)` has parent `x'`
with canonical transition `e` if and only if the single membership query
`mem∼(A_{<e}, q, ws)` returns false. -/
theorem Node.child_iff_not_mem_below {x' : A.Node I} {w : List α} (hw : A.Reach x'.state w)
    (hwx : Trace.mk I w = x'.trace) (τ : A.Trans) (hs : τ.src = x'.state) :
    ((Node.childOf x' τ hs).par = x' ∧
        ∃ hy : Node.childOf x' τ hs ≠ A.root I, (Node.childOf x' τ hs).ctrans hy = τ) ↔
      ¬ (A.below (τ.src, τ.letter, τ.tgt)).Mem I τ.tgt (w ++ [τ.letter]) := by
  rw [Node.child_test_childOf hw hwx τ hs]
  exact childTest_iff_not_mem I

/-- **Paper, Definition 3.2**: for valid weights the retention probability of a node `x` is
`ρ(x) = h(st(par x)) / h(st x)`, a number in `(0, 1]`. -/
theorem canonTree_retention_mem_Ioc (h : Q → ℝ) (hpos : ∀ q, 0 < h q)
    (hmono : ∀ {p a q}, A.δ p a q → h p ≤ h q) (x : A.Node I) :
    (A.canonTree I h hpos hmono).ρ x = h x.par.state / h x.state ∧
      h x.par.state / h x.state ∈ Set.Ioc (0 : ℝ) 1 := by
  refine ⟨rfl, div_pos (hpos _) (hpos _), (div_le_one (hpos _)).2 ?_⟩
  by_cases hx : x = A.root I
  · rw [hx, Node.par_root]
  · exact hmono (x.δ_par hx)

end LNFA

/-! ## Section 3: the attachment point -/

namespace WTree

variable {N : Type*} (T : WTree N)

/-- **Paper, Section 3, "a subset of nodes `U` is closed if it contains the root, and for each
non-root node in `U`, its parent is also in `U`"**: this is the predicate `AncClosed` of the
library (which asks for the parent of every member; the root is its own parent). -/
theorem ancClosed_iff_root_mem_and_par_mem (U : Finset N) :
    T.AncClosed U ↔ T.root ∈ U ∧ ∀ y ∈ U, y ≠ T.root → T.par y ∈ U := by
  constructor
  · intro h
    exact ⟨h.root_mem, fun y hy _ => h.par_mem y hy⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun y hy => ?_⟩
    by_cases hyr : y = T.root
    · rw [hyr, T.par_root]
      exact h1
    · exact h2 y hy hyr

/-- The attachment point of `x` is `x` or an ancestor of `x`: it lies on `path(x)`. -/
theorem anc_att_self (U : Finset N) (x : N) : T.Anc (T.att U x) x := by
  refine T.tree_induction (P := fun x => T.Anc (T.att U x) x) ?_ ?_ x
  · rw [T.att_root]
    exact T.anc_refl _
  · intro x hx ih
    by_cases hxU : x ∈ U
    · rw [T.att_of_mem hxU]
      exact T.anc_refl _
    · rw [T.att_of_not_mem hx hxU]
      exact T.anc_par ih

/-- Every node of `U` on the root path of `x` is on the root path of the attachment point. -/
theorem anc_att_of_mem_of_anc {U : Finset N} {a : N} (ha : a ∈ U) (x : N) (hax : T.Anc a x) :
    T.Anc a (T.att U x) := by
  revert hax
  refine T.tree_induction (P := fun x => T.Anc a x → T.Anc a (T.att U x)) ?_ ?_ x
  · intro hax
    rw [T.att_root]
    exact hax
  · intro x hx ih hax
    by_cases hxU : x ∈ U
    · rw [T.att_of_mem hxU]
      exact hax
    · rw [T.att_of_not_mem hx hxU]
      rcases T.anc_iff.1 hax with hax' | hax'
      · rw [hax'] at ha
        exact absurd ha hxU
      · exact ih hax'

variable {T} in
/-- **Paper, Section 3, "the attachment point `att(x; U)` is the deepest node in the path
`path(x)` that is in `U`"**, for a closed set `U`: `att(x; U)` lies in `U` and on the root path
of `x`, and every node of `U` on the root path of `x` is an ancestor of it (or equal to it), in
particular not deeper. -/
theorem AncClosed.att_deepest_on_path {U : Finset N} (hU : T.AncClosed U) (x : N) :
    T.att U x ∈ U ∧ T.Anc (T.att U x) x ∧
      ∀ a ∈ U, T.Anc a x → T.Anc a (T.att U x) ∧ T.depth a ≤ T.depth (T.att U x) :=
  ⟨hU.att_mem x, T.anc_att_self U x, fun _ ha hax =>
    ⟨T.anc_att_of_mem_of_anc ha x hax, T.anc_depth_le (T.anc_att_of_mem_of_anc ha x hax)⟩⟩

end WTree

/-! ## Section 3: the total order on the transitions -/

/-- Every strict total order on a subset of a finite set is induced by an injective rank on
the whole set. -/
theorem exists_rank_of_total_order {X : Type*} [Finite X] (P : X → Prop)
    (lt : {x : X // P x} → {x : X // P x} → Prop) (hirr : ∀ s, ¬ lt s s)
    (htr : ∀ s t u, lt s t → lt t u → lt s u) (htot : ∀ s t, lt s t ∨ s = t ∨ lt t s) :
    ∃ ord : X → ℕ, Function.Injective ord ∧
      ∀ s t : {x : X // P x}, ord s.1 < ord t.1 ↔ lt s t := by
  classical
  have : Fintype {x : X // P x} := Fintype.ofFinite _
  obtain ⟨g, hg⟩ := exists_injective_nat X
  -- the rank of a member of the ordered set is the number of smaller members
  have hr : ∀ s t : {x : X // P x}, lt s t →
      (Finset.univ.filter fun u : {x : X // P x} => lt u s).card
        < (Finset.univ.filter fun u : {x : X // P x} => lt u t).card := by
    intro s t hst
    refine Finset.card_lt_card (Finset.ssubset_def.2 ⟨fun u hu => ?_, fun hsub => ?_⟩)
    · rw [Finset.mem_filter] at hu ⊢
      exact ⟨hu.1, htr u s t hu.2 hst⟩
    · have hs := hsub (Finset.mem_filter.2 ⟨Finset.mem_univ s, hst⟩)
      exact hirr s (Finset.mem_filter.1 hs).2
  have hiff : ∀ s t : {x : X // P x},
      (Finset.univ.filter fun u : {x : X // P x} => lt u s).card
        < (Finset.univ.filter fun u : {x : X // P x} => lt u t).card ↔ lt s t := by
    intro s t
    refine ⟨fun h => ?_, hr s t⟩
    rcases htot s t with h1 | h1 | h1
    · exact h1
    · rw [h1] at h
      exact absurd h (lt_irrefl _)
    · exact absurd (hr t s h1) (not_lt.2 h.le)
  have hle : ∀ s : {x : X // P x},
      (Finset.univ.filter fun u : {x : X // P x} => lt u s).card
        ≤ Fintype.card {x : X // P x} := fun s => Finset.card_le_univ _
  refine ⟨fun x => if hx : P x then
      (Finset.univ.filter fun u : {x : X // P x} => lt u ⟨x, hx⟩).card
    else Fintype.card {x : X // P x} + 1 + g x, ?_, ?_⟩
  · intro x y hxy
    by_cases hx : P x
    · by_cases hy : P y
      · simp only [dite_eq_left hx, dite_eq_left hy] at hxy
        rcases htot ⟨x, hx⟩ ⟨y, hy⟩ with h1 | h1 | h1
        · exact absurd hxy (hr _ _ h1).ne
        · exact congrArg Subtype.val h1
        · exact absurd hxy (hr _ _ h1).ne'
      · simp only [dite_eq_left hx, dite_eq_right hy] at hxy
        have := hle ⟨x, hx⟩
        omega
    · by_cases hy : P y
      · simp only [dite_eq_right hx, dite_eq_left hy] at hxy
        have := hle ⟨y, hy⟩
        omega
      · simp only [dite_eq_right hx, dite_eq_right hy] at hxy
        exact hg (by omega)
  · intro s t
    simp only [dite_eq_left s.2, dite_eq_left t.2]
    exact hiff s t

/-- **Paper, Section 3, "we fix a total order `≺` on `T`"**: the library orders the transitions
by an injective rank `ord : Q × Σ × Q → ℕ`, and this loses no generality.  For every strict
total order `≺` on the transitions of a layered automaton with finitely many states and letters
there is an automaton of the library with the same initial state, levels and transitions whose
rank orders the transitions by `≺`. -/
theorem LNFA.exists_lnfa_of_total_order [Finite α] [Finite Q] (A : LNFA α Q)
    (lt : {τ : Q × α × Q // A.δ τ.1 τ.2.1 τ.2.2} → {τ : Q × α × Q // A.δ τ.1 τ.2.1 τ.2.2} → Prop)
    (hirr : ∀ s, ¬ lt s s) (htr : ∀ s t u, lt s t → lt t u → lt s u)
    (htot : ∀ s t, lt s t ∨ s = t ∨ lt t s) :
    ∃ A' : LNFA α Q, A'.init = A.init ∧ A'.level = A.level ∧ A'.δ = A.δ ∧
      ∀ s t : {τ : Q × α × Q // A.δ τ.1 τ.2.1 τ.2.2}, A'.ord s.1 < A'.ord t.1 ↔ lt s t := by
  obtain ⟨ord, hinj, hord⟩ :=
    exists_rank_of_total_order (fun τ : Q × α × Q => A.δ τ.1 τ.2.1 τ.2.2) lt hirr htr htot
  exact ⟨{ A with ord := ord, ord_inj := hinj }, rfl, rfl, rfl, hord⟩

/-! ## Section 5: Definition 5.1 and Lemma 5.2 -/

/-- A trace of positive length exists only over a nonempty alphabet. -/
lemma Trace.nonempty_of_length_pos {I : Indep α} (t : Trace I) (h : 1 ≤ t.length) :
    Nonempty α := by
  induction t using Trace.ind with | _ w
  cases w with
  | nil =>
    rw [Trace.length_mk, List.length_nil] at h
    omega
  | cons a _ => exact ⟨a⟩

namespace Indep

variable {I : Indep α}

/-- **Paper, Definition 5.1**, in one statement, for a nonempty alphabet and `0 ≤ j ≤ ℓ`: the
factorization number `K_{j,ℓ}` is the largest number of pairs `(t₁, t₂)` with `|t₁| = j` and
`t₁ · t₂ = t` over the traces `t` of length `ℓ`; `K_{j,ℓ} ≥ 1`; and `K_{0,0} = 1`. -/
theorem factNumber_def_spec [Nonempty α] (I : Indep α) {j ℓ : ℕ} (hj : j ≤ ℓ) :
    IsGreatest (I.factNum j '' {t : Trace I | t.length = ℓ}) (I.factNumber j ℓ) ∧
      1 ≤ I.factNumber j ℓ ∧ I.factNumber 0 0 = 1 :=
  ⟨isGreatest_factNumber j (Or.inl inferInstance), one_le_factNumber hj (Or.inl inferInstance),
    factNumber_zero_zero I⟩

end Indep

namespace LNFA

variable {A : LNFA α Q} {I : Indep α}

/-- In the setting of the paper (`n ≥ 1` and the state `q_F` of level `n` is reachable) the
alphabet is not empty: a word reaching a state of level at least `1` has a letter. -/
theorem nonempty_alphabet_of_reach {q : Q} {w : List α} (hw : A.Reach q w)
    (hq : 1 ≤ A.level q) : Nonempty α := by
  have hlen := hw.length_eq
  cases w with
  | nil =>
    rw [List.length_nil] at hlen
    omega
  | cons a _ => exact ⟨a⟩

/-- **Paper, Definition 5.1, "note that `K_{j,ℓ} ≥ 1`"**, for `0 ≤ j ≤ ℓ`, in the setting of
the paper: some state of level at least `1` is reachable (for instance `q_F`, since
`n ≥ 1`). -/
theorem one_le_factNumber_of_reach (I : Indep α) {q : Q} {w : List α} (hw : A.Reach q w)
    (hq : 1 ≤ A.level q) {j ℓ : ℕ} (hj : j ≤ ℓ) : 1 ≤ I.factNumber j ℓ :=
  Indep.one_le_factNumber hj (Or.inl (nonempty_alphabet_of_reach hw hq))

/-- **Paper, Lemma 5.2** (descendants), with the parameters of the paper: let `a` be a node of
level `j` and `q` a state of level `ℓ`, where `j ≤ ℓ`.  Then
`C(st(a)) · D(a) ≤ K_{j,ℓ} · C(q)`, where `D(a)` is the number of nodes of `N_q` in the subtree
of `a`.  (The hypothesis `j ≤ ℓ` is not needed.) -/
theorem card_mul_desc_le_level [Finite α] [Finite Q] (h : Q → ℝ) (hpos : ∀ q, 0 < h q)
    (hmono : ∀ {p a q}, A.δ p a q → h p ≤ h q) (a : A.Node I) (q : Q) {j ℓ : ℕ}
    (hj : A.level a.state = j) (hℓ : A.level q = ℓ) (_hjℓ : j ≤ ℓ) :
    A.C I a.state * (A.canonTree I h hpos hmono).desc (A.nodesAt I q) a
      ≤ I.factNumber j ℓ * A.C I q := by
  rw [← hj, ← hℓ]
  exact card_mul_desc_le_factNumber h hpos hmono a q

/-- **Paper, Lemma 5.2 with the constant `K` of Definition 5.1**: if the real number `K` is an
upper bound on the factorization numbers `K_{j,ℓ}` for `0 ≤ j ≤ ℓ ≤ n`, then for every node `a`
and every state `q` of level at most `n`, `C(st(a)) · D(a) ≤ K · C(q)`. -/
theorem card_mul_desc_le_of_factNumber_le [Finite α] [Finite Q] (h : Q → ℝ)
    (hpos : ∀ q, 0 < h q) (hmono : ∀ {p a q}, A.δ p a q → h p ≤ h q) {K : ℝ} {n : ℕ}
    (hK : ∀ j ℓ : ℕ, j ≤ ℓ → ℓ ≤ n → (I.factNumber j ℓ : ℝ) ≤ K) (a : A.Node I) (q : Q)
    (hq : A.level q ≤ n) :
    (A.C I a.state : ℝ) * ((A.canonTree I h hpos hmono).desc (A.nodesAt I q) a : ℝ)
      ≤ K * A.C I q := by
  have h1 : (A.C I a.state : ℝ) * ((A.canonTree I h hpos hmono).desc (A.nodesAt I q) a : ℝ)
      ≤ (I.factNumber (A.level a.state) (A.level q) : ℝ) * A.C I q := by
    exact_mod_cast card_mul_desc_le_factNumber h hpos hmono a q
  have hC : (0 : ℝ) ≤ A.C I q := Nat.cast_nonneg _
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ hC)
  rcases le_or_gt (A.level a.state) (A.level q) with hle | hlt
  · exact hK _ _ hle hq
  · have h0 : I.factNumber (A.level a.state) (A.level q) = 0 :=
      Nat.le_zero.1 (Indep.factNumber_le_iff.2 fun t ht => Indep.factBound_iff.2
        (Indep.factNum_eq_zero_of_lt (by rw [ht]; exact hlt)).le)
    have hK1 : (1 : ℝ) ≤ K := by
      have h00 := hK 0 0 le_rfl (Nat.zero_le n)
      rw [Indep.factNumber_zero_zero] at h00
      exact_mod_cast h00
    rw [h0, Nat.cast_zero]
    linarith

/-- **Paper, Definition 5.1, "`K` denotes any upper bound on the `K_{j,ℓ}` for
`0 ≤ j ≤ ℓ ≤ n`"**: such a `K` is a factorization bound for every trace of every state of a
layered automaton with levels at most `n`.  This is the hypothesis on `K` of the theorems of the
library (`Indep.FactBoundR`, and `Indep.FactBound` for a natural number). -/
theorem factBoundR_of_factNumber_le {K : ℝ} {n : ℕ}
    (hK : ∀ j ℓ : ℕ, j ≤ ℓ → ℓ ≤ n → (I.factNumber j ℓ : ℝ) ≤ K) (hn : ∀ q, A.level q ≤ n) :
    ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBoundR K j t := fun q j hj _ ht =>
  (Indep.factBound_iff.2 (Indep.factNum_le_factNumber (length_of_mem_traces ht))).toReal
    (hK j _ hj (hn q))

end LNFA

/-! ## Section 5 and Appendix A.13: Proposition 5.3 -/

namespace Indep

variable {I : Indep α}

/-- **Paper, Proposition 5.3(a)**: the number of factorizations `t = t₁ · t₂` with `|t₁| = j`
is at most `∏_{c ∈ Σ} (#_c(t) + 1)`. -/
theorem factNum_le_prod_count [Fintype α] [DecidableEq α] (j : ℕ) (t : Trace I) :
    I.factNum j t ≤ ∏ c, (t.count c + 1) :=
  factBound_iff.1 (factBound_prod_count j t)

/-- **Paper, Proposition 5.3(b)**: for a trace `t` of length `ℓ ≥ 1` the number of
factorizations `t = t₁ · t₂` with `|t₁| = j` is at most `ω ℓ^ω`.  Here `ω ≥ 1` is any upper
bound of the width. -/
theorem factNum_le_omega_pow {ω : ℕ} (hω : 1 ≤ ω) (hI : I.WidthLE ω) (j : ℕ) (t : Trace I)
    (ht : 1 ≤ t.length) : I.factNum j t ≤ ω * t.length ^ ω :=
  factBound_iff.1 (factBound_omega_pow_length hω hI j t ht)

/-- **Paper, Proposition 5.3(c)**, not rounded: for a trace `t` of length `ℓ` the number of
factorizations `t = t₁ · t₂` with `|t₁| = j` is at most the real number `(ℓ/ω + 1)^(ω-1)`.
Here `ω ≥ 1` is any upper bound of the width. -/
theorem factNum_le_width_real {ω : ℕ} (hω : 1 ≤ ω) (hI : I.WidthLE ω) (j : ℕ) (t : Trace I) :
    (I.factNum j t : ℝ) ≤ ((t.length : ℝ) / ω + 1) ^ (ω - 1) :=
  (Nat.cast_le.2 (factBound_iff.1 (factBound_width hω hI t.length j t le_rfl))).trans
    (Nat.floor_le (by positivity))

/-- **Paper, Proposition 5.3** (factorization numbers), as stated: let `t` be a trace of length
`ℓ ≥ 1` and let `0 ≤ j ≤ ℓ`.  The number of factorizations `t = t₁ · t₂` with `|t₁| = j` is at
most each of (a) `∏_{c ∈ Σ} (#_c(t) + 1)`, (b) `ω ℓ^ω`, (c) `(ℓ/ω + 1)^(ω-1)`, where `ω` is the
width (the size of the largest set of pairwise independent letters). -/
theorem prop_fact_exactWidth [Fintype α] [DecidableEq α] (t : Trace I) (hℓ : 1 ≤ t.length)
    {j : ℕ} (_hj : j ≤ t.length) :
    I.factNum j t ≤ ∏ c, (t.count c + 1) ∧
      I.factNum j t ≤ I.exactWidth * t.length ^ I.exactWidth ∧
      (I.factNum j t : ℝ) ≤ ((t.length : ℝ) / I.exactWidth + 1) ^ (I.exactWidth - 1) := by
  have hα : Nonempty α := t.nonempty_of_length_pos hℓ
  have hω : 1 ≤ I.exactWidth := one_le_exactWidth I
  exact ⟨factNum_le_prod_count j t, factNum_le_omega_pow hω (widthLE_exactWidth I) j t hℓ,
    factNum_le_width_real hω (widthLE_exactWidth I) j t⟩

/-- **Paper, Section 5, "for `n ≥ 1` both (b) and (c) give bounds for `K`"**, bound (c) not
rounded: `K_{j,ℓ} ≤ (n/ω + 1)^(ω-1)` for `ℓ ≤ n`. -/
theorem factNumber_le_width_real_of_le {ω : ℕ} (hω : 1 ≤ ω) (hI : I.WidthLE ω) (j : ℕ)
    {ℓ n : ℕ} (hℓ : ℓ ≤ n) : (I.factNumber j ℓ : ℝ) ≤ ((n : ℝ) / ω + 1) ^ (ω - 1) :=
  (Nat.cast_le.2 (factNumber_le_width_of_le hω hI j hℓ)).trans (Nat.floor_le (by positivity))

/-- **Paper, Algorithm 4, step 3, with Definition 5.1**: for `n ≥ 1` the constant
`K = min(ω n^ω, (n/ω + 1)^(ω-1))` is an upper bound on the factorization numbers `K_{j,ℓ}` for
`0 ≤ j ≤ ℓ ≤ n`. -/
theorem factNumber_le_Kreal {ω : ℕ} (hω : 1 ≤ ω) (hI : I.WidthLE ω) (j : ℕ) {ℓ n : ℕ}
    (hℓ : ℓ ≤ n) (hn : 1 ≤ n) : (I.factNumber j ℓ : ℝ) ≤ LNFA.Alg4.Kreal ω n := by
  unfold LNFA.Alg4.Kreal
  refine le_min ?_ (factNumber_le_width_real_of_le hω hI j hℓ)
  have h := factNumber_le_omega_pow_of_le hω hI j hℓ hn
  exact_mod_cast h

end Indep

/-- **Paper, Section 5, "if `ω = 1` … (c) gives `K = 1`"**: for `ω = 1` and `n ≥ 1` the
constant `K = min(ω n^ω, (n/ω + 1)^(ω-1))` of Algorithm 4 is `1`. -/
theorem LNFA.Alg4.Kreal_one {n : ℕ} (hn : 1 ≤ n) : LNFA.Alg4.Kreal 1 n = 1 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold LNFA.Alg4.Kreal
  rw [Nat.sub_self, pow_zero, pow_one, Nat.cast_one, one_mul]
  exact min_eq_right hn'

/-! ## Appendix A.14: Corollary A.14 for `ε = 1/2` with a real `K` -/

namespace LNFA

variable [Finite α] [Finite Q] {A : LNFA α Q} {I : Indep α}

/-- **Paper, Corollary A.14, the case `ε = 1/2`**, for a real upper bound `K` on the
factorization numbers `K_{j,ℓ'}`, `0 ≤ j ≤ ℓ' ≤ n` (Definition 5.1): for valid weights that are
`(1 ± 1/2)`-accurate and a state `q` of level `ℓ ≤ n`, `Λ = 3K` and `L = min(ℓ, ln h(q))` are an
admissible spread and path loss, and `B ≤ 2 + 3K min(n, ln h(q))`. -/
theorem cor_B_half_real (h : Q → ℝ) (hpos : ∀ q, 0 < h q)
    (hmono : ∀ {p a q}, A.δ p a q → h p ≤ h q) (h_init : h A.init = 1) (K : ℝ) (n : ℕ)
    (hh : ∀ q', (A.traces I q').Nonempty →
      (1 - 1 / 2) * (A.C I q' : ℝ) ≤ h q' ∧ h q' ≤ (1 + 1 / 2) * (A.C I q' : ℝ))
    (hK : ∀ j ℓ' : ℕ, j ≤ ℓ' → ℓ' ≤ n → (I.factNumber j ℓ' : ℝ) ≤ K)
    (q : Q) (hq : ∃ w, A.Reach q w) (hn : A.level q ≤ n) :
    (A.canonTree I h hpos hmono).Spread (A.nodesAt I q) (h q) (3 * K)
        (min (A.level q : ℝ) (Real.log (h q))) ∧
      (A.canonTree I h hpos hmono).bound (A.nodesAt I q) (h q) (3 * K)
          (min (A.level q : ℝ) (Real.log (h q)))
        ≤ 2 + 3 * K * min (n : ℝ) (Real.log (h q)) := by
  obtain ⟨hs, hb⟩ := cor_B_real h hpos hmono h_init K n (1 / 2) (by norm_num) (by norm_num) hh
    hK q hq hn
  have e : (1 + 1 / 2 : ℝ) / (1 - 1 / 2) * K = 3 * K := by norm_num
  rw [e] at hs hb
  refine ⟨hs, hb.trans ?_⟩
  have hK1 : (1 : ℝ) ≤ K := by
    have h00 := hK 0 0 le_rfl (Nat.zero_le n)
    rw [Indep.factNumber_zero_zero] at h00
    exact_mod_cast h00
  have hlev : (A.level q : ℝ) ≤ n := by exact_mod_cast hn
  have hmin : min (A.level q : ℝ) (Real.log (h q)) ≤ min (n : ℝ) (Real.log (h q)) :=
    min_le_min hlev le_rfl
  have hK0 : (0 : ℝ) ≤ 3 * K := by linarith
  have e2 : (1 : ℝ) / (1 - 1 / 2) = 2 := by norm_num
  rw [e2]
  linarith [mul_le_mul_of_nonneg_left hmin hK0]

/-- **Paper, Corollary A.14, "which is `O(n^ω)` for fixed `ω` by Proposition 5.3(c)"**, with
the bound (c) not rounded: for `ε = 1/2` and `K = (n/ω + 1)^(ω-1)`, the constant `B` of a state
of level at most `n`, `n ≥ 1`, is at most `5 · 2^(ω-1) · n^ω`. -/
theorem cor_B_half_width_real (h : Q → ℝ) (hpos : ∀ q, 0 < h q)
    (hmono : ∀ {p a q}, A.δ p a q → h p ≤ h q) (h_init : h A.init = 1)
    (hh : ∀ q', (A.traces I q').Nonempty →
      (1 - 1 / 2) * (A.C I q' : ℝ) ≤ h q' ∧ h q' ≤ (1 + 1 / 2) * (A.C I q' : ℝ))
    (q : Q) (hq : ∃ w, A.Reach q w) {ω n : ℕ} (hω : 1 ≤ ω) (hI : I.WidthLE ω)
    (hn : A.level q ≤ n) (hn1 : 1 ≤ n) :
    (A.canonTree I h hpos hmono).Spread (A.nodesAt I q) (h q)
        (3 * ((n : ℝ) / ω + 1) ^ (ω - 1)) (min (A.level q : ℝ) (Real.log (h q))) ∧
      (A.canonTree I h hpos hmono).bound (A.nodesAt I q) (h q)
          (3 * ((n : ℝ) / ω + 1) ^ (ω - 1)) (min (A.level q : ℝ) (Real.log (h q)))
        ≤ 5 * 2 ^ (ω - 1) * (n : ℝ) ^ ω := by
  obtain ⟨hs, hb⟩ := cor_B_half_real h hpos hmono h_init (((n : ℝ) / ω + 1) ^ (ω - 1)) n hh
    (fun j _ _ hℓ => Indep.factNumber_le_width_real_of_le hω hI j hℓ) q hq hn
  refine ⟨hs, hb.trans ?_⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hω' : (1 : ℝ) ≤ ω := by exact_mod_cast hω
  have hbase0 : (0 : ℝ) ≤ (n : ℝ) / ω + 1 := by positivity
  have hbase : (n : ℝ) / ω + 1 ≤ 2 * n := by
    have : (n : ℝ) / ω ≤ n := div_le_self (by linarith) hω'
    linarith
  have hK : ((n : ℝ) / ω + 1) ^ (ω - 1) ≤ (2 * (n : ℝ)) ^ (ω - 1) :=
    pow_le_pow_left₀ hbase0 hbase _
  have hK0 : (0 : ℝ) ≤ ((n : ℝ) / ω + 1) ^ (ω - 1) := by positivity
  have hpow : (n : ℝ) ^ ω = n ^ (ω - 1) * n := by
    rw [← pow_succ, Nat.sub_add_cancel hω]
  have h1 : (1 : ℝ) ≤ 2 ^ (ω - 1) * (n : ℝ) ^ (ω - 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hn')
  have h2 := mul_le_mul_of_nonneg_right hK (by linarith : (0 : ℝ) ≤ n)
  rw [mul_pow] at h2
  have hXn : (1 : ℝ) ≤ 2 ^ (ω - 1) * (n : ℝ) ^ (ω - 1) * n :=
    one_le_mul_of_one_le_of_one_le h1 hn'
  have h3 := mul_le_mul_of_nonneg_left (min_le_left (n : ℝ) (Real.log (h q)))
    (by linarith : (0 : ℝ) ≤ 3 * ((n : ℝ) / ω + 1) ^ (ω - 1))
  rw [hpow]
  linarith

/-- **Paper, Corollary A.14** (the constant for accurate weights), as stated, with the
predicates of the library for Definition 3.2 (`ValidW`: valid weights; `Accurate`:
`ε`-accurate): if `h` is valid and `ε`-accurate with `0 < ε < 1`, every state is reachable, the
levels are at most `n`, and `K` is an upper bound on the factorization numbers `K_{j,ℓ'}` for
`0 ≤ j ≤ ℓ' ≤ n`, then for every state `q` at level `ℓ` one can take `Λ = (1+ε)/(1-ε) · K` and
`L = min(ℓ, ln h(q))`, and `B = μ + ΛL ≤ 1/(1-ε) + (1+ε)/(1-ε) · K · min(ℓ, ln h(q))`. -/
theorem cor_A14_validW (W : ValidW A) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hacc : Accurate I ε W) (hreach : ∀ q, ∃ w, A.Reach q w) {K : ℝ} {n : ℕ}
    (hK : ∀ j ℓ : ℕ, j ≤ ℓ → ℓ ≤ n → (I.factNumber j ℓ : ℝ) ≤ K) (hn : ∀ q, A.level q ≤ n)
    (q : Q) :
    (W.tree I).Spread (A.nodesAt I q) (W.h q) ((1 + ε) / (1 - ε) * K)
        (min (A.level q : ℝ) (Real.log (W.h q))) ∧
      (W.tree I).bound (A.nodesAt I q) (W.h q) ((1 + ε) / (1 - ε) * K)
          (min (A.level q : ℝ) (Real.log (W.h q)))
        ≤ 1 / (1 - ε) + (1 + ε) / (1 - ε) * K * min (A.level q : ℝ) (Real.log (W.h q)) :=
  cor_B_real W.h W.pos W.mono W.init K n ε hε0.le hε1 (fun q' _ => hacc q') hK q (hreach q)
    (hn q)

/-- **Paper, Corollary A.14, "for `ε = 1/2` this is `B ≤ 2 + 3K min(n, ln h(q))`"**, in the same
form. -/
theorem cor_A14_half_validW (W : ValidW A) (hacc : Accurate I (1 / 2) W)
    (hreach : ∀ q, ∃ w, A.Reach q w) {K : ℝ} {n : ℕ}
    (hK : ∀ j ℓ : ℕ, j ≤ ℓ → ℓ ≤ n → (I.factNumber j ℓ : ℝ) ≤ K) (hn : ∀ q, A.level q ≤ n)
    (q : Q) :
    (W.tree I).Spread (A.nodesAt I q) (W.h q) (3 * K)
        (min (A.level q : ℝ) (Real.log (W.h q))) ∧
      (W.tree I).bound (A.nodesAt I q) (W.h q) (3 * K)
          (min (A.level q : ℝ) (Real.log (W.h q)))
        ≤ 2 + 3 * K * min (n : ℝ) (Real.log (W.h q)) :=
  cor_B_half_real W.h W.pos W.mono W.init K n (fun q' _ => hacc q') hK q (hreach q) (hn q)

omit [Finite Q] in
/-- **Paper, Section 3.1, "exact counts are valid"** (`exactValidW`), and they are `ε`-accurate
for every `ε ≥ 0`: the weights `h = C` of Figure 1 satisfy Definition 3.2. -/
theorem exactValidW_accurate (hreach : ∀ q : Q, ∃ w, A.Reach q w) {ε : ℝ} (hε : 0 ≤ ε) :
    Accurate I ε (exactValidW (I := I) hreach) := by
  intro q
  have hC : (0 : ℝ) ≤ (A.C I q : ℝ) := Nat.cast_nonneg _
  have hmul : 0 ≤ ε * (A.C I q : ℝ) := mul_nonneg hε hC
  constructor
  · show (1 - ε) * (A.C I q : ℝ) ≤ (A.C I q : ℝ)
    linarith
  · show (A.C I q : ℝ) ≤ (1 + ε) * (A.C I q : ℝ)
    linarith

end LNFA

/-! ## Remark B.1 and steps 1 to 3 of Algorithm 4 -/

namespace Indep

variable {I : Indep α}

/-- **Paper, Remark B.1, "since `ω ≥ 1`, the width does not change"**: the width of the
alphabet with the end marker `#` (dependent on all letters) is `max(1, ω)`. -/
theorem exactWidth_withMarker [Finite α] (I : Indep α) :
    I.withMarker.exactWidth = max 1 I.exactWidth := by
  refine eq_of_forall_ge_iff fun ω => ?_
  rw [exactWidth_le_iff, max_le_iff, exactWidth_le_iff]
  constructor
  · intro h
    refine ⟨?_, widthLE_of_withMarker h⟩
    have h1 := h {none} (fun a ha b hb hab => by
      rw [Finset.mem_singleton] at ha hb
      exact absurd (ha.trans hb.symm) hab)
    rwa [Finset.card_singleton] at h1
  · rintro ⟨h1, h2⟩
    exact withMarker_widthLE h1 h2

/-- **Paper, Remark B.1**: for a nonempty alphabet (`ω ≥ 1`) the end marker does not change the
width. -/
theorem exactWidth_withMarker_of_nonempty [Finite α] [Nonempty α] (I : Indep α) :
    I.withMarker.exactWidth = I.exactWidth := by
  rw [exactWidth_withMarker, max_eq_right (one_le_exactWidth I)]

end Indep

namespace LNFA

/-- **Paper, Remark B.1, "the layered automaton then has one more level than the word
length"**: if the levels of `A` are at most `n₀`, the maximum level of the automaton with the
end marker is `n₀ + 1`. -/
theorem isGreatest_withMarker_level [Countable α] [Countable Q] {A : LNFA α Q} {F : Set Q}
    {n₀ : ℕ} (hn : ∀ q, A.level q ≤ n₀) :
    IsGreatest (Set.range (A.withMarker F n₀).level) (n₀ + 1) :=
  ⟨⟨none, rfl⟩, by
    rintro _ ⟨q, rfl⟩
    exact withMarker_level_le hn q⟩

/-- **Paper, Algorithm 4, step 3, "let `n` be the maximum depth"** (Remark B.1: `n = n₀ + 1`):
the maximum level of the automaton on which Algorithm 4 runs (end marker, then the states that
reach `q_F`) is `n₀ + 1`. -/
theorem isGreatest_finalAut_level [Finite α] [Finite Q] {A : LNFA α Q} {I : Indep α}
    {F : Set Q} {n₀ : ℕ} (hn : ∀ q, A.level q ≤ n₀) (hne : (A.langTraces I F n₀).Nonempty) :
    IsGreatest (Set.range (A.finalAut F n₀ hne).level) (n₀ + 1) :=
  ⟨⟨finalState A F n₀, rfl⟩, by
    rintro _ ⟨q, rfl⟩
    exact finalAut_level_le hn hne q⟩

end LNFA

section NFASpec

open LNFA

variable {S : Type*} [Finite α] [Finite S] (N : NFA α S)

/-- **Paper, Remark B.1, "the language has no word of length `n₀` if no final state is
reachable at level `n₀`"** (an equivalence): some word of length `n₀` is accepted iff some
final state of level `n₀` of the unrolled automaton is reachable. -/
theorem nfa_accepts_iff_final_reachable (n₀ : ℕ) :
    (∃ w : List α, w.length = n₀ ∧ N.Accepts w) ↔
      ∃ f ∈ N.ufinal n₀, (N.unroll n₀).level f = n₀ ∧ ∃ w, (N.unroll n₀).Reach f w := by
  have I : Indep α := ⟨fun _ _ => False, fun h => h, fun _ h => h⟩
  rw [← nfa_slice_nonempty_iff N I n₀, LNFA.langTraces_nonempty_iff]

/-- **Paper, Algorithm 4, step 3, "compute `ω`"**, with Theorem 8.1: when `ω` is the width of
a nonempty alphabet, the output of `Sample` (with `K = min(ω n^ω, (n/ω+1)^(ω-1))`,
`n = n₀ + 1`) is within total variation distance `δ` of the uniform law on the traces of the
accepted words of length `n₀`, if such a word exists. -/
theorem nfa_sample_uniform_tv_exactWidth [Nonempty α] (I : Indep α) (n₀ : ℕ)
    (hacc : ∃ w : List α, w.length = n₀ ∧ N.Accepts w) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    tvDist (nfaSampleLaw N I n₀ I.exactWidth δ)
      (uniformSome ((N.unroll n₀).langTraces I (N.ufinal n₀) n₀)) ≤ δ :=
  nfa_sample_uniform_tv N I n₀ (Indep.one_le_exactWidth I) (Indep.widthLE_exactWidth I) hacc
    hδ0 hδ1

/-- The same for any finite alphabet, with `ω` the width of the alphabet with the end marker,
which is `max(1, width)` (`Indep.exactWidth_withMarker`). -/
theorem nfa_sample_uniform_tv_markerWidth (I : Indep α) (n₀ : ℕ)
    (hacc : ∃ w : List α, w.length = n₀ ∧ N.Accepts w) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    tvDist (nfaSampleLaw N I n₀ I.withMarker.exactWidth δ)
      (uniformSome ((N.unroll n₀).langTraces I (N.ufinal n₀) n₀)) ≤ δ := by
  refine nfa_sample_uniform_tv N I n₀ ?_ ?_ hacc hδ0 hδ1
  · rw [Indep.exactWidth_withMarker]
    exact le_max_left _ _
  · refine Indep.exactWidth_le_iff.1 ?_
    rw [Indep.exactWidth_withMarker]
    exact le_max_right _ _

end NFASpec

end CountingToSampling

/-! ## Axiom audit -/

section AxiomAudit

open CountingToSampling

#print axioms Indep.traceEq_smallest_equivalence
#print axioms Indep.TraceEq.length_eq_and_count_eq
#print axioms Indep.traceEq_cancellation
#print axioms Indep.TraceEq.of_append_of_count_eq
#print axioms Indep.exactWidth_bddAbove
#print axioms Indep.isGreatest_exactWidth
#print axioms Indep.exists_card_eq_exactWidth
#print axioms Indep.exactWidth_le_iff
#print axioms Indep.widthLE_exactWidth
#print axioms Indep.one_le_exactWidth_iff
#print axioms Indep.one_le_exactWidth
#print axioms Indep.exactWidth_le_card
#print axioms LNFA.level_eq_zero_iff_of_reach
#print axioms LNFA.oracle_time_layered
#print axioms LNFA.mul_letter_mapsTo_injOn
#print axioms LNFA.Node.par_unique_spec
#print axioms LNFA.Node.iterate_par_level
#print axioms LNFA.Node.exists_path_can_of_iterate
#print axioms LNFA.can_prefix_of_anc
#print axioms LNFA.suffix_trace_of_anc
#print axioms LNFA.below_δ_iff
#print axioms LNFA.Node.child_iff_not_mem_below
#print axioms LNFA.canonTree_retention_mem_Ioc
#print axioms WTree.ancClosed_iff_root_mem_and_par_mem
#print axioms WTree.anc_att_self
#print axioms WTree.anc_att_of_mem_of_anc
#print axioms WTree.AncClosed.att_deepest_on_path
#print axioms exists_rank_of_total_order
#print axioms LNFA.exists_lnfa_of_total_order
#print axioms Trace.nonempty_of_length_pos
#print axioms Indep.factNumber_def_spec
#print axioms LNFA.nonempty_alphabet_of_reach
#print axioms LNFA.one_le_factNumber_of_reach
#print axioms LNFA.card_mul_desc_le_level
#print axioms LNFA.card_mul_desc_le_of_factNumber_le
#print axioms LNFA.factBoundR_of_factNumber_le
#print axioms Indep.factNum_le_prod_count
#print axioms Indep.factNum_le_omega_pow
#print axioms Indep.factNum_le_width_real
#print axioms Indep.prop_fact_exactWidth
#print axioms Indep.factNumber_le_width_real_of_le
#print axioms Indep.factNumber_le_Kreal
#print axioms LNFA.Alg4.Kreal_one
#print axioms LNFA.cor_B_half_real
#print axioms LNFA.cor_B_half_width_real
#print axioms LNFA.cor_A14_validW
#print axioms LNFA.cor_A14_half_validW
#print axioms LNFA.exactValidW_accurate
#print axioms Indep.exactWidth_withMarker
#print axioms Indep.exactWidth_withMarker_of_nonempty
#print axioms LNFA.isGreatest_withMarker_level
#print axioms LNFA.isGreatest_finalAut_level
#print axioms nfa_accepts_iff_final_reachable
#print axioms nfa_sample_uniform_tv_exactWidth
#print axioms nfa_sample_uniform_tv_markerWidth

end AxiomAudit
