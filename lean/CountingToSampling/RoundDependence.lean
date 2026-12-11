import CountingToSampling.LevelCounter

/-!
# Remark `rem:rand`: the set sizes of two states in one run are dependent

Remark `rem:rand` ("Within a round, across states") says that the numbers `X^r(q)` and
`X^r(q̃)` of one run are dependent, since they extend the same sets of the previous level, and
that the proof therefore takes only a union bound over the states of a level.  This file gives
a concrete witness.

## The witness

The alphabet has one letter (`Unit`, with the empty independence relation `I`).  The automaton
`A` has the states `0, 1, 2, 3 : Fin 4`: the initial state `0` (level `0`), the state `p = 1`
(level `1`) and the two states `q = 2`, `q̃ = 3` (level `2`), with the transitions `0 → p`,
`p → q`, `p → q̃`.  Every state is reached by exactly one word, so the canonical tree has the
four nodes `root`, `xp`, `xq`, `xq'` (`node_ext`, `C_eq_one`), and `xp` is the parent of both
`xq` and `xq'` (`par_xq`, `par_xq'`).

Let `W'` be valid weights with `h(q) = h(q̃) = h(p) = c`.  Then the coin of `xp` is `true` with
probability `1 / c` and the coins of `xq`, `xq'` with probability `1`.  With
`X(q) = (W'.tree I).count (A.nodesAt I q)` (the size of the set of `q` in one generation run):

* `prob_nonempty_q`, `prob_nonempty_q'`: `Pr[X(q) ≥ 1] = 1 / h(q)` and `Pr[X(q̃) ≥ 1] = 1 / h(q̃)`.
* `prob_nonempty_both`: `Pr[X(q) ≥ 1 and X(q̃) ≥ 1] = 1 / h(q)` when `h(q̃) = h(p)`.
* **`sizes_not_indep`**: for `c > 1` the functions `X(q)` and `X(q̃)` are not independent under
  the coin measure of the canonical tree (`1/c ≠ 1/c²`).
* **`gmodel_not_indep`**: the same for the two coordinates under the size law
  `A.Gmodel I 2 W'` of `LevelCounter.lean`.
* **`round_two_dependent`**: for *every* valid weight vector `W` with `h(p) > 1`, the working
  weights `work 2 W` of round `2` of the counter satisfy the hypothesis (`g(q) = g(q̃) = h(p)`),
  so in each run of round `2` (size law `A.Gmodel I 2 (work 2 W)`, the factor of `roundLaw`) the
  sizes at `q` and `q̃` are not independent.
* `witness_probabilities`: for `h(p) = 2` the three probabilities are `1/2`, `1/2`, `1/2`
  (`1/2 ≠ 1/4`).
* **`round_dependence_witness`**: there are valid weights that are `1/2`-accurate below level
  `2` (the hypothesis `hacc` of `LNFA.round_accurate` for round `2`) for which the sizes at `q`
  and `q̃` in a run of round `2` are not independent.  (`h(p) = 3/2`; `weights_accurate_below`.)
* `not_indepFun_of_pos`: two `ℕ`-valued functions with
  `Pr[f > 0] = Pr[g > 0] = Pr[f > 0, g > 0] = a ∈ (0, 1)` are not independent.

## Deviations from the paper

* The paper states the dependence in general ("are dependent"); this is one example, which
  shows that independence across the states of a level cannot be used.  In general the two
  numbers can be independent (for instance when one of them is constant).
* The weights of the witness are valid, and for `1 < h(p) ≤ 1 + ε` they are `ε`-accurate below
  level `2`, which is all that the analysis of round `2` assumes.  They are not the weights that
  the counter computes on this automaton: there the node of `p` is kept with probability `1` in
  round `1`, so that round returns `h(p) = C(p) = 1` (this is not formalized).  A witness that
  arises in an actual run needs a state `p` with `C(p) ≥ 2` (two nodes at `p`), and is not
  formalized either.
* "The sizes of the sets" are the functions `X(q)` on the coin space, or the coordinates of the
  size vector under `Gmodel`; non-independence is `¬ IndepFun`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

namespace CountingToSampling

namespace RoundDependence

open Classical

/-! ## Two functions that are positive together -/

/-- Two `ℕ`-valued functions with `Pr[f > 0] = Pr[g > 0] = Pr[f > 0 and g > 0] = a` for some
`0 < a < 1` are not independent. -/
lemma not_indepFun_of_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℕ} {a : ℝ}
    (h1 : μ.real {ω | 0 < f ω} = a) (h2 : μ.real {ω | 0 < g ω} = a)
    (h12 : μ.real {ω | 0 < f ω ∧ 0 < g ω} = a) (ha0 : 0 < a) (ha1 : a < 1) :
    ¬ IndepFun f g μ := by
  intro h
  have hm : MeasurableSet (Set.Ioi (0 : ℕ)) := MeasurableSet.of_discrete
  have key := h.measure_inter_preimage_eq_mul (Set.Ioi 0) (Set.Ioi 0) hm hm
  have hreal : μ.real (f ⁻¹' Set.Ioi 0 ∩ g ⁻¹' Set.Ioi 0)
      = μ.real (f ⁻¹' Set.Ioi 0) * μ.real (g ⁻¹' Set.Ioi 0) := by
    simp only [measureReal_def, key, ENNReal.toReal_mul]
  have e1 : f ⁻¹' Set.Ioi 0 = {ω | 0 < f ω} := rfl
  have e2 : g ⁻¹' Set.Ioi 0 = {ω | 0 < g ω} := rfl
  have e12 : f ⁻¹' Set.Ioi 0 ∩ g ⁻¹' Set.Ioi 0 = {ω | 0 < f ω ∧ 0 < g ω} := rfl
  rw [e12, e1, e2, h12, h1, h2] at hreal
  nlinarith

/-! ## The automaton -/

/-- The one-letter alphabet, with the empty independence relation. -/
def I : Indep Unit where
  rel _ _ := False
  symm h := h
  irrefl _ h := h

/-- The rank of a transition. -/
def ordA (t : Fin 4 × Unit × Fin 4) : ℕ := t.1.val * 4 + t.2.2.val

lemma ordA_injective : Function.Injective ordA := by
  rintro ⟨p, x, q⟩ ⟨p', x', q'⟩ h
  unfold ordA at h
  have hp := p.isLt
  have hq := q.isLt
  have hp' := p'.isLt
  have hq' := q'.isLt
  simp only at h
  have h3 : p.val = p'.val := by omega
  have h4 : q.val = q'.val := by omega
  rw [Fin.ext h3, Fin.ext h4]

/-- The automaton: the initial state `0`, the state `p = 1` of level `1`, and the two states
`q = 2`, `q̃ = 3` of level `2`; transitions `0 → 1`, `1 → 2`, `1 → 3`. -/
def A : LNFA Unit (Fin 4) where
  init := 0
  level q := min q.val 2
  δ p _ q := (p = 0 ∧ q = 1) ∨ (p = 1 ∧ (q = 2 ∨ q = 3))
  level_init := rfl
  level_δ := by
    intro p a q h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> rfl
  ord := ordA
  ord_inj := ordA_injective

lemma δ_one {p : Fin 4} {a : Unit} (h : A.δ p a 1) : p = 0 := by
  rcases h with ⟨h, -⟩ | ⟨-, h | h⟩
  · exact h
  · exact absurd h (by decide)
  · exact absurd h (by decide)

lemma δ_two {p : Fin 4} {a : Unit} (h : A.δ p a 2) : p = 1 := by
  rcases h with ⟨-, h⟩ | ⟨h, -⟩
  · exact absurd h (by decide)
  · exact h

lemma δ_three {p : Fin 4} {a : Unit} (h : A.δ p a 3) : p = 1 := by
  rcases h with ⟨-, h⟩ | ⟨h, -⟩
  · exact absurd h (by decide)
  · exact h

/-! ## The four nodes of the canonical tree -/

lemma reach_p : A.Reach 1 [()] := by
  show A.Reach 1 ([] ++ [()])
  exact LNFA.Reach.snoc LNFA.Reach.nil (Or.inl ⟨rfl, rfl⟩)

lemma reach_q : A.Reach 2 [(), ()] := by
  show A.Reach 2 ([()] ++ [()])
  exact LNFA.Reach.snoc reach_p (Or.inr ⟨rfl, Or.inl rfl⟩)

lemma reach_q' : A.Reach 3 [(), ()] := by
  show A.Reach 3 ([()] ++ [()])
  exact LNFA.Reach.snoc reach_p (Or.inr ⟨rfl, Or.inr rfl⟩)

/-- The node of the state `p`. -/
def xp : A.Node I := LNFA.nodeOf I reach_p

/-- The node of the state `q`. -/
def xq : A.Node I := LNFA.nodeOf I reach_q

/-- The node of the state `q̃`. -/
def xq' : A.Node I := LNFA.nodeOf I reach_q'

lemma xp_state : xp.state = 1 := rfl
lemma xq_state : xq.state = 2 := rfl
lemma xq'_state : xq'.state = 3 := rfl

/-- Two words over the one-letter alphabet of the same length are equal. -/
lemma list_unit_eq {u v : List Unit} (h : u.length = v.length) : u = v :=
  List.ext_get h fun _ _ _ => Subsingleton.elim _ _

/-- A node is determined by its state: every state is reached by at most one word. -/
lemma node_ext {x y : A.Node I} (h : x.state = y.state) : x = y := by
  obtain ⟨w, hw, hwx⟩ := x.trace_mem
  obtain ⟨v, hv, hvy⟩ := y.trace_mem
  have hl : w.length = v.length := by rw [hw.length_eq, hv.length_eq, h]
  refine LNFA.Node.ext h ?_
  rw [← hwx, ← hvy, list_unit_eq hl]

lemma ne_root_of_state {x : A.Node I} (h : x.state ≠ 0) : x ≠ A.root I := fun e => h (e ▸ rfl)

lemma xp_ne_root : xp ≠ A.root I := ne_root_of_state (by rw [xp_state]; decide)
lemma xq_ne_root : xq ≠ A.root I := ne_root_of_state (by rw [xq_state]; decide)
lemma xq'_ne_root : xq' ≠ A.root I := ne_root_of_state (by rw [xq'_state]; decide)

lemma par_xp : xp.par = A.root I :=
  LNFA.Node.eq_root_of_state (δ_one (xp.δ_par xp_ne_root))

lemma par_xq : xq.par = xp := node_ext (δ_two (xq.δ_par xq_ne_root))

lemma par_xq' : xq'.par = xp := node_ext (δ_three (xq'.δ_par xq'_ne_root))

lemma mem_nodesAt_two {x : A.Node I} : x ∈ A.nodesAt I 2 ↔ x = xq := by
  rw [LNFA.mem_nodesAt]
  exact ⟨fun h => node_ext h, fun h => h ▸ rfl⟩

lemma mem_nodesAt_three {x : A.Node I} : x ∈ A.nodesAt I 3 ↔ x = xq' := by
  rw [LNFA.mem_nodesAt]
  exact ⟨fun h => node_ext h, fun h => h ▸ rfl⟩

lemma exists_node (q : Fin 4) : ∃ x : A.Node I, x.state = q := by
  fin_cases q
  · exact ⟨A.root I, rfl⟩
  · exact ⟨xp, rfl⟩
  · exact ⟨xq, rfl⟩
  · exact ⟨xq', rfl⟩

/-- Every state is reached by exactly one trace. -/
theorem C_eq_one (q : Fin 4) : A.C I q = 1 := by
  obtain ⟨x, hx⟩ := exists_node q
  rw [← LNFA.card_nodesAt, Finset.card_eq_one]
  refine ⟨x, ?_⟩
  ext y
  rw [LNFA.mem_nodesAt, Finset.mem_singleton]
  exact ⟨fun h => node_ext (h.trans hx.symm), fun h => h ▸ hx⟩

/-! ## The coin measure of the canonical tree -/

section Witness

variable (W' : LNFA.ValidW A)

lemma tree_par (x : A.Node I) : (W'.tree I).par x = x.par := rfl

lemma tree_w (x : A.Node I) : (W'.tree I).w x = W'.h x.state := rfl

lemma path_root' : (W'.tree I).path (A.root I) = {A.root I} := (W'.tree I).path_root

lemma path_xp : (W'.tree I).path xp = {xp, A.root I} := by
  rw [(W'.tree I).path_eq_insert xp, tree_par, par_xp, path_root']

lemma path_xq : (W'.tree I).path xq = {xq, xp, A.root I} := by
  rw [(W'.tree I).path_eq_insert xq, tree_par, par_xq, path_xp]

/-- The attachment point of `xq'` to the root path of `xq` is their common parent `xp`. -/
lemma att_xq' : (W'.tree I).att ((W'.tree I).path xq) xq' = xp := by
  have hnot : xq' ∉ (W'.tree I).path xq := by
    rw [path_xq]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (e | e | e)
    · have h := congrArg LNFA.Node.state e
      rw [xq'_state, xq_state] at h
      exact absurd h (by decide)
    · have h := congrArg LNFA.Node.state e
      rw [xq'_state, xp_state] at h
      exact absurd h (by decide)
    · exact xq'_ne_root e
  rw [(W'.tree I).att_of_not_mem xq'_ne_root hnot, tree_par, par_xq']
  refine (W'.tree I).att_of_mem ?_
  rw [path_xq]
  simp

/-- A node is retained with probability `1 / h(state)`. -/
lemma retained_prob (x : A.Node I) :
    (W'.tree I).coins.real {ω | (W'.tree I).Retained ω x} = 1 / W'.h x.state := by
  rw [WTree.coins_retained]
  show W'.h A.init / W'.h x.state = 1 / W'.h x.state
  rw [W'.init]

/-- Both `xq` and `xq'` are retained with probability `1 / h(q)`, when `h(q̃) = h(p)`. -/
lemma retained_both_prob (h3 : W'.h 3 = W'.h 1) :
    (W'.tree I).coins.real
        {ω | (W'.tree I).Retained ω xq ∧ (W'.tree I).Retained ω xq'}
      = 1 / W'.h 2 := by
  have hset : {ω | (W'.tree I).Retained ω xq ∧ (W'.tree I).Retained ω xq'}
      = (W'.tree I).E ((W'.tree I).path xq ∪ (W'.tree I).path xq') := by
    rw [WTree.E_union, ← WTree.retained_eq, ← WTree.retained_eq]
    rfl
  rw [hset, ((W'.tree I).ancClosed_path xq).coins_E_union_path xq', ← WTree.retained_eq,
    retained_prob, att_xq', tree_w, tree_w]
  show 1 / W'.h 2 * (W'.h 1 / W'.h 3) = 1 / W'.h 2
  rw [h3, div_self (W'.pos 1).ne', mul_one]

/-- The set of a state is nonempty iff one of its nodes is retained. -/
lemma count_pos_iff (S : Finset (A.Node I)) (ω : A.Node I → Bool) :
    0 < (W'.tree I).count S ω ↔ ∃ x ∈ S, (W'.tree I).Retained ω x := by
  unfold WTree.count
  rw [Finset.card_pos]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, (Finset.mem_filter.1 hx).1, (Finset.mem_filter.1 hx).2⟩
  · rintro ⟨x, hx, hr⟩
    exact ⟨x, Finset.mem_filter.2 ⟨hx, hr⟩⟩

lemma count_two_pos (ω : A.Node I → Bool) :
    0 < (W'.tree I).count (A.nodesAt I 2) ω ↔ (W'.tree I).Retained ω xq := by
  rw [count_pos_iff]
  constructor
  · rintro ⟨x, hx, hr⟩
    rwa [mem_nodesAt_two.1 hx] at hr
  · intro hr
    exact ⟨xq, mem_nodesAt_two.2 rfl, hr⟩

lemma count_three_pos (ω : A.Node I → Bool) :
    0 < (W'.tree I).count (A.nodesAt I 3) ω ↔ (W'.tree I).Retained ω xq' := by
  rw [count_pos_iff]
  constructor
  · rintro ⟨x, hx, hr⟩
    rwa [mem_nodesAt_three.1 hx] at hr
  · intro hr
    exact ⟨xq', mem_nodesAt_three.2 rfl, hr⟩

/-- `Pr[X(q) ≥ 1] = 1 / h(q)`. -/
theorem prob_nonempty_q :
    (W'.tree I).coins.real {ω | 0 < (W'.tree I).count (A.nodesAt I 2) ω} = 1 / W'.h 2 := by
  have hset : {ω | 0 < (W'.tree I).count (A.nodesAt I 2) ω}
      = {ω | (W'.tree I).Retained ω xq} := Set.ext fun ω => count_two_pos W' ω
  rw [hset, retained_prob, xq_state]

/-- `Pr[X(q̃) ≥ 1] = 1 / h(q̃)`. -/
theorem prob_nonempty_q' :
    (W'.tree I).coins.real {ω | 0 < (W'.tree I).count (A.nodesAt I 3) ω} = 1 / W'.h 3 := by
  have hset : {ω | 0 < (W'.tree I).count (A.nodesAt I 3) ω}
      = {ω | (W'.tree I).Retained ω xq'} := Set.ext fun ω => count_three_pos W' ω
  rw [hset, retained_prob, xq'_state]

/-- `Pr[X(q) ≥ 1 and X(q̃) ≥ 1] = 1 / h(q)` when `h(q̃) = h(p)`: the two sets are nonempty
together, namely when the node of `p` is retained. -/
theorem prob_nonempty_both (h3 : W'.h 3 = W'.h 1) :
    (W'.tree I).coins.real
        {ω | 0 < (W'.tree I).count (A.nodesAt I 2) ω
          ∧ 0 < (W'.tree I).count (A.nodesAt I 3) ω}
      = 1 / W'.h 2 := by
  have hset : {ω | 0 < (W'.tree I).count (A.nodesAt I 2) ω
        ∧ 0 < (W'.tree I).count (A.nodesAt I 3) ω}
      = {ω | (W'.tree I).Retained ω xq ∧ (W'.tree I).Retained ω xq'} :=
    Set.ext fun ω => and_congr (count_two_pos W' ω) (count_three_pos W' ω)
  rw [hset, retained_both_prob W' h3]

/-- **The sizes of the sets of `q` and `q̃` in one run are not independent** under the coin
measure of the canonical tree, for valid weights with `h(q) = h(q̃) = h(p) > 1`. -/
theorem sizes_not_indep (h2 : W'.h 2 = W'.h 1) (h3 : W'.h 3 = W'.h 1) (hc : 1 < W'.h 1) :
    ¬ IndepFun (fun ω => (W'.tree I).count (A.nodesAt I 2) ω)
      (fun ω => (W'.tree I).count (A.nodesAt I 3) ω) (W'.tree I).coins := by
  have hc0 : 0 < W'.h 1 := by linarith
  refine not_indepFun_of_pos (a := 1 / W'.h 1) ?_ ?_ ?_ (by positivity) ?_
  · rw [prob_nonempty_q, h2]
  · rw [prob_nonempty_q', h3]
  · rw [prob_nonempty_both W' h3, h2]
  · rw [div_lt_one hc0]
    exact hc

/-- The size of the set of `q` is a coordinate of the size vector of a run of `2` levels. -/
lemma sizes_two (ξ : A.Node I → Bool) :
    LNFA.sizes I 2 W' ξ 2 = (W'.tree I).count (A.nodesAt I 2) ξ := by
  unfold LNFA.sizes
  exact ite_eq_left (show A.level 2 ≤ 2 from le_refl 2)

lemma sizes_three (ξ : A.Node I → Bool) :
    LNFA.sizes I 2 W' ξ 3 = (W'.tree I).count (A.nodesAt I 3) ξ := by
  unfold LNFA.sizes
  exact ite_eq_left (show A.level 3 ≤ 2 from le_refl 2)

/-- **The same under the size law `Gmodel`** of `LevelCounter.lean`: the coordinates at `q` and
`q̃` of the size vector of one generation run of `2` levels are not independent. -/
theorem gmodel_not_indep (h2 : W'.h 2 = W'.h 1) (h3 : W'.h 3 = W'.h 1) (hc : 1 < W'.h 1) :
    ¬ IndepFun (fun v : Fin 4 → ℕ => v 2) (fun v : Fin 4 → ℕ => v 3) (A.Gmodel I 2 W') := by
  have hc0 : 0 < W'.h 1 := by linarith
  have hmap : ∀ s : Set (Fin 4 → ℕ), (A.Gmodel I 2 W').real s
      = (W'.tree I).coins.real (LNFA.sizes I 2 W' ⁻¹' s) := fun s => by
    rw [LNFA.Gmodel_eq, map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete]
  have e1 : LNFA.sizes I 2 W' ⁻¹' {v : Fin 4 → ℕ | 0 < v 2}
      = {ω | 0 < (W'.tree I).count (A.nodesAt I 2) ω} := by
    ext ξ
    show 0 < LNFA.sizes I 2 W' ξ 2 ↔ _
    rw [sizes_two]
    rfl
  have e2 : LNFA.sizes I 2 W' ⁻¹' {v : Fin 4 → ℕ | 0 < v 3}
      = {ω | 0 < (W'.tree I).count (A.nodesAt I 3) ω} := by
    ext ξ
    show 0 < LNFA.sizes I 2 W' ξ 3 ↔ _
    rw [sizes_three]
    rfl
  have e12 : LNFA.sizes I 2 W' ⁻¹' {v : Fin 4 → ℕ | 0 < v 2 ∧ 0 < v 3}
      = {ω | 0 < (W'.tree I).count (A.nodesAt I 2) ω
          ∧ 0 < (W'.tree I).count (A.nodesAt I 3) ω} := by
    ext ξ
    show 0 < LNFA.sizes I 2 W' ξ 2 ∧ 0 < LNFA.sizes I 2 W' ξ 3 ↔ _
    rw [sizes_two, sizes_three]
    rfl
  refine not_indepFun_of_pos (a := 1 / W'.h 1) ?_ ?_ ?_ (by positivity) ?_
  · rw [hmap, e1, prob_nonempty_q, h2]
  · rw [hmap, e2, prob_nonempty_q', h3]
  · rw [hmap, e12, prob_nonempty_both W' h3, h2]
  · rw [div_lt_one hc0]
    exact hc

end Witness

/-! ## Round `2` of the counter -/

lemma g_two (W : LNFA.ValidW A) (h1 : 1 ≤ W.h 1) : W.g 2 = W.h 1 :=
  le_antisymm (W.g_le h1 fun _ _ hδ => le_of_eq (by rw [δ_two hδ]))
    (W.le_g (a := ()) (show A.δ 1 () 2 from Or.inr ⟨rfl, Or.inl rfl⟩))

lemma g_three (W : LNFA.ValidW A) (h1 : 1 ≤ W.h 1) : W.g 3 = W.h 1 :=
  le_antisymm (W.g_le h1 fun _ _ hδ => le_of_eq (by rw [δ_three hδ]))
    (W.le_g (a := ()) (show A.δ 1 () 3 from Or.inr ⟨rfl, Or.inr rfl⟩))

/-- **In round `2` of the counter the sizes at `q` and `q̃` of one run are dependent**, for
every valid weight vector `W` with `h(p) > 1`: the working weights of round `2` give both
states the weight `g(q) = g(q̃) = h(p)`, and the size law of each run of the round is
`A.Gmodel I 2 (work 2 W)`. -/
theorem round_two_dependent (W : LNFA.ValidW A) (hW : 1 < W.h 1) :
    ¬ IndepFun (fun v : Fin 4 → ℕ => v 2) (fun v : Fin 4 → ℕ => v 3)
      (A.Gmodel I 2 (LNFA.work 2 W)) := by
  have h1 : (LNFA.work 2 W).h 1 = W.h 1 :=
    LNFA.work_h_of_lt W (show A.level 1 < 2 from Nat.lt_succ_self 1)
  have h2 : (LNFA.work 2 W).h 2 = W.h 1 := by
    rw [LNFA.work_h_of_eq W (show A.level 2 = 2 from rfl), g_two W hW.le]
  have h3 : (LNFA.work 2 W).h 3 = W.h 1 := by
    rw [LNFA.work_h_of_eq W (show A.level 3 = 2 from rfl), g_three W hW.le]
  exact gmodel_not_indep (LNFA.work 2 W) (h2.trans h1.symm) (h3.trans h1.symm)
    (by rw [h1]; exact hW)

/-! ## Explicit weights -/

/-- The valid weights `h(0) = 1`, `h(p) = h(q) = h(q̃) = c`, for `c ≥ 1`. -/
def weights (c : ℝ) (hc : 1 ≤ c) : LNFA.ValidW A where
  h q := if q = 0 then 1 else c
  pos q := by
    split_ifs
    · exact one_pos
    · linarith
  mono := by
    intro p a q hδ
    rcases hδ with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
    · simpa using hc
    · simp
    · simp
  init := by
    show (if (0 : Fin 4) = 0 then (1 : ℝ) else c) = 1
    simp

lemma weights_h_zero (c : ℝ) (hc : 1 ≤ c) : (weights c hc).h 0 = 1 := by
  show (if (0 : Fin 4) = 0 then (1 : ℝ) else c) = 1
  simp

lemma weights_h_of_ne (c : ℝ) (hc : 1 ≤ c) {q : Fin 4} (hq : q ≠ 0) :
    (weights c hc).h q = c := by
  show (if q = 0 then (1 : ℝ) else c) = c
  simp [hq]

/-- **The example of the remark, with numbers**: for `h(p) = h(q) = h(q̃) = 2` each of the two
sets is nonempty with probability `1/2`, and both are nonempty with probability `1/2`, not
`1/4`. -/
theorem witness_probabilities :
    ((weights 2 one_le_two).tree I).coins.real
        {ω | 0 < ((weights 2 one_le_two).tree I).count (A.nodesAt I 2) ω} = 1 / 2
      ∧ ((weights 2 one_le_two).tree I).coins.real
        {ω | 0 < ((weights 2 one_le_two).tree I).count (A.nodesAt I 3) ω} = 1 / 2
      ∧ ((weights 2 one_le_two).tree I).coins.real
        {ω | 0 < ((weights 2 one_le_two).tree I).count (A.nodesAt I 2) ω
          ∧ 0 < ((weights 2 one_le_two).tree I).count (A.nodesAt I 3) ω} = 1 / 2 := by
  have e1 : (weights 2 one_le_two).h 1 = 2 := weights_h_of_ne 2 _ (by decide)
  have e2 : (weights 2 one_le_two).h 2 = 2 := weights_h_of_ne 2 _ (by decide)
  have e3 : (weights 2 one_le_two).h 3 = 2 := weights_h_of_ne 2 _ (by decide)
  refine ⟨?_, ?_, ?_⟩
  · rw [prob_nonempty_q, e2]
  · rw [prob_nonempty_q', e3]
  · rw [prob_nonempty_both _ (e3.trans e1.symm), e2]

/-- The weights with `1 ≤ c ≤ 1 + ε` are `ε`-accurate below level `2` (the hypothesis `hacc`
of `LNFA.round_accurate` for round `2`). -/
theorem weights_accurate_below {c ε : ℝ} (hc : 1 ≤ c) (hcε : c ≤ 1 + ε) :
    ∀ p, A.level p < 2 → (1 - ε) * (A.C I p : ℝ) ≤ (weights c hc).h p
      ∧ (weights c hc).h p ≤ (1 + ε) * (A.C I p : ℝ) := by
  intro p _
  rw [C_eq_one]
  rcases eq_or_ne p 0 with rfl | hp
  · rw [weights_h_zero]
    constructor <;> norm_num <;> linarith
  · rw [weights_h_of_ne c hc hp]
    constructor <;> norm_num <;> linarith

/-- **Witness for Remark `rem:rand`.**  There are valid weights that are `1/2`-accurate below
level `2` such that, in a run of round `2` of the counter, the sizes of the sets of the two
states `q ≠ q̃` of level `2` are not independent. -/
theorem round_dependence_witness :
    ∃ W : LNFA.ValidW A,
      (∀ p, A.level p < 2 → (1 - 1 / 2) * (A.C I p : ℝ) ≤ W.h p
        ∧ W.h p ≤ (1 + 1 / 2) * (A.C I p : ℝ))
      ∧ ¬ IndepFun (fun v : Fin 4 → ℕ => v 2) (fun v : Fin 4 → ℕ => v 3)
          (A.Gmodel I 2 (LNFA.work 2 W)) := by
  have hc : (1 : ℝ) ≤ 3 / 2 := by norm_num
  refine ⟨weights (3 / 2) hc, weights_accurate_below hc (by norm_num), ?_⟩
  refine round_two_dependent _ ?_
  rw [weights_h_of_ne _ _ (by decide)]
  norm_num

end RoundDependence

end CountingToSampling

#print axioms CountingToSampling.RoundDependence.not_indepFun_of_pos
#print axioms CountingToSampling.RoundDependence.C_eq_one
#print axioms CountingToSampling.RoundDependence.prob_nonempty_q
#print axioms CountingToSampling.RoundDependence.prob_nonempty_q'
#print axioms CountingToSampling.RoundDependence.prob_nonempty_both
#print axioms CountingToSampling.RoundDependence.sizes_not_indep
#print axioms CountingToSampling.RoundDependence.gmodel_not_indep
#print axioms CountingToSampling.RoundDependence.round_two_dependent
#print axioms CountingToSampling.RoundDependence.witness_probabilities
#print axioms CountingToSampling.RoundDependence.weights_accurate_below
#print axioms CountingToSampling.RoundDependence.round_dependence_witness
