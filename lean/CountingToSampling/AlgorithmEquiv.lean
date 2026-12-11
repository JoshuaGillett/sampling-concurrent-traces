import CountingToSampling.Algorithm

/-!
# The generation procedure has the law of the percolation model

`CountingToSampling.Algorithm` defines the imperative generation procedure `LNFA.generate` (a
program over words that reads a random tape and asks membership queries) and the sample sets
`LNFA.modelFamily` of the abstract percolation model on the canonical tree.  This file proves
that the two have the same law.

Throughout, `N` is a bound on the levels (`hN : ∀ q, A.level q ≤ N`), so that the coin of every
word reaching a state is on the tape.

## Contents

* `mem_generate_zero`, `mem_generate_succ`, `generate_succ_of_ne`: unfolding of the procedure.
* **E0** `reach_of_mem_generate`, `generate_eq_empty`, `generate_stable`: every word of
  `generate I ω i q` reaches `q` and `level q ≤ i`; the sample set of `q` is final after level
  `level q`.
* **E1** `tapeOfCoins`, `generate_tapeOfCoins`: on the tape that gives the pair `(τ, w)` the coin
  of the node it leads to, the procedure returns the sample sets of the model.
* **E2** `coinsOfTape`, `generate_eq_of_coinsOfTape`: the procedure only reads the coins of the
  canonical pairs `(canonical transition of x, canonical word of the parent of x)`.
  `generate_eq_modelFamily` combines E1 and E2: for *every* tape,
  `generate I ω i q = modelFamily (coinsOfTape I ω) q` when `level q ≤ i`.
* **E3** `map_coinsOfTape`: under the tape measure the coins read off the tape have the law
  `coins` of the canonical tree.  `tape_law_comp` is the resulting transfer principle.
* **E4** `generate_law`: the law of the output of the procedure is the law of the sample sets of
  the model.
* **E5** `card_modelFamily`, `generate_card_law` (and `generate_card_law'` without the
  superfluous hypothesis `i ≤ N`), `generate_event`, `genQueries_eq`, `genQueries_eq_count`,
  `genQueries_tapeOfCoins`, `genQueries_eq_queries`, `genQueries_tapeOfCoins_eq_queries`,
  `genQueries_law`, `generate_genQueries_law` (joint law of the output and the query count).

## What is proved, and under which hypotheses

There is no `sorry` and no axiom beyond `propext`, `Classical.choice`, `Quot.sound`.  The only
hypothesis beyond the standing ones (`[Finite α] [Finite Q]`, the weights `h` with `hpos`,
`hmono`) is the bound `hN : ∀ q, A.level q ≤ N` on the levels; E0 and E2 do not need it.

## Deviations from the suggested statements (none changes the meaning)

* `tapeOfCoins` takes the automaton and the tape length explicitly (`A.tapeOfCoins N ξ`) and
  `coinsOfTape` takes the automaton and the independence relation explicitly
  (`A.coinsOfTape I ω`): they are not determined by the other arguments.
* `coinsOfTape` is written with `Node.ctrans x hx`, the canonical transition of `x` as an
  element of `A.Trans`; it unfolds to `⟨(x.par.state, (x.canonTrans hx).2, x.state), x.δ_par hx⟩`.
* `generate_eq_of_coinsOfTape` (E2) is proved without the bound `hN`.
* `generate_event` (E5 c) is proved for an arbitrary set `F`, through `map_coinsOfTape` rather
  than through `generate_law`, so that no measurability of `F` is needed.
* Generic facts about `WTree` live in the namespace `AlgEquiv` to avoid clashes with other
  files.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

namespace CountingToSampling

/-! ## Retained nodes of a weighted tree -/

namespace AlgEquiv

variable {V : Type*} (T : WTree V)

/-- The root is retained under every coin assignment. -/
lemma retained_root (ξ : V → Bool) : T.Retained ξ T.root := fun _ ha hne =>
  absurd (T.anc_root_iff.1 ha) hne

/-- A non-root node is retained iff its parent is retained and its own coin is `true`. -/
lemma retained_iff_par (ξ : V → Bool) {x : V} (hx : x ≠ T.root) :
    T.Retained ξ x ↔ T.Retained ξ (T.par x) ∧ ξ x = true := by
  constructor
  · intro hr
    exact ⟨fun a ha hne => hr a (T.anc_par ha) hne, hr x (T.anc_refl x) hx⟩
  · rintro ⟨hp, hξ⟩ a ha hne
    rcases T.anc_iff.1 ha with rfl | ha'
    · exact hξ
    · exact hp a ha' hne

/-- The coin of the root is the Dirac mass at `true`: it charges every set containing
`true`. -/
lemma bernoulli_root_of_mem {s : Set Bool} (hs : true ∈ s) :
    bernoulliMeasure true false (⟨T.ρ T.root, T.ρ_mem T.root⟩ : unitInterval) s = 1 := by
  have h1 : (⟨T.ρ T.root, T.ρ_mem T.root⟩ : unitInterval) = 1 := Subtype.ext T.ρ_root
  rw [h1, bernoulliMeasure_one]
  exact Measure.dirac_apply_of_mem hs

/-- The coin of the root is the Dirac mass at `true`: a set without `true` is null. -/
lemma bernoulli_root_of_notMem {s : Set Bool} (hs : true ∉ s) :
    bernoulliMeasure true false (⟨T.ρ T.root, T.ρ_mem T.root⟩ : unitInterval) s = 0 := by
  have h1 : (⟨T.ρ T.root, T.ρ_mem T.root⟩ : unitInterval) = 1 := Subtype.ext T.ρ_root
  rw [h1, bernoulliMeasure_one, Measure.dirac_apply, Set.indicator_of_notMem hs]

end AlgEquiv

namespace LNFA

/-! ## Canonical pairs -/

section Nodes

variable {α Q : Type*} {A : LNFA α Q} {I : Indep α}

namespace Node

/-- The canonical transition of a non-root node, as a transition of the automaton: from the
state of the parent, with the canonical letter, into the state of the node. -/
def ctrans (x : A.Node I) (hx : x ≠ A.root I) : A.Trans :=
  ⟨(x.par.state, (x.canonTrans hx).2, x.state), x.δ_par hx⟩

@[simp] lemma ctrans_src (x : A.Node I) (hx : x ≠ A.root I) :
    (x.ctrans hx).src = x.par.state := rfl

@[simp] lemma ctrans_letter (x : A.Node I) (hx : x ≠ A.root I) :
    (x.ctrans hx).letter = (x.canonTrans hx).2 := rfl

@[simp] lemma ctrans_tgt (x : A.Node I) (hx : x ≠ A.root I) :
    (x.ctrans hx).tgt = x.state := rfl

/-- A node is the node of the word `can (par x) · a`, where `a` is its canonical letter. -/
lemma nodeOf_can_par_snoc (x : A.Node I) (hx : x ≠ A.root I) :
    nodeOf I (x.par.reach_can.snoc (x.δ_par hx)) = x :=
  Node.ext rfl (by rw [nodeOf_trace, Trace.mk_append, x.par.mk_can, x.par_trace_mul hx])

/-- A node is determined by its state and its canonical word. -/
lemma nodeOf_eq_of_can {x : A.Node I} {q : Q} {w : List α} (hw : A.Reach q w)
    (hs : x.state = q) (hc : x.can = w) : nodeOf I hw = x := by
  subst hs hc
  exact x.eq_nodeOf_can.symm

/-- The canonical word is injective on the nodes of one state. -/
lemma can_inj {x y : A.Node I} (hs : x.state = y.state) (hc : x.can = y.can) : x = y :=
  Node.ext hs (by rw [← x.mk_can, ← y.mk_can, hc])

/-- The membership query succeeds on the canonical pair of a non-root node. -/
lemma childTest_ctrans (x : A.Node I) (hx : x ≠ A.root I) :
    A.ChildTest I x.par.can (x.ctrans hx).src (x.ctrans hx).letter (x.ctrans hx).tgt := by
  refine (isCanon_nodeOf_iff x.par.reach_can (x.δ_par hx)).1 ?_
  rw [x.nodeOf_can_par_snoc hx, x.par_state hx]
  exact x.isCanon_canonTrans hx

/-- If the membership query succeeds on a canonical word `can x'` and a transition `τ` leaving
the state of `x'`, then `(τ, can x')` is the canonical pair of a child `x` of `x'`. -/
lemma exists_child {x' : A.Node I} {τ : A.Trans} (hs : x'.state = τ.src)
    (hct : A.ChildTest I x'.can τ.src τ.letter τ.tgt) :
    ∃ (x : A.Node I) (hx : x ≠ A.root I), x.par = x' ∧ x.ctrans hx = τ := by
  have hr : A.Reach τ.src x'.can := hs ▸ x'.reach_can
  have hcan : (nodeOf I (hr.snoc τ.δ)).IsCanon τ.src τ.letter :=
    (isCanon_nodeOf_iff hr τ.δ).2 hct
  have hx : nodeOf I (hr.snoc τ.δ) ≠ A.root I := hcan.1.ne_root
  have hpar : (nodeOf I (hr.snoc τ.δ)).par = x' :=
    (hcan.par_eq hr rfl).trans (nodeOf_eq_of_can hr hs rfl)
  refine ⟨_, hx, hpar, Subtype.ext ?_⟩
  show ((nodeOf I (hr.snoc τ.δ)).par.state, ((nodeOf I (hr.snoc τ.δ)).canonTrans hx).2,
    (nodeOf I (hr.snoc τ.δ)).state) = τ.1
  rw [hpar, hcan.canonTrans_eq hx, hs]
  rfl

end Node

end Nodes

variable {α Q : Type*} [Finite α] [Finite Q] {A : LNFA α Q} {I : Indep α}

/-! ## Unfolding the procedure -/

section Unfold

variable {N : ℕ} {ω : A.Tape N} {i : ℕ} {q : Q} {w : List α}

lemma mem_generate_zero : w ∈ A.generate I ω 0 q ↔ q = A.init ∧ w = [] := by
  unfold generate
  by_cases hq : q = A.init
  · rw [ite_eq_left hq, Finset.mem_singleton]
    exact ⟨fun h => ⟨hq, h⟩, fun h => h.2⟩
  · rw [ite_eq_right hq]
    exact ⟨fun h => absurd h (Finset.notMem_empty _), fun h => absurd h.1 hq⟩

lemma generate_succ_of_ne (hq : A.level q ≠ i + 1) :
    A.generate I ω (i + 1) q = A.generate I ω i q := by
  rw [generate]
  exact ite_eq_right hq

lemma mem_generate_succ (hq : A.level q = i + 1) :
    w ∈ A.generate I ω (i + 1) q ↔
      ∃ τ : A.Trans, τ.tgt = q ∧ ∃ w', w' ∈ A.generate I ω i τ.src ∧
        A.ChildTest I w' τ.src τ.letter q ∧ ω.coin τ w' = true ∧ w' ++ [τ.letter] = w := by
  rw [generate]
  classical
  beta_reduce
  rw [ite_eq_left hq, Finset.mem_biUnion]
  constructor
  · rintro ⟨τ, -, hτ⟩
    by_cases ht : τ.tgt = q
    · rw [ite_eq_left ht] at hτ
      obtain ⟨w', hw', rfl⟩ := Finset.mem_image.1 hτ
      obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hw'
      exact ⟨τ, ht, w', h1, h2, h3, rfl⟩
    · rw [ite_eq_right ht] at hτ
      exact absurd hτ (Finset.notMem_empty _)
  · rintro ⟨τ, ht, w', h1, h2, h3, rfl⟩
    refine ⟨τ, Finset.mem_univ _, ?_⟩
    rw [ite_eq_left ht]
    exact Finset.mem_image.2 ⟨w', Finset.mem_filter.2 ⟨h1, h2, h3⟩, rfl⟩

end Unfold

/-! ## E0: basic facts about the procedure -/

/-- **E0 (a).**  Every word in the sample set of `q` after `i` levels reaches `q`, and `q` has
level at most `i`. -/
theorem reach_of_mem_generate {N : ℕ} (ω : A.Tape N) {i : ℕ} {q : Q} {w : List α}
    (hw : w ∈ A.generate I ω i q) : A.Reach q w ∧ A.level q ≤ i := by
  induction i generalizing q w with
  | zero =>
    obtain ⟨rfl, rfl⟩ := mem_generate_zero.1 hw
    exact ⟨Reach.nil, A.level_init.le⟩
  | succ i ih =>
    by_cases hq : A.level q = i + 1
    · obtain ⟨τ, rfl, w', hw', -, -, rfl⟩ := (mem_generate_succ hq).1 hw
      exact ⟨(ih hw').1.snoc τ.δ, hq.le⟩
    · rw [generate_succ_of_ne hq] at hw
      exact ⟨(ih hw).1, (ih hw).2.trans (Nat.le_succ i)⟩

/-- **E0 (a).**  The sample set of a state of level greater than `i` is empty after `i`
levels. -/
theorem generate_eq_empty {N : ℕ} (ω : A.Tape N) {i : ℕ} {q : Q} (hq : i < A.level q) :
    A.generate I ω i q = ∅ :=
  Finset.eq_empty_of_forall_notMem fun _ hw =>
    absurd (reach_of_mem_generate ω hw).2 (not_le.2 hq)

/-- **E0 (b).**  The sample set of `q` does not change after level `level q`. -/
theorem generate_stable {N : ℕ} (ω : A.Tape N) {i j : ℕ} {q : Q} (hq : A.level q ≤ i)
    (hij : i ≤ j) : A.generate I ω j q = A.generate I ω i q := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hj ih => rw [generate_succ_of_ne (by omega), ih]

/-- Every word in a sample set of the procedure is the canonical word of a node. -/
lemma exists_can_of_mem_generate {N : ℕ} (ω : A.Tape N) {i : ℕ} {q : Q} {w : List α}
    (hw : w ∈ A.generate I ω i q) : ∃ x : A.Node I, x.state = q ∧ x.can = w := by
  induction i generalizing q w with
  | zero =>
    obtain ⟨rfl, rfl⟩ := mem_generate_zero.1 hw
    exact ⟨A.root I, rfl, Node.can_root⟩
  | succ i ih =>
    by_cases hq : A.level q = i + 1
    · obtain ⟨τ, rfl, w', hw', hct, -, rfl⟩ := (mem_generate_succ hq).1 hw
      obtain ⟨x', hs, rfl⟩ := ih hw'
      obtain ⟨x, hx, rfl, rfl⟩ := Node.exists_child hs hct
      exact ⟨x, rfl, x.can_of_ne_root hx⟩
    · rw [generate_succ_of_ne hq] at hw
      exact ih hw

/-! ## E1: the deterministic coupling -/

open Classical in
/-- The tape that gives the pair `(τ, w)` the coin of the node it leads to. -/
def tapeOfCoins (A : LNFA α Q) {I : Indep α} (N : ℕ) (ξ : A.Node I → Bool) : A.Tape N :=
  fun pr => if hw : A.Reach pr.1.src pr.2.1 then ξ (nodeOf I (hw.snoc pr.1.δ)) else false

omit [Finite α] [Finite Q] in
lemma Tape.coin_of_not_le {N : ℕ} (ω : A.Tape N) (τ : A.Trans) {w : List α}
    (hw : ¬ w.length ≤ N) : ω.coin τ w = false := by
  rw [Tape.coin, dite_eq_right hw]

omit [Finite α] [Finite Q] in
lemma Tape.coin_of_le {N : ℕ} (ω : A.Tape N) (τ : A.Trans) {w : List α}
    (hw : w.length ≤ N) : ω.coin τ w = ω (τ, ⟨w, hw⟩) := by
  rw [Tape.coin, dite_eq_left hw]

omit [Finite α] [Finite Q] in
/-- On the coupled tape, the coin of the canonical pair of `x` is the coin of `x`, provided the
pair is on the tape. -/
lemma coin_tapeOfCoins_ctrans {N : ℕ} (ξ : A.Node I → Bool) (x : A.Node I)
    (hx : x ≠ A.root I) (hlen : x.par.can.length ≤ N) :
    (A.tapeOfCoins N ξ).coin (x.ctrans hx) x.par.can = ξ x := by
  classical
  rw [Tape.coin_of_le _ _ hlen]
  show (if hw : A.Reach x.par.state x.par.can then
    ξ (nodeOf I (hw.snoc (x.ctrans hx).δ)) else false) = ξ x
  rw [dite_eq_left x.par.reach_can]
  exact congrArg ξ (x.nodeOf_can_par_snoc hx)

omit [Finite α] [Finite Q] in
lemma Node.length_can_le {N : ℕ} (hN : ∀ q, A.level q ≤ N) (x : A.Node I) :
    x.can.length ≤ N :=
  x.reach_can.length_eq.le.trans (hN _)

section E1

variable {h : Q → ℝ} {hpos : ∀ q, 0 < h q} {hmono : ∀ {p a q}, A.δ p a q → h p ≤ h q}

lemma mem_modelFamily {ξ : A.Node I → Bool} {q : Q} {w : List α} :
    w ∈ A.modelFamily I h hpos hmono ξ q ↔
      ∃ x : A.Node I, x.state = q ∧ (A.canonTree I h hpos hmono).Retained ξ x ∧ x.can = w := by
  simp only [modelFamily, Finset.mem_image, Finset.mem_filter, mem_nodesAt, and_assoc]

lemma mem_generate_tapeOfCoins {N : ℕ} (hN : ∀ q, A.level q ≤ N) (ξ : A.Node I → Bool)
    (i : ℕ) (q : Q) (w : List α) (hq : A.level q ≤ i) :
    w ∈ A.generate I (A.tapeOfCoins N ξ) i q ↔
      ∃ x : A.Node I, x.state = q ∧ (A.canonTree I h hpos hmono).Retained ξ x ∧ x.can = w := by
  induction i generalizing q w with
  | zero =>
    rw [mem_generate_zero]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨A.root I, rfl, AlgEquiv.retained_root _ ξ, Node.can_root⟩
    · rintro ⟨x, rfl, -, rfl⟩
      obtain rfl : x = A.root I := Node.eq_root_of_level (Nat.le_zero.1 hq)
      exact ⟨rfl, Node.can_root⟩
  | succ i ih =>
    by_cases hq' : A.level q = i + 1
    · rw [mem_generate_succ hq']
      constructor
      · rintro ⟨τ, rfl, w', hw', hct, hcoin, rfl⟩
        have hlev : A.level τ.src ≤ i := by have := A.level_δ τ.δ; omega
        obtain ⟨x', hs, hret, rfl⟩ := (ih τ.src w' hlev).1 hw'
        obtain ⟨x, hx, rfl, rfl⟩ := Node.exists_child hs hct
        rw [coin_tapeOfCoins_ctrans ξ x hx (x.par.length_can_le hN)] at hcoin
        exact ⟨x, rfl, (AlgEquiv.retained_iff_par (A.canonTree I h hpos hmono) ξ hx).2
          ⟨hret, hcoin⟩, x.can_of_ne_root hx⟩
      · rintro ⟨x, rfl, hret, rfl⟩
        have hx : x ≠ A.root I := by
          rintro rfl
          rw [root_state, A.level_init] at hq'
          omega
        obtain ⟨hretp, hξ⟩ :=
          (AlgEquiv.retained_iff_par (A.canonTree I h hpos hmono) ξ hx).1 hret
        have hlev : A.level x.par.state ≤ i := by have := x.level_par hx; omega
        refine ⟨x.ctrans hx, rfl, x.par.can, (ih _ _ hlev).2 ⟨x.par, rfl, hretp, rfl⟩,
          x.childTest_ctrans hx, ?_, (x.can_of_ne_root hx).symm⟩
        rw [coin_tapeOfCoins_ctrans ξ x hx (x.par.length_can_le hN)]
        exact hξ
    · rw [generate_succ_of_ne hq']
      exact ih q w (by omega)

/-- **E1 (deterministic coupling).**  On the tape `tapeOfCoins ξ`, the procedure returns, for
every state `q` of level at most `i`, the canonical words of the retained nodes with state
`q`. -/
theorem generate_tapeOfCoins {N : ℕ} (hN : ∀ q, A.level q ≤ N) (ξ : A.Node I → Bool) {i : ℕ}
    {q : Q} (hq : A.level q ≤ i) :
    A.generate I (A.tapeOfCoins N ξ) i q = A.modelFamily I h hpos hmono ξ q := by
  ext w
  rw [mem_generate_tapeOfCoins hN ξ i q w hq, mem_modelFamily]

end E1

/-! ## E2: only the coins of the canonical pairs are read -/

open Classical in
/-- The node coins read off a tape: the coin of a non-root node `x` is the coin of the pair of
the canonical transition of `x` and the canonical word of the parent of `x`. -/
def coinsOfTape (A : LNFA α Q) (I : Indep α) {N : ℕ} (ω : A.Tape N) : A.Node I → Bool :=
  fun x => if hx : x = A.root I then true else ω.coin (x.ctrans hx) x.par.can

omit [Finite α] [Finite Q] in
@[simp] lemma coinsOfTape_root {N : ℕ} (ω : A.Tape N) :
    A.coinsOfTape I ω (A.root I) = true := by
  rw [coinsOfTape, dite_eq_left rfl]

omit [Finite α] [Finite Q] in
lemma coinsOfTape_of_ne_root {N : ℕ} (ω : A.Tape N) (x : A.Node I) (hx : x ≠ A.root I) :
    A.coinsOfTape I ω x = ω.coin (x.ctrans hx) x.par.can := by
  rw [coinsOfTape, dite_eq_right hx]

omit [Finite α] [Finite Q] in
/-- On a canonical pair the tape `ω` and the tape coupled to `coinsOfTape ω` agree. -/
lemma coin_tapeOfCoins_coinsOfTape {N : ℕ} (ω : A.Tape N) (x : A.Node I)
    (hx : x ≠ A.root I) :
    (A.tapeOfCoins N (A.coinsOfTape I ω)).coin (x.ctrans hx) x.par.can =
      ω.coin (x.ctrans hx) x.par.can := by
  by_cases hlen : x.par.can.length ≤ N
  · rw [coin_tapeOfCoins_ctrans _ x hx hlen, coinsOfTape_of_ne_root ω x hx]
  · rw [Tape.coin_of_not_le _ _ hlen, Tape.coin_of_not_le _ _ hlen]

/-- **E2.**  The run on a tape `ω` is the run on the tape coupled to the node coins read off
`ω`: the procedure only reads the coins of canonical pairs.  (No bound on the levels is
needed.) -/
theorem generate_eq_of_coinsOfTape {N : ℕ} (ω : A.Tape N) (i : ℕ) :
    A.generate I ω i = A.generate I (A.tapeOfCoins N (A.coinsOfTape I ω)) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    funext q
    by_cases hq : A.level q = i + 1
    · ext w
      rw [mem_generate_succ hq, mem_generate_succ hq, ← ih]
      refine exists_congr fun τ => and_congr_right fun hτ => exists_congr fun w' =>
        and_congr_right fun hw' => and_congr_right fun hct => and_congr_left' ?_
      subst hτ
      obtain ⟨x', hs, rfl⟩ := exists_can_of_mem_generate ω hw'
      obtain ⟨x, hx, rfl, rfl⟩ := Node.exists_child hs hct
      rw [coin_tapeOfCoins_coinsOfTape ω x hx]
    · rw [generate_succ_of_ne hq, generate_succ_of_ne hq, ih]

section E12

variable {h : Q → ℝ} {hpos : ∀ q, 0 < h q} {hmono : ∀ {p a q}, A.δ p a q → h p ≤ h q}

/-- **E1 + E2.**  For every tape, the sample set of a state `q` of level at most `i` after `i`
levels is the sample set of the model for the node coins read off the tape. -/
theorem generate_eq_modelFamily {N : ℕ} (hN : ∀ q, A.level q ≤ N) (ω : A.Tape N) {i : ℕ}
    {q : Q} (hq : A.level q ≤ i) :
    A.generate I ω i q = A.modelFamily I h hpos hmono (A.coinsOfTape I ω) q := by
  rw [generate_eq_of_coinsOfTape ω i, generate_tapeOfCoins hN _ hq]

end E12

/-! ## E3: the marginal of the tape measure -/

section E3

variable {N : ℕ}

/-- The tape coordinate of the canonical pair of a non-root node. -/
def tapeIdx (hN : ∀ q, A.level q ≤ N) (x : {x : A.Node I // x ≠ A.root I}) :
    A.Trans × WordsLE α N :=
  (x.1.ctrans x.2, ⟨x.1.par.can, x.1.par.length_can_le hN⟩)

omit [Finite α] [Finite Q] in
/-- Distinct non-root nodes read distinct tape coordinates. -/
lemma tapeIdx_injective (hN : ∀ q, A.level q ≤ N) :
    Function.Injective (tapeIdx (I := I) hN) := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
  have h1 : x.ctrans hx = y.ctrans hy := congrArg Prod.fst hxy
  have h2 : x.par.can = y.par.can := congrArg (fun pr => pr.2.1) hxy
  have hs : x.state = y.state := congrArg Trans.tgt h1
  have hl : (x.canonTrans hx).2 = (y.canonTrans hy).2 := congrArg Trans.letter h1
  refine Subtype.ext (Node.can_inj hs ?_)
  rw [x.can_of_ne_root hx, y.can_of_ne_root hy, h2, hl]

omit [Finite α] [Finite Q] in
/-- The coin of a non-root node read off the tape is the coin of its tape coordinate. -/
lemma coinsOfTape_eq_tapeIdx (hN : ∀ q, A.level q ≤ N) (ω : A.Tape N)
    (x : {x : A.Node I // x ≠ A.root I}) : A.coinsOfTape I ω x.1 = ω (tapeIdx hN x) := by
  rw [coinsOfTape_of_ne_root ω x.1 x.2, Tape.coin_of_le _ _ (x.1.par.length_can_le hN)]
  rfl

end E3

section Law

variable {h : Q → ℝ} {hpos : ∀ q, 0 < h q} {hmono : ∀ {p a q}, A.δ p a q → h p ≤ h q}
  {N : ℕ}

/-- **E3 (marginal of the tape measure).**  Under the law of the tape, the node coins read off
the tape have the law `coins` of the canonical tree: they are independent, the coin of a
non-root node `x` is `true` with probability `h (state (par x)) / h (state x)`, and the coin of
the root is `true`. -/
theorem map_coinsOfTape (hN : ∀ q, A.level q ≤ N) :
    (A.tapeMeasure h hpos hmono N).map (A.coinsOfTape I) =
      (A.canonTree I h hpos hmono).coins := by
  classical
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (measurable_of_finite _) (MeasurableSet.univ_pi hs)]
  by_cases htrue : true ∈ s (A.root I)
  · -- the preimage of the box is a box in the tape coordinates
    let t : A.Trans × WordsLE α N → Set Bool :=
      fun pr => {b | ∀ x, tapeIdx (I := I) hN x = pr → b ∈ s x.1}
    have hpre : A.coinsOfTape I ⁻¹' Set.pi Set.univ s = Set.pi Set.univ t := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
      constructor
      · intro hω pr x hx
        rw [← hx, ← coinsOfTape_eq_tapeIdx hN ω x]
        exact hω x.1
      · intro hω x
        by_cases hx : x = A.root I
        · rw [hx, coinsOfTape_root]
          exact htrue
        · rw [coinsOfTape_eq_tapeIdx hN ω ⟨x, hx⟩]
          exact hω _ ⟨x, hx⟩ rfl
    rw [hpre, tapeMeasure, Measure.pi_pi]
    have e1 : ∏ x : {x : A.Node I // x ≠ A.root I},
          bernoulliMeasure true false (⟨(A.canonTree I h hpos hmono).ρ x.1,
            (A.canonTree I h hpos hmono).ρ_mem x.1⟩ : unitInterval) (s x.1) =
        ∏ pr : A.Trans × WordsLE α N,
          bernoulliMeasure true false (⟨h pr.1.src / h pr.1.tgt,
            ratio_mem hpos hmono pr.1⟩ : unitInterval) (t pr) := by
      refine Fintype.prod_of_injective (tapeIdx hN) (tapeIdx_injective hN) _ _ ?_ ?_
      · intro pr hpr
        have ht : t pr = Set.univ := Set.eq_univ_of_forall fun b x hx => absurd ⟨x, hx⟩ hpr
        rw [ht, measure_univ]
      · intro x
        have ht : t (tapeIdx hN x) = s x.1 := by
          ext b
          refine ⟨fun hb => hb x rfl, fun hb y hy => ?_⟩
          rw [tapeIdx_injective hN hy]
          exact hb
        rw [ht]
        rfl
    have e2 : ∏ x : {x : A.Node I // x ≠ A.root I},
          bernoulliMeasure true false (⟨(A.canonTree I h hpos hmono).ρ x.1,
            (A.canonTree I h hpos hmono).ρ_mem x.1⟩ : unitInterval) (s x.1) =
        ∏ x : A.Node I,
          bernoulliMeasure true false (⟨(A.canonTree I h hpos hmono).ρ x,
            (A.canonTree I h hpos hmono).ρ_mem x⟩ : unitInterval) (s x) := by
      refine Fintype.prod_of_injective Subtype.val Subtype.val_injective _ _ ?_ fun _ => rfl
      intro x hx
      have hxr : x = A.root I := by
        by_contra hne
        exact hx ⟨⟨x, hne⟩, rfl⟩
      rw [hxr]
      exact AlgEquiv.bernoulli_root_of_mem (A.canonTree I h hpos hmono) htrue
    exact e1.symm.trans e2
  · have hpre : (A.coinsOfTape I : A.Tape N → A.Node I → Bool) ⁻¹' Set.pi Set.univ s = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => htrue ?_
      have := hω (A.root I) (Set.mem_univ _)
      rwa [coinsOfTape_root] at this
    rw [hpre, measure_empty]
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ (A.root I))
      (AlgEquiv.bernoulli_root_of_notMem (A.canonTree I h hpos hmono) htrue)

/-- **Transfer principle.**  Any quantity of a run that is a function of the node coins read
off the tape has, under the law of the tape, the law of that function under the coin measure of
the canonical tree.  (No measurability hypothesis: the coin space is finite.) -/
theorem tape_law_comp (hN : ∀ q, A.level q ≤ N) {β : Type*} [MeasurableSpace β]
    (Φ : (A.Node I → Bool) → β) :
    (A.tapeMeasure h hpos hmono N).map (fun ω => Φ (A.coinsOfTape I ω)) =
      (A.canonTree I h hpos hmono).coins.map Φ := by
  rw [← map_coinsOfTape hN, Measure.map_map (measurable_of_finite _) (measurable_of_finite _)]
  rfl

/-! ## E4: the law of the output -/

/-- The output of the procedure is the model family of the coins read off the tape. -/
lemma generate_eq_modelFamily_fun (hN : ∀ q, A.level q ≤ N) (ω : A.Tape N) :
    A.generate I ω N = A.modelFamily I h hpos hmono (A.coinsOfTape I ω) :=
  funext fun q => generate_eq_modelFamily hN ω (hN q)

/-- **E4 (main theorem).**  The family of sample sets returned by the generation procedure on a
random tape has the same law as the family of sample sets of the percolation model on the
canonical tree. -/
theorem generate_law (hN : ∀ q, A.level q ≤ N) :
    (A.tapeMeasure h hpos hmono N).map (fun ω => A.generate I ω N) =
      (A.canonTree I h hpos hmono).coins.map (A.modelFamily I h hpos hmono) := by
  have hfun : (fun ω : A.Tape N => A.generate I ω N) =
      fun ω => A.modelFamily I h hpos hmono (A.coinsOfTape I ω) :=
    funext fun ω => generate_eq_modelFamily_fun hN ω
  rw [hfun]
  exact tape_law_comp hN (A.modelFamily I h hpos hmono)

/-! ## E5: corollaries -/

/-- **E5 (a).**  The size of the sample set of `q` in the model is the number of retained nodes
with state `q`. -/
theorem card_modelFamily (ξ : A.Node I → Bool) (q : Q) :
    (A.modelFamily I h hpos hmono ξ q).card =
      (A.canonTree I h hpos hmono).count (A.nodesAt I q) ξ := by
  classical
  rw [modelFamily, WTree.count]
  refine Finset.card_image_of_injOn fun x hx y hy hxy => Node.can_inj ?_ hxy
  exact (mem_nodesAt.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).1).trans
    (mem_nodesAt.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).1).symm

/-- The sizes of the sample sets after `i` levels, as a function of the coins read off the
tape. -/
lemma card_generate (hN : ∀ q, A.level q ≤ N) (ω : A.Tape N) (i : ℕ) (q : Q) :
    (A.generate I ω i q).card =
      if A.level q ≤ i then
        (A.canonTree I h hpos hmono).count (A.nodesAt I q) (A.coinsOfTape I ω)
      else 0 := by
  by_cases hq : A.level q ≤ i
  · rw [ite_eq_left hq, generate_eq_modelFamily (h := h) (hpos := hpos) (hmono := hmono) hN ω hq,
      card_modelFamily]
  · rw [ite_eq_right hq, generate_eq_empty ω (not_le.1 hq), Finset.card_empty]

/-- **E5 (b)**, for every `i`.  The law of the sizes of the sample sets after `i` levels. -/
theorem generate_card_law' (hN : ∀ q, A.level q ≤ N) (i : ℕ) :
    (A.tapeMeasure h hpos hmono N).map (fun ω q => (A.generate I ω i q).card) =
      (A.canonTree I h hpos hmono).coins.map (fun ξ q =>
        if A.level q ≤ i then (A.canonTree I h hpos hmono).count (A.nodesAt I q) ξ else 0) := by
  have hfun : (fun (ω : A.Tape N) q => (A.generate I ω i q).card) =
      fun ω => (fun (ξ : A.Node I → Bool) q =>
        if A.level q ≤ i then (A.canonTree I h hpos hmono).count (A.nodesAt I q) ξ else 0)
        (A.coinsOfTape I ω) :=
    funext fun ω => funext fun q => card_generate hN ω i q
  rw [hfun]
  exact tape_law_comp hN (fun (ξ : A.Node I → Bool) q =>
    if A.level q ≤ i then (A.canonTree I h hpos hmono).count (A.nodesAt I q) ξ else 0)

/-- **E5 (b).**  The law of the sizes of the sample sets after `i ≤ N` levels.  (The hypothesis
`i ≤ N` is not needed, see `generate_card_law'`.) -/
theorem generate_card_law (hN : ∀ q, A.level q ≤ N) {i : ℕ} (_hi : i ≤ N) :
    (A.tapeMeasure h hpos hmono N).map (fun ω q => (A.generate I ω i q).card) =
      (A.canonTree I h hpos hmono).coins.map (fun ξ q =>
        if A.level q ≤ i then (A.canonTree I h hpos hmono).count (A.nodesAt I q) ξ else 0) :=
  generate_card_law' hN i

/-- **E5 (c).**  Every event of the output of the procedure has the probability of the
corresponding event of the model.  (No measurability hypothesis on `F`.) -/
theorem generate_event (hN : ∀ q, A.level q ≤ N) (F : Set (Q → Finset (List α))) :
    (A.tapeMeasure h hpos hmono N).real {ω | A.generate I ω N ∈ F} =
      (A.canonTree I h hpos hmono).coins.real {ξ | A.modelFamily I h hpos hmono ξ ∈ F} := by
  rw [← map_coinsOfTape hN,
    map_measureReal_apply (measurable_of_finite (A.coinsOfTape I)) (Set.toFinite _).measurableSet]
  congr 1
  ext ω
  show A.generate I ω N ∈ F ↔ A.modelFamily I h hpos hmono (A.coinsOfTape I ω) ∈ F
  rw [generate_eq_modelFamily_fun (h := h) (hpos := hpos) (hmono := hmono) hN ω]

/-- **E5 (d).**  The number of membership queries of a full run: one for every transition and
every word in the sample set of its source. -/
theorem genQueries_eq (hN : ∀ q, A.level q ≤ N) (ω : A.Tape N) :
    A.genQueries I ω N = ∑ τ : A.Trans, (A.generate I ω N τ.src).card := by
  unfold genQueries
  exact Finset.sum_congr rfl fun τ _ => ite_eq_left (hN _)

/-- **E5 (d).**  The number of membership queries of a full run on an arbitrary tape, in terms
of the node coins read off the tape. -/
theorem genQueries_eq_count (hN : ∀ q, A.level q ≤ N) (ω : A.Tape N) :
    A.genQueries I ω N =
      ∑ τ : A.Trans,
        (A.canonTree I h hpos hmono).count (A.nodesAt I τ.src) (A.coinsOfTape I ω) := by
  rw [genQueries_eq hN]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [generate_eq_modelFamily (h := h) (hpos := hpos) (hmono := hmono) hN ω (hN _),
    card_modelFamily]

/-- **E5 (d).**  Under the coupling of E1, the number of membership queries is the number of
pairs of a transition and a retained node with the state of its source. -/
theorem genQueries_tapeOfCoins (hN : ∀ q, A.level q ≤ N) (ξ : A.Node I → Bool) :
    A.genQueries I (A.tapeOfCoins N ξ) N =
      ∑ τ : A.Trans, (A.canonTree I h hpos hmono).count (A.nodesAt I τ.src) ξ := by
  rw [genQueries_eq hN]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [generate_tapeOfCoins (h := h) (hpos := hpos) (hmono := hmono) hN ξ (hN _),
    card_modelFamily]

/-- The number of membership queries of a full run is the quantity `queries` of
`CountingToSampling.Main`, evaluated at the node coins read off the tape. -/
theorem genQueries_eq_queries (hN : ∀ q, A.level q ≤ N) (ω : A.Tape N) :
    (A.genQueries I ω N : ℝ) = A.queries I h hpos hmono (A.coinsOfTape I ω) := by
  rw [genQueries_eq_count (h := h) (hpos := hpos) (hmono := hmono) hN ω, Nat.cast_sum]
  rfl

/-- Under the coupling of E1, the number of membership queries is the quantity `queries` of
`CountingToSampling.Main`. -/
theorem genQueries_tapeOfCoins_eq_queries (hN : ∀ q, A.level q ≤ N) (ξ : A.Node I → Bool) :
    (A.genQueries I (A.tapeOfCoins N ξ) N : ℝ) = A.queries I h hpos hmono ξ := by
  rw [genQueries_tapeOfCoins (h := h) (hpos := hpos) (hmono := hmono) hN ξ, Nat.cast_sum]
  rfl

/-- The joint law of the output and the number of membership queries of a run is the joint law
of the sample sets and of `queries` in the model. -/
theorem generate_genQueries_law (hN : ∀ q, A.level q ≤ N) :
    (A.tapeMeasure h hpos hmono N).map
        (fun ω => (A.generate I ω N, (A.genQueries I ω N : ℝ))) =
      (A.canonTree I h hpos hmono).coins.map
        (fun ξ => (A.modelFamily I h hpos hmono ξ, A.queries I h hpos hmono ξ)) := by
  have hfun : (fun ω : A.Tape N => (A.generate I ω N, (A.genQueries I ω N : ℝ))) =
      fun ω => (fun ξ : A.Node I → Bool =>
        (A.modelFamily I h hpos hmono ξ, A.queries I h hpos hmono ξ)) (A.coinsOfTape I ω) :=
    funext fun ω => Prod.ext
      (generate_eq_modelFamily_fun (h := h) (hpos := hpos) (hmono := hmono) hN ω)
      (genQueries_eq_queries (h := h) (hpos := hpos) (hmono := hmono) hN ω)
  rw [hfun]
  exact tape_law_comp hN (fun ξ : A.Node I → Bool =>
    (A.modelFamily I h hpos hmono ξ, A.queries I h hpos hmono ξ))

/-- The law of the number of membership queries of a run. -/
theorem genQueries_law (hN : ∀ q, A.level q ≤ N) :
    (A.tapeMeasure h hpos hmono N).map (fun ω => (A.genQueries I ω N : ℝ)) =
      (A.canonTree I h hpos hmono).coins.map (A.queries I h hpos hmono) := by
  have hfun : (fun ω : A.Tape N => (A.genQueries I ω N : ℝ)) =
      fun ω => A.queries I h hpos hmono (A.coinsOfTape I ω) :=
    funext fun ω => genQueries_eq_queries hN ω
  rw [hfun]
  exact tape_law_comp hN _

end Law

end LNFA

end CountingToSampling

open CountingToSampling CountingToSampling.LNFA in
#print axioms reach_of_mem_generate
open CountingToSampling CountingToSampling.LNFA in
#print axioms generate_stable
open CountingToSampling CountingToSampling.LNFA in
#print axioms generate_tapeOfCoins
open CountingToSampling CountingToSampling.LNFA in
#print axioms generate_eq_of_coinsOfTape
open CountingToSampling CountingToSampling.LNFA in
#print axioms map_coinsOfTape
open CountingToSampling CountingToSampling.LNFA in
#print axioms generate_law
open CountingToSampling CountingToSampling.LNFA in
#print axioms card_modelFamily
open CountingToSampling CountingToSampling.LNFA in
#print axioms generate_card_law
open CountingToSampling CountingToSampling.LNFA in
#print axioms generate_event
open CountingToSampling CountingToSampling.LNFA in
#print axioms genQueries_eq
open CountingToSampling CountingToSampling.LNFA in
#print axioms genQueries_tapeOfCoins
open CountingToSampling CountingToSampling.LNFA in
#print axioms generate_genQueries_law
