import CountingToSampling.AlgorithmEquiv

/-!
# Fresh coins are tape coins (principle of deferred decisions)

Algorithm 1 (`Generate`) of the proof notes flips *a fresh coin* each time a pair of a
transition `τ = (q', s, q)` and a word `w ∈ S(q')` passes the child test.  The procedure
`LNFA.generate` of `CountingToSampling.Algorithm` instead reads the coin of the pair `(τ, w)`
from a random tape with one independent coin per pair (`LNFA.tapeMeasure`).  This file proves
that the two have the same law, so the identification is a theorem and not a convention.

## Part 1: the abstract principle (namespace `FreshCoins`)

Let `ι` be a finite type of coin indices with biases `p : ι → unitInterval`, `σ` a measurable
space of states, `need : σ → ι → Prop` (decidable) and `step : σ → ι → Bool → σ`.

* `FreshCoins.seqLaw p need step L s`: the law of the final state of the sequential procedure
  that goes through the list `L` from the state `s`; at the index `i` in the state `s` it draws
  a fresh coin `b` of bias `p i` and moves to `step s i b` if `need s i`, and it moves to
  `step s i false` without drawing otherwise.  Defined by recursion on `L` with `Measure.bind`.
* `FreshCoins.seqLaw_isProbabilityMeasure`, `FreshCoins.seqLaw_cons_of_need` (the law at an
  index that needs a coin is the mixture of the two continuations with weights `p i` and
  `1 - p i`), `FreshCoins.seqLaw_cons_of_not_need`: the definition says what it should.
* `FreshCoins.tapeRun need step tape L s`: the same procedure with the coin of `i` read from
  `tape i`; it is the fold of the proposed statement.
* `FreshCoins.map_update_prod`: resampling one coordinate of a product measure from its own
  marginal does not change the product measure.
* **`FreshCoins.seqLaw_eq_map_tapeRun`**: if `L` has no duplicates, then
  `seqLaw p need step L s₀ = (Measure.pi fun i => bernoulliMeasure true false (p i)).map
  fun tape => tapeRun need step tape L s₀`.
  No hypothesis on `σ` beyond a measurable space (the tape space is finite, so every map out
  of it is measurable); `ι` needs `Fintype` only.

## Part 2: Algorithm 1 (namespace `LNFA`)

* `algInit`, `algNeed`, `algStep`, `algBias`: the state is the family `S : Q → Finset (List α)`
  of sample sets, initially `S(init) = {[]}` and `∅` elsewhere; the indices are the pairs
  `(τ, w) : A.Trans × WordsLE α N`; a coin is needed at `(τ, w)`, `τ = (p, a, q)`, iff
  `w ∈ S p` and `A.ChildTest I w p a q`; the coin `true` inserts `w ++ [a]` into `S q`; the
  bias is `h p / h q`.
* `algLaw I h hpos hmono pairs`: the law of the final family of **Algorithm 1 with fresh
  coins**, the pairs being processed in the order of the list `pairs`.
* `algRun I ω pairs`: the same procedure on the tape `ω`.
* `LevelOrdered pairs`: the order hypothesis (see below); `exists_levelOrdered`.
* **Deterministic lemma** `algRun_eq_generate_level`: if `pairs` contains every pair and is
  sorted by the level of the target, then `algRun I ω pairs q = generate I ω (level q) q` for
  every tape and every state, with no bound on the levels.  `algRun_eq_generate`: if moreover
  all levels are at most `N`, then `algRun I ω pairs = generate I ω N`.
  `algRun_prefix_src`: when a pair is processed, the sample set of its source is final.
* `algLaw_eq_map_algRun`: for `pairs` without duplicates, fresh coins are tape coins.
* **Main theorem `algLaw_eq_map_generate`**: for `hN : ∀ q, A.level q ≤ N` and
  `LevelOrdered pairs`,
  `algLaw I h hpos hmono pairs = (tapeMeasure h hpos hmono N).map fun ω => generate I ω N`.
  The right-hand side is literally the left-hand side of `generate_law`.
* `algLaw_eq_model`: hence Algorithm 1 with fresh coins has the law of the sample sets of the
  percolation model (Lemma 4.2 for the algorithm as written).
* **The variant of the remark in §4** (`algNeed'`, `algStep'`, `algLaw'`): the coin of a pair
  is flipped before the pair is tested, that is, a coin is needed iff `w ∈ S p` and the word is
  inserted iff the coin is `true` and the child test holds.  `algLaw'_eq_algLaw` (for `pairs`
  without duplicates) and `algLaw'_eq_map_generate`: the law is the same.

The number of membership queries of the sequential procedure is treated in
`CountingToSampling.FreshCoinsQueries`.

## Modelling choices

* **A fresh coin** is a draw from `bernoulliMeasure true false (p i)` that is composed with the
  law of the rest of the run by `Measure.bind`; the rest of the run depends on the past only
  through the current state.
* **The loop over `w ∈ S(q')`** is a loop over all words of length at most `N` in a fixed order;
  a word that is not in `S(q')` when its pair is reached is skipped: no coin is drawn and the
  state does not change (`step s i false`, with `algStep S x false = S`).  This is the same loop
  because `S(q')` does not change while the transitions into `q` are processed.
* **The order of the pairs** is a list `pairs` with the hypothesis `LevelOrdered pairs`:
  no duplicates, every pair `(τ, w)` with `|w| ≤ N` occurs, and the list is sorted by
  `level (tgt τ)`, that is, a pair whose transition enters level `i` comes after all pairs whose
  transitions enter lower levels.  The order inside a level is arbitrary; the order of
  Algorithm 1 (states of a level one after the other, transitions in increasing `≺`-order) is a
  special case.  The order of the list is fixed in advance and does not depend on the coins.
* **The assignments `S(q) ← ∅`** are part of the initial state `algInit`.
* **The bound `N` on the word lengths.**  Only words of length at most `N` are on the tape and
  in the list of pairs.  The main theorem assumes `hN : ∀ q, A.level q ≤ N`, as `generate_law`
  does; then every word of every sample set has length at most `N`.
* The child test and equality of states are decided classically (`open Classical`); the child
  test is the oracle query of the algorithm.

There is no `sorry` and no axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

namespace CountingToSampling

namespace FreshCoins

/-! ## The abstract principle -/

section Defs

variable {ι σ : Type*} [MeasurableSpace σ]
  (p : ι → unitInterval) (need : σ → ι → Prop) [∀ s i, Decidable (need s i)]
  (step : σ → ι → Bool → σ)

/-- **The sequential law with fresh coins.**  Starting from the state `s`, go through the list of
indices; at the index `i` in the state `s`: if `need s i`, draw a fresh coin `b` with
`Pr[b = true] = p i` and move to `step s i b`; otherwise move to `step s i false` without
drawing. -/
def seqLaw : List ι → σ → Measure σ
  | [], s => Measure.dirac s
  | i :: L, s =>
      if need s i then
        (bernoulliMeasure true false (p i)).bind fun b => seqLaw L (step s i b)
      else seqLaw L (step s i false)

omit [MeasurableSpace σ] in
/-- **The run on a tape**: the same procedure, with the coin of the index `i` read from the
tape. -/
def tapeRun (tape : ι → Bool) (L : List ι) (s₀ : σ) : σ :=
  L.foldl (fun s i => step s i (if need s i then tape i else false)) s₀

/-- The sequential law is a probability measure. -/
instance seqLaw_isProbabilityMeasure (L : List ι) (s : σ) :
    IsProbabilityMeasure (seqLaw p need step L s) := by
  induction L generalizing s with
  | nil =>
    rw [seqLaw]
    infer_instance
  | cons i L ih =>
    by_cases hn : need s i
    · rw [seqLaw, ite_eq_left hn]
      refine ⟨?_⟩
      rw [Measure.bind_apply MeasurableSet.univ (measurable_of_finite _).aemeasurable]
      simp only [measure_univ, lintegral_one]
    · rw [seqLaw, ite_eq_right hn]
      exact ih _

/-- **A fresh coin.**  At an index that needs a coin, the sequential law is the mixture of the
laws of the two continuations, with weights `p i` (coin `true`) and `1 - p i` (coin `false`). -/
lemma seqLaw_cons_of_need {i : ι} {s : σ} (hn : need s i) (L : List ι) :
    seqLaw p need step (i :: L) s =
      unitInterval.toNNReal (p i) • seqLaw p need step L (step s i true) +
        unitInterval.toNNReal (unitInterval.symm (p i)) •
          seqLaw p need step L (step s i false) := by
  ext S hS
  rw [seqLaw, ite_eq_left hn, Measure.bind_apply hS (measurable_of_finite _).aemeasurable,
    bernoulliMeasure_def, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac, lintegral_dirac]
  rfl

/-- At an index that needs no coin, no coin is drawn. -/
lemma seqLaw_cons_of_not_need {i : ι} {s : σ} (hn : ¬ need s i) (L : List ι) :
    seqLaw p need step (i :: L) s = seqLaw p need step L (step s i false) := by
  rw [seqLaw, ite_eq_right hn]

end Defs

section Principle

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace σ]

/-- Resampling one coordinate of a product measure from its own marginal does not change the
product measure. -/
lemma map_update_prod (μ : ι → Measure Bool) [∀ i, IsProbabilityMeasure (μ i)] (i : ι) :
    ((μ i).prod (Measure.pi μ)).map
      (fun x : Bool × (ι → Bool) => Function.update x.2 i x.1) = Measure.pi μ := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (measurable_of_finite _) (MeasurableSet.univ_pi hs)]
  have hpre : (fun x : Bool × (ι → Bool) => Function.update x.2 i x.1) ⁻¹' Set.pi Set.univ s =
      s i ×ˢ Set.pi Set.univ (Function.update s i Set.univ) := by
    ext ⟨b, t⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
    constructor
    · intro hx
      refine ⟨by simpa using hx i, fun j => ?_⟩
      by_cases hj : j = i
      · subst hj
        simp
      · have := hx j
        rw [Function.update_of_ne hj] at this ⊢
        exact this
    · rintro ⟨hb, ht⟩ j
      by_cases hj : j = i
      · subst hj
        simpa using hb
      · have := ht j
        rw [Function.update_of_ne hj] at this ⊢
        exact this
  rw [hpre, Measure.prod_prod, Measure.pi_pi,
    ← Finset.mul_prod_erase Finset.univ (fun j => μ j (s j)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => μ j (Function.update s i Set.univ j))
      (Finset.mem_univ i)]
  have h1 : μ i (Function.update s i Set.univ i) = 1 := by
    rw [Function.update_self, measure_univ]
  have h2 : ∏ j ∈ Finset.univ.erase i, μ j (Function.update s i Set.univ j) =
      ∏ j ∈ Finset.univ.erase i, μ j (s j) :=
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [h1, h2, one_mul]

variable (need : σ → ι → Prop) [∀ s i, Decidable (need s i)] (step : σ → ι → Bool → σ)

omit [Fintype ι] [MeasurableSpace σ] in
/-- The run over a list does not read the coins of the indices outside the list. -/
lemma tapeRun_update {i : ι} {L : List ι} (hi : i ∉ L) (tape : ι → Bool) (b : Bool) (s : σ) :
    tapeRun need step (Function.update tape i b) L s = tapeRun need step tape L s := by
  induction L generalizing s with
  | nil => rfl
  | cons j L ih =>
    have hj : j ≠ i := fun h => hi (h ▸ List.mem_cons_self)
    have hi' : i ∉ L := fun h => hi (List.mem_cons_of_mem _ h)
    simp only [tapeRun, List.foldl_cons, Function.update_of_ne hj]
    exact ih hi' _

omit [Fintype ι] [DecidableEq ι] [MeasurableSpace σ] in
/-- Processing one more index. -/
lemma tapeRun_concat (tape : ι → Bool) (L : List ι) (i : ι) (s₀ : σ) :
    tapeRun need step tape (L ++ [i]) s₀ =
      step (tapeRun need step tape L s₀) i
        (if need (tapeRun need step tape L s₀) i then tape i else false) := by
  unfold tapeRun
  rw [List.foldl_append]
  rfl

omit [Fintype ι] [DecidableEq ι] [MeasurableSpace σ] in
/-- Two procedures that act in the same way on every tape have the same run. -/
lemma tapeRun_congr {need' : σ → ι → Prop} [∀ s i, Decidable (need' s i)]
    {step' : σ → ι → Bool → σ} (tape : ι → Bool)
    (hstep : ∀ s i, step' s i (if need' s i then tape i else false) =
      step s i (if need s i then tape i else false)) (L : List ι) (s₀ : σ) :
    tapeRun need' step' tape L s₀ = tapeRun need step tape L s₀ := by
  have hfun : (fun s i => step' s i (if need' s i then tape i else false)) =
      fun s i => step s i (if need s i then tape i else false) :=
    funext fun s => funext fun i => hstep s i
  simp only [tapeRun, hfun]

variable (p : ι → unitInterval)

omit [DecidableEq ι] in
/-- **Principle of deferred decisions.**  For a list of indices without duplicates, the
sequential procedure that flips a fresh coin at every index that needs one has the same law as
the procedure that reads the coin of the index `i` from a random tape with independent coins,
the coin of `i` having bias `p i`. -/
theorem seqLaw_eq_map_tapeRun {L : List ι} (hL : L.Nodup) (s₀ : σ) :
    seqLaw p need step L s₀ =
      (Measure.pi fun i => bernoulliMeasure true false (p i)).map
        fun tape => tapeRun need step tape L s₀ := by
  classical
  induction L generalizing s₀ with
  | nil =>
    simp only [seqLaw, tapeRun, List.foldl_nil]
    rw [Measure.map_const, measure_univ, one_smul]
  | cons i L ih =>
    have hi : i ∉ L := (List.nodup_cons.1 hL).1
    have hL' : L.Nodup := (List.nodup_cons.1 hL).2
    by_cases hn : need s₀ i
    · -- a coin is needed: resample the coordinate `i` of the tape
      have hseq : seqLaw p need step (i :: L) s₀ =
          (bernoulliMeasure true false (p i)).bind fun b =>
            (Measure.pi fun i => bernoulliMeasure true false (p i)).map
              fun tape => tapeRun need step tape L (step s₀ i b) := by
        rw [seqLaw, ite_eq_left hn]
        exact congrArg _ (funext fun b => ih hL' _)
      have hrun : (fun tape : ι → Bool => tapeRun need step tape (i :: L) s₀) =
          fun tape => tapeRun need step tape L (step s₀ i (tape i)) := by
        funext tape
        simp only [tapeRun, List.foldl_cons]
        rw [ite_eq_left hn]
      rw [hseq, hrun]
      symm
      calc (Measure.pi fun i => bernoulliMeasure true false (p i)).map
              (fun tape => tapeRun need step tape L (step s₀ i (tape i)))
          = (((bernoulliMeasure true false (p i)).prod
              (Measure.pi fun i => bernoulliMeasure true false (p i))).map
                (fun x : Bool × (ι → Bool) => Function.update x.2 i x.1)).map
              (fun tape => tapeRun need step tape L (step s₀ i (tape i))) := by
            rw [map_update_prod (fun i => bernoulliMeasure true false (p i)) i]
        _ = ((bernoulliMeasure true false (p i)).prod
              (Measure.pi fun i => bernoulliMeasure true false (p i))).map
              (fun x : Bool × (ι → Bool) => tapeRun need step x.2 L (step s₀ i x.1)) := by
            rw [Measure.map_map (measurable_of_finite _) (measurable_of_finite _)]
            refine congrArg (fun f => Measure.map f _) (funext fun x => ?_)
            simp only [Function.comp_apply, Function.update_self]
            exact tapeRun_update need step hi _ _ _
        _ = (bernoulliMeasure true false (p i)).bind fun b =>
              (Measure.pi fun i => bernoulliMeasure true false (p i)).map
                fun tape => tapeRun need step tape L (step s₀ i b) := by
            ext S hS
            rw [Measure.map_apply (measurable_of_finite _) hS,
              Measure.prod_apply (measurable_of_finite _ hS),
              Measure.bind_apply hS (measurable_of_finite _).aemeasurable]
            refine lintegral_congr fun b => ?_
            rw [Measure.map_apply (measurable_of_finite _) hS]
            rfl
    · -- no coin is drawn
      have hseq : seqLaw p need step (i :: L) s₀ = seqLaw p need step L (step s₀ i false) := by
        rw [seqLaw, ite_eq_right hn]
      have hrun : (fun tape : ι → Bool => tapeRun need step tape (i :: L) s₀) =
          fun tape => tapeRun need step tape L (step s₀ i false) := by
        funext tape
        simp only [tapeRun, List.foldl_cons]
        rw [ite_eq_right hn]
      rw [hseq, hrun]
      exact ih hL' _

end Principle

end FreshCoins

/-! ## Algorithm 1 as a sequential procedure -/

namespace LNFA

variable {α Q : Type*} [Finite α] [Finite Q] (A : LNFA α Q) (I : Indep α) {N : ℕ}

open Classical in
/-- The initial family of sample sets of Algorithm 1: `S(init) = {λ}`, the other sets are
empty. -/
def algInit : Q → Finset (List α) := fun q => if q = A.init then {[]} else ∅

/-- **The condition for flipping a coin** at the pair `(τ, w)`, `τ = (p, a, q)`, in the state
`S`: the word `w` is in the sample set of `p` and the child test succeeds. -/
def algNeed (S : Q → Finset (List α)) (x : A.Trans × WordsLE α N) : Prop :=
  x.2.1 ∈ S x.1.src ∧ A.ChildTest I x.2.1 x.1.src x.1.letter x.1.tgt

open Classical in
/-- **The update** at the pair `(τ, w)`, `τ = (p, a, q)`, with the coin `b`: if `b` is `true`,
the word `w a` is inserted in the sample set of `q`. -/
def algStep (S : Q → Finset (List α)) (x : A.Trans × WordsLE α N) (b : Bool) :
    Q → Finset (List α) :=
  if b = true then Function.update S x.1.tgt (insert (x.2.1 ++ [x.1.letter]) (S x.1.tgt)) else S

/-- The bias of the coin of the pair `(τ, w)`: `h (src τ) / h (tgt τ)`. -/
def algBias (h : Q → ℝ) (hpos : ∀ q, 0 < h q) (hmono : ∀ {p a q}, A.δ p a q → h p ≤ h q)
    (x : A.Trans × WordsLE α N) : unitInterval :=
  ⟨h x.1.src / h x.1.tgt, ratio_mem hpos hmono x.1⟩

open Classical in
/-- **Algorithm 1 with fresh coins.**  The law of the final family of sample sets when the pairs
of the list `pairs` are processed in order, starting from `algInit`: at the pair `(τ, w)` a
fresh coin of bias `h (src τ) / h (tgt τ)` is flipped if `algNeed` holds, and the family is
updated by `algStep`. -/
def algLaw (h : Q → ℝ) (hpos : ∀ q, 0 < h q) (hmono : ∀ {p a q}, A.δ p a q → h p ≤ h q)
    (pairs : List (A.Trans × WordsLE α N)) : Measure (Q → Finset (List α)) :=
  FreshCoins.seqLaw (A.algBias h hpos hmono) (A.algNeed I) A.algStep pairs A.algInit

open Classical in
/-- **Algorithm 1 on a tape**: the same sequential procedure, with the coin of every pair read
from the tape `ω`. -/
def algRun (ω : A.Tape N) (pairs : List (A.Trans × WordsLE α N)) : Q → Finset (List α) :=
  FreshCoins.tapeRun (A.algNeed I) A.algStep ω pairs A.algInit

/-- **The order hypothesis** on the list of pairs processed by Algorithm 1: every pair of a
transition and a word of length at most `N` occurs exactly once, and the pairs are sorted by the
level of the target of their transition (so a pair whose transition enters level `i` comes after
all pairs whose transitions enter lower levels).  The order inside a level is arbitrary. -/
structure LevelOrdered (pairs : List (A.Trans × WordsLE α N)) : Prop where
  /-- no pair occurs twice -/
  nodup : pairs.Nodup
  /-- every pair occurs -/
  complete : ∀ x, x ∈ pairs
  /-- the pairs are sorted by the level of the target of their transition -/
  sorted : pairs.Pairwise fun x y => A.level x.1.tgt ≤ A.level y.1.tgt

/-- A list of pairs satisfying the order hypothesis exists. -/
theorem exists_levelOrdered (N : ℕ) :
    ∃ pairs : List (A.Trans × WordsLE α N), A.LevelOrdered pairs := by
  classical
  let r : A.Trans × WordsLE α N → A.Trans × WordsLE α N → Prop :=
    fun x y => A.level x.1.tgt ≤ A.level y.1.tgt
  have : Std.Total r := ⟨fun x y => le_total (A.level x.1.tgt) (A.level y.1.tgt)⟩
  have : IsTrans _ r := ⟨fun _ _ _ hxy hyz => le_trans hxy hyz⟩
  refine ⟨(Finset.univ : Finset (A.Trans × WordsLE α N)).toList.insertionSort r, ?_, ?_, ?_⟩
  · exact (List.perm_insertionSort r _).nodup_iff.2 (Finset.nodup_toList _)
  · intro x
    exact (List.mem_insertionSort r).2 (Finset.mem_toList.2 (Finset.mem_univ x))
  · exact List.pairwise_insertionSort r _

variable {A I}

/-! ### The deterministic lemma -/

section Deterministic

variable {S : Q → Finset (List α)} {x : A.Trans × WordsLE α N} {b : Bool} {q : Q}
  {v : List α} {ω : A.Tape N}

omit [Finite α] [Finite Q] in
lemma mem_algInit : v ∈ A.algInit q ↔ q = A.init ∧ v = [] := by
  classical
  show v ∈ (if q = A.init then {[]} else ∅ : Finset (List α)) ↔ _
  by_cases hq : q = A.init
  · rw [ite_eq_left hq, Finset.mem_singleton]
    exact ⟨fun h => ⟨hq, h⟩, fun h => h.2⟩
  · rw [ite_eq_right hq]
    exact ⟨fun h => absurd h (Finset.notMem_empty _), fun h => absurd h.1 hq⟩

omit [Finite α] [Finite Q] in
lemma mem_algStep :
    v ∈ A.algStep S x b q ↔
      v ∈ S q ∨ (b = true ∧ q = x.1.tgt ∧ v = x.2.1 ++ [x.1.letter]) := by
  classical
  unfold algStep
  by_cases hb : b = true
  · rw [ite_eq_left hb]
    by_cases hq : q = x.1.tgt
    · rw [hq, Function.update_self, Finset.mem_insert]
      tauto
    · rw [Function.update_of_ne hq]
      tauto
  · rw [ite_eq_right hb]
    tauto

omit [Finite α] [Finite Q] in
/-- Processing one more pair. -/
lemma mem_algRun_concat (L : List (A.Trans × WordsLE α N)) :
    v ∈ A.algRun I ω (L ++ [x]) q ↔
      v ∈ A.algRun I ω L q ∨
        (x.2.1 ∈ A.algRun I ω L x.1.src ∧ A.ChildTest I x.2.1 x.1.src x.1.letter x.1.tgt ∧
          ω x = true ∧ q = x.1.tgt ∧ v = x.2.1 ++ [x.1.letter]) := by
  classical
  have hrun : A.algRun I ω (L ++ [x]) =
      A.algStep (A.algRun I ω L) x
        (if A.algNeed I (A.algRun I ω L) x then ω x else false) :=
    FreshCoins.tapeRun_concat (A.algNeed I) A.algStep ω L x A.algInit
  rw [hrun, mem_algStep]
  refine or_congr_right ?_
  by_cases hneed : A.algNeed I (A.algRun I ω L) x
  · rw [ite_eq_left hneed]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨hneed.1, hneed.2, h1, h2, h3⟩,
      fun ⟨_, _, h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩
  · rw [ite_eq_right hneed]
    exact ⟨fun ⟨h1, _⟩ => absurd h1 Bool.false_ne_true,
      fun ⟨h1, h2, _⟩ => absurd ⟨h1, h2⟩ hneed⟩

/-- The sample set of `q` returned by `generate` after `level q` levels, in terms of the pairs
of a transition into `q` and a word on the tape. -/
lemma mem_generate_level (ω : A.Tape N) (q : Q) (v : List α) :
    v ∈ A.generate I ω (A.level q) q ↔
      (q = A.init ∧ v = []) ∨ ∃ x : A.Trans × WordsLE α N, x.1.tgt = q ∧
        x.2.1 ∈ A.generate I ω (A.level x.1.src) x.1.src ∧
        A.ChildTest I x.2.1 x.1.src x.1.letter x.1.tgt ∧ ω x = true ∧
        x.2.1 ++ [x.1.letter] = v := by
  cases hq : A.level q with
  | zero =>
    rw [mem_generate_zero]
    constructor
    · exact fun h => Or.inl h
    · rintro (h | ⟨x, hx, -⟩)
      · exact h
      · have hlev := A.level_δ x.1.δ
        rw [hx, hq] at hlev
        exact absurd hlev.symm (Nat.succ_ne_zero _)
  | succ i =>
    rw [mem_generate_succ hq]
    constructor
    · rintro ⟨τ, hτ, w', hw', hct, hcoin, rfl⟩
      have hlen : w'.length ≤ N := by
        by_contra hlen
        rw [Tape.coin_of_not_le ω τ hlen] at hcoin
        exact Bool.false_ne_true hcoin
      have hi : A.level τ.src = i := by
        have hlev := A.level_δ τ.δ
        rw [hτ, hq] at hlev
        omega
      refine Or.inr ⟨(τ, ⟨w', hlen⟩), hτ, ?_, ?_, ?_, rfl⟩
      · show w' ∈ A.generate I ω (A.level τ.src) τ.src
        rw [hi]
        exact hw'
      · show A.ChildTest I w' τ.src τ.letter τ.tgt
        rw [hτ]
        exact hct
      · rw [← Tape.coin_of_le ω τ hlen]
        exact hcoin
    · rintro (⟨hq0, -⟩ | ⟨x, hx, hw, hct, hω, rfl⟩)
      · rw [hq0, A.level_init] at hq
        exact absurd hq.symm (Nat.succ_ne_zero _)
      · have hi : A.level x.1.src = i := by
          have hlev := A.level_δ x.1.δ
          rw [hx, hq] at hlev
          omega
        refine ⟨x.1, hx, x.2.1, ?_, ?_, ?_, rfl⟩
        · rw [← hi]
          exact hw
        · rw [← hx]
          exact hct
        · rw [Tape.coin_of_le ω x.1 x.2.2]
          exact hω

omit [Finite α] [Finite Q] in
/-- In a complete list of pairs sorted by level, every pair whose transition enters the source
of the transition of `x` comes before `x`. -/
lemma mem_prefix_of_tgt_eq_src {pairs : List (A.Trans × WordsLE α N)} (hall : ∀ x, x ∈ pairs)
    (hord : pairs.Pairwise fun x y => A.level x.1.tgt ≤ A.level y.1.tgt)
    {L R : List (A.Trans × WordsLE α N)} {x y : A.Trans × WordsLE α N}
    (hLR : pairs = L ++ x :: R) (hy : y.1.tgt = x.1.src) : y ∈ L := by
  have hy' := hall y
  rw [hLR, List.mem_append] at hy'
  rcases hy' with hy' | hy'
  · exact hy'
  · exfalso
    have hle : A.level x.1.tgt ≤ A.level y.1.tgt := by
      rcases List.mem_cons.1 hy' with hyx | hyR
      · rw [hyx]
      · rw [hLR] at hord
        exact List.rel_of_pairwise_cons (List.pairwise_append.1 hord).2.1 hyR
    have hlev := A.level_δ x.1.δ
    rw [hy] at hle
    omega

/-- **The invariant of the sequential procedure.**  After a prefix `L` of a list of pairs that
is complete and sorted by level, the sample set of `q` consists of the words inserted by the
pairs of `L`, and the pairs of `L` act as in `generate`. -/
lemma mem_algRun_prefix {pairs : List (A.Trans × WordsLE α N)} (hall : ∀ x, x ∈ pairs)
    (hord : pairs.Pairwise fun x y => A.level x.1.tgt ≤ A.level y.1.tgt) (ω : A.Tape N)
    (L R : List (A.Trans × WordsLE α N)) (hLR : pairs = L ++ R) (q : Q) (v : List α) :
    v ∈ A.algRun I ω L q ↔
      (q = A.init ∧ v = []) ∨ ∃ x ∈ L, x.1.tgt = q ∧
        x.2.1 ∈ A.generate I ω (A.level x.1.src) x.1.src ∧
        A.ChildTest I x.2.1 x.1.src x.1.letter x.1.tgt ∧ ω x = true ∧
        x.2.1 ++ [x.1.letter] = v := by
  induction L using List.reverseRecOn generalizing R q v with
  | nil =>
    have h0 : A.algRun I ω [] = A.algInit := rfl
    rw [h0, mem_algInit]
    exact ⟨fun h => Or.inl h, fun h => h.elim id fun ⟨_, hx, _⟩ => absurd hx List.not_mem_nil⟩
  | append_singleton L x ih =>
    have hLR' : pairs = L ++ (x :: R) := by
      rw [hLR, List.append_assoc]
      rfl
    -- the sample set of the source of `x` is already final
    have hsrc : x.2.1 ∈ A.algRun I ω L x.1.src ↔
        x.2.1 ∈ A.generate I ω (A.level x.1.src) x.1.src := by
      rw [ih (x :: R) hLR', mem_generate_level]
      exact or_congr_right ⟨fun ⟨y, _, hy⟩ => ⟨y, hy⟩,
        fun ⟨y, hy⟩ => ⟨y, mem_prefix_of_tgt_eq_src hall hord hLR' hy.1, hy⟩⟩
    rw [mem_algRun_concat, ih (x :: R) hLR', hsrc]
    constructor
    · rintro ((h | ⟨y, hy, h⟩) | ⟨h1, h2, h3, h4, h5⟩)
      · exact Or.inl h
      · exact Or.inr ⟨y, List.mem_append_left _ hy, h⟩
      · exact Or.inr ⟨x, List.mem_append_right _ List.mem_cons_self, h4.symm, h1, h2, h3,
          h5.symm⟩
    · rintro (h | ⟨y, hy, h⟩)
      · exact Or.inl (Or.inl h)
      · rcases List.mem_append.1 hy with hy' | hy'
        · exact Or.inl (Or.inr ⟨y, hy', h⟩)
        · rw [List.mem_singleton] at hy'
          rw [hy'] at h
          exact Or.inr ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.1.symm, h.2.2.2.2.symm⟩

/-- When the pair `x` is processed, the sample set of the source of its transition is already
the one that `generate` returns. -/
theorem algRun_prefix_src {pairs : List (A.Trans × WordsLE α N)} (hall : ∀ x, x ∈ pairs)
    (hord : pairs.Pairwise fun x y => A.level x.1.tgt ≤ A.level y.1.tgt) (ω : A.Tape N)
    {L R : List (A.Trans × WordsLE α N)} {x : A.Trans × WordsLE α N}
    (hLR : pairs = L ++ x :: R) :
    A.algRun I ω L x.1.src = A.generate I ω (A.level x.1.src) x.1.src := by
  ext v
  rw [mem_algRun_prefix hall hord ω L (x :: R) hLR, mem_generate_level]
  exact or_congr_right ⟨fun ⟨y, _, hy⟩ => ⟨y, hy⟩,
    fun ⟨y, hy⟩ => ⟨y, mem_prefix_of_tgt_eq_src hall hord hLR hy.1, hy⟩⟩

/-- **The deterministic lemma.**  On every tape, Algorithm 1 run over a complete list of pairs
sorted by level ends with the sample sets of `generate`: the sample set of `q` is the one that
`generate` has computed after `level q` levels.  (No bound on the levels is needed.) -/
theorem algRun_eq_generate_level {pairs : List (A.Trans × WordsLE α N)} (hall : ∀ x, x ∈ pairs)
    (hord : pairs.Pairwise fun x y => A.level x.1.tgt ≤ A.level y.1.tgt) (ω : A.Tape N)
    (q : Q) : A.algRun I ω pairs q = A.generate I ω (A.level q) q := by
  ext v
  rw [mem_algRun_prefix hall hord ω pairs [] (List.append_nil _).symm, mem_generate_level]
  exact or_congr_right ⟨fun ⟨y, _, hy⟩ => ⟨y, hy⟩, fun ⟨y, hy⟩ => ⟨y, hall y, hy⟩⟩

/-- **The deterministic lemma**, for an automaton with all levels at most `N`: on every tape,
Algorithm 1 ends with the family of sample sets `generate I ω N`. -/
theorem algRun_eq_generate (hN : ∀ q, A.level q ≤ N) {pairs : List (A.Trans × WordsLE α N)}
    (hall : ∀ x, x ∈ pairs)
    (hord : pairs.Pairwise fun x y => A.level x.1.tgt ≤ A.level y.1.tgt) (ω : A.Tape N) :
    A.algRun I ω pairs = A.generate I ω N :=
  funext fun q => (algRun_eq_generate_level hall hord ω q).trans
    (generate_stable ω le_rfl (hN q)).symm

end Deterministic

/-! ### The law of Algorithm 1 -/

section Law

variable {h : Q → ℝ} {hpos : ∀ q, 0 < h q} {hmono : ∀ {p a q}, A.δ p a q → h p ≤ h q}
  {pairs : List (A.Trans × WordsLE α N)}

/-- **Fresh coins are tape coins.**  For a list of pairs without duplicates, Algorithm 1 with
fresh coins has the law of Algorithm 1 run on a random tape. -/
theorem algLaw_eq_map_algRun (hnd : pairs.Nodup) :
    A.algLaw I h hpos hmono pairs =
      (A.tapeMeasure h hpos hmono N).map fun ω => A.algRun I ω pairs := by
  classical
  exact FreshCoins.seqLaw_eq_map_tapeRun (A.algNeed I) A.algStep (A.algBias h hpos hmono) hnd
    A.algInit

/-- **Main theorem.**  Let all levels be at most `N` and let `pairs` satisfy the order
hypothesis.  The law of the final family of sample sets of Algorithm 1, which flips a fresh coin
whenever a pair passes the child test, is the law of `generate` on a random tape. -/
theorem algLaw_eq_map_generate (hN : ∀ q, A.level q ≤ N) (hp : A.LevelOrdered pairs) :
    A.algLaw I h hpos hmono pairs =
      (A.tapeMeasure h hpos hmono N).map fun ω => A.generate I ω N := by
  rw [algLaw_eq_map_algRun hp.nodup]
  exact congrArg (fun f => Measure.map f _)
    (funext fun ω => algRun_eq_generate hN hp.complete hp.sorted ω)

/-- **Lemma 4.2 for Algorithm 1 as written.**  The family of sample sets returned by
Algorithm 1 with fresh coins has the law of the sample sets of the percolation model on the
canonical tree. -/
theorem algLaw_eq_model (hN : ∀ q, A.level q ≤ N) (hp : A.LevelOrdered pairs) :
    A.algLaw I h hpos hmono pairs =
      (A.canonTree I h hpos hmono).coins.map (A.modelFamily I h hpos hmono) :=
  (algLaw_eq_map_generate hN hp).trans (generate_law hN)

end Law

/-! ### The variant that flips the coin before the test -/

section Variant

variable (A I)

/-- The condition for flipping a coin in the variant: the word is in the sample set of the
source of the transition.  The child test is made afterwards. -/
def algNeed' (S : Q → Finset (List α)) (x : A.Trans × WordsLE α N) : Prop :=
  x.2.1 ∈ S x.1.src

open Classical in
/-- The update of the variant at the pair `(τ, w)` with the coin `b`: the word `w a` is inserted
if the coin is `true` and the child test succeeds. -/
def algStep' (S : Q → Finset (List α)) (x : A.Trans × WordsLE α N) (b : Bool) :
    Q → Finset (List α) :=
  if A.ChildTest I x.2.1 x.1.src x.1.letter x.1.tgt then A.algStep S x b else S

open Classical in
/-- **The variant of Algorithm 1 that flips the coin of a pair before testing it**: at the pair
`(τ, w)` a fresh coin is flipped as soon as `w` is in the sample set of the source of `τ`, and
the child test is made afterwards. -/
def algLaw' (h : Q → ℝ) (hpos : ∀ q, 0 < h q) (hmono : ∀ {p a q}, A.δ p a q → h p ≤ h q)
    (pairs : List (A.Trans × WordsLE α N)) : Measure (Q → Finset (List α)) :=
  FreshCoins.seqLaw (A.algBias h hpos hmono) A.algNeed' (A.algStep' I) pairs A.algInit

variable {A I}

omit [Finite α] [Finite Q] in
lemma algStep_false (S : Q → Finset (List α)) (x : A.Trans × WordsLE α N) :
    A.algStep S x false = S := by
  unfold algStep
  exact ite_eq_right Bool.false_ne_true

omit [Finite α] [Finite Q] in
open Classical in
/-- On a tape, the two procedures make the same update at every pair. -/
lemma algStep'_eq (S : Q → Finset (List α)) (x : A.Trans × WordsLE α N) (ω : A.Tape N) :
    A.algStep' I S x (if A.algNeed' S x then ω x else false) =
      A.algStep S x (if A.algNeed I S x then ω x else false) := by
  unfold algStep'
  by_cases hct : A.ChildTest I x.2.1 x.1.src x.1.letter x.1.tgt
  · rw [ite_eq_left hct]
    by_cases hw : x.2.1 ∈ S x.1.src
    · have h1 : A.algNeed' S x := hw
      have h2 : A.algNeed I S x := ⟨hw, hct⟩
      rw [ite_eq_left h1, ite_eq_left h2]
    · have h1 : ¬ A.algNeed' S x := hw
      have h2 : ¬ A.algNeed I S x := fun hn => hw hn.1
      rw [ite_eq_right h1, ite_eq_right h2]
  · have h2 : ¬ A.algNeed I S x := fun hn => hct hn.2
    rw [ite_eq_right hct, ite_eq_right h2, algStep_false]

variable {h : Q → ℝ} {hpos : ∀ q, 0 < h q} {hmono : ∀ {p a q}, A.δ p a q → h p ≤ h q}
  {pairs : List (A.Trans × WordsLE α N)}

/-- **Flipping the coin of a pair before testing it does not change the law.**  For a list of
pairs without duplicates the variant has the law of Algorithm 1 (no order hypothesis is
needed). -/
theorem algLaw'_eq_algLaw (hnd : pairs.Nodup) :
    A.algLaw' I h hpos hmono pairs = A.algLaw I h hpos hmono pairs := by
  classical
  rw [algLaw_eq_map_algRun hnd]
  refine (FreshCoins.seqLaw_eq_map_tapeRun A.algNeed' (A.algStep' I) (A.algBias h hpos hmono)
    hnd A.algInit).trans ?_
  exact congrArg (fun f => Measure.map f _) (funext fun ω =>
    FreshCoins.tapeRun_congr (A.algNeed I) A.algStep ω (fun S x => algStep'_eq S x ω) pairs
      A.algInit)

/-- The variant that flips the coin before the test has the law of `generate` on a random
tape. -/
theorem algLaw'_eq_map_generate (hN : ∀ q, A.level q ≤ N) (hp : A.LevelOrdered pairs) :
    A.algLaw' I h hpos hmono pairs =
      (A.tapeMeasure h hpos hmono N).map fun ω => A.generate I ω N :=
  (algLaw'_eq_algLaw hp.nodup).trans (algLaw_eq_map_generate hN hp)

end Variant

end LNFA

end CountingToSampling

open CountingToSampling in
#print axioms FreshCoins.seqLaw_isProbabilityMeasure
open CountingToSampling in
#print axioms FreshCoins.seqLaw_cons_of_need
open CountingToSampling in
#print axioms FreshCoins.map_update_prod
open CountingToSampling in
#print axioms FreshCoins.seqLaw_eq_map_tapeRun
open CountingToSampling CountingToSampling.LNFA in
#print axioms exists_levelOrdered
open CountingToSampling CountingToSampling.LNFA in
#print axioms algRun_prefix_src
open CountingToSampling CountingToSampling.LNFA in
#print axioms algRun_eq_generate_level
open CountingToSampling CountingToSampling.LNFA in
#print axioms algRun_eq_generate
open CountingToSampling CountingToSampling.LNFA in
#print axioms algLaw_eq_map_algRun
open CountingToSampling CountingToSampling.LNFA in
#print axioms algLaw_eq_map_generate
open CountingToSampling CountingToSampling.LNFA in
#print axioms algLaw_eq_model
open CountingToSampling CountingToSampling.LNFA in
#print axioms algLaw'_eq_algLaw
open CountingToSampling CountingToSampling.LNFA in
#print axioms algLaw'_eq_map_generate
