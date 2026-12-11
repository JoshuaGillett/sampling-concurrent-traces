import CountingToSampling.FreshCoins

/-!
# The membership queries of Algorithm 1 with fresh coins

`CountingToSampling.FreshCoins` proves that the family of sample sets of Algorithm 1 with fresh
coins has the law of `LNFA.generate` on a random tape.  The sampler and the counter also use the
*number of membership queries* of a run (`LNFA.genQueries`).  This file instruments the
sequential procedure with a query counter and proves that the pair (family of sample sets,
number of queries) of Algorithm 1 with fresh coins has the joint law of
`(generate I ω N, genQueries I ω N)` on a random tape.

* `algNeedQ`, `algStepQ`: the state is a pair of a family of sample sets and a counter.  At the
  pair `(τ, w)`, `τ = (p, a, q)`, the family is updated as in `algStep` and the counter is
  increased by one iff `w ∈ S p`, that is, iff the child test of the pair is made.
* `algLawQ I h hpos hmono pairs`: the law of the final state with fresh coins; `algRunQ`: the
  same procedure on a tape.
* `algRunQ_fst`: the counter does not change the family of sample sets.
  `algLawQ_map_fst`: the first marginal of `algLawQ` is `algLaw` (for `pairs` without
  duplicates).
* **Deterministic lemma** `algRunQ_eq`: for `hN : ∀ q, A.level q ≤ N` and `LevelOrdered pairs`,
  `algRunQ I ω pairs = (generate I ω N, genQueries I ω N)` on every tape.
* **`algLawQ_eq_map_generate`**: under the same hypotheses,
  `algLawQ I h hpos hmono pairs =
    (tapeMeasure h hpos hmono N).map fun ω => (generate I ω N, genQueries I ω N)`.
* `algLawQ_eq_model`: hence the joint law of the sample sets and of the number of queries of
  Algorithm 1 with fresh coins is the one of the percolation model (`generate_genQueries_law`).

## Modelling choices

Those of `CountingToSampling.FreshCoins`, and: one membership query is counted for every pair
`(τ, w)` with `w` in the sample set of the source of `τ` when the pair is reached, whether or
not the test succeeds.  This is Algorithm 1 as written (the test is made for every
`w ∈ S(q')`); it is not the variant that flips the coin first and saves queries.

There is no `sorry` and no axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

namespace CountingToSampling

namespace LNFA

variable {α Q : Type*} [Finite α] [Finite Q] (A : LNFA α Q) (I : Indep α) {N : ℕ}

/-- The condition for flipping a coin, for the procedure with a query counter: the one of
`algNeed` for the family of sample sets. -/
def algNeedQ (s : (Q → Finset (List α)) × ℕ) (x : A.Trans × WordsLE α N) : Prop :=
  A.algNeed I s.1 x

open Classical in
/-- The update of the procedure with a query counter at the pair `(τ, w)`: the family of sample
sets is updated by `algStep`, and one query is counted if `w` is in the sample set of the source
of `τ`. -/
def algStepQ (s : (Q → Finset (List α)) × ℕ) (x : A.Trans × WordsLE α N) (b : Bool) :
    (Q → Finset (List α)) × ℕ :=
  (A.algStep s.1 x b, if x.2.1 ∈ s.1 x.1.src then s.2 + 1 else s.2)

open Classical in
/-- **Algorithm 1 with fresh coins and a query counter**: the joint law of the final family of
sample sets and of the number of membership queries. -/
def algLawQ (h : Q → ℝ) (hpos : ∀ q, 0 < h q) (hmono : ∀ {p a q}, A.δ p a q → h p ≤ h q)
    (pairs : List (A.Trans × WordsLE α N)) : Measure ((Q → Finset (List α)) × ℕ) :=
  FreshCoins.seqLaw (A.algBias h hpos hmono) (A.algNeedQ I) A.algStepQ pairs (A.algInit, 0)

open Classical in
/-- Algorithm 1 with a query counter on a tape. -/
def algRunQ (ω : A.Tape N) (pairs : List (A.Trans × WordsLE α N)) :
    (Q → Finset (List α)) × ℕ :=
  FreshCoins.tapeRun (A.algNeedQ I) A.algStepQ ω pairs (A.algInit, 0)

variable {A I}

section Deterministic

variable {ω : A.Tape N}

omit [Finite α] [Finite Q] in
open Classical in
lemma algRunQ_concat (ω : A.Tape N) (L : List (A.Trans × WordsLE α N))
    (x : A.Trans × WordsLE α N) :
    A.algRunQ I ω (L ++ [x]) =
      A.algStepQ (A.algRunQ I ω L) x
        (if A.algNeed I (A.algRunQ I ω L).1 x then ω x else false) :=
  FreshCoins.tapeRun_concat (A.algNeedQ I) A.algStepQ ω L x (A.algInit, 0)

omit [Finite α] [Finite Q] in
/-- The counter does not change the family of sample sets. -/
lemma algRunQ_fst (ω : A.Tape N) (L : List (A.Trans × WordsLE α N)) :
    (A.algRunQ I ω L).1 = A.algRun I ω L := by
  classical
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton L x ih =>
    have hrun : A.algRun I ω (L ++ [x]) =
        A.algStep (A.algRun I ω L) x
          (if A.algNeed I (A.algRun I ω L) x then ω x else false) :=
      FreshCoins.tapeRun_concat (A.algNeed I) A.algStep ω L x A.algInit
    rw [algRunQ_concat, hrun, ← ih]
    rfl

omit [Finite α] [Finite Q] in
/-- A list without duplicates that contains every element counts as the whole type. -/
lemma countP_eq_card_filter {β : Type*} [Fintype β] {l : List β} (hnd : l.Nodup)
    (hall : ∀ x, x ∈ l) (P : β → Prop) [DecidablePred P] :
    l.countP (fun x => decide (P x)) = (Finset.univ.filter P).card := by
  classical
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _)]
  congr 1
  ext x
  simp [hall x]

omit [Finite Q] in
open Classical in
/-- A set of words of length at most `N` has as many elements as there are words of length at
most `N` in it. -/
lemma card_filter_wordsLE (T : Finset (List α)) (hT : ∀ w ∈ T, w.length ≤ N) :
    (Finset.univ.filter fun w : WordsLE α N => w.1 ∈ T).card = T.card := by
  exact Finset.card_bij (fun w _ => w.1) (fun w hw => (Finset.mem_filter.1 hw).2)
    (fun w₁ _ w₂ _ hw => Subtype.ext hw)
    (fun v hv => ⟨⟨v, hT v hv⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩, rfl⟩)

open Classical in
/-- **The invariant of the counter.**  After a prefix `L` of a complete list of pairs sorted by
level, the counter is the number of pairs of `L` whose word is in the final sample set of the
source of their transition. -/
lemma algRunQ_snd_prefix (hN : ∀ q, A.level q ≤ N) {pairs : List (A.Trans × WordsLE α N)}
    (hall : ∀ x, x ∈ pairs)
    (hord : pairs.Pairwise fun x y => A.level x.1.tgt ≤ A.level y.1.tgt) (ω : A.Tape N)
    (L R : List (A.Trans × WordsLE α N)) (hLR : pairs = L ++ R) :
    (A.algRunQ I ω L).2 =
      L.countP fun x => decide (x.2.1 ∈ A.generate I ω N x.1.src) := by
  induction L using List.reverseRecOn generalizing R with
  | nil => rfl
  | append_singleton L x ih =>
    have hLR' : pairs = L ++ (x :: R) := by
      rw [hLR, List.append_assoc]
      rfl
    have hsrc : (A.algRunQ I ω L).1 x.1.src = A.generate I ω N x.1.src := by
      rw [algRunQ_fst, algRun_prefix_src hall hord ω hLR',
        ← generate_stable ω le_rfl (hN x.1.src)]
    have hstep : (A.algRunQ I ω (L ++ [x])).2 =
        if x.2.1 ∈ (A.algRunQ I ω L).1 x.1.src then (A.algRunQ I ω L).2 + 1
        else (A.algRunQ I ω L).2 := by
      rw [algRunQ_concat]
      rfl
    rw [hstep, hsrc, List.countP_append, ← ih (x :: R) hLR']
    by_cases hmem : x.2.1 ∈ A.generate I ω N x.1.src
    · rw [ite_eq_left hmem]
      simp [hmem]
    · rw [ite_eq_right hmem]
      simp [hmem]

/-- **The deterministic lemma with the query counter.**  On every tape, Algorithm 1 run over a
list of pairs satisfying the order hypothesis ends with the sample sets of `generate` and has
made `genQueries` membership queries. -/
theorem algRunQ_eq (hN : ∀ q, A.level q ≤ N) {pairs : List (A.Trans × WordsLE α N)}
    (hp : A.LevelOrdered pairs) (ω : A.Tape N) :
    A.algRunQ I ω pairs = (A.generate I ω N, A.genQueries I ω N) := by
  classical
  refine Prod.ext ?_ ?_
  · rw [algRunQ_fst]
    exact algRun_eq_generate hN hp.complete hp.sorted ω
  · show (A.algRunQ I ω pairs).2 = A.genQueries I ω N
    rw [algRunQ_snd_prefix hN hp.complete hp.sorted ω pairs [] (List.append_nil _).symm,
      genQueries_eq hN,
      countP_eq_card_filter hp.nodup hp.complete
        (fun x : A.Trans × WordsLE α N => x.2.1 ∈ A.generate I ω N x.1.src),
      Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hcard := card_filter_wordsLE (N := N) (A.generate I ω N τ.src) fun w hw =>
      (reach_of_mem_generate ω hw).1.length_eq.le.trans (hN _)
    exact (Finset.card_filter (fun w : WordsLE α N => w.1 ∈ A.generate I ω N τ.src)
      Finset.univ).symm.trans hcard

end Deterministic

section Law

variable {h : Q → ℝ} {hpos : ∀ q, 0 < h q} {hmono : ∀ {p a q}, A.δ p a q → h p ≤ h q}
  {pairs : List (A.Trans × WordsLE α N)}

/-- For a list of pairs without duplicates, Algorithm 1 with fresh coins and a query counter has
the law of the same procedure on a random tape. -/
theorem algLawQ_eq_map_algRunQ (hnd : pairs.Nodup) :
    A.algLawQ I h hpos hmono pairs =
      (A.tapeMeasure h hpos hmono N).map fun ω => A.algRunQ I ω pairs := by
  classical
  exact FreshCoins.seqLaw_eq_map_tapeRun (A.algNeedQ I) A.algStepQ (A.algBias h hpos hmono) hnd
    (A.algInit, 0)

/-- Counting the queries does not change the law of the sample sets: the first marginal of
`algLawQ` is `algLaw`. -/
theorem algLawQ_map_fst (hnd : pairs.Nodup) :
    (A.algLawQ I h hpos hmono pairs).map Prod.fst = A.algLaw I h hpos hmono pairs := by
  rw [algLawQ_eq_map_algRunQ hnd, algLaw_eq_map_algRun hnd,
    Measure.map_map measurable_fst (measurable_of_finite _)]
  exact congrArg (fun f => Measure.map f _) (funext fun ω => algRunQ_fst ω pairs)

/-- **The joint law of the sample sets and of the number of queries.**  Let all levels be at
most `N` and let `pairs` satisfy the order hypothesis.  The final family of sample sets and the
number of membership queries of Algorithm 1 with fresh coins have the joint law of
`generate I ω N` and `genQueries I ω N` on a random tape. -/
theorem algLawQ_eq_map_generate (hN : ∀ q, A.level q ≤ N) (hp : A.LevelOrdered pairs) :
    A.algLawQ I h hpos hmono pairs =
      (A.tapeMeasure h hpos hmono N).map fun ω => (A.generate I ω N, A.genQueries I ω N) := by
  rw [algLawQ_eq_map_algRunQ hp.nodup]
  exact congrArg (fun f => Measure.map f _) (funext fun ω => algRunQ_eq hN hp ω)

/-- The joint law of the sample sets and of the number of queries of Algorithm 1 with fresh
coins is the joint law of the sample sets and of `queries` in the percolation model. -/
theorem algLawQ_eq_model (hN : ∀ q, A.level q ≤ N) (hp : A.LevelOrdered pairs) :
    (A.algLawQ I h hpos hmono pairs).map (fun s => (s.1, (s.2 : ℝ))) =
      (A.canonTree I h hpos hmono).coins.map
        (fun ξ => (A.modelFamily I h hpos hmono ξ, A.queries I h hpos hmono ξ)) := by
  have hmeas : Measurable fun s : (Q → Finset (List α)) × ℕ => (s.1, (s.2 : ℝ)) :=
    measurable_fst.prodMk ((measurable_from_nat (f := fun n : ℕ => (n : ℝ))).comp measurable_snd)
  rw [algLawQ_eq_map_generate hN hp, Measure.map_map hmeas (measurable_of_finite _),
    ← generate_genQueries_law hN]
  rfl

end Law

end LNFA

end CountingToSampling

open CountingToSampling CountingToSampling.LNFA in
#print axioms algRunQ_fst
open CountingToSampling CountingToSampling.LNFA in
#print axioms algRunQ_eq
open CountingToSampling CountingToSampling.LNFA in
#print axioms algLawQ_eq_map_algRunQ
open CountingToSampling CountingToSampling.LNFA in
#print axioms algLawQ_map_fst
open CountingToSampling CountingToSampling.LNFA in
#print axioms algLawQ_eq_map_generate
open CountingToSampling CountingToSampling.LNFA in
#print axioms algLawQ_eq_model
