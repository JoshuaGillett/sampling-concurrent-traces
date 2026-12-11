import CountingToSampling.FreshCoinsQueries
import CountingToSampling.BudgetStop
import CountingToSampling.AdaptivePipeline

/-!
# Fresh coins in the counter, in the sampler and in Algorithm 4

Algorithms 3 and 4 of the paper flip *fresh coins*: every generation run of a round of
`Count`, and every sampling attempt, is a run of Algorithm 1 that flips a new coin whenever a
pair of a transition and a word passes the child test.  The laws `counterLaw (A.Galg I n)`,
`algAttemptLaw` and `budgetPipelineLaw` of this project are built instead from
`LNFA.generate` on a random tape (`tapeMeasure`, one pre-drawn coin per pair).
`FreshCoins.lean` proves the equivalence of the two for one stand-alone run of full depth.
This file carries that equivalence into the counter, the sampler and the pipeline.

## The run of `i` levels

A generation run of round `i` of the counter processes the levels `1, …, i` only, with the
working weights of the round.

* `A.LevelOrderedUpTo i pairs`: the order hypothesis for a run of `i` levels: the list `pairs`
  has no duplicates, contains exactly the pairs `(τ, w)` (`|w| ≤ N`) whose transition enters a
  level at most `i`, and is sorted by the level of the target.  `LevelOrdered.upTo`,
  `exists_levelOrderedUpTo`, `exists_levelOrderedUpTo_family`: such lists exist.
* **Deterministic lemmas** `algRun_eq_generate_upTo`: on every tape, the sequential procedure
  over such a list ends with the sample sets `generate I ω i` (no bound on the levels is
  needed); `algRunQ_eq_upTo`: and it has made `genQueries I ω i` membership queries (if all
  levels are at most the tape length).
* `algLaw_upTo_eq_map_generate`, `algLawQ_upTo_eq_map_generate`: hence Algorithm 1 with fresh
  coins, run on the levels `1, …, i`, has the law of `generate I ω i` on a random tape, also
  jointly with the number of queries.

## The counter

* `A.Gfresh I n pairs i W'`: the size law of one generation run of `i` levels **with fresh
  coins** under the weights `W'` (the law of the set sizes of `algLaw` over `pairs i`).
* **`Gfresh_eq_Galg`**: `A.Gfresh I n pairs i W' = A.Galg I n i W'`, for every `i` and `W'`.
  This is exactly the equality that the counter needs: `Galg … i W'` is the law of
  `q ↦ |generate I ω i q|` for a tape `ω` of length `n` (words of length at most `n`), run for
  `i` levels.  No hypothesis relating `i`, `n` and the levels is needed.
* `A.runCost i x`: the number of queries of a run of `i` levels with set sizes `x`;
  `roundCost_eq_sum_runCost`; **`algLawQ_upTo_sizes_queries`**: the pair (set sizes, number of
  queries counted by the sequential procedure) of a fresh-coin run has the law of
  `(x, runCost i x)` with `x` drawn from the size law.  So the cost `roundCost` charged by the
  counter is the number of membership queries of its fresh-coin runs.
* `A.freshCounterLaw I n pairs γ β`: the counter whose generation runs flip fresh coins.
  **`freshCounterLaw_eq`**: it is `algCounterLaw`.  `fresh_counter_accurate`: its accuracy.
* `A.freshStoppedCounterLaw`: the stopped (budgeted) counter of `BudgetStop.lean` with
  fresh-coin runs; `freshStoppedCounterLaw_eq`, `freshStoppedCounterLaw_map_out`: it is the
  stopped counter on tapes, and its output law is `budgetedCounterLaw`.

## The sampler

* `A.termSetOf I qF S`: the terminal set `S(qF)` of a family of sample sets, as canonical
  words; `A.freshOk qF M`: the no-abort event in terms of (family, number of queries).
* **`algLawQ_termSet_queries_real`**: the pair (terminal set, number of queries) of a run of
  Algorithm 1 with fresh coins and a query counter has the law of
  `(algTermSet I qF ω, genQueries I ω n)` on a random tape (event form).
* `freshAttemptLaw`: one sampling attempt whose generation run flips fresh coins.
  **`freshAttemptLaw_eq`**: it is `algAttemptLaw`.  `freshSampleLaw_eq`: `R` attempts.
* `freshBudgetSampleLaw`, **`freshBudgetSampleLaw_eq`**: the budgeted sampling phase (step 4
  of Algorithm 4) with fresh-coin attempts is `budgetSampleLaw`.

## Algorithm 4

* `A.freshPipelineLaw`: `κ` independent stopped runs of the counter with fresh-coin generation
  runs, coordinatewise medians and monotone weights, then the budgeted sampling phase with
  fresh-coin attempts.  **`freshPipelineLaw_eq`**: it is `budgetPipelineLaw`.
* `fresh_pipeline_uniform_explicit`: Theorem `thm:e2e` (the guarantee `≤ δ`) for
  `freshPipelineLaw` with the explicit adaptive parameters of Algorithm 4.

## Modelling choices and deviations from the paper

* **Fresh coins** are those of `FreshCoins.seqLaw`: a draw from a Bernoulli measure composed
  with the rest of the run by `Measure.bind`.  The equivalence is used at the level of one
  generation run.  The `γ · β` runs of a round are independent copies of the fresh-coin run
  (a product measure, `roundLaw`), the rounds are composed by `Measure.bind` (`counterLaw`),
  and the attempts of the sampling phase are independent copies (a product measure).
* **The order of the pairs.**  `pairs i` is the order in which a generation run of `i` levels
  processes the pairs (for the counter, a family `cpairs : ℕ → List _` with
  `∀ i, LevelOrderedUpTo i (cpairs i)`); a sampling attempt uses a list `spairs` with
  `LevelOrdered spairs`.  Any order compatible with the levels is allowed; all runs of a round
  use the same order.
* The loop over the words of a sample set is a loop over all words of length at most `n` in a
  fixed order, a word that is not in the set being skipped, as in `FreshCoins.lean`.
* In round `i` the coin of a pair `(q', s, q)` with `q` of level `i` has bias `h(q') / g(q)`:
  these are the working weights `work i W` of `LevelCounter.lean`, with which `Gfresh` is
  evaluated by `counterLaw`.
* The sampler statements need `0 < M` (the uniform index is drawn from `Fin M`), and the levels
  at most `n` (`hn`), as `algLawQ_eq_map_generate` does.
* The joint law of the terminal set and of the number of queries is stated in event form
  (no σ-algebra is put on sets of canonical words).
* The truncation of an attempt at `|T| · M` queries and of the sampling phase at its budget is
  that of `BudgetSampler.lean` (`attemptCost`, `budgetedFirst`), now applied to the number of
  queries counted by the fresh-coin procedure; it is not refined here.

There is no `sorry` and no axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable section

namespace CountingToSampling

/-! ## An attempt on a pushforward of the generation randomness -/

/-- **An attempt only depends on the law of what it reads.**  If the generation randomness is
the image under `f` of another randomness, the attempt is the attempt run on that randomness
with the terminal set and the no-abort event pulled back along `f`. -/
theorem attemptLaw_map {Ω Ω' T : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω)
    {f : Ω → Ω'} (hf : Measurable f) (S : Ω' → Finset T) (ok : Set Ω') {M : ℕ} (hM0 : 0 < M)
    (hg : Measurable fun p : Ω' × Fin M => attemptOut S ok p.1 p.2) :
    attemptLaw (P.map f) S ok M = attemptLaw P (fun ω => S (f ω)) (f ⁻¹' ok) M := by
  have hne : Nonempty (Fin M) := ⟨⟨0, hM0⟩⟩
  unfold attemptLaw
  have h1 : (P.map f).prod (uniformFin M) = (P.prod (uniformFin M)).map (Prod.map f id) := by
    have h := Measure.map_prod_map P (uniformFin M) hf measurable_id
    rwa [Measure.map_id] at h
  rw [h1, Measure.map_map hg (hf.prodMap measurable_id)]
  rfl

namespace LNFA

variable {α Q : Type*} [Finite α] [Finite Q] {A : LNFA α Q} {I : Indep α}

/-! ## The order of the pairs of a run of `i` levels -/

section UpTo

variable {N : ℕ}

/-- **The order hypothesis for a generation run of `i` levels**: every pair of a transition
into a level at most `i` and a word of length at most `N` occurs exactly once, no other pair
occurs, and the pairs are sorted by the level of the target of their transition. -/
structure LevelOrderedUpTo (A : LNFA α Q) (i : ℕ) (pairs : List (A.Trans × WordsLE α N)) :
    Prop where
  /-- no pair occurs twice -/
  nodup : pairs.Nodup
  /-- the pairs of the list are those whose transition enters a level at most `i` -/
  mem_iff : ∀ x, x ∈ pairs ↔ A.level x.1.tgt ≤ i
  /-- the pairs are sorted by the level of the target of their transition -/
  sorted : pairs.Pairwise fun x y => A.level x.1.tgt ≤ A.level y.1.tgt

omit [Finite α] [Finite Q] in
/-- The pairs of a full run whose transition enters a level at most `i`, in the same order. -/
theorem LevelOrdered.upTo {pairs : List (A.Trans × WordsLE α N)} (hp : A.LevelOrdered pairs)
    (i : ℕ) : A.LevelOrderedUpTo i (pairs.filter fun x => decide (A.level x.1.tgt ≤ i)) where
  nodup := hp.nodup.filter _
  mem_iff x := by
    rw [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hp.complete x, h⟩⟩
  sorted := hp.sorted.filter _

omit [Finite α] [Finite Q] in
/-- If all levels are at most `i`, a run of `i` levels is a full run. -/
theorem LevelOrdered.upTo_of_le {pairs : List (A.Trans × WordsLE α N)}
    (hp : A.LevelOrdered pairs) {i : ℕ} (hi : ∀ q, A.level q ≤ i) :
    A.LevelOrderedUpTo i pairs :=
  ⟨hp.nodup, fun x => ⟨fun _ => hi _, fun _ => hp.complete x⟩, hp.sorted⟩

/-- A list of pairs satisfying the order hypothesis for `i` levels exists. -/
theorem exists_levelOrderedUpTo (A : LNFA α Q) (N i : ℕ) :
    ∃ pairs : List (A.Trans × WordsLE α N), A.LevelOrderedUpTo i pairs := by
  obtain ⟨pairs, hp⟩ := A.exists_levelOrdered N
  exact ⟨_, hp.upTo i⟩

/-- A family of orders, one for every number of levels, exists. -/
theorem exists_levelOrderedUpTo_family (A : LNFA α Q) (N : ℕ) :
    ∃ pairs : ℕ → List (A.Trans × WordsLE α N), ∀ i, A.LevelOrderedUpTo i (pairs i) :=
  ⟨fun i => (A.exists_levelOrderedUpTo N i).choose,
    fun i => (A.exists_levelOrderedUpTo N i).choose_spec⟩

/-- The pairs of a run of `i` levels are a prefix of a complete list sorted by level. -/
lemma LevelOrderedUpTo.exists_rest {i : ℕ} {pairs : List (A.Trans × WordsLE α N)}
    (hp : A.LevelOrderedUpTo i pairs) :
    ∃ rest : List (A.Trans × WordsLE α N), (∀ x, x ∈ pairs ++ rest) ∧
      (pairs ++ rest).Pairwise fun x y => A.level x.1.tgt ≤ A.level y.1.tgt := by
  obtain ⟨all, hall⟩ := A.exists_levelOrdered N
  refine ⟨all.filter fun x => decide (¬ A.level x.1.tgt ≤ i), fun x => ?_, ?_⟩
  · by_cases hx : A.level x.1.tgt ≤ i
    · exact List.mem_append_left _ ((hp.mem_iff x).2 hx)
    · exact List.mem_append_right _ (List.mem_filter.2 ⟨hall.complete x, decide_eq_true hx⟩)
  · rw [List.pairwise_append]
    refine ⟨hp.sorted, hall.sorted.filter _, fun x hx y hy => ?_⟩
    have h1 := (hp.mem_iff x).1 hx
    have h2 : ¬ A.level y.1.tgt ≤ i := of_decide_eq_true (List.mem_filter.1 hy).2
    omega

/-! ## The deterministic lemmas for a run of `i` levels -/

/-- **The deterministic lemma for `i` levels.**  On every tape, Algorithm 1 run over the pairs
of the levels `1, …, i`, sorted by level, ends with the sample sets `generate I ω i`. -/
theorem algRun_eq_generate_upTo {i : ℕ} {pairs : List (A.Trans × WordsLE α N)}
    (hp : A.LevelOrderedUpTo i pairs) (ω : A.Tape N) :
    A.algRun I ω pairs = A.generate I ω i := by
  obtain ⟨rest, hall, hord⟩ := hp.exists_rest
  funext q
  ext v
  rw [mem_algRun_prefix hall hord ω pairs rest rfl q v]
  by_cases hq : A.level q ≤ i
  · rw [generate_stable ω le_rfl hq, mem_generate_level]
    refine or_congr_right ⟨fun ⟨y, _, hy⟩ => ⟨y, hy⟩, fun ⟨y, hy⟩ => ⟨y, ?_, hy⟩⟩
    refine (hp.mem_iff y).2 ?_
    rw [hy.1]
    exact hq
  · rw [generate_eq_empty ω (not_le.1 hq)]
    constructor
    · rintro (⟨hq0, -⟩ | ⟨x, hx, hxq, -⟩)
      · rw [hq0, A.level_init] at hq
        exact absurd (Nat.zero_le i) hq
      · rw [← hxq] at hq
        exact absurd ((hp.mem_iff x).1 hx) hq
    · intro h
      exact absurd h (Finset.notMem_empty _)

/-- **The deterministic lemma for `i` levels, with the query counter.**  If all levels are at
most the tape length, Algorithm 1 run over the pairs of the levels `1, …, i` ends with the
sample sets `generate I ω i` and has made `genQueries I ω i` membership queries. -/
theorem algRunQ_eq_upTo (hN : ∀ q, A.level q ≤ N) {i : ℕ}
    {pairs : List (A.Trans × WordsLE α N)} (hp : A.LevelOrderedUpTo i pairs) (ω : A.Tape N) :
    A.algRunQ I ω pairs = (A.generate I ω i, A.genQueries I ω i) := by
  classical
  obtain ⟨rest, hall, hord⟩ := hp.exists_rest
  refine Prod.ext ?_ ?_
  · rw [algRunQ_fst]
    exact algRun_eq_generate_upTo hp ω
  · show (A.algRunQ I ω pairs).2 = A.genQueries I ω i
    rw [algRunQ_snd_prefix hN hall hord ω pairs rest rfl]
    have hcount : pairs.countP (fun x => decide (x.2.1 ∈ A.generate I ω N x.1.src))
        = (Finset.univ.filter fun x : A.Trans × WordsLE α N =>
            A.level x.1.tgt ≤ i ∧ x.2.1 ∈ A.generate I ω N x.1.src).card := by
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hp.nodup.filter _)]
      congr 1
      ext x
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_filter,
        Finset.mem_univ, true_and, hp.mem_iff x]
    rw [hcount, Finset.card_filter, Fintype.sum_prod_type]
    unfold genQueries
    refine Finset.sum_congr rfl fun τ _ => ?_
    by_cases hτ : A.level τ.tgt ≤ i
    · have hsrc : A.level τ.src ≤ i := by
        have := A.level_δ τ.δ
        omega
      have hgen : A.generate I ω N τ.src = A.generate I ω i τ.src := by
        rw [generate_stable ω le_rfl (hN τ.src), generate_stable ω le_rfl hsrc]
      have hcard := card_filter_wordsLE (N := N) (A.generate I ω N τ.src) fun w hw =>
        (reach_of_mem_generate ω hw).1.length_eq.le.trans (hN _)
      rw [ite_eq_left hτ, ← hgen, ← hcard, Finset.card_filter]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hiff : (A.level (τ, w).1.tgt ≤ i ∧ (τ, w).2.1 ∈ A.generate I ω N (τ, w).1.src)
          ↔ w.1 ∈ A.generate I ω N τ.src := ⟨fun h => h.2, fun h => ⟨hτ, h⟩⟩
      exact if_congr hiff rfl rfl
    · rw [ite_eq_right hτ]
      refine Finset.sum_eq_zero fun w _ => ?_
      exact ite_eq_right fun h => hτ h.1

/-! ## The laws of a fresh-coin run of `i` levels -/

section Law

variable {h : Q → ℝ} {hpos : ∀ q, 0 < h q} {hmono : ∀ {p a q}, A.δ p a q → h p ≤ h q}
  {i : ℕ} {pairs : List (A.Trans × WordsLE α N)}

/-- **Fresh coins, `i` levels.**  Algorithm 1 with fresh coins, run over the pairs of the
levels `1, …, i`, has the law of `generate I ω i` on a random tape. -/
theorem algLaw_upTo_eq_map_generate (hp : A.LevelOrderedUpTo i pairs) :
    A.algLaw I h hpos hmono pairs =
      (A.tapeMeasure h hpos hmono N).map fun ω => A.generate I ω i := by
  rw [algLaw_eq_map_algRun hp.nodup]
  exact congrArg (fun f => Measure.map f _) (funext fun ω => algRun_eq_generate_upTo hp ω)

/-- **Fresh coins, `i` levels, with the number of queries.**  The final family of sample sets
and the number of membership queries of Algorithm 1 with fresh coins, run over the pairs of
the levels `1, …, i`, have the joint law of `generate I ω i` and `genQueries I ω i` on a
random tape. -/
theorem algLawQ_upTo_eq_map_generate (hN : ∀ q, A.level q ≤ N)
    (hp : A.LevelOrderedUpTo i pairs) :
    A.algLawQ I h hpos hmono pairs =
      (A.tapeMeasure h hpos hmono N).map fun ω => (A.generate I ω i, A.genQueries I ω i) := by
  rw [algLawQ_eq_map_algRunQ hp.nodup]
  exact congrArg (fun f => Measure.map f _) (funext fun ω => algRunQ_eq_upTo hN hp ω)

end Law

end UpTo

/-! ## The counter with fresh-coin generation runs -/

section Counter

variable {n : ℕ}

/-- The number of membership queries of a generation run of `i` levels whose sets have the
sizes `x`: one query for every transition into a level at most `i` and every word of the set
of its source. -/
def runCost (A : LNFA α Q) (i : ℕ) (x : Q → ℕ) : ℕ :=
  ∑ τ : A.Trans, if A.level τ.1.2.2 ≤ i then x τ.1.1 else 0

/-- The cost of a round is the sum of the costs of its runs. -/
lemma roundCost_eq_sum_runCost {γ β : ℕ} (i : ℕ) (runs : Runs Q γ β) :
    A.roundCost i runs = ∑ b, ∑ j, A.runCost i (runs b j) := rfl

/-- The number of queries of `generate` is `runCost` of its set sizes. -/
lemma genQueries_eq_runCost (ω : A.Tape n) (i : ℕ) :
    A.genQueries I ω i = A.runCost i fun q => (A.generate I ω i q).card := rfl

/-- **The size law of one generation run of `i` levels with fresh coins**, under the weights
`W'`: Algorithm 1 processes the pairs of the list `pairs i` and flips a fresh coin of bias
`h'(src τ) / h'(tgt τ)` whenever a pair `(τ, w)` passes the child test. -/
def Gfresh (A : LNFA α Q) (I : Indep α) (n : ℕ) (pairs : ℕ → List (A.Trans × WordsLE α n)) :
    ℕ → ValidW A → Measure (Q → ℕ) :=
  fun i W' => (A.algLaw I W'.h W'.pos W'.mono (pairs i)).map fun S q => (S q).card

variable {pairs : ℕ → List (A.Trans × WordsLE α n)}

/-- **The size law of a fresh-coin run is the size law used by the counter.**  For a run of
`i` levels over a list of pairs satisfying the order hypothesis,
`Gfresh … i W' = Galg … i W'`: the law of the set sizes `q ↦ |generate I ω i q|` on a random
tape of length `n`. -/
theorem Gfresh_eq_Galg (hp : ∀ i, A.LevelOrderedUpTo i (pairs i)) (i : ℕ) (W' : ValidW A) :
    A.Gfresh I n pairs i W' = A.Galg I n i W' := by
  unfold Gfresh Galg
  rw [algLaw_upTo_eq_map_generate (hp i)]
  exact Measure.map_map Measurable.of_discrete (measurable_of_finite _)

/-- The size laws as functions. -/
theorem Gfresh_eq_Galg' (hp : ∀ i, A.LevelOrderedUpTo i (pairs i)) :
    A.Gfresh I n pairs = A.Galg I n :=
  funext fun i => funext fun W' => Gfresh_eq_Galg hp i W'

/-- **The cost charged by the counter is the number of queries of the fresh-coin run.**  The
pair (set sizes, number of membership queries counted by the sequential procedure) of a
fresh-coin run of `i` levels has the law of `(x, runCost i x)`, where `x` has the size law of
the run. -/
theorem algLawQ_upTo_sizes_queries (hn : ∀ q, A.level q ≤ n) {h : Q → ℝ}
    {hpos : ∀ q, 0 < h q} {hmono : ∀ {p a q}, A.δ p a q → h p ≤ h q} {i : ℕ}
    {l : List (A.Trans × WordsLE α n)} (hl : A.LevelOrderedUpTo i l) :
    (A.algLawQ I h hpos hmono l).map (fun s => ((fun q => (s.1 q).card), s.2))
      = ((A.algLaw I h hpos hmono l).map fun S q => (S q).card).map
          fun x => (x, A.runCost i x) := by
  have hL : (A.algLawQ I h hpos hmono l).map (fun s => ((fun q => (s.1 q).card), s.2))
      = (A.tapeMeasure h hpos hmono n).map fun ω =>
          ((fun q => (A.generate I ω i q).card), A.genQueries I ω i) := by
    rw [algLawQ_upTo_eq_map_generate hn hl]
    exact Measure.map_map Measurable.of_discrete (measurable_of_finite _)
  have hR : ((A.algLaw I h hpos hmono l).map fun S q => (S q).card).map
        (fun x => (x, A.runCost i x))
      = (A.tapeMeasure h hpos hmono n).map fun ω =>
          ((fun q => (A.generate I ω i q).card), A.genQueries I ω i) := by
    rw [algLaw_upTo_eq_map_generate hl,
      Measure.map_map (μ := A.tapeMeasure h hpos hmono n) Measurable.of_discrete
        (measurable_of_finite _)]
    exact Measure.map_map Measurable.of_discrete (measurable_of_finite _)
  rw [hL, hR]

/-- **The counter whose generation runs flip fresh coins**, after `n` rounds. -/
def freshCounterLaw (A : LNFA α Q) (I : Indep α) (n : ℕ)
    (pairs : ℕ → List (A.Trans × WordsLE α n)) (γ β : ℕ) : Measure (CState A) :=
  counterLaw (A.Gfresh I n pairs) γ β n

/-- **The counter with fresh-coin generation runs has the law `algCounterLaw`.** -/
theorem freshCounterLaw_eq (hp : ∀ i, A.LevelOrderedUpTo i (pairs i)) (γ β : ℕ) :
    A.freshCounterLaw I n pairs γ β = A.algCounterLaw I n γ β :=
  counterLaw_congr' (Gfresh_eq_Galg hp) γ β n

/-- **Theorem `thm:count` for the counter with fresh-coin runs.**  After `n` rounds the
weights are `ε`-accurate, except with probability `|Q| · (√(7/16))^γ`. -/
theorem fresh_counter_accurate (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {ε : ℝ} (hε0 : 0 < ε) {K : ℕ}
    (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t) {β : ℕ}
    (hβ : 8 * (1 + ε) * K * n ≤ β * ε ^ 2) (γ : ℕ)
    (hp : ∀ i, A.LevelOrderedUpTo i (pairs i)) :
    (A.freshCounterLaw I n pairs γ β).real {s | ¬ Accurate I ε s.weights}
      ≤ (Nat.card Q : ℝ) * Real.sqrt (7 / 16) ^ γ := by
  rw [freshCounterLaw_eq hp]
  exact alg_counter_accurate' hn hreach hε0 hK hβ γ

/-- **The stopped counter with fresh-coin generation runs**: the run of `BudgetStop.lean` that
stops before a round that would exceed the budget `b`. -/
def freshStoppedCounterLaw (A : LNFA α Q) (I : Indep α) (n : ℕ)
    (pairs : ℕ → List (A.Trans × WordsLE α n)) (γ β : ℕ) (b : ℝ) :
    Measure (Halting (CState A)) :=
  stoppedCounterLaw (A.Gfresh I n pairs) γ β b n

/-- The stopped counter with fresh-coin runs is the stopped counter on tapes. -/
theorem freshStoppedCounterLaw_eq (hp : ∀ i, A.LevelOrderedUpTo i (pairs i)) (γ β : ℕ)
    (b : ℝ) : A.freshStoppedCounterLaw I n pairs γ β b = A.stoppedAlgCounterLaw I n γ β b := by
  unfold freshStoppedCounterLaw stoppedAlgCounterLaw
  rw [Gfresh_eq_Galg' hp]

/-- **Lemma `lem:budget` with fresh coins and a run that stops**: the output law of the stopped
counter with fresh-coin generation runs is `budgetedCounterLaw`. -/
theorem freshStoppedCounterLaw_map_out (hp : ∀ i, A.LevelOrderedUpTo i (pairs i)) (γ β : ℕ)
    {b : ℝ} (hb : 0 ≤ b) :
    (A.freshStoppedCounterLaw I n pairs γ β b).map stopOut = A.budgetedCounterLaw I n γ β b := by
  rw [freshStoppedCounterLaw_eq hp]
  exact stoppedAlgCounterLaw_map_out I n γ β hb

end Counter

/-! ## The sampler with fresh-coin attempts -/

section Sampler

variable {n : ℕ}

open Classical in
/-- The terminal set `S(qF)` of a family of sample sets, as a set of canonical words. -/
def termSetOf (A : LNFA α Q) (I : Indep α) (qF : Q) (S : Q → Finset (List α)) :
    Finset (CanWord A I qF) :=
  Finset.univ.filter fun u => u.word ∈ S qF

/-- The terminal set of a run on a tape is the terminal set of its family of sample sets. -/
lemma algTermSet_eq_termSetOf (qF : Q) (ω : A.Tape n) :
    A.algTermSet I qF ω = A.termSetOf I qF (A.generate I ω n) := by
  unfold algTermSet termSetOf
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- The no-abort event of an attempt, in terms of the family of sample sets and the number of
queries: at most `M` words in `S(qF)` and at most `|T| · M` membership queries. -/
def freshOk (A : LNFA α Q) (qF : Q) (M : ℕ) : Set ((Q → Finset (List α)) × ℕ) :=
  {s | (s.1 qF).card ≤ M ∧ (s.2 : ℝ) ≤ (Fintype.card A.Trans : ℝ) * M}

variable {spairs : List (A.Trans × WordsLE α n)}

/-- **The law of (terminal set, number of queries) of a fresh-coin run.**  Every event of the
terminal set and of the number of membership queries of Algorithm 1 with fresh coins has the
probability of the corresponding event of `(algTermSet I qF ω, genQueries I ω n)` on a random
tape. -/
theorem algLawQ_termSet_queries_real (hn : ∀ q, A.level q ≤ n) (hs : A.LevelOrdered spairs)
    (W : ValidW A) (qF : Q) (F : Set (Finset (CanWord A I qF) × ℕ)) :
    (A.algLawQ I W.h W.pos W.mono spairs).real {s | (A.termSetOf I qF s.1, s.2) ∈ F}
      = (A.tapeMeasure W.h W.pos W.mono n).real
          {ω | (A.algTermSet I qF ω, A.genQueries I ω n) ∈ F} := by
  rw [algLawQ_eq_map_generate hn hs,
    map_measureReal_apply (measurable_of_finite _) MeasurableSet.of_discrete]
  have hset : (fun ω : A.Tape n => (A.generate I ω n, A.genQueries I ω n)) ⁻¹'
        {s | (A.termSetOf I qF s.1, s.2) ∈ F}
      = {ω | (A.algTermSet I qF ω, A.genQueries I ω n) ∈ F} := by
    ext ω
    show (A.termSetOf I qF (A.generate I ω n), A.genQueries I ω n) ∈ F ↔ _
    rw [← algTermSet_eq_termSetOf]
    exact Iff.rfl
  rw [hset]

/-- **One sampling attempt whose generation run flips fresh coins**: run Algorithm 1 with
fresh coins and a query counter over the list `spairs`; abort outside `freshOk`; draw a uniform
index in `Fin M` and output the word of `S(qF)` with that index, if there is one. -/
def freshAttemptLaw (I : Indep α) (n : ℕ) (W : ValidW A) (qF : Q) (M : ℕ)
    (spairs : List (A.Trans × WordsLE α n)) : Measure (Option (CanWord A I qF)) :=
  attemptLaw (A.algLawQ I W.h W.pos W.mono spairs)
    (fun s : (Q → Finset (List α)) × ℕ => A.termSetOf I qF s.1) (A.freshOk qF M) M

/-- **An attempt with fresh coins has the law `algAttemptLaw`.** -/
theorem freshAttemptLaw_eq (hn : ∀ q, A.level q ≤ n) (hs : A.LevelOrdered spairs)
    (W : ValidW A) (qF : Q) {M : ℕ} (hM0 : 0 < M) :
    freshAttemptLaw I n W qF M spairs = algAttemptLaw I n W qF M := by
  have hS : (fun ω : A.Tape n => A.termSetOf I qF (A.generate I ω n)) = A.algTermSet I qF :=
    funext fun ω => (algTermSet_eq_termSetOf qF ω).symm
  unfold freshAttemptLaw algAttemptLaw
  rw [algLawQ_eq_map_generate hn hs, ← hS]
  exact attemptLaw_map _ (measurable_of_finite _) _ _ hM0 Measurable.of_discrete

/-- `R` attempts with fresh coins: the output of the first successful attempt. -/
def freshSampleLaw (I : Indep α) (n : ℕ) (W : ValidW A) (qF : Q) (M R : ℕ)
    (spairs : List (A.Trans × WordsLE α n)) : Measure (Option (CanWord A I qF)) :=
  (Measure.pi fun _ : Fin R => freshAttemptLaw I n W qF M spairs).map firstSome

/-- `R` attempts with fresh coins have the law `algSampleLaw`. -/
theorem freshSampleLaw_eq (hn : ∀ q, A.level q ≤ n) (hs : A.LevelOrdered spairs)
    (W : ValidW A) (qF : Q) {M : ℕ} (hM0 : 0 < M) (R : ℕ) :
    freshSampleLaw I n W qF M R spairs = algSampleLaw I n W qF M R := by
  unfold freshSampleLaw algSampleLaw
  rw [freshAttemptLaw_eq hn hs W qF hM0]

/-- The randomness of `R` attempts with fresh coins: `R` independent pairs of a fresh-coin run
(family of sample sets, number of queries) and a uniform index. -/
def freshSampleSpace (I : Indep α) (n : ℕ) (W : ValidW A) (M R : ℕ)
    (spairs : List (A.Trans × WordsLE α n)) :
    Measure (Fin R → ((Q → Finset (List α)) × ℕ) × Fin M) :=
  Measure.pi fun _ : Fin R => (A.algLawQ I W.h W.pos W.mono spairs).prod (uniformFin M)

/-- The outputs of the `R` attempts with fresh coins. -/
def freshAttemptOuts (A : LNFA α Q) (I : Indep α) (qF : Q) (M : ℕ) {R : ℕ}
    (y : Fin R → ((Q → Finset (List α)) × ℕ) × Fin M) : Fin R → Option (CanWord A I qF) :=
  fun k => attemptOut (fun s : (Q → Finset (List α)) × ℕ => A.termSetOf I qF s.1)
    (A.freshOk qF M) (y k).1 (y k).2

/-- **The output of the budgeted sampling phase with fresh coins**: the output of the first
successful attempt, provided the attempts up to it make at most `B` queries in total (an
attempt makes at most `|T| · M` queries); `none` otherwise. -/
def freshBudgetSampleOut (A : LNFA α Q) (I : Indep α) (qF : Q) (M B : ℕ) {R : ℕ}
    (y : Fin R → ((Q → Finset (List α)) × ℕ) × Fin M) : Option (CanWord A I qF) :=
  budgetedFirst B (A.freshAttemptOuts I qF M y)
    fun k => min (y k).1.2 (Fintype.card A.Trans * M)

/-- **The output law of the budgeted sampling phase with fresh-coin attempts.** -/
def freshBudgetSampleLaw (I : Indep α) (n : ℕ) (W : ValidW A) (qF : Q) (M R B : ℕ)
    (spairs : List (A.Trans × WordsLE α n)) : Measure (Option (CanWord A I qF)) :=
  (freshSampleSpace I n W M R spairs).map (A.freshBudgetSampleOut I qF M B)

/-- **The budgeted sampling phase with fresh-coin attempts has the law `budgetSampleLaw`.** -/
theorem freshBudgetSampleLaw_eq (hn : ∀ q, A.level q ≤ n) (hs : A.LevelOrdered spairs)
    (W : ValidW A) (qF : Q) {M : ℕ} (hM0 : 0 < M) (R B : ℕ) :
    freshBudgetSampleLaw I n W qF M R B spairs = budgetSampleLaw I n W qF M R B := by
  have hne : Nonempty (Fin M) := ⟨⟨0, hM0⟩⟩
  have hfm : Measurable fun ω : A.Tape n => (A.generate I ω n, A.genQueries I ω n) :=
    measurable_of_finite _
  have hF : Measurable (Prod.map (fun ω : A.Tape n => (A.generate I ω n, A.genQueries I ω n))
      (id : Fin M → Fin M)) := hfm.prodMap measurable_id
  have h1 : (A.algLawQ I W.h W.pos W.mono spairs).prod (uniformFin M)
      = ((A.tapeMeasure W.h W.pos W.mono n).prod (uniformFin M)).map
          (Prod.map (fun ω : A.Tape n => (A.generate I ω n, A.genQueries I ω n)) id) := by
    rw [algLawQ_eq_map_generate hn hs]
    have h := Measure.map_prod_map (A.tapeMeasure W.h W.pos W.mono n) (uniformFin M) hfm
      measurable_id
    rwa [Measure.map_id] at h
  have h2 : freshSampleSpace I n W M R spairs
      = (sampleSpace n W M R).map fun x k =>
          Prod.map (fun ω : A.Tape n => (A.generate I ω n, A.genQueries I ω n)) id (x k) := by
    unfold freshSampleSpace sampleSpace
    rw [h1]
    exact (Measure.pi_map_pi
      (μ := fun _ : Fin R => (A.tapeMeasure W.h W.pos W.mono n).prod (uniformFin M))
      (f := fun _ => Prod.map (fun ω : A.Tape n => (A.generate I ω n, A.genQueries I ω n)) id)
      fun _ => hF.aemeasurable).symm
  have hG : Measurable fun (x : Fin R → A.Tape n × Fin M) (k : Fin R) =>
      Prod.map (fun ω : A.Tape n => (A.generate I ω n, A.genQueries I ω n)) id (x k) :=
    Measurable.of_eval fun k => hF.comp (measurable_pi_apply k)
  have hfun : (A.freshBudgetSampleOut I qF M B ∘ fun (x : Fin R → A.Tape n × Fin M)
        (k : Fin R) =>
        Prod.map (fun ω : A.Tape n => (A.generate I ω n, A.genQueries I ω n)) id (x k))
      = budgetSampleOut I n qF M B := by
    funext x
    have houts : (A.freshAttemptOuts I qF M fun k =>
          Prod.map (fun ω : A.Tape n => (A.generate I ω n, A.genQueries I ω n)) id (x k))
        = attemptOuts I n qF M x := by
      funext k
      have hS : (fun ω : A.Tape n => A.termSetOf I qF (A.generate I ω n))
          = A.algTermSet I qF := funext fun ω => (algTermSet_eq_termSetOf qF ω).symm
      show attemptOut (fun ω : A.Tape n => A.termSetOf I qF (A.generate I ω n))
          (A.algOk I n qF M) (x k).1 (x k).2
        = attemptOut (A.algTermSet I qF) (A.algOk I n qF M) (x k).1 (x k).2
      rw [hS]
    show budgetedFirst B (A.freshAttemptOuts I qF M fun k =>
          Prod.map (fun ω : A.Tape n => (A.generate I ω n, A.genQueries I ω n)) id (x k))
        (fun k => A.attemptCost I n M (x k).1)
      = budgetedFirst B (attemptOuts I n qF M x) (fun k => A.attemptCost I n M (x k).1)
    rw [houts]
  unfold freshBudgetSampleLaw budgetSampleLaw
  rw [h2, Measure.map_map Measurable.of_discrete hG, hfun]

end Sampler

/-! ## Algorithm 4 with fresh coins -/

section Pipeline

variable {n : ℕ} {cpairs : ℕ → List (A.Trans × WordsLE α n)}
  {spairs : List (A.Trans × WordsLE α n)}

/-- **The weights of the preprocessing phase with fresh coins**: `κ` independent stopped runs
of the counter with fresh-coin generation runs, coordinatewise medians (a stopped run
contributes `0`), monotone weights. -/
def freshPreWeightLaw (A : LNFA α Q) (I : Indep α) (n : ℕ)
    (cpairs : ℕ → List (A.Trans × WordsLE α n)) (γ β : ℕ) (b : ℝ) (κ : ℕ) :
    Measure (ValidW A) :=
  (Measure.pi fun _ : Fin κ => A.freshStoppedCounterLaw I n cpairs γ β b).map
    fun t => medW fun i => stopOut (t i)

/-- The preprocessing phase with fresh coins has the law `preWeightLaw`. -/
theorem freshPreWeightLaw_eq (hc : ∀ i, A.LevelOrderedUpTo i (cpairs i)) (γ β : ℕ) {b : ℝ}
    (hb : 0 ≤ b) (κ : ℕ) :
    A.freshPreWeightLaw I n cpairs γ β b κ = A.preWeightLaw I n γ β b κ := by
  unfold freshPreWeightLaw
  rw [freshStoppedCounterLaw_eq hc, ← preWeightLaw_eq_stopped I n γ β hb κ]

/-- **The output law of Algorithm 4, steps 2–4, with fresh coins.**  The preprocessing phase
makes `κ` independent stopped runs of the counter whose generation runs flip fresh coins
(orders `cpairs`), and computes the weights `W`; then the budgeted sampling phase is run with
fresh-coin attempts (order `spairs`), the cap `M W`, `R W` attempts and a total budget of
`4 · R W · |T|` membership queries. -/
def freshPipelineLaw (A : LNFA α Q) (I : Indep α) (n : ℕ)
    (cpairs : ℕ → List (A.Trans × WordsLE α n)) (spairs : List (A.Trans × WordsLE α n))
    (γ β : ℕ) (b : ℝ) (κ : ℕ) (qF : Q) (M R : ValidW A → ℕ) :
    Measure (Option (CanWord A I qF)) :=
  (A.freshPreWeightLaw I n cpairs γ β b κ).bind fun W =>
    freshBudgetSampleLaw I n W qF (M W) (R W) (4 * R W * Fintype.card A.Trans) spairs

/-- **Algorithm 4 with fresh coins has the law `budgetPipelineLaw`.**  All levels are at most
`n`, the orders of the pairs satisfy the order hypotheses, `0 ≤ b` and the caps are
positive. -/
theorem freshPipelineLaw_eq (hn : ∀ q, A.level q ≤ n)
    (hc : ∀ i, A.LevelOrderedUpTo i (cpairs i)) (hs : A.LevelOrdered spairs) (γ β : ℕ)
    {b : ℝ} (hb : 0 ≤ b) (κ : ℕ) (qF : Q) {M : ValidW A → ℕ} (hM0 : ∀ W, 0 < M W)
    (R : ValidW A → ℕ) :
    A.freshPipelineLaw I n cpairs spairs γ β b κ qF M R
      = A.budgetPipelineLaw I n γ β b κ qF M R := by
  unfold freshPipelineLaw budgetPipelineLaw
  rw [freshPreWeightLaw_eq hc γ β hb κ]
  exact congrArg (Measure.bind _)
    (funext fun W => freshBudgetSampleLaw_eq hn hs W qF (hM0 W) _ _)

/-- **Theorem `thm:e2e` for Algorithm 4 with fresh coins**, with the explicit adaptive
parameters: the output law of `freshPipelineLaw` is within `δ` of the uniform law on the
canonical words of `𝒯(qF)`. -/
theorem fresh_pipeline_uniform_explicit (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {K : ℕ}
    (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) {qF : Q} (hco : ∀ q, ∃ v, A.Path q v qF)
    (hc : ∀ i, A.LevelOrderedUpTo i (cpairs i)) (hs : A.LevelOrdered spairs) :
    (1 / 2) * ((A.freshPipelineLaw I n cpairs spairs (Alg4.γ Q) (Alg4.β K n) (Alg4.b A K n)
          (Alg4.κ δ) qF (Alg4.Mhat K n δ qF) (Alg4.Rhat K n δ qF)).real {none}
        + ∑ u : CanWord A I qF,
            |(A.freshPipelineLaw I n cpairs spairs (Alg4.γ Q) (Alg4.β K n) (Alg4.b A K n)
                (Alg4.κ δ) qF (Alg4.Mhat K n δ qF) (Alg4.Rhat K n δ qF)).real {some u}
              - 1 / (A.C I qF : ℝ)|)
      ≤ δ := by
  have hb : 0 ≤ Alg4.b A K n := by
    unfold Alg4.b
    positivity
  have hM0 : ∀ W : ValidW A, 0 < Alg4.Mhat K n δ qF W := by
    obtain ⟨v, hv⟩ := hco A.init
    intro W
    have hM : 4 * Real.exp (-(Alg4.Mhat K n δ qF W : ℝ) / (2 * Bhat (1 / 2) K n (W.h qF)))
        ≤ δ / 4 :=
      cap_exp_le (Bhat_pos (by norm_num) (by norm_num) K n (W.one_le_of_path hv))
        (by positivity) (Nat.le_ceil _)
    exact cap_pos_of_exp_le hM (by linarith)
  rw [freshPipelineLaw_eq hn hc hs _ _ hb _ qF hM0]
  exact adaptive_pipeline_uniform_explicit hn hreach hK hδ0 hδ1 hco

end Pipeline

end LNFA

end CountingToSampling

/-! ## Axiom audit -/

#print axioms CountingToSampling.attemptLaw_map
#print axioms CountingToSampling.LNFA.exists_levelOrderedUpTo_family
#print axioms CountingToSampling.LNFA.algRun_eq_generate_upTo
#print axioms CountingToSampling.LNFA.algRunQ_eq_upTo
#print axioms CountingToSampling.LNFA.algLaw_upTo_eq_map_generate
#print axioms CountingToSampling.LNFA.algLawQ_upTo_eq_map_generate
#print axioms CountingToSampling.LNFA.Gfresh_eq_Galg
#print axioms CountingToSampling.LNFA.algLawQ_upTo_sizes_queries
#print axioms CountingToSampling.LNFA.freshCounterLaw_eq
#print axioms CountingToSampling.LNFA.fresh_counter_accurate
#print axioms CountingToSampling.LNFA.freshStoppedCounterLaw_eq
#print axioms CountingToSampling.LNFA.freshStoppedCounterLaw_map_out
#print axioms CountingToSampling.LNFA.algLawQ_termSet_queries_real
#print axioms CountingToSampling.LNFA.freshAttemptLaw_eq
#print axioms CountingToSampling.LNFA.freshSampleLaw_eq
#print axioms CountingToSampling.LNFA.freshBudgetSampleLaw_eq
#print axioms CountingToSampling.LNFA.freshPreWeightLaw_eq
#print axioms CountingToSampling.LNFA.freshPipelineLaw_eq
#print axioms CountingToSampling.LNFA.fresh_pipeline_uniform_explicit
