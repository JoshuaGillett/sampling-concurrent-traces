import CountingToSampling.FreshPipeline
import CountingToSampling.AttemptLiteral

/-!
# The budgeted counter that stops before a single run, and before a single query

Lemma `lem:budget` of the paper runs `Count` "and stops with output `⊥` before any query that
would exceed the budget of `b`".  `BudgetStop.lean` formalizes a run that stops before a
*round*.  This file refines the granularity twice, to the single generation runs (Part 1) and
to the single membership queries (Part 2), and proves in both cases that the pair
(output, number of queries asked) of the stopped process has the law of
`(budgetOut b s, min s.cost ⌊b⌋₊)` for the final state `s` of the complete counter
(`algCounterLaw`).  Hence its output law is `budgetedCounterLaw` and it asks at most `b`
queries.

## Costed procedures (namespace `CountingToSampling`)

A *costed outcome* is a pair `(y, c) : Y × ℕ` of an output and a number of queries; a *stopped
outcome* is a pair `(o, c) : Option Y × ℕ`, where `o = none` is `⊥` (the run was stopped).

* `costTrunc r (y, c) = (if c ≤ r then some y else none, min c r)`: what a run that stops
  before the query number `r + 1` shows of a complete run with the outcome `(y, c)`.
* `contStop κ r t`: the continuation of a stopped process with the total budget `r` after a
  first stage that ended in `t`.  From `(some y, c)` the stopped second stage `κ (r - c) y` is
  run with the remaining budget and `c` is added to its number of queries; from `(none, c)`
  nothing is drawn (the kernel is a Dirac measure).
* **Composition lemma** `contStop_costTrunc` (for a fixed outcome of the first stage) and
  `bind_contStop_costTrunc`: if the stopped second stage is the truncation of a costed
  procedure `k` (`κ r y = (k y).map (costTrunc r)`), then the first stage truncated at `r`
  followed by the stopped second stage has the law of the truncation at `r` of the composed
  procedure with the costs added.  If the first stage is stopped the outcome is `(⊥, r)`; if
  the second stage is stopped after a first stage of cost `c`, `c + (r - c) = r` queries were
  asked.
* `seqStop σ m r`: `m` stopped stages one after the other with the total budget `r`, where
  `σ r'` is the law of one stopped stage with the remaining budget `r'`; the outcome is the
  vector of the `m` outputs, or `⊥`, and the total number of queries asked.
* `pi_succ_map_eq_bind`: a function of `m + 1` independent draws has the law obtained by
  drawing the coordinate `0` first and then the others (from
  `measurePreserving_piFinSuccAbove`).
* **`seqStop_eq`**: if `σ r = μ.map fun x => costTrunc r (x, cost x)` for every `r`, then
  `seqStop σ m r` is the truncation at `r` of `m` independent draws from `μ` (the product
  measure `Measure.pi`) with the costs added.

## The stopped counter built from stopped runs (namespace `LNFA`)

* `stopRound σ γ β i W r`: one stopped round: `γ` batches of `β` stopped runs, one after the
  other (`seqStop (seqStop σ β) γ r`), and then the update of the weights.
  `stopRound_eq`: it is the truncation at `r` of the round of `counterLaw`
  (`roundLaw`, a product measure; `update`; `roundCost`).
* `stoppedCounterOf σrun γ β B i`: the stopped counter with the budget `B` after `i` rounds,
  built from a family `σrun i W' r` of laws of stopped generation runs (`i` levels, weights
  `W'`, remaining budget `r`).  Its value is the pair (weights or `⊥`, number of queries
  asked).
* **`stoppedCounterOf_eq`**: if every `σrun i W' r` is the truncation at `r` of (sizes drawn
  from `G i W'`, cost `runCost i`), then `stoppedCounterOf σrun γ β B n
  = (counterLaw G γ β n).map fun s => costTrunc B (s.weights, s.cost)`.
* `costTrunc_floor`: for `0 ≤ b`,
  `costTrunc ⌊b⌋₊ (s.weights, s.cost) = (budgetOut b s, min s.cost ⌊b⌋₊)`.
  `min_floor_le_budgetCost`: `min s.cost ⌊b⌋₊ ≤ budgetCost b s`;
  `min_natCast_eq_budgetCost`: equality for a natural budget.
* `stoppedCounterOf_map`, `stoppedCounterOf_map_out`, `stoppedCounterOf_queries_le`,
  `stoppedCounterOf_queries_le_real`: the consequences for a real budget `b ≥ 0`.

## Part 1: stopping before a generation run

* `cutRunLaw G i W' r = (G i W').map fun x => costTrunc r (x, runCost i x)`: a generation run
  as a costed procedure, cut at the remaining budget.
* `runStoppedCounterLaw G γ β B i = stoppedCounterOf (cutRunLaw G) γ β B i`, and
  `A.runStoppedAlgCounterLaw I n γ β B` for `G = A.Galg I n` after `n` rounds.
* `runStoppedCounterLaw_eq`, **`runStoppedCounterLaw_map`** (the law of (output, number of
  queries asked)), **`runStoppedCounterLaw_map_out`** (the output law),
  **`runStoppedCounterLaw_queries_le`**, `runStoppedCounterLaw_queries_le_real` (at most `B`,
  resp. `b`, queries almost surely); `runStoppedAlgCounterLaw_map`,
  `runStoppedAlgCounterLaw_map_out` (`= budgetedCounterLaw`),
  `runStoppedAlgCounterLaw_queries_le`.

## Part 2: stopping before a membership query

* `queryRunLaw I l W' r`: a generation run that stops before the query number `r + 1`: the
  literal sequential procedure `litLaw` of `AttemptLiteral.lean` (fresh coins, a query counter,
  an abort flag) over the list `l` of pairs, mapped by `litOutcome` to (sizes or `⊥`, number
  of queries asked).
* **`queryRunLaw_eq`** (the base case): for `hn : ∀ q, A.level q ≤ n` and
  `LevelOrderedUpTo i l`, `queryRunLaw I l W' r
  = (A.Galg I n i W').map fun x => costTrunc r (x, A.runCost i x)`.  It follows from
  `litRun_trunc` (every tape) and `algRunQ_eq_upTo`.
* `A.queryStoppedCounterLaw I n pairs γ β B`: **the counter that stops before any membership
  query that would exceed the budget**: `stoppedCounterOf` with the runs `queryRunLaw`, after
  `n` rounds.
* `queryStoppedCounterLaw_eq` (natural budget), **`queryStoppedCounterLaw_map`**:
  for `0 ≤ b`, `A.queryStoppedCounterLaw I n pairs γ β ⌊b⌋₊
  = (A.algCounterLaw I n γ β).map fun s => (budgetOut b s, min s.cost ⌊b⌋₊)`;
  `queryStoppedCounterLaw_map_fresh`: the same with `freshCounterLaw`.
* **`queryStoppedCounterLaw_map_out`**: the output law is `budgetedCounterLaw`.
* **`queryStoppedCounterLaw_queries_le`** (`queryStoppedCounterLaw_queries_le_nat`): almost
  surely at most `b` (resp. `B`) queries.
* `queryStoppedCounterLaw_eq_runStopped`, `queryStoppedCounterLaw_map_out_eq_roundStopped`:
  comparison with the run-stopped counter (same law) and with the round-stopped counter of
  `BudgetStop.lean` (same output law).
* `queryStopped_counter_accurate`: Lemma `lem:budget` (accuracy with probability `≥ 3/4`) for
  the counter that stops before a query.

## `κ` independent stopped runs and Algorithm 4

* `pi_queries_le_ae`, `preWeightLaw_eq_of_map_fst`: for any law `ν` of (output, queries) with
  the output law `budgetedCounterLaw`: `κ` independent copies ask at most `κ · b` queries, and
  `preWeightLaw` is the law of `medW` of their outputs.
* `preWeightLaw_eq_runStopped`, `runStopped_runs_queries_le_ae` (Part 1);
  **`preWeightLaw_eq_queryStopped`**, **`queryStopped_runs_queries_le_ae`** (Part 2);
  `queryStoppedRuns_eq` (the joint law of the `κ` pairs), `sum_min_floor_le_preQueries` (the
  total number of queries is at most `preQueries b`), `queryStopped_preprocess_fail_le`.
* `queryPipelineLaw`, `queryPipelineLaw_eq`, `query_pipeline_uniform_explicit`: Algorithm 4
  whose preprocessing phase uses the counters that stop before a query has the law
  `budgetPipelineLaw`, and Theorem `thm:e2e` holds for it.

## Deviations and modelling choices

* **The value of the stopped laws** is a pair in `Option (ValidW A) × ℕ`: `(some W, c)` is a
  run with the weights `W` after `c` queries, `(none, c)` a run that has stopped after `c`
  queries.  The first component is the output, the second the number of queries asked.  (It
  carries the information of `Halting (CState A)` of `BudgetStop.lean` with its two maps
  `stopOut` and `stopQueries`.)  The laws are stated directly for this pair, so
  `queryStoppedCounterLaw_map` is an equality for the law itself, with no map on the left.
* **The budget is a natural number `B`.**  For a real `b ≥ 0` the statements use `B = ⌊b⌋₊`;
  `cost ≤ b` iff `cost ≤ ⌊b⌋₊` (`costTrunc_floor`).  The number of queries asked is the natural
  number `min cost ⌊b⌋₊`.  It is at most `budgetCost b = min cost b`, and equal to it when `b`
  is a natural number; `min cost b` itself need not be an integer.
* **The order of the runs within a round**: the batches `0, …, γ - 1` one after the other, and
  in a batch the runs `0, …, β - 1` one after the other (`seqStop` draws the coordinate `0`
  first).  The complete round is the product measure `roundLaw`; `seqStop_eq` identifies the
  sequential draws with it.  Other orders are not treated.
* **The order of the pairs within a run** (Part 2): the list `pairs i` for a run of round `i`,
  with `LevelOrderedUpTo i (pairs i)` (every pair of a transition into a level at most `i`
  once, sorted by the level of the target; the order inside a level is arbitrary).  All runs
  of a round use the same list.  The loop over the words of a sample set is the loop over all
  words of length at most `n`, as in `FreshCoins.lean`.
* **What is drawn when, Part 1.**  A run is not modelled query by query: its sizes are drawn
  from the size law `G i W'` at once.  The first run whose cost exceeds the remaining budget
  `r` is also drawn (the kernel needs its cost to decide) and then cut: the output is `⊥` and
  the run is counted for the `r` queries that remained, as a run that proceeds until the
  budget is exhausted.  No later run and no later round is drawn.  So Part 1 does *not* model
  a process that refrains from starting the offending run: such a process would report the
  queries of the completed runs only, a number that is not a function of the complete run,
  and it is not formalized.
* **What is drawn when, Part 2.**  In a run, a fresh coin (a `Measure.bind` of a Bernoulli
  measure) is drawn only at a pair `(τ, w)` with `w ∈ S(src τ)` that passes the child test, in
  a run that has not aborted and does not abort at this pair (`litNeed`).  At a pair where a
  query is due while the counter of the run equals the remaining budget, the run aborts
  *before* the query; afterwards it asks no query and flips no coin (the remaining pairs of
  the list are traversed as no-ops).  After an aborted run no later run of the batch, no later
  batch and no later round is made (`contStop` is a Dirac measure on `⊥`).  The update of the
  weights at the end of a round is deterministic.
* The literal run is `litLaw` of `AttemptLiteral.lean` with `qF := A.init`; its insertion list
  `ins` is carried along and not used.
* **Hypotheses of Part 2**: all levels are at most `n` (`hn`) and the lists `pairs i` satisfy
  the order hypothesis (`hp`), as in `FreshPipeline.lean`.  The bound on the number of queries
  is derived from the law, so it is stated under the same hypotheses.  Part 1 holds for every
  size law `G` of probability measures.
* The statements about the number of queries are almost sure statements for the laws.  For one
  run, the statement on every tape is `litRun_trunc` / `litRun_cnt_le` of `AttemptLiteral.lean`.
* `Option T` carries the discrete σ-algebra (the scoped instance of the project), and
  `discreteMeasurableSpace_prod_nat` (a local instance) makes `Y × ℕ` discrete for a discrete
  `Y`, which may be uncountable (`ValidW A`).  `seqStop_eq` and `pi_succ_map_eq_bind` assume a
  countable discrete space of draws (here `Q → ℕ` and `Fin β → Q → ℕ`).

There is no `sorry` and no axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable section

namespace CountingToSampling

/-! ## Costed procedures and their truncation -/

section Costed

variable {X Y Z : Type*}

/-- A product of a discrete measurable space with `ℕ` is discrete (the first factor may be
uncountable). -/
theorem discreteMeasurableSpace_prod_nat {Y : Type*} [MeasurableSpace Y]
    [DiscreteMeasurableSpace Y] : DiscreteMeasurableSpace (Y × ℕ) :=
  ⟨fun s => measurableSet_setOfPred.2
    (measurable_from_prod_countable_left fun _ => Measurable.of_discrete :
      Measurable fun p : Y × ℕ => p ∈ s)⟩

attribute [local instance] discreteMeasurableSpace_prod_nat

/-- **Truncation at a budget.**  A costed outcome `(y, c)` (output `y`, `c` queries) is replaced
by what a run that stops before the query number `r + 1` shows: the output if `c ≤ r` and `⊥`
otherwise, and the number `min c r` of queries asked. -/
def costTrunc (r : ℕ) (p : Y × ℕ) : Option Y × ℕ :=
  (if p.2 ≤ r then some p.1 else none, min p.2 r)

lemma costTrunc_mk (r : ℕ) (y : Y) (c : ℕ) :
    costTrunc r (y, c) = (if c ≤ r then some y else none, min c r) := rfl

lemma costTrunc_of_le {r c : ℕ} (h : c ≤ r) (y : Y) : costTrunc r (y, c) = (some y, c) := by
  rw [costTrunc_mk, ite_eq_left h, min_eq_left h]

lemma costTrunc_of_lt {r c : ℕ} (h : r < c) (y : Y) : costTrunc r (y, c) = (none, r) := by
  rw [costTrunc_mk, ite_eq_right (not_le.2 h), min_eq_right h.le]

/-- A truncated run asks at most `r` queries. -/
lemma costTrunc_snd_le (r : ℕ) (p : Y × ℕ) : (costTrunc r p).2 ≤ r := min_le_right _ _

/-- Renaming the output commutes with the truncation. -/
lemma costTrunc_map (f : Y → Z) (r : ℕ) (y : Y) (c : ℕ) :
    (Option.map f (costTrunc r (y, c)).1, (costTrunc r (y, c)).2) = costTrunc r (f y, c) := by
  rw [costTrunc_mk, costTrunc_mk]
  split_ifs <;> rfl

/-- **The continuation of a stopped process.**  After a first stage that ended in `t`
(`(some y, c)`: output `y` after `c` queries; `(none, c)`: stopped after `c` queries), with the
total budget `r`: in the first case run the stopped second stage `κ` from `y` with the
remaining budget `r - c` and add the `c` queries already asked; in the second case do nothing
(the kernel is a Dirac measure). -/
def contStop (κ : ℕ → Y → Measure (Option Z × ℕ)) (r : ℕ) (t : Option Y × ℕ) :
    Measure (Option Z × ℕ) :=
  match t.1 with
  | some y => (κ (r - t.2) y).map fun q => (q.1, t.2 + q.2)
  | none => Measure.dirac (none, t.2)

lemma contStop_some (κ : ℕ → Y → Measure (Option Z × ℕ)) (r : ℕ) (y : Y) (c : ℕ) :
    contStop κ r (some y, c) = (κ (r - c) y).map fun q => (q.1, c + q.2) := rfl

lemma contStop_none (κ : ℕ → Y → Measure (Option Z × ℕ)) (r : ℕ) (c : ℕ) :
    contStop κ r (none, c) = Measure.dirac (none, c) := rfl

instance contStop_prob (κ : ℕ → Y → Measure (Option Z × ℕ))
    [∀ r y, IsProbabilityMeasure (κ r y)] (r : ℕ) (t : Option Y × ℕ) :
    IsProbabilityMeasure (contStop κ r t) := by
  obtain ⟨o, c⟩ := t
  cases o with
  | some y =>
    rw [contStop_some]
    infer_instance
  | none =>
    rw [contStop_none]
    infer_instance

/-- **Composition, pointwise.**  Let the stopped second stage `κ` be the truncation of the
costed procedure `k`.  After a first stage with the costed outcome `(y, c)`, truncated at `r`,
the continuation has the law of the truncation at `r` of the second stage with the `c` queries
of the first stage added.  If the first stage is stopped the outcome is `(⊥, r)`; if the second
stage is stopped, `c + (r - c) = r` queries have been asked. -/
theorem contStop_costTrunc [MeasurableSpace Z] [DiscreteMeasurableSpace Z]
    {κ : ℕ → Y → Measure (Option Z × ℕ)} {k : Y → Measure (Z × ℕ)}
    [∀ y, IsProbabilityMeasure (k y)] (hκ : ∀ r y, κ r y = (k y).map (costTrunc r)) (r : ℕ)
    (y : Y) (c : ℕ) :
    contStop κ r (costTrunc r (y, c)) = (k y).map fun q => costTrunc r (q.1, c + q.2) := by
  rcases Nat.lt_or_ge r c with hc | hc
  · have hfun : (fun q : Z × ℕ => costTrunc r (q.1, c + q.2)) = fun _ => (none, r) :=
      funext fun q => costTrunc_of_lt (by omega) q.1
    rw [costTrunc_of_lt hc, contStop_none, hfun, Measure.map_const, measure_univ, one_smul]
  · rw [costTrunc_of_le hc, contStop_some, hκ,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    refine congrArg (fun f => Measure.map f (k y)) (funext fun q => ?_)
    obtain ⟨z, d⟩ := q
    show ((costTrunc (r - c) (z, d)).1, c + (costTrunc (r - c) (z, d)).2)
      = costTrunc r (z, c + d)
    by_cases hd : d ≤ r - c
    · have hd' : c + d ≤ r := by omega
      rw [costTrunc_of_le hd, costTrunc_of_le hd']
    · have hd' : r < c + d := by omega
      rw [costTrunc_of_lt (not_le.1 hd), costTrunc_of_lt hd']
      show ((none : Option Z), c + (r - c)) = (none, r)
      rw [Nat.add_sub_cancel' hc]

/-- **The composition lemma.**  Run a first costed procedure (law `μ` of the pair of its output
and its number of queries) truncated at the budget `r`, and then, if it was not stopped after
`c` queries, the stopped second stage with the remaining budget `r - c`.  If the stopped second
stage is the truncation of the costed procedure `k`, the pair (output, total number of queries
asked) has the law of the truncation at `r` of the composed procedure with the costs added. -/
theorem bind_contStop_costTrunc [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    [MeasurableSpace Z] [DiscreteMeasurableSpace Z] (μ : Measure (Y × ℕ))
    {κ : ℕ → Y → Measure (Option Z × ℕ)} {k : Y → Measure (Z × ℕ)}
    [∀ y, IsProbabilityMeasure (k y)] (hκ : ∀ r y, κ r y = (k y).map (costTrunc r)) (r : ℕ) :
    (μ.map (costTrunc r)).bind (contStop κ r)
      = (μ.bind fun p => (k p.1).map fun q => (q.1, p.2 + q.2)).map (costTrunc r) := by
  rw [Measure.bind_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable,
    Measure.map_bind Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
  refine congrArg (Measure.bind μ) (funext fun p => ?_)
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  exact contStop_costTrunc hκ r p.1 p.2

/-! ## Independent draws, one after the other -/

/-- **Drawing the coordinates of a product measure one after the other.**  A function of
`m + 1` independent draws from `μ` has the law obtained by drawing the coordinate `0` first and
then, independently, the `m` other coordinates. -/
theorem pi_succ_map_eq_bind [MeasurableSpace X] [DiscreteMeasurableSpace X] [Countable X]
    [MeasurableSpace Z] (μ : Measure X) [IsProbabilityMeasure μ] (m : ℕ)
    (g : (Fin (m + 1) → X) → Z) :
    (Measure.pi fun _ : Fin (m + 1) => μ).map g
      = μ.bind fun x => (Measure.pi fun _ : Fin m => μ).map fun v => g (Fin.cons x v) := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) 0
  have he : (Measure.pi fun _ : Fin (m + 1) => μ)
      = (μ.prod (Measure.pi fun _ : Fin m => μ)).map
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => X) 0).symm := by
    have h2 := hmp.symm.map_eq
    exact h2.symm
  have hg : Measurable g := Measurable.of_discrete
  rw [he, Measure.map_map hg (MeasurableEquiv.measurable _), Measure.prod_eq_of_sfinite,
    Measure.map_bind Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
  refine congrArg (Measure.bind μ) (funext fun x => ?_)
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  refine congrArg (fun f => Measure.map f _) (funext fun v => ?_)
  exact congrArg g (Fin.insertNth_zero' x v)

/-- **Sequential stopped draws.**  `seqStop σ m r` makes `m` stopped stages one after the
other with the total budget `r`; `σ r'` is the law of one stopped stage with the remaining
budget `r'` (a pair of an output or `⊥` and a number of queries).  The stage of index `0` is
made first.  If a stage is stopped the later stages are not made.  The outcome is the vector of
the `m` outputs, or `⊥`, and the total number of queries asked. -/
def seqStop (σ : ℕ → Measure (Option X × ℕ)) : (m : ℕ) → ℕ → Measure (Option (Fin m → X) × ℕ)
  | 0, _ => Measure.dirac (some fun i => i.elim0, 0)
  | m + 1, r => (σ r).bind (contStop (fun r' x => (seqStop σ m r').map fun q =>
      (Option.map (fun v => (Fin.cons x v : Fin (m + 1) → X)) q.1, q.2)) r)

lemma seqStop_zero (σ : ℕ → Measure (Option X × ℕ)) (r : ℕ) :
    seqStop σ 0 r = Measure.dirac (some fun i => i.elim0, 0) := rfl

lemma seqStop_succ (σ : ℕ → Measure (Option X × ℕ)) (m r : ℕ) :
    seqStop σ (m + 1) r = (σ r).bind (contStop (fun r' x => (seqStop σ m r').map fun q =>
      (Option.map (fun v => (Fin.cons x v : Fin (m + 1) → X)) q.1, q.2)) r) := rfl

instance seqStop_prob (σ : ℕ → Measure (Option X × ℕ)) [∀ r, IsProbabilityMeasure (σ r)]
    (m r : ℕ) : IsProbabilityMeasure (seqStop σ m r) := by
  induction m generalizing r with
  | zero =>
    rw [seqStop_zero]
    infer_instance
  | succ m ih =>
    rw [seqStop_succ]
    exact isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
      (ae_of_all _ fun t => inferInstance)

/-- **Sequential stopped draws are the truncation of the product.**  Let every stopped stage
be the truncation of the costed procedure "draw `x` from `μ`, at the cost `cost x`".  Then `m`
stopped stages made one after the other with the total budget `r` have the law of the
truncation at `r` of `m` independent draws from `μ` with the costs added. -/
theorem seqStop_eq [MeasurableSpace X] [DiscreteMeasurableSpace X] [Countable X] (μ : Measure X)
    [IsProbabilityMeasure μ] (cost : X → ℕ) {σ : ℕ → Measure (Option X × ℕ)}
    (hσ : ∀ r, σ r = μ.map fun x => costTrunc r (x, cost x)) (m r : ℕ) :
    seqStop σ m r
      = (Measure.pi fun _ : Fin m => μ).map fun v => costTrunc r (v, ∑ i, cost (v i)) := by
  induction m generalizing r with
  | zero =>
    rw [seqStop_zero, Measure.pi_of_empty (fun _ : Fin 0 => μ) (fun i => i.elim0),
      Measure.map_dirac' Measurable.of_discrete, Finset.univ_eq_empty, Finset.sum_empty,
      costTrunc_of_le (Nat.zero_le r)]
  | succ m ih =>
    have hκ : ∀ r' x, (seqStop σ m r').map (fun q =>
          (Option.map (fun v => (Fin.cons x v : Fin (m + 1) → X)) q.1, q.2))
        = ((Measure.pi fun _ : Fin m => μ).map fun v =>
            ((Fin.cons x v : Fin (m + 1) → X), ∑ i, cost (v i))).map (costTrunc r') := by
      intro r' x
      rw [ih r', Measure.map_map Measurable.of_discrete Measurable.of_discrete,
        Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      refine congrArg (fun f => Measure.map f _) (funext fun v => ?_)
      exact costTrunc_map _ r' v _
    rw [seqStop_succ, hσ r,
      Measure.bind_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable,
      pi_succ_map_eq_bind μ m]
    refine congrArg (Measure.bind μ) (funext fun x => ?_)
    rw [contStop_costTrunc hκ r x (cost x),
      Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    refine congrArg (fun f => Measure.map f _) (funext fun v => ?_)
    show costTrunc r ((Fin.cons x v : Fin (m + 1) → X), cost x + ∑ i, cost (v i))
      = costTrunc r ((Fin.cons x v : Fin (m + 1) → X),
          ∑ i, cost ((Fin.cons x v : Fin (m + 1) → X) i))
    rw [Fin.sum_univ_succ]
    rfl

end Costed

namespace LNFA

variable {α Q : Type*} [Finite α] [Finite Q] {A : LNFA α Q} {I : Indep α}

attribute [local instance] discreteMeasurableSpace_prod_nat

/-! ## The stopped counter built from stopped generation runs -/

/-- **One round of the stopped counter, built from stopped generation runs.**  `σ r'` is the
law of one stopped generation run of the round with the remaining budget `r'`.  The `γ`
batches are made one after the other (batch `0` first), and in a batch its `β` runs one after
the other (run `0` first), all sharing the budget `r`.  If no run is stopped, the weights are
updated with the sizes of the `γ · β` runs; otherwise the outcome is `⊥`.  The second component
is the number of queries asked. -/
def stopRound (σ : ℕ → Measure (Option (Q → ℕ) × ℕ)) (γ β i : ℕ) (W : ValidW A) (r : ℕ) :
    Measure (Option (ValidW A) × ℕ) :=
  (seqStop (seqStop σ β) γ r).map fun q => (Option.map (update i W) q.1, q.2)

instance stopRound_prob (σ : ℕ → Measure (Option (Q → ℕ) × ℕ))
    [∀ r, IsProbabilityMeasure (σ r)] (γ β i : ℕ) (W : ValidW A) (r : ℕ) :
    IsProbabilityMeasure (stopRound σ γ β i W r) := by
  unfold stopRound
  infer_instance

/-- **A stopped round is the truncation of the round.**  If every stopped run is the
truncation of a run (sizes drawn from `G i (work i W)`, cost `runCost`), the stopped round with
the budget `r` has the law of the truncation at `r` of the complete round: new weights
`update i W runs` and cost `roundCost i runs`, with `runs` drawn from the product measure
`roundLaw`. -/
theorem stopRound_eq (G : ℕ → ValidW A → Measure (Q → ℕ)) [∀ i W, IsProbabilityMeasure (G i W)]
    {σ : ℕ → Measure (Option (Q → ℕ) × ℕ)} (γ β i : ℕ) (W : ValidW A)
    (hσ : ∀ r, σ r = (G i (work i W)).map fun x => costTrunc r (x, A.runCost i x)) (r : ℕ) :
    stopRound σ γ β i W r
      = (roundLaw G γ β i W).map fun runs =>
          costTrunc r (update i W runs, A.roundCost i runs) := by
  have h1 : ∀ r', seqStop σ β r' = (Measure.pi fun _ : Fin β => G i (work i W)).map
      fun v => costTrunc r' (v, ∑ j, A.runCost i (v j)) :=
    fun r' => seqStop_eq (G i (work i W)) (A.runCost i) hσ β r'
  have h2 := seqStop_eq (Measure.pi fun _ : Fin β => G i (work i W))
    (fun v : Fin β → Q → ℕ => ∑ j, A.runCost i (v j)) h1 γ r
  unfold stopRound roundLaw
  rw [h2, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  refine congrArg (fun f => Measure.map f _) (funext fun runs => ?_)
  exact costTrunc_map (update i W) r runs _

/-- **The stopped counter built from stopped generation runs.**  `σrun i W' r` is the law of
one stopped generation run of `i` levels with the weights `W'` and the remaining budget `r`.
The value is the pair of the state and of the number of queries asked so far: `(some W, c)`,
running with the weights `W`, or `(none, c)`, stopped.  The run starts with the weights `1` and
no query; in a running state, round `i + 1` is the stopped round `stopRound` with the working
weights of the round and the remaining budget `B - c`; in a stopped state nothing is drawn. -/
def stoppedCounterOf (σrun : ℕ → ValidW A → ℕ → Measure (Option (Q → ℕ) × ℕ)) (γ β B : ℕ) :
    ℕ → Measure (Option (ValidW A) × ℕ)
  | 0 => Measure.dirac (some ValidW.ones, 0)
  | i + 1 => (stoppedCounterOf σrun γ β B i).bind
      (contStop (fun r W => stopRound (σrun (i + 1) (work (i + 1) W)) γ β (i + 1) W r) B)

omit [Finite α] in
lemma stoppedCounterOf_zero (σrun : ℕ → ValidW A → ℕ → Measure (Option (Q → ℕ) × ℕ))
    (γ β B : ℕ) : stoppedCounterOf σrun γ β B 0 = Measure.dirac (some ValidW.ones, 0) := rfl

omit [Finite α] in
lemma stoppedCounterOf_succ (σrun : ℕ → ValidW A → ℕ → Measure (Option (Q → ℕ) × ℕ))
    (γ β B i : ℕ) :
    stoppedCounterOf σrun γ β B (i + 1) = (stoppedCounterOf σrun γ β B i).bind
      (contStop (fun r W => stopRound (σrun (i + 1) (work (i + 1) W)) γ β (i + 1) W r) B) :=
  rfl

instance stoppedCounterOf_prob (σrun : ℕ → ValidW A → ℕ → Measure (Option (Q → ℕ) × ℕ))
    [∀ i W r, IsProbabilityMeasure (σrun i W r)] (γ β B n : ℕ) :
    IsProbabilityMeasure (stoppedCounterOf σrun γ β B n) := by
  induction n with
  | zero =>
    rw [stoppedCounterOf_zero]
    infer_instance
  | succ i ih =>
    rw [stoppedCounterOf_succ]
    exact isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
      (ae_of_all _ fun t => inferInstance)

/-- **The stopped counter is the truncation of the counter.**  If every stopped generation run
is the truncation of a run with the size law `G` and the cost `runCost`, then after `n` rounds
the pair (state or `⊥`, number of queries asked) of the stopped counter with the budget `B` has
the law of `(weights if cost ≤ B and ⊥ otherwise, min cost B)` for the final state of the
complete counter `counterLaw G γ β n`. -/
theorem stoppedCounterOf_eq (G : ℕ → ValidW A → Measure (Q → ℕ))
    [∀ i W, IsProbabilityMeasure (G i W)]
    {σrun : ℕ → ValidW A → ℕ → Measure (Option (Q → ℕ) × ℕ)}
    (hσ : ∀ i W' r, σrun i W' r = (G i W').map fun x => costTrunc r (x, A.runCost i x))
    (γ β B n : ℕ) :
    stoppedCounterOf σrun γ β B n
      = (counterLaw G γ β n).map fun s => costTrunc B (s.weights, s.cost) := by
  induction n with
  | zero =>
    rw [stoppedCounterOf_zero, counterLaw_zero, Measure.map_dirac' Measurable.of_discrete,
      costTrunc_of_le (Nat.zero_le B)]
  | succ i ih =>
    have hκ : ∀ r W, stopRound (σrun (i + 1) (work (i + 1) W)) γ β (i + 1) W r
        = ((roundLaw G γ β (i + 1) W).map fun runs =>
            (update (i + 1) W runs, A.roundCost (i + 1) runs)).map (costTrunc r) := by
      intro r W
      rw [stopRound_eq G γ β (i + 1) W (fun r' => hσ (i + 1) (work (i + 1) W) r') r,
        Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      rfl
    rw [stoppedCounterOf_succ, ih, counterLaw_succ,
      Measure.bind_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable,
      Measure.map_bind Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
    refine congrArg (Measure.bind _) (funext fun s => ?_)
    rw [contStop_costTrunc hκ B s.weights s.cost,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    rfl

/-! ## The real budget `b` and the natural budget `⌊b⌋₊` -/

omit [Finite α] [Finite Q] in
/-- **The link between the budgets.**  For `0 ≤ b`, the truncation of the final state of the
counter at the natural budget `⌊b⌋₊` is the pair of `budgetOut b` and of `min cost ⌊b⌋₊`: the
costs are natural numbers, so `cost ≤ b` iff `cost ≤ ⌊b⌋₊`. -/
lemma costTrunc_floor {b : ℝ} (hb : 0 ≤ b) (s : CState A) :
    costTrunc ⌊b⌋₊ (s.weights, s.cost) = (budgetOut b s, min s.cost ⌊b⌋₊) := by
  have hiff : s.cost ≤ ⌊b⌋₊ ↔ (s.cost : ℝ) ≤ b := Nat.le_floor_iff hb
  rw [costTrunc_mk]
  unfold budgetOut
  by_cases h : s.cost ≤ ⌊b⌋₊
  · have h' : (s.cost : ℝ) ≤ b := hiff.1 h
    rw [ite_eq_left h, ite_eq_left h']
  · have h' : ¬ (s.cost : ℝ) ≤ b := fun h' => h (hiff.2 h')
    rw [ite_eq_right h, ite_eq_right h']

omit [Finite α] [Finite Q] in
/-- The number `min cost ⌊b⌋₊` of queries asked by a run that stops before the query number
`⌊b⌋₊ + 1` is at most `budgetCost b = min cost b`, the number counted in `preQueries`. -/
lemma min_floor_le_budgetCost {b : ℝ} (hb : 0 ≤ b) (s : CState A) :
    ((min s.cost ⌊b⌋₊ : ℕ) : ℝ) ≤ budgetCost b s := by
  unfold budgetCost
  refine le_min ?_ ?_
  · exact_mod_cast min_le_left s.cost ⌊b⌋₊
  · have h : ((min s.cost ⌊b⌋₊ : ℕ) : ℝ) ≤ (⌊b⌋₊ : ℝ) := by
      exact_mod_cast min_le_right s.cost ⌊b⌋₊
    exact h.trans (Nat.floor_le hb)

omit [Finite α] [Finite Q] in
/-- For a natural budget `B` the two numbers are equal. -/
lemma min_natCast_eq_budgetCost (B : ℕ) (s : CState A) :
    ((min s.cost B : ℕ) : ℝ) = budgetCost (B : ℝ) s := by
  unfold budgetCost
  exact Nat.cast_min s.cost B

section Generic

variable (G : ℕ → ValidW A → Measure (Q → ℕ)) [∀ i W, IsProbabilityMeasure (G i W)]
  {σrun : ℕ → ValidW A → ℕ → Measure (Option (Q → ℕ) × ℕ)}

/-- The law of (output, number of queries asked) of the stopped counter, for a real budget. -/
theorem stoppedCounterOf_map
    (hσ : ∀ i W' r, σrun i W' r = (G i W').map fun x => costTrunc r (x, A.runCost i x))
    (γ β : ℕ) {b : ℝ} (hb : 0 ≤ b) (n : ℕ) :
    stoppedCounterOf σrun γ β ⌊b⌋₊ n
      = (counterLaw G γ β n).map fun s => (budgetOut b s, min s.cost ⌊b⌋₊) := by
  rw [stoppedCounterOf_eq G hσ]
  exact congrArg (fun f => Measure.map f _) (funext fun s => costTrunc_floor hb s)

/-- The output law of the stopped counter. -/
theorem stoppedCounterOf_map_out
    (hσ : ∀ i W' r, σrun i W' r = (G i W').map fun x => costTrunc r (x, A.runCost i x))
    (γ β : ℕ) {b : ℝ} (hb : 0 ≤ b) (n : ℕ) :
    (stoppedCounterOf σrun γ β ⌊b⌋₊ n).map Prod.fst = (counterLaw G γ β n).map (budgetOut b) := by
  rw [stoppedCounterOf_map G hσ γ β hb n, Measure.map_map measurable_fst Measurable.of_discrete]
  rfl

/-- The stopped counter never asks more than `B` queries. -/
theorem stoppedCounterOf_queries_le
    (hσ : ∀ i W' r, σrun i W' r = (G i W').map fun x => costTrunc r (x, A.runCost i x))
    (γ β B n : ℕ) : ∀ᵐ t ∂(stoppedCounterOf σrun γ β B n), t.2 ≤ B := by
  rw [stoppedCounterOf_eq G hσ,
    ae_map_iff Measurable.of_discrete.aemeasurable MeasurableSet.of_discrete]
  exact ae_of_all _ fun s => costTrunc_snd_le B _

/-- The stopped counter with the budget `⌊b⌋₊` never asks more than `b` queries. -/
theorem stoppedCounterOf_queries_le_real
    (hσ : ∀ i W' r, σrun i W' r = (G i W').map fun x => costTrunc r (x, A.runCost i x))
    (γ β : ℕ) {b : ℝ} (hb : 0 ≤ b) (n : ℕ) :
    ∀ᵐ t ∂(stoppedCounterOf σrun γ β ⌊b⌋₊ n), (t.2 : ℝ) ≤ b := by
  filter_upwards [stoppedCounterOf_queries_le G hσ γ β ⌊b⌋₊ n] with t ht
  have h : ((t.2 : ℕ) : ℝ) ≤ (⌊b⌋₊ : ℝ) := by exact_mod_cast ht
  exact h.trans (Nat.floor_le hb)

end Generic

/-! ## Part 1: stopping before a generation run -/

/-- **A generation run cut at the budget**, as a costed procedure: the sizes `x` of the run are
drawn from the size law `G i W'`; the run has `runCost i x` queries; the outcome is `x` if the
remaining budget `r` suffices and `⊥` otherwise, with `min (runCost i x) r` queries.  The run is
not modelled query by query here: its outcome is drawn and then cut. -/
def cutRunLaw (G : ℕ → ValidW A → Measure (Q → ℕ)) (i : ℕ) (W' : ValidW A) (r : ℕ) :
    Measure (Option (Q → ℕ) × ℕ) :=
  (G i W').map fun x => costTrunc r (x, A.runCost i x)

/-- **The counter that stops at the granularity of the generation runs**, budget `B`, after
`i` rounds.  The runs are drawn one after the other; the first run whose queries bring the
total above `B` is cut (`cutRunLaw`), the output is `⊥`, and no later run is drawn.  The value
is the pair (state or `⊥`, number of queries asked). -/
def runStoppedCounterLaw (G : ℕ → ValidW A → Measure (Q → ℕ)) (γ β B : ℕ) :
    ℕ → Measure (Option (ValidW A) × ℕ) :=
  stoppedCounterOf (cutRunLaw G) γ β B

instance runStoppedCounterLaw_prob (G : ℕ → ValidW A → Measure (Q → ℕ))
    [∀ i W, IsProbabilityMeasure (G i W)] (γ β B n : ℕ) :
    IsProbabilityMeasure (runStoppedCounterLaw G γ β B n) := by
  have : ∀ i W' r, IsProbabilityMeasure (cutRunLaw G i W' r) := fun i W' r => by
    unfold cutRunLaw
    infer_instance
  unfold runStoppedCounterLaw
  infer_instance

/-- **The run-stopped counter is the truncation of the counter** (natural budget). -/
theorem runStoppedCounterLaw_eq (G : ℕ → ValidW A → Measure (Q → ℕ))
    [∀ i W, IsProbabilityMeasure (G i W)] (γ β B n : ℕ) :
    runStoppedCounterLaw G γ β B n
      = (counterLaw G γ β n).map fun s => costTrunc B (s.weights, s.cost) :=
  stoppedCounterOf_eq G (fun _ _ _ => rfl) γ β B n

/-- **Part 1, the law.**  For `0 ≤ b`, the pair (output, number of queries asked) of the
counter that stops at the granularity of the runs, with the budget `⌊b⌋₊`, has the law of
`(budgetOut b s, min s.cost ⌊b⌋₊)` for the final state `s` of the complete counter. -/
theorem runStoppedCounterLaw_map (G : ℕ → ValidW A → Measure (Q → ℕ))
    [∀ i W, IsProbabilityMeasure (G i W)] (γ β : ℕ) {b : ℝ} (hb : 0 ≤ b) (n : ℕ) :
    runStoppedCounterLaw G γ β ⌊b⌋₊ n
      = (counterLaw G γ β n).map fun s => (budgetOut b s, min s.cost ⌊b⌋₊) :=
  stoppedCounterOf_map G (fun _ _ _ => rfl) γ β hb n

/-- **Part 1, the output law.** -/
theorem runStoppedCounterLaw_map_out (G : ℕ → ValidW A → Measure (Q → ℕ))
    [∀ i W, IsProbabilityMeasure (G i W)] (γ β : ℕ) {b : ℝ} (hb : 0 ≤ b) (n : ℕ) :
    (runStoppedCounterLaw G γ β ⌊b⌋₊ n).map Prod.fst
      = (counterLaw G γ β n).map (budgetOut b) :=
  stoppedCounterOf_map_out G (fun _ _ _ => rfl) γ β hb n

/-- **Part 1, the number of queries**: almost surely at most `B`. -/
theorem runStoppedCounterLaw_queries_le (G : ℕ → ValidW A → Measure (Q → ℕ))
    [∀ i W, IsProbabilityMeasure (G i W)] (γ β B n : ℕ) :
    ∀ᵐ t ∂(runStoppedCounterLaw G γ β B n), t.2 ≤ B :=
  stoppedCounterOf_queries_le G (fun _ _ _ => rfl) γ β B n

/-- **Part 1, the number of queries**, real budget: almost surely at most `b`. -/
theorem runStoppedCounterLaw_queries_le_real (G : ℕ → ValidW A → Measure (Q → ℕ))
    [∀ i W, IsProbabilityMeasure (G i W)] (γ β : ℕ) {b : ℝ} (hb : 0 ≤ b) (n : ℕ) :
    ∀ᵐ t ∂(runStoppedCounterLaw G γ β ⌊b⌋₊ n), (t.2 : ℝ) ≤ b :=
  stoppedCounterOf_queries_le_real G (fun _ _ _ => rfl) γ β hb n

/-- The run-stopped counter with the imperative generation procedure, `n` rounds. -/
def runStoppedAlgCounterLaw (A : LNFA α Q) (I : Indep α) (n γ β B : ℕ) :
    Measure (Option (ValidW A) × ℕ) :=
  runStoppedCounterLaw (A.Galg I n) γ β B n

instance runStoppedAlgCounterLaw_prob (I : Indep α) (n γ β B : ℕ) :
    IsProbabilityMeasure (A.runStoppedAlgCounterLaw I n γ β B) := by
  unfold runStoppedAlgCounterLaw
  infer_instance

/-- **Part 1 for `Count`, the law of (output, queries asked).** -/
theorem runStoppedAlgCounterLaw_map (I : Indep α) (n γ β : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    A.runStoppedAlgCounterLaw I n γ β ⌊b⌋₊
      = (A.algCounterLaw I n γ β).map fun s => (budgetOut b s, min s.cost ⌊b⌋₊) :=
  runStoppedCounterLaw_map (A.Galg I n) γ β hb n

/-- **Part 1 for `Count`, the output law** is `budgetedCounterLaw`. -/
theorem runStoppedAlgCounterLaw_map_out (I : Indep α) (n γ β : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    (A.runStoppedAlgCounterLaw I n γ β ⌊b⌋₊).map Prod.fst = A.budgetedCounterLaw I n γ β b :=
  runStoppedCounterLaw_map_out (A.Galg I n) γ β hb n

/-- **Part 1 for `Count`, the number of queries**: almost surely at most `b`. -/
theorem runStoppedAlgCounterLaw_queries_le (I : Indep α) (n γ β : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    ∀ᵐ t ∂(A.runStoppedAlgCounterLaw I n γ β ⌊b⌋₊), (t.2 : ℝ) ≤ b :=
  runStoppedCounterLaw_queries_le_real (A.Galg I n) γ β hb n

/-! ## Part 2: stopping before a membership query -/

section Query

variable {n : ℕ}

/-- The outcome of the literal generation run with a query budget: the sizes of the sample
sets if the run was not aborted, `⊥` if it was, and the number of queries asked. -/
def litOutcome (s : LitState α Q) : Option (Q → ℕ) × ℕ :=
  (if s.aborted = true then none else some fun q => (s.fam q).card, s.cnt)

/-- **A generation run that stops before the membership query number `r + 1`**: the
sequential procedure of `AttemptLiteral.lean` with fresh coins over the list `l` of pairs, the
weights `W'` and the query budget `r`.  It goes through the pairs; at a pair `(τ, w)` with
`w ∈ S(src τ)` it aborts if `r` queries have been asked, and otherwise asks the query and flips
a fresh coin if the child test holds.  After aborting it asks no query and flips no coin.  The
outcome is the pair (sizes of the sample sets or `⊥`, number of queries asked). -/
def queryRunLaw (I : Indep α) (l : List (A.Trans × WordsLE α n)) (W' : ValidW A) (r : ℕ) :
    Measure (Option (Q → ℕ) × ℕ) :=
  (litLaw I W' r A.init l).map litOutcome

instance queryRunLaw_prob (I : Indep α) (l : List (A.Trans × WordsLE α n)) (W' : ValidW A)
    (r : ℕ) : IsProbabilityMeasure (queryRunLaw I l W' r) := by
  have : IsProbabilityMeasure (litLaw I W' r A.init l) := by
    unfold litLaw
    infer_instance
  unfold queryRunLaw
  infer_instance

/-- **The base case: a query-stopped run is the truncation of a run.**  Let all levels be at
most `n` and let `l` list the pairs of the levels `1, …, i` in an order compatible with the
levels.  The literal run that stops before the query number `r + 1` has the law of the
truncation at `r` of (sizes, `runCost`) of a complete run of `i` levels: on every tape the
truncated run either is not aborted and equals the complete run, which asks at most `r`
queries, or is aborted after exactly `r` queries while the complete run asks more. -/
theorem queryRunLaw_eq (hn : ∀ q, A.level q ≤ n) {i : ℕ} {l : List (A.Trans × WordsLE α n)}
    (hl : A.LevelOrderedUpTo i l) (W' : ValidW A) (r : ℕ) :
    queryRunLaw I l W' r = (A.Galg I n i W').map fun x => costTrunc r (x, A.runCost i x) := by
  unfold queryRunLaw Galg
  rw [litLaw_eq_map_litRun W' r A.init hl.nodup,
    Measure.map_map Measurable.of_discrete (measurable_of_finite _),
    Measure.map_map Measurable.of_discrete (measurable_of_finite _)]
  refine congrArg (fun f => Measure.map f _) (funext fun ω => ?_)
  show litOutcome (A.litRun I r A.init ω l)
    = costTrunc r ((fun q => (A.generate I ω i q).card), A.genQueries I ω i)
  have hfull : A.algRunQ I ω l = (A.generate I ω i, A.genQueries I ω i) :=
    algRunQ_eq_upTo hn hl ω
  rcases litRun_trunc (I := I) r A.init ω l with ⟨ha, hfam, hcnt, hle⟩ | ⟨ha, hlt, hcnt⟩
  · have hfam' : (A.litRun I r A.init ω l).fam = A.generate I ω i := by rw [hfam, hfull]
    have hcnt' : (A.litRun I r A.init ω l).cnt = A.genQueries I ω i := by rw [hcnt, hfull]
    have hle' : A.genQueries I ω i ≤ r := by
      rw [hfull] at hle
      exact hle
    rw [costTrunc_of_le hle']
    unfold litOutcome
    rw [ha, hfam', hcnt', ite_eq_right Bool.false_ne_true]
  · have hlt' : r < A.genQueries I ω i := by
      rw [hfull] at hlt
      exact hlt
    rw [costTrunc_of_lt hlt']
    unfold litOutcome
    rw [ha, hcnt, ite_eq_left rfl]

/-- **The counter that stops before any membership query that would exceed the budget** `B`,
after `n` rounds.  The generation runs of round `i` process the pairs of the list `pairs i`
with fresh coins and stop before the query that would bring the total number of queries above
`B` (`queryRunLaw` with the remaining budget); the runs of a round and the rounds follow one
another as in `stoppedCounterOf`.  Once the run has stopped no query is asked and no coin is
flipped.  The value is the pair (weights or `⊥`, number of queries asked). -/
def queryStoppedCounterLaw (A : LNFA α Q) (I : Indep α) (n : ℕ)
    (pairs : ℕ → List (A.Trans × WordsLE α n)) (γ β B : ℕ) : Measure (Option (ValidW A) × ℕ) :=
  stoppedCounterOf (fun i W' r => queryRunLaw I (pairs i) W' r) γ β B n

variable {pairs : ℕ → List (A.Trans × WordsLE α n)}

instance queryStoppedCounterLaw_prob (I : Indep α) (n : ℕ)
    (pairs : ℕ → List (A.Trans × WordsLE α n)) (γ β B : ℕ) :
    IsProbabilityMeasure (A.queryStoppedCounterLaw I n pairs γ β B) := by
  unfold queryStoppedCounterLaw
  infer_instance

/-- **The query-stopped counter is the truncation of the counter** (natural budget `B`): the
pair (output, number of queries asked) has the law of
`(weights if cost ≤ B and ⊥ otherwise, min cost B)` under `algCounterLaw`. -/
theorem queryStoppedCounterLaw_eq (hn : ∀ q, A.level q ≤ n)
    (hp : ∀ i, A.LevelOrderedUpTo i (pairs i)) (γ β B : ℕ) :
    A.queryStoppedCounterLaw I n pairs γ β B
      = (A.algCounterLaw I n γ β).map fun s => costTrunc B (s.weights, s.cost) :=
  stoppedCounterOf_eq (A.Galg I n) (fun i W' r => queryRunLaw_eq hn (hp i) W' r) γ β B n

/-- **Lemma `lem:budget` for the run that stops before a query, the law.**  Let all levels be
at most `n`, let `pairs i` list the pairs of the levels `1, …, i` in an order compatible with
the levels, and let `0 ≤ b`.  The pair (output, number of queries asked) of the counter that
stops before any query that would exceed the budget has the law of
`(budgetOut b s, min s.cost ⌊b⌋₊)` for the final state `s` of the complete counter. -/
theorem queryStoppedCounterLaw_map (hn : ∀ q, A.level q ≤ n)
    (hp : ∀ i, A.LevelOrderedUpTo i (pairs i)) (γ β : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    A.queryStoppedCounterLaw I n pairs γ β ⌊b⌋₊
      = (A.algCounterLaw I n γ β).map fun s => (budgetOut b s, min s.cost ⌊b⌋₊) :=
  stoppedCounterOf_map (A.Galg I n) (fun i W' r => queryRunLaw_eq hn (hp i) W' r) γ β hb n

/-- The same law, with the unstopped counter whose generation runs flip fresh coins. -/
theorem queryStoppedCounterLaw_map_fresh (hn : ∀ q, A.level q ≤ n)
    (hp : ∀ i, A.LevelOrderedUpTo i (pairs i)) (γ β : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    A.queryStoppedCounterLaw I n pairs γ β ⌊b⌋₊
      = (A.freshCounterLaw I n pairs γ β).map fun s => (budgetOut b s, min s.cost ⌊b⌋₊) := by
  rw [freshCounterLaw_eq hp]
  exact queryStoppedCounterLaw_map hn hp γ β hb

/-- **Lemma `lem:budget` for the run that stops before a query, the output law**: it is
`budgetedCounterLaw`. -/
theorem queryStoppedCounterLaw_map_out (hn : ∀ q, A.level q ≤ n)
    (hp : ∀ i, A.LevelOrderedUpTo i (pairs i)) (γ β : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    (A.queryStoppedCounterLaw I n pairs γ β ⌊b⌋₊).map Prod.fst
      = A.budgetedCounterLaw I n γ β b :=
  stoppedCounterOf_map_out (A.Galg I n) (fun i W' r => queryRunLaw_eq hn (hp i) W' r) γ β hb n

/-- **The number of queries**, natural budget: almost surely at most `B`. -/
theorem queryStoppedCounterLaw_queries_le_nat (hn : ∀ q, A.level q ≤ n)
    (hp : ∀ i, A.LevelOrderedUpTo i (pairs i)) (γ β B : ℕ) :
    ∀ᵐ t ∂(A.queryStoppedCounterLaw I n pairs γ β B), t.2 ≤ B :=
  stoppedCounterOf_queries_le (A.Galg I n) (fun i W' r => queryRunLaw_eq hn (hp i) W' r)
    γ β B n

/-- **The run that stops before a query never exceeds the budget**: almost surely it asks at
most `b` queries. -/
theorem queryStoppedCounterLaw_queries_le (hn : ∀ q, A.level q ≤ n)
    (hp : ∀ i, A.LevelOrderedUpTo i (pairs i)) (γ β : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    ∀ᵐ t ∂(A.queryStoppedCounterLaw I n pairs γ β ⌊b⌋₊), (t.2 : ℝ) ≤ b :=
  stoppedCounterOf_queries_le_real (A.Galg I n) (fun i W' r => queryRunLaw_eq hn (hp i) W' r)
    γ β hb n

/-- The query-stopped and the run-stopped counters have the same law of (output, number of
queries asked). -/
theorem queryStoppedCounterLaw_eq_runStopped (hn : ∀ q, A.level q ≤ n)
    (hp : ∀ i, A.LevelOrderedUpTo i (pairs i)) (γ β B : ℕ) :
    A.queryStoppedCounterLaw I n pairs γ β B = A.runStoppedAlgCounterLaw I n γ β B := by
  rw [queryStoppedCounterLaw_eq hn hp]
  exact (runStoppedCounterLaw_eq (A.Galg I n) γ β B n).symm

/-- **Lemma `lem:budget` (budgeted run) for the run that stops before a query.**  Let
`β ≥ 8 (1 + ε) K n / ε²`, `γ ≥ 2 ln(8|Q|) / ln(16/7)` and `b ≥ 8 γ β n |T| / (1 - ε)`.  The run
of the counter that stops with output `⊥` before any membership query that would exceed the
budget of `b` queries returns `ε`-accurate weights with probability at least `3/4`. -/
theorem queryStopped_counter_accurate (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {K : ℕ}
    (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t) {β : ℕ}
    (hβ : 8 * (1 + ε) * K * n ≤ β * ε ^ 2) {γ : ℕ}
    (hγ : 2 * Real.log (8 * Nat.card Q) / Real.log (16 / 7) ≤ γ) {b : ℝ}
    (hb : 8 * ((γ * β * n * Fintype.card A.Trans : ℝ) / (1 - ε)) ≤ b)
    (hp : ∀ i, A.LevelOrderedUpTo i (pairs i)) :
    3 / 4 ≤ (A.queryStoppedCounterLaw I n pairs γ β ⌊b⌋₊).real
      {t | ∃ W, t.1 = some W ∧ Accurate I ε W} := by
  have hε : 0 < 1 - ε := by linarith
  have hd : 0 ≤ (γ * β * n * Fintype.card A.Trans : ℝ) / (1 - ε) :=
    div_nonneg (by positivity) hε.le
  have hb0 : 0 ≤ b := by linarith
  have h := budgeted_counter_accurate hn hreach hε0 hε1 hK hβ hγ hb
  rw [← queryStoppedCounterLaw_map_out hn hp γ β hb0,
    map_measureReal_apply measurable_fst MeasurableSet.of_discrete] at h
  exact h

end Query

/-! ## `κ` independent stopped runs -/

section Runs

variable {n : ℕ}

omit [Finite α] [Finite Q] in
/-- `κ` independent runs, each of which asks at most `b` queries almost surely, ask at most
`κ · b` queries almost surely. -/
theorem pi_queries_le_ae (ν : Measure (Option (ValidW A) × ℕ)) [IsProbabilityMeasure ν]
    {b : ℝ} (hν : ∀ᵐ t ∂ν, (t.2 : ℝ) ≤ b) (κ : ℕ) :
    ∀ᵐ t ∂(Measure.pi fun _ : Fin κ => ν), ∑ i, ((t i).2 : ℝ) ≤ κ * b := by
  have h : ∀ i : Fin κ, ∀ᵐ t ∂(Measure.pi fun _ : Fin κ => ν), ((t i).2 : ℝ) ≤ b := fun i =>
    (measurePreserving_eval (fun _ : Fin κ => ν) i).quasiMeasurePreserving.ae hν
  filter_upwards [ae_all_iff.2 h] with t ht
  calc ∑ i, ((t i).2 : ℝ) ≤ ∑ _i : Fin κ, b := Finset.sum_le_sum fun i _ => ht i
    _ = κ * b := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **The preprocessing phase of Algorithm 4 from any stopped run with the right output
law.**  If the output of a stopped run (law `ν` of the pair of the output and of the number of
queries) has the law `budgetedCounterLaw`, then `preWeightLaw` is the law of `medW` of the
outputs of `κ` independent stopped runs. -/
theorem preWeightLaw_eq_of_map_fst (I : Indep α) (n γ β : ℕ) (b : ℝ)
    (ν : Measure (Option (ValidW A) × ℕ)) [IsProbabilityMeasure ν]
    (hν : ν.map Prod.fst = A.budgetedCounterLaw I n γ β b) (κ : ℕ) :
    A.preWeightLaw I n γ β b κ
      = (Measure.pi fun _ : Fin κ => ν).map fun t => medW fun i => (t i).1 := by
  have hmeas : Measurable fun (t : Fin κ → Option (ValidW A) × ℕ) (i : Fin κ) => (t i).1 :=
    Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)
  have hout : (Measure.pi fun _ : Fin κ => ν).map (fun t i => (t i).1)
      = Measure.pi fun _ : Fin κ => A.budgetedCounterLaw I n γ β b := by
    rw [Measure.pi_map_pi (μ := fun _ : Fin κ => ν) (f := fun _ => Prod.fst)
      fun _ => measurable_fst.aemeasurable]
    simp_rw [hν]
  have hae : AEMeasurable (medW (A := A) (κ := κ))
      ((Measure.pi fun _ : Fin κ => ν).map fun t i => (t i).1) := by
    rw [hout]
    exact aemeasurable_budgetedRuns I n γ β b medW
  unfold preWeightLaw
  rw [← hout, AEMeasurable.map_map_of_aemeasurable hae hmeas.aemeasurable]
  rfl

omit [Finite α] [Finite Q] in
/-- The sum over `κ` runs of the numbers `min cost ⌊b⌋₊` of queries asked is at most
`preQueries b`, the number of queries counted for the preprocessing phase in
`BudgetPipeline.lean`. -/
theorem sum_min_floor_le_preQueries {b : ℝ} (hb : 0 ≤ b) {κ : ℕ} (s : Fin κ → CState A) :
    ∑ i, ((min (s i).cost ⌊b⌋₊ : ℕ) : ℝ) ≤ preQueries b s :=
  Finset.sum_le_sum fun i _ => min_floor_le_budgetCost hb (s i)

/-! ### Runs that stop before a generation run -/

/-- **The preprocessing phase with run-stopped counters.** -/
theorem preWeightLaw_eq_runStopped (I : Indep α) (n γ β : ℕ) {b : ℝ} (hb : 0 ≤ b) (κ : ℕ) :
    A.preWeightLaw I n γ β b κ
      = (Measure.pi fun _ : Fin κ => A.runStoppedAlgCounterLaw I n γ β ⌊b⌋₊).map
          fun t => medW fun i => (t i).1 :=
  preWeightLaw_eq_of_map_fst I n γ β b _ (runStoppedAlgCounterLaw_map_out I n γ β hb) κ

/-- **`κ` independent run-stopped counters ask at most `κ · b` queries**, almost surely. -/
theorem runStopped_runs_queries_le_ae (I : Indep α) (n γ β : ℕ) {b : ℝ} (hb : 0 ≤ b) (κ : ℕ) :
    ∀ᵐ t ∂(Measure.pi fun _ : Fin κ => A.runStoppedAlgCounterLaw I n γ β ⌊b⌋₊),
      ∑ i, ((t i).2 : ℝ) ≤ κ * b :=
  pi_queries_le_ae _ (runStoppedAlgCounterLaw_queries_le I n γ β hb) κ

/-! ### Runs that stop before a membership query -/

variable {pairs : ℕ → List (A.Trans × WordsLE α n)}

/-- **The joint law of `κ` independent query-stopped counters**: the outputs and the numbers of
queries asked have the joint law of `(budgetOut b (s i), min (s i).cost ⌊b⌋₊)` for `κ`
independent complete runs `s i` of the counter. -/
theorem queryStoppedRuns_eq (hn : ∀ q, A.level q ≤ n)
    (hp : ∀ i, A.LevelOrderedUpTo i (pairs i)) (γ β : ℕ) {b : ℝ} (hb : 0 ≤ b) (κ : ℕ) :
    (Measure.pi fun _ : Fin κ => A.queryStoppedCounterLaw I n pairs γ β ⌊b⌋₊)
      = (Measure.pi fun _ : Fin κ => A.algCounterLaw I n γ β).map
          fun s i => (budgetOut b (s i), min (s i).cost ⌊b⌋₊) := by
  rw [queryStoppedCounterLaw_map hn hp γ β hb]
  exact (Measure.pi_map_pi (μ := fun _ : Fin κ => A.algCounterLaw I n γ β)
    (f := fun _ s => (budgetOut b s, min s.cost ⌊b⌋₊))
    fun _ => Measurable.of_discrete.aemeasurable).symm

/-- **The preprocessing phase of Algorithm 4 with counters that stop before a query.**  The
law `preWeightLaw` of the weights is the law of `medW` of the outputs of `κ` independent runs
of the counter that stop before any membership query that would exceed the budget. -/
theorem preWeightLaw_eq_queryStopped (hn : ∀ q, A.level q ≤ n)
    (hp : ∀ i, A.LevelOrderedUpTo i (pairs i)) (γ β : ℕ) {b : ℝ} (hb : 0 ≤ b) (κ : ℕ) :
    A.preWeightLaw I n γ β b κ
      = (Measure.pi fun _ : Fin κ => A.queryStoppedCounterLaw I n pairs γ β ⌊b⌋₊).map
          fun t => medW fun i => (t i).1 :=
  preWeightLaw_eq_of_map_fst I n γ β b _ (queryStoppedCounterLaw_map_out hn hp γ β hb) κ

/-- **`κ` independent query-stopped counters ask at most `κ · b` queries**, almost surely. -/
theorem queryStopped_runs_queries_le_ae (hn : ∀ q, A.level q ≤ n)
    (hp : ∀ i, A.LevelOrderedUpTo i (pairs i)) (γ β : ℕ) {b : ℝ} (hb : 0 ≤ b) (κ : ℕ) :
    ∀ᵐ t ∂(Measure.pi fun _ : Fin κ => A.queryStoppedCounterLaw I n pairs γ β ⌊b⌋₊),
      ∑ i, ((t i).2 : ℝ) ≤ κ * b :=
  pi_queries_le_ae _ (queryStoppedCounterLaw_queries_le hn hp γ β hb) κ

/-- **The weights of the preprocessing phase with query-stopped counters are accurate.**
Under the hypotheses of `preprocess_fail_le`, the weights `medW` of the outputs of
`κ ≥ 7 ln(1/δ₁)` independent runs of the counter that stop before any query that would exceed
the budget are `ε`-accurate except with probability `δ₁`. -/
theorem queryStopped_preprocess_fail_le (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {K : ℕ}
    (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t) {β : ℕ}
    (hβ : 8 * (1 + ε) * K * n ≤ β * ε ^ 2) {γ : ℕ}
    (hγ : 2 * Real.log (8 * Nat.card Q) / Real.log (16 / 7) ≤ γ) {b : ℝ}
    (hb : 8 * ((γ * β * n * Fintype.card A.Trans : ℝ) / (1 - ε)) ≤ b) {δ₁ : ℝ} (hδ : 0 < δ₁)
    {κ : ℕ} (hκ : 7 * Real.log (1 / δ₁) ≤ κ) (hp : ∀ i, A.LevelOrderedUpTo i (pairs i)) :
    ((Measure.pi fun _ : Fin κ => A.queryStoppedCounterLaw I n pairs γ β ⌊b⌋₊).map
        fun t => medW fun i => (t i).1).real {W | ¬ Accurate I ε W} ≤ δ₁ := by
  have hε : 0 < 1 - ε := by linarith
  have hd : 0 ≤ (γ * β * n * Fintype.card A.Trans : ℝ) / (1 - ε) :=
    div_nonneg (by positivity) hε.le
  have hb0 : 0 ≤ b := by linarith
  have h := preprocess_fail_le hn hreach hε0 hε1 hK hβ hγ hb hδ hκ
  rw [← preWeightLaw_eq_queryStopped hn hp γ β hb0 κ, preWeightLaw_real]
  exact h

/-- The three stopped counters (stopping before a round, `BudgetStop.lean`; before a run;
before a query) have the same output law. -/
theorem queryStoppedCounterLaw_map_out_eq_roundStopped (hn : ∀ q, A.level q ≤ n)
    (hp : ∀ i, A.LevelOrderedUpTo i (pairs i)) (γ β : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    (A.queryStoppedCounterLaw I n pairs γ β ⌊b⌋₊).map Prod.fst
      = (A.stoppedAlgCounterLaw I n γ β b).map stopOut := by
  rw [queryStoppedCounterLaw_map_out hn hp γ β hb, stoppedAlgCounterLaw_map_out I n γ β hb]

/-! ### Algorithm 4 with counters that stop before a query -/

variable {spairs : List (A.Trans × WordsLE α n)}

/-- **The output law of Algorithm 4, steps 2–4, with fresh coins and counters that stop before
a query.**  The preprocessing phase makes `κ` independent runs of the counter that stop before
any membership query that would exceed the budget `b` (fresh-coin generation runs, orders
`cpairs`), and computes the weights `medW` of their outputs; then the budgeted sampling phase
of `FreshPipeline.lean` is run with fresh-coin attempts (order `spairs`). -/
def queryPipelineLaw (A : LNFA α Q) (I : Indep α) (n : ℕ)
    (cpairs : ℕ → List (A.Trans × WordsLE α n)) (spairs : List (A.Trans × WordsLE α n))
    (γ β : ℕ) (b : ℝ) (κ : ℕ) (qF : Q) (M R : ValidW A → ℕ) :
    Measure (Option (CanWord A I qF)) :=
  ((Measure.pi fun _ : Fin κ => A.queryStoppedCounterLaw I n cpairs γ β ⌊b⌋₊).map
      fun t => medW fun i => (t i).1).bind fun W =>
    freshBudgetSampleLaw I n W qF (M W) (R W) (4 * R W * Fintype.card A.Trans) spairs

/-- **Algorithm 4 with counters that stop before a query has the law `budgetPipelineLaw`.** -/
theorem queryPipelineLaw_eq (hn : ∀ q, A.level q ≤ n)
    (hc : ∀ i, A.LevelOrderedUpTo i (pairs i)) (hs : A.LevelOrdered spairs) (γ β : ℕ)
    {b : ℝ} (hb : 0 ≤ b) (κ : ℕ) (qF : Q) {M : ValidW A → ℕ} (hM0 : ∀ W, 0 < M W)
    (R : ValidW A → ℕ) :
    A.queryPipelineLaw I n pairs spairs γ β b κ qF M R
      = A.budgetPipelineLaw I n γ β b κ qF M R := by
  unfold queryPipelineLaw budgetPipelineLaw
  rw [← preWeightLaw_eq_queryStopped hn hc γ β hb κ]
  exact congrArg (Measure.bind _)
    (funext fun W => freshBudgetSampleLaw_eq hn hs W qF (hM0 W) _ _)

/-- **Theorem `thm:e2e` for Algorithm 4 whose counters stop before a query**, with the
explicit adaptive parameters: the output law of `queryPipelineLaw` is within `δ` of the uniform
law on the canonical words of `𝒯(qF)`. -/
theorem query_pipeline_uniform_explicit (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {K : ℕ}
    (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) {qF : Q} (hco : ∀ q, ∃ v, A.Path q v qF)
    (hc : ∀ i, A.LevelOrderedUpTo i (pairs i)) (hs : A.LevelOrdered spairs) :
    (1 / 2) * ((A.queryPipelineLaw I n pairs spairs (Alg4.γ Q) (Alg4.β K n) (Alg4.b A K n)
          (Alg4.κ δ) qF (Alg4.Mhat K n δ qF) (Alg4.Rhat K n δ qF)).real {none}
        + ∑ u : CanWord A I qF,
            |(A.queryPipelineLaw I n pairs spairs (Alg4.γ Q) (Alg4.β K n) (Alg4.b A K n)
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
  rw [queryPipelineLaw_eq hn hc hs _ _ hb _ qF hM0]
  exact adaptive_pipeline_uniform_explicit hn hreach hK hδ0 hδ1 hco

end Runs

end LNFA

end CountingToSampling

/-! ## Axiom audit -/

#print axioms CountingToSampling.contStop_costTrunc
#print axioms CountingToSampling.bind_contStop_costTrunc
#print axioms CountingToSampling.pi_succ_map_eq_bind
#print axioms CountingToSampling.seqStop_eq
#print axioms CountingToSampling.LNFA.stopRound_eq
#print axioms CountingToSampling.LNFA.stoppedCounterOf_eq
#print axioms CountingToSampling.LNFA.costTrunc_floor
#print axioms CountingToSampling.LNFA.min_floor_le_budgetCost
#print axioms CountingToSampling.LNFA.stoppedCounterOf_map
#print axioms CountingToSampling.LNFA.stoppedCounterOf_map_out
#print axioms CountingToSampling.LNFA.stoppedCounterOf_queries_le
#print axioms CountingToSampling.LNFA.runStoppedCounterLaw_eq
#print axioms CountingToSampling.LNFA.runStoppedCounterLaw_map
#print axioms CountingToSampling.LNFA.runStoppedCounterLaw_map_out
#print axioms CountingToSampling.LNFA.runStoppedCounterLaw_queries_le
#print axioms CountingToSampling.LNFA.runStoppedCounterLaw_queries_le_real
#print axioms CountingToSampling.LNFA.runStoppedAlgCounterLaw_map
#print axioms CountingToSampling.LNFA.runStoppedAlgCounterLaw_map_out
#print axioms CountingToSampling.LNFA.runStoppedAlgCounterLaw_queries_le
#print axioms CountingToSampling.LNFA.queryRunLaw_eq
#print axioms CountingToSampling.LNFA.queryStoppedCounterLaw_eq
#print axioms CountingToSampling.LNFA.queryStoppedCounterLaw_map
#print axioms CountingToSampling.LNFA.queryStoppedCounterLaw_map_fresh
#print axioms CountingToSampling.LNFA.queryStoppedCounterLaw_map_out
#print axioms CountingToSampling.LNFA.queryStoppedCounterLaw_queries_le_nat
#print axioms CountingToSampling.LNFA.queryStoppedCounterLaw_queries_le
#print axioms CountingToSampling.LNFA.queryStoppedCounterLaw_eq_runStopped
#print axioms CountingToSampling.LNFA.queryStopped_counter_accurate
#print axioms CountingToSampling.LNFA.pi_queries_le_ae
#print axioms CountingToSampling.LNFA.preWeightLaw_eq_of_map_fst
#print axioms CountingToSampling.LNFA.preWeightLaw_eq_runStopped
#print axioms CountingToSampling.LNFA.runStopped_runs_queries_le_ae
#print axioms CountingToSampling.LNFA.queryStoppedRuns_eq
#print axioms CountingToSampling.LNFA.preWeightLaw_eq_queryStopped
#print axioms CountingToSampling.LNFA.queryStopped_runs_queries_le_ae
#print axioms CountingToSampling.LNFA.queryStopped_preprocess_fail_le
#print axioms CountingToSampling.LNFA.queryStoppedCounterLaw_map_out_eq_roundStopped
#print axioms CountingToSampling.LNFA.queryPipelineLaw_eq
#print axioms CountingToSampling.LNFA.query_pipeline_uniform_explicit
