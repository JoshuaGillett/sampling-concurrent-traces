import CountingToSampling.BudgetPipeline

/-!
# The budgeted run of the counter as a process that actually stops

Lemma `lem:budget` of the paper runs `Count` and *stops it with output `⊥`* before the budget
of `b` membership queries is exceeded.  `BudgetCounter.budgetedCounterLaw` models the output of
that run as a post-processing of the final state of the complete (unbudgeted) run
(`budgetOut`: the weights if the total cost is at most `b`, `⊥` otherwise), and the number of
queries as `min cost b` (`budgetCost`).  This file defines the run that stops, as a process, and
proves that it has that output law and that it never makes more than `b` queries.

## The process

* `Halting S`: the state of a process that may have stopped: `run s` (still running, in the
  state `s`) or `halt q` (stopped, after `q` queries).  `Halting.proj`: `some s` or `none`;
  `Halting.queries cost`: the number of queries made, `cost s` or `q`.
* `stopStep b i t runs`: one round of the stopped counter.  From `run s`, with the sizes
  `runs` of the `γ · β` generation runs of round `i`: if the cost after the round,
  `s.cost + roundCost i runs`, is at most `b`, the new state is `run (stepState i s runs)`;
  otherwise the run stops in `halt s.cost`.  From `halt q` nothing happens.
* `stoppedCounterLaw G γ β b i`: the law of the state after `i` rounds, built with
  `Measure.bind` like `counterLaw`.  In a state `run s` round `i + 1` draws its `γ · β` runs
  from `roundLaw G γ β (i + 1) s.weights`; in a state `halt q` the kernel is the Dirac measure:
  **no generation run is made after stopping**.
* `stopOut t`: the output, `some weights` or `none = ⊥`; `stopQueries t`: the number of queries
  made, i.e. the cost accumulated before stopping.
* `A.stoppedAlgCounterLaw I n γ β b`: the stopped counter with the imperative generation
  procedure (`Galg`), after `n` rounds.
* `counterPath ρ`, `stopPath b ρ`: the complete run and the stopped run on a given sequence
  `ρ` of round outcomes (`ρ i` are the sizes of the runs of round `i + 1`).

## Results

* Abstract (any Markov chain `chainLaw s₀ K` on a discrete state space with a cost that does
  not decrease along the steps): `stoppedChainLaw_map_proj`, the state of the stopped chain
  (or `⊥`) has the law of `truncState cost b` of the state of the complete chain;
  `stoppedChainLaw_queries_le`, the stopped chain makes at most `b` queries almost surely.
* **Lemma `lem:budget`, the output law** `stoppedCounterLaw_map_out`,
  `stoppedAlgCounterLaw_map_out`: for `0 ≤ b`,
  `(stoppedAlgCounterLaw I n γ β b).map stopOut = budgetedCounterLaw I n γ β b`.
  The proof uses that the accumulated cost is nondecreasing over the rounds
  (`cost_le_stepState`, `cost_le_roundKernel`): once the cost of the complete run exceeds `b`
  it stays above `b`.  `stoppedCounterLaw_map_proj` is the stronger statement for the whole
  state (weights and cost of the runs that are not stopped).
* `stopPath_proj`, `stopPath_out`: the same on every sequence of round outcomes:
  `stopOut (stopPath b ρ n) = budgetOut b (counterPath ρ n)`.
* **The number of queries** `stopStep_queries_le`, `stopPath_queries_le`: on every sequence of
  round outcomes the stopped run makes at most `b` queries;
  `stoppedCounterLaw_queries_le`, `stoppedAlgCounterLaw_queries_le`: almost surely for the
  law.  `stopPath_queries_le_budgetCost`: it makes at most `budgetCost b = min cost b`
  queries, the count used in `BudgetPipeline.preQueries`.
* **`κ` runs** `stopped_runs_queries_le` (every outcome), `stopped_runs_queries_le_ae`
  (`κ` independent stopped runs): at most `κ · b` queries.
* **Lemma `lem:budget` for the run that stops** `stopped_counter_accurate`: with
  `β ≥ 8 (1+ε) K n / ε²`, `γ ≥ 2 ln(8|Q|) / ln(16/7)` and `b ≥ 8 γ β n |T| / (1 - ε)` the
  stopped run returns `ε`-accurate weights with probability at least `3/4`.
* `stoppedRuns_map_out`, `preWeightLaw_eq_stopped`: the weights of the preprocessing phase of
  Algorithm 4 (`preWeightLaw`) are the weights `medW` of the outputs of `κ` independent stopped
  runs.

## Modelling choices and deviations from the paper

* **The stopping granularity is the round.**  The paper stops the run before any single query
  that would exceed the budget.  Here the run stops *before a round* whose queries would bring
  the total above `b`; the queries counted for a stopped run are those of the rounds completed
  before (`halt s.cost`).  So the run of this file stops no later than the run of the paper,
  it has the same output (`⊥` exactly when the complete run would make more than `b` queries),
  and its number of queries is at most that of the run of the paper, which is
  `min cost ⌊b⌋ ≤ budgetCost b` (`stopPath_queries_le_budgetCost`).
  A refinement to single generation runs or single queries is **not** formalized: it needs the
  rounds to be defined as sequences of runs drawn one after the other (they are a product
  measure in `roundLaw`).  The abstract theorems `stoppedChainLaw_map_proj` and
  `stoppedChainLaw_queries_le` apply to any decomposition into steps with nondecreasing cost.
* The decision to stop before round `i` is taken from the cost that round `i` would have; in
  the model this cost is a function of the round outcome `runs`, which is drawn by the kernel
  of the round.  What is *not* done after stopping is every later round.
* `0 ≤ b` is assumed where the statement needs it (the run starts with `0` queries).
* "On every outcome" is stated for every sequence `ρ` of round outcomes (`stopPath`), and
  almost surely for the laws.

There is no `sorry` and no axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable section

namespace CountingToSampling

/-! ## Processes that may stop -/

/-- The state of a process that may have stopped: `run s`, still running in the state `s`, or
`halt q`, stopped after `q` queries. -/
inductive Halting (S : Type*) : Type _
  | run (s : S) : Halting S
  | halt (q : ℕ) : Halting S

namespace Halting

variable {S : Type*}

/-- The discrete σ-algebra. -/
instance instMeasurableSpace : MeasurableSpace (Halting S) := ⊤

instance instDiscreteMeasurableSpace : DiscreteMeasurableSpace (Halting S) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- The state of a running process, `none` for a stopped one. -/
def proj : Halting S → Option S
  | run s => some s
  | halt _ => none

/-- The number of queries made: the cost of the current state, or the number recorded when the
process stopped. -/
def queries (cost : S → ℕ) : Halting S → ℕ
  | run s => cost s
  | halt q => q

@[simp] lemma proj_run (s : S) : (run s).proj = some s := rfl
@[simp] lemma proj_halt (q : ℕ) : (halt q : Halting S).proj = none := rfl
@[simp] lemma queries_run (cost : S → ℕ) (s : S) : (run s).queries cost = cost s := rfl
@[simp] lemma queries_halt (cost : S → ℕ) (q : ℕ) : (halt q : Halting S).queries cost = q := rfl

end Halting

section Chain

variable {S : Type*}

/-- The state `s` if its cost is at most `b`, and `none` otherwise. -/
def truncState (cost : S → ℕ) (b : ℝ) (s : S) : Option S :=
  if (cost s : ℝ) ≤ b then some s else none

lemma truncState_of_le {cost : S → ℕ} {b : ℝ} {s : S} (h : (cost s : ℝ) ≤ b) :
    truncState cost b s = some s := ite_eq_left h

lemma truncState_of_not_le {cost : S → ℕ} {b : ℝ} {s : S} (h : ¬ (cost s : ℝ) ≤ b) :
    truncState cost b s = none := ite_eq_right h

/-- One step of a stopped process from the running state `s`, when the unstopped process
would move to `s'`: move to `s'` if its cost is within the budget, and stop otherwise, having
made the `cost s` queries of the steps completed so far. -/
def haltStep (cost : S → ℕ) (b : ℝ) (s s' : S) : Halting S :=
  if (cost s' : ℝ) ≤ b then Halting.run s' else Halting.halt (cost s)

lemma proj_haltStep (cost : S → ℕ) (b : ℝ) (s s' : S) :
    (haltStep cost b s s').proj = truncState cost b s' := by
  unfold haltStep truncState
  split_ifs <;> rfl

/-- A step from a state within the budget ends in a state within the budget. -/
lemma queries_haltStep_le (cost : S → ℕ) {b : ℝ} {s : S} (hs : (cost s : ℝ) ≤ b) (s' : S) :
    ((haltStep cost b s s').queries cost : ℝ) ≤ b := by
  unfold haltStep
  split_ifs with h
  · exact h
  · exact hs

variable [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- The law of the state of a Markov chain after `i` steps: start in `s₀`; step `i + 1` moves
from `s` according to `K i s`. -/
def chainLaw (s₀ : S) (K : ℕ → S → Measure S) : ℕ → Measure S
  | 0 => Measure.dirac s₀
  | i + 1 => (chainLaw s₀ K i).bind (K i)

omit [DiscreteMeasurableSpace S] in
@[simp] lemma chainLaw_zero (s₀ : S) (K : ℕ → S → Measure S) :
    chainLaw s₀ K 0 = Measure.dirac s₀ := rfl

omit [DiscreteMeasurableSpace S] in
lemma chainLaw_succ (s₀ : S) (K : ℕ → S → Measure S) (i : ℕ) :
    chainLaw s₀ K (i + 1) = (chainLaw s₀ K i).bind (K i) := rfl

/-- The kernel of one step of the stopped chain: from `run s` make the step of the chain and
stop if the new cost exceeds the budget; from `halt q` do nothing. -/
def stopKernel (cost : S → ℕ) (b : ℝ) (K : S → Measure S) : Halting S → Measure (Halting S)
  | Halting.run s => (K s).map (haltStep cost b s)
  | Halting.halt q => Measure.dirac (Halting.halt q)

/-- The law of the state of the stopped chain after `i` steps. -/
def stoppedChainLaw (s₀ : S) (K : ℕ → S → Measure S) (cost : S → ℕ) (b : ℝ) :
    ℕ → Measure (Halting S)
  | 0 => Measure.dirac (Halting.run s₀)
  | i + 1 => (stoppedChainLaw s₀ K cost b i).bind (stopKernel cost b (K i))

omit [DiscreteMeasurableSpace S] in
@[simp] lemma stoppedChainLaw_zero (s₀ : S) (K : ℕ → S → Measure S) (cost : S → ℕ) (b : ℝ) :
    stoppedChainLaw s₀ K cost b 0 = Measure.dirac (Halting.run s₀) := rfl

omit [DiscreteMeasurableSpace S] in
lemma stoppedChainLaw_succ (s₀ : S) (K : ℕ → S → Measure S) (cost : S → ℕ) (b : ℝ) (i : ℕ) :
    stoppedChainLaw s₀ K cost b (i + 1)
      = (stoppedChainLaw s₀ K cost b i).bind (stopKernel cost b (K i)) := rfl

instance stopKernel_prob (cost : S → ℕ) (b : ℝ) (K : S → Measure S)
    [∀ s, IsProbabilityMeasure (K s)] (t : Halting S) :
    IsProbabilityMeasure (stopKernel cost b K t) := by
  cases t with
  | run s =>
    show IsProbabilityMeasure ((K s).map (haltStep cost b s))
    infer_instance
  | halt q =>
    show IsProbabilityMeasure (Measure.dirac (Halting.halt q))
    infer_instance

instance stoppedChainLaw_prob (s₀ : S) (K : ℕ → S → Measure S)
    [∀ i s, IsProbabilityMeasure (K i s)] (cost : S → ℕ) (b : ℝ) (n : ℕ) :
    IsProbabilityMeasure (stoppedChainLaw s₀ K cost b n) := by
  induction n with
  | zero =>
    rw [stoppedChainLaw_zero]
    infer_instance
  | succ i ih =>
    rw [stoppedChainLaw_succ]
    exact isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
      (ae_of_all _ fun t => inferInstance)

/-- The kernel of one step on `Option S`: the step of the chain followed by the truncation;
`none` stays `none`. -/
def optKernel (cost : S → ℕ) (b : ℝ) (K : S → Measure S) : Option S → Measure (Option S)
  | some s => (K s).map (truncState cost b)
  | none => Measure.dirac none

omit [DiscreteMeasurableSpace S] in
lemma optKernel_some (cost : S → ℕ) (b : ℝ) (K : S → Measure S) (s : S) :
    optKernel cost b K (some s) = (K s).map (truncState cost b) := rfl

omit [DiscreteMeasurableSpace S] in
lemma optKernel_none (cost : S → ℕ) (b : ℝ) (K : S → Measure S) :
    optKernel cost b K none = Measure.dirac none := rfl

lemma stopKernel_map_proj (cost : S → ℕ) (b : ℝ) (K : S → Measure S) (t : Halting S) :
    (stopKernel cost b K t).map Halting.proj = optKernel cost b K t.proj := by
  cases t with
  | run s =>
    show ((K s).map (haltStep cost b s)).map Halting.proj = (K s).map (truncState cost b)
    rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    exact congrArg (fun f => Measure.map f (K s)) (funext fun s' => proj_haltStep cost b s s')
  | halt q =>
    exact Measure.map_dirac' Measurable.of_discrete _

omit [DiscreteMeasurableSpace S] in
/-- **The cost is nondecreasing, so a chain that is over the budget stays over it**: one step
from `truncState cost b s` is the truncation of one step from `s`. -/
lemma optKernel_truncState (cost : S → ℕ) {b : ℝ} {K : S → Measure S} {s : S}
    [IsProbabilityMeasure (K s)] (hmono : ∀ᵐ s' ∂(K s), cost s ≤ cost s') :
    optKernel cost b K (truncState cost b s) = (K s).map (truncState cost b) := by
  by_cases h : (cost s : ℝ) ≤ b
  · rw [truncState_of_le h, optKernel_some]
  · have hae : truncState cost b =ᵐ[K s] fun _ => none := by
      filter_upwards [hmono] with s' hs'
      refine truncState_of_not_le fun h' => h ?_
      have hc : (cost s : ℝ) ≤ cost s' := by exact_mod_cast hs'
      exact hc.trans h'
    rw [truncState_of_not_le h, optKernel_none, Measure.map_congr hae, Measure.map_const,
      measure_univ, one_smul]

/-- **The stopped chain has the truncated law of the complete chain.**  Let the cost not
decrease along the steps of the chain, and let the initial cost be within the budget.  After
`n` steps, the state of the stopped chain (`none` if it has stopped) has the law of the state
of the complete chain, replaced by `none` if its cost exceeds the budget. -/
theorem stoppedChainLaw_map_proj (s₀ : S) (K : ℕ → S → Measure S)
    [∀ i s, IsProbabilityMeasure (K i s)] (cost : S → ℕ) {b : ℝ} (h₀ : (cost s₀ : ℝ) ≤ b)
    (hmono : ∀ i s, ∀ᵐ s' ∂(K i s), cost s ≤ cost s') (n : ℕ) :
    (stoppedChainLaw s₀ K cost b n).map Halting.proj
      = (chainLaw s₀ K n).map (truncState cost b) := by
  induction n with
  | zero =>
    have e1 : (Measure.dirac (Halting.run s₀)).map Halting.proj = Measure.dirac (some s₀) :=
      Measure.map_dirac' Measurable.of_discrete _
    have e2 : (Measure.dirac s₀).map (truncState cost b) = Measure.dirac (some s₀) := by
      rw [Measure.map_dirac' Measurable.of_discrete, truncState_of_le h₀]
    rw [stoppedChainLaw_zero, chainLaw_zero, e1, e2]
  | succ i ih =>
    have e1 : (stoppedChainLaw s₀ K cost b (i + 1)).map Halting.proj
        = ((stoppedChainLaw s₀ K cost b i).map Halting.proj).bind (optKernel cost b (K i)) := by
      rw [stoppedChainLaw_succ,
        Measure.map_bind Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable,
        Measure.bind_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
      exact congrArg (Measure.bind _) (funext fun t => stopKernel_map_proj cost b (K i) t)
    have e2 : (chainLaw s₀ K (i + 1)).map (truncState cost b)
        = ((chainLaw s₀ K i).map (truncState cost b)).bind (optKernel cost b (K i)) := by
      rw [chainLaw_succ,
        Measure.map_bind Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable,
        Measure.bind_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
      exact congrArg (Measure.bind _)
        (funext fun s => (optKernel_truncState cost (hmono i s)).symm)
    rw [e1, e2, ih]

/-- **The stopped chain never exceeds the budget**: almost surely, the number of queries it
has made after `n` steps is at most `b`. -/
theorem stoppedChainLaw_queries_le (s₀ : S) (K : ℕ → S → Measure S) (cost : S → ℕ) {b : ℝ}
    (h₀ : (cost s₀ : ℝ) ≤ b) (n : ℕ) :
    ∀ᵐ t ∂(stoppedChainLaw s₀ K cost b n), (t.queries cost : ℝ) ≤ b := by
  induction n with
  | zero =>
    rw [stoppedChainLaw_zero]
    exact (ae_dirac_iff MeasurableSet.of_discrete).2 h₀
  | succ i ih =>
    rw [stoppedChainLaw_succ, ae_iff,
      Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
      lintegral_eq_zero_iff Measurable.of_discrete]
    filter_upwards [ih] with t ht
    show stopKernel cost b (K i) t {t | ¬ (t.queries cost : ℝ) ≤ b} = 0
    cases t with
    | run s =>
      show (K i s).map (haltStep cost b s) {t | ¬ (t.queries cost : ℝ) ≤ b} = 0
      rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
      have hempty : haltStep cost b s ⁻¹' {t | ¬ (t.queries cost : ℝ) ≤ b} = ∅ :=
        Set.eq_empty_of_forall_notMem fun s' hs' => hs' (queries_haltStep_le cost ht s')
      rw [hempty, measure_empty]
    | halt q =>
      show Measure.dirac (Halting.halt q) {t | ¬ (t.queries cost : ℝ) ≤ b} = 0
      rw [Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_of_notMem]
      exact fun h => h ht

end Chain

namespace LNFA

variable {α Q : Type*} [Finite α] [Finite Q] {A : LNFA α Q} {I : Indep α}

/-! ## The counter as a chain -/

/-- The kernel of round `i + 1` of the counter: from the state `s`, draw the `γ · β` runs of
the round and make the step. -/
def roundKernel (G : ℕ → ValidW A → Measure (Q → ℕ)) (γ β i : ℕ) (s : CState A) :
    Measure (CState A) :=
  (roundLaw G γ β (i + 1) s.weights).map (stepState (i + 1) s)

instance roundKernel_prob (G : ℕ → ValidW A → Measure (Q → ℕ))
    [∀ i W, IsProbabilityMeasure (G i W)] (γ β i : ℕ) (s : CState A) :
    IsProbabilityMeasure (roundKernel G γ β i s) := by
  unfold roundKernel
  infer_instance

/-- The counter is the chain of its rounds. -/
lemma counterLaw_eq_chainLaw (G : ℕ → ValidW A → Measure (Q → ℕ)) (γ β i : ℕ) :
    counterLaw G γ β i = chainLaw ⟨ValidW.ones, 0⟩ (roundKernel G γ β) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [counterLaw_succ, chainLaw_succ, ih]
    rfl

/-- **The accumulated cost is nondecreasing over the rounds.** -/
lemma cost_le_stepState {γ β : ℕ} (i : ℕ) (s : CState A) (runs : Runs Q γ β) :
    s.cost ≤ (stepState i s runs).cost := Nat.le_add_right _ _

lemma cost_le_roundKernel (G : ℕ → ValidW A → Measure (Q → ℕ)) (γ β i : ℕ) (s : CState A) :
    ∀ᵐ s' ∂(roundKernel G γ β i s), s.cost ≤ s'.cost := by
  unfold roundKernel
  rw [ae_map_iff Measurable.of_discrete.aemeasurable MeasurableSet.of_discrete]
  exact ae_of_all _ fun runs => cost_le_stepState (i + 1) s runs

/-! ## The counter that stops -/

/-- **One round of the stopped counter.**  From the running state `s`, with the sizes `runs`
of the generation runs of round `i`: if the number of queries after the round,
`s.cost + roundCost i runs`, is at most the budget `b`, make the step of the counter;
otherwise stop, having made the `s.cost` queries of the rounds completed before.  A stopped
run stays stopped. -/
def stopStep {γ β : ℕ} (b : ℝ) (i : ℕ) (t : Halting (CState A)) (runs : Runs Q γ β) :
    Halting (CState A) :=
  match t with
  | Halting.run s =>
      if ((s.cost + A.roundCost i runs : ℕ) : ℝ) ≤ b then Halting.run (stepState i s runs)
      else Halting.halt s.cost
  | Halting.halt q => Halting.halt q

lemma stopStep_run {γ β : ℕ} (b : ℝ) (i : ℕ) (s : CState A) (runs : Runs Q γ β) :
    stopStep b i (Halting.run s) runs = haltStep CState.cost b s (stepState i s runs) := rfl

lemma stopStep_halt {γ β : ℕ} (b : ℝ) (i : ℕ) (q : ℕ) (runs : Runs Q γ β) :
    stopStep b i (Halting.halt q : Halting (CState A)) runs = Halting.halt q := rfl

/-- **The law of the state of the stopped counter after `i` rounds.**  The run starts with the
weights `1` and no query.  In a running state `s`, round `i + 1` draws its `γ · β` generation
runs with the working weights of `s` and makes the step `stopStep`; in a stopped state nothing
is drawn (the kernel is a Dirac measure). -/
def stoppedCounterLaw (G : ℕ → ValidW A → Measure (Q → ℕ)) (γ β : ℕ) (b : ℝ) :
    ℕ → Measure (Halting (CState A))
  | 0 => Measure.dirac (Halting.run ⟨ValidW.ones, 0⟩)
  | i + 1 => (stoppedCounterLaw G γ β b i).bind fun t =>
      match t with
      | Halting.run s =>
          (roundLaw G γ β (i + 1) s.weights).map (stopStep b (i + 1) (Halting.run s))
      | Halting.halt q => Measure.dirac (Halting.halt q)

/-- The output of the stopped counter: the weights, or `none = ⊥` if it has stopped. -/
def stopOut (t : Halting (CState A)) : Option (ValidW A) :=
  match t with
  | Halting.run s => some s.weights
  | Halting.halt _ => none

/-- The number of membership queries made by the stopped counter: the cost accumulated before
stopping. -/
def stopQueries (t : Halting (CState A)) : ℕ := t.queries CState.cost

omit [Finite α] [Finite Q] in
lemma stopOut_eq (t : Halting (CState A)) : stopOut t = t.proj.map CState.weights := by
  cases t <;> rfl

omit [Finite α] [Finite Q] in
lemma budgetOut_eq_map_truncState (b : ℝ) (s : CState A) :
    budgetOut b s = (truncState CState.cost b s).map CState.weights := by
  unfold budgetOut truncState
  split_ifs <;> rfl

/-- The stopped counter is the stopped chain of the rounds of the counter. -/
lemma stoppedCounterLaw_eq (G : ℕ → ValidW A → Measure (Q → ℕ)) (γ β : ℕ) (b : ℝ) (i : ℕ) :
    stoppedCounterLaw G γ β b i
      = stoppedChainLaw ⟨ValidW.ones, 0⟩ (roundKernel G γ β) CState.cost b i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hk : (fun t : Halting (CState A) =>
        match t with
        | Halting.run s =>
            (roundLaw G γ β (i + 1) s.weights).map (stopStep b (i + 1) (Halting.run s))
        | Halting.halt q => Measure.dirac (Halting.halt q))
        = stopKernel CState.cost b (roundKernel G γ β i) := by
      funext t
      cases t with
      | run s =>
        show (roundLaw G γ β (i + 1) s.weights).map (stopStep b (i + 1) (Halting.run s))
          = ((roundLaw G γ β (i + 1) s.weights).map (stepState (i + 1) s)).map
              (haltStep CState.cost b s)
        rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
        rfl
      | halt q => rfl
    show (stoppedCounterLaw G γ β b i).bind _ = _
    rw [stoppedChainLaw_succ, ih, hk]

instance stoppedCounterLaw_prob (G : ℕ → ValidW A → Measure (Q → ℕ))
    [∀ i W, IsProbabilityMeasure (G i W)] (γ β : ℕ) (b : ℝ) (i : ℕ) :
    IsProbabilityMeasure (stoppedCounterLaw G γ β b i) := by
  rw [stoppedCounterLaw_eq]
  infer_instance

/-- **The state of the stopped counter.**  For `0 ≤ b`, after `n` rounds the state of the
stopped counter (`none` if it has stopped) has the law of the state of the complete counter,
replaced by `none` if its cost exceeds `b`.  In particular a run that is not stopped has the
weights and the number of queries of the complete run. -/
theorem stoppedCounterLaw_map_proj (G : ℕ → ValidW A → Measure (Q → ℕ))
    [∀ i W, IsProbabilityMeasure (G i W)] (γ β : ℕ) {b : ℝ} (hb : 0 ≤ b) (n : ℕ) :
    (stoppedCounterLaw G γ β b n).map Halting.proj
      = (counterLaw G γ β n).map (truncState CState.cost b) := by
  have h₀ : ((CState.cost (⟨ValidW.ones, 0⟩ : CState A) : ℕ) : ℝ) ≤ b := by
    show ((0 : ℕ) : ℝ) ≤ b
    rw [Nat.cast_zero]
    exact hb
  rw [stoppedCounterLaw_eq, counterLaw_eq_chainLaw]
  exact stoppedChainLaw_map_proj _ _ _ h₀ (fun i s => cost_le_roundKernel G γ β i s) n

/-- **Lemma `lem:budget`, the output law of the run that stops.**  For `0 ≤ b`, the output of
the stopped counter after `n` rounds has the law of `budgetOut b` of the complete counter: the
weights of the complete run if its total cost is at most `b`, and `⊥` otherwise. -/
theorem stoppedCounterLaw_map_out (G : ℕ → ValidW A → Measure (Q → ℕ))
    [∀ i W, IsProbabilityMeasure (G i W)] (γ β : ℕ) {b : ℝ} (hb : 0 ≤ b) (n : ℕ) :
    (stoppedCounterLaw G γ β b n).map stopOut = (counterLaw G γ β n).map (budgetOut b) := by
  have h1 : (stopOut : Halting (CState A) → Option (ValidW A))
      = Option.map CState.weights ∘ Halting.proj := funext stopOut_eq
  have h2 : (budgetOut b : CState A → Option (ValidW A))
      = Option.map CState.weights ∘ truncState CState.cost b :=
    funext (budgetOut_eq_map_truncState b)
  rw [h1, h2, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    stoppedCounterLaw_map_proj G γ β hb n]

/-- **The stopped counter never exceeds the budget**: almost surely it has made at most `b`
queries. -/
theorem stoppedCounterLaw_queries_le (G : ℕ → ValidW A → Measure (Q → ℕ)) (γ β : ℕ) {b : ℝ}
    (hb : 0 ≤ b) (n : ℕ) :
    ∀ᵐ t ∂(stoppedCounterLaw G γ β b n), (stopQueries t : ℝ) ≤ b := by
  have h₀ : ((CState.cost (⟨ValidW.ones, 0⟩ : CState A) : ℕ) : ℝ) ≤ b := by
    show ((0 : ℕ) : ℝ) ≤ b
    rw [Nat.cast_zero]
    exact hb
  rw [stoppedCounterLaw_eq]
  exact stoppedChainLaw_queries_le _ _ _ h₀ n

/-! ## Every outcome: the runs on a given sequence of round outcomes -/

section Path

variable {γ β : ℕ}

/-- The complete run of the counter on the sequence `ρ` of round outcomes (`ρ i` are the sizes
of the generation runs of round `i + 1`). -/
def counterPath (ρ : ℕ → Runs Q γ β) : ℕ → CState A
  | 0 => ⟨ValidW.ones, 0⟩
  | i + 1 => stepState (i + 1) (counterPath ρ i) (ρ i)

/-- The stopped run of the counter on the sequence `ρ` of round outcomes. -/
def stopPath (b : ℝ) (ρ : ℕ → Runs Q γ β) : ℕ → Halting (CState A)
  | 0 => Halting.run ⟨ValidW.ones, 0⟩
  | i + 1 => stopStep b (i + 1) (stopPath b ρ i) (ρ i)

/-- A round of the stopped counter keeps the number of queries within the budget. -/
theorem stopStep_queries_le {b : ℝ} (i : ℕ) {t : Halting (CState A)}
    (ht : (stopQueries t : ℝ) ≤ b) (runs : Runs Q γ β) :
    (stopQueries (stopStep b i t runs) : ℝ) ≤ b := by
  cases t with
  | run s =>
    rw [stopStep_run]
    exact queries_haltStep_le (CState.cost (A := A)) ht (stepState i s runs)
  | halt q => exact ht

/-- **The stopped counter makes at most `b` queries on every outcome.** -/
theorem stopPath_queries_le {b : ℝ} (hb : 0 ≤ b) (ρ : ℕ → Runs Q γ β) (i : ℕ) :
    (stopQueries (stopPath (A := A) b ρ i) : ℝ) ≤ b := by
  induction i with
  | zero =>
    show ((0 : ℕ) : ℝ) ≤ b
    rw [Nat.cast_zero]
    exact hb
  | succ i ih => exact stopStep_queries_le (i + 1) ih (ρ i)

/-- The cost of the complete run is nondecreasing over the rounds. -/
lemma counterPath_cost_mono (ρ : ℕ → Runs Q γ β) {i j : ℕ} (h : i ≤ j) :
    (counterPath (A := A) ρ i).cost ≤ (counterPath (A := A) ρ j).cost := by
  induction j with
  | zero =>
    have hi : i = 0 := Nat.le_zero.1 h
    rw [hi]
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with hlt | hge
    · exact (ih (Nat.le_of_lt_succ hlt)).trans (cost_le_stepState (j + 1) _ (ρ j))
    · have hi : i = j + 1 := le_antisymm h hge
      rw [hi]

/-- **On every outcome the stopped run is the truncation of the complete run**: after `i`
rounds its state is the state of the complete run if that run has made at most `b` queries,
and it has stopped otherwise. -/
theorem stopPath_proj {b : ℝ} (hb : 0 ≤ b) (ρ : ℕ → Runs Q γ β) (i : ℕ) :
    (stopPath (A := A) b ρ i).proj = truncState CState.cost b (counterPath ρ i) := by
  induction i with
  | zero =>
    have h₀ : ((CState.cost (⟨ValidW.ones, 0⟩ : CState A) : ℕ) : ℝ) ≤ b := by
      show ((0 : ℕ) : ℝ) ≤ b
      rw [Nat.cast_zero]
      exact hb
    exact (truncState_of_le h₀).symm
  | succ i ih =>
    show (stopStep b (i + 1) (stopPath b ρ i) (ρ i)).proj
      = truncState CState.cost b (stepState (i + 1) (counterPath ρ i) (ρ i))
    cases hst : stopPath (A := A) b ρ i with
    | run s =>
      rw [hst] at ih
      by_cases hc : ((counterPath (A := A) ρ i).cost : ℝ) ≤ b
      · rw [truncState_of_le hc] at ih
        have hs : s = counterPath ρ i := Option.some.inj ih
        rw [stopStep_run, proj_haltStep, hs]
      · rw [truncState_of_not_le hc] at ih
        exact absurd ih (Option.some_ne_none s)
    | halt q =>
      rw [hst] at ih
      have hc : ¬ ((counterPath (A := A) ρ i).cost : ℝ) ≤ b := by
        intro hc
        rw [truncState_of_le hc] at ih
        exact absurd ih.symm (Option.some_ne_none _)
      have hc' : ¬ ((stepState (i + 1) (counterPath (A := A) ρ i) (ρ i)).cost : ℝ) ≤ b := by
        intro h'
        have hmono : ((counterPath (A := A) ρ i).cost : ℝ)
            ≤ (stepState (i + 1) (counterPath (A := A) ρ i) (ρ i)).cost := by
          exact_mod_cast cost_le_stepState (i + 1) _ (ρ i)
        exact hc (hmono.trans h')
      rw [stopStep_halt, truncState_of_not_le hc']
      rfl

/-- **Lemma `lem:budget` on every outcome**: the stopped run outputs the weights of the
complete run if that run makes at most `b` queries, and `⊥` otherwise. -/
theorem stopPath_out {b : ℝ} (hb : 0 ≤ b) (ρ : ℕ → Runs Q γ β) (n : ℕ) :
    stopOut (stopPath (A := A) b ρ n) = budgetOut b (counterPath ρ n) := by
  rw [stopOut_eq, budgetOut_eq_map_truncState, stopPath_proj hb]

/-- The stopped run never makes more queries than the complete run. -/
theorem stopPath_queries_le_cost (b : ℝ) (ρ : ℕ → Runs Q γ β) (i : ℕ) :
    stopQueries (stopPath (A := A) b ρ i) ≤ (counterPath (A := A) ρ i).cost := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    show stopQueries (stopStep b (i + 1) (stopPath b ρ i) (ρ i))
      ≤ (stepState (i + 1) (counterPath ρ i) (ρ i)).cost
    have hmono := cost_le_stepState (i + 1) (counterPath (A := A) ρ i) (ρ i)
    cases hst : stopPath (A := A) b ρ i with
    | run s =>
      rw [hst] at ih
      have hs : s.cost ≤ (counterPath (A := A) ρ i).cost := ih
      rw [stopStep_run]
      unfold haltStep
      split_ifs
      · show s.cost + A.roundCost (i + 1) (ρ i)
          ≤ (counterPath (A := A) ρ i).cost + A.roundCost (i + 1) (ρ i)
        omega
      · exact hs.trans hmono
    | halt q =>
      rw [hst] at ih
      exact le_trans ih hmono

/-- The stopped run makes at most `budgetCost b = min cost b` queries, the number counted for
a budgeted run in `preQueries`. -/
theorem stopPath_queries_le_budgetCost {b : ℝ} (hb : 0 ≤ b) (ρ : ℕ → Runs Q γ β) (n : ℕ) :
    (stopQueries (stopPath (A := A) b ρ n) : ℝ) ≤ budgetCost b (counterPath (A := A) ρ n) :=
  le_min (by exact_mod_cast stopPath_queries_le_cost b ρ n) (stopPath_queries_le hb ρ n)

end Path

/-! ## `κ` runs -/

omit [Finite α] [Finite Q] in
/-- **`κ` stopped runs make at most `κ · b` queries**, on every outcome within the budget. -/
theorem stopped_runs_queries_le {b : ℝ} {κ : ℕ} (t : Fin κ → Halting (CState A))
    (ht : ∀ i, (stopQueries (t i) : ℝ) ≤ b) : ∑ i, (stopQueries (t i) : ℝ) ≤ κ * b := by
  calc ∑ i, (stopQueries (t i) : ℝ) ≤ ∑ _i : Fin κ, b := Finset.sum_le_sum fun i _ => ht i
    _ = κ * b := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- `κ` stopped runs on `κ` sequences of round outcomes make at most `κ · b` queries. -/
theorem stopPath_runs_queries_le {γ β : ℕ} {b : ℝ} (hb : 0 ≤ b) {κ : ℕ}
    (ρ : Fin κ → ℕ → Runs Q γ β) (n : ℕ) :
    ∑ i, (stopQueries (stopPath (A := A) b (ρ i) n) : ℝ) ≤ κ * b :=
  stopped_runs_queries_le _ fun i => stopPath_queries_le hb (ρ i) n

/-! ## The stopped counter with the imperative generation procedure -/

/-- **The stopped run of the counter** with the imperative generation procedure, `n` rounds,
budget `b`. -/
def stoppedAlgCounterLaw (A : LNFA α Q) (I : Indep α) (n γ β : ℕ) (b : ℝ) :
    Measure (Halting (CState A)) :=
  stoppedCounterLaw (A.Galg I n) γ β b n

instance stoppedAlgCounterLaw_prob (I : Indep α) (n γ β : ℕ) (b : ℝ) :
    IsProbabilityMeasure (A.stoppedAlgCounterLaw I n γ β b) := by
  unfold stoppedAlgCounterLaw
  infer_instance

/-- **Lemma `lem:budget`, the output law.**  The run of the counter that stops with output `⊥`
before a round that would exceed the budget `b ≥ 0` has the output law
`budgetedCounterLaw`. -/
theorem stoppedAlgCounterLaw_map_out (I : Indep α) (n γ β : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    (A.stoppedAlgCounterLaw I n γ β b).map stopOut = A.budgetedCounterLaw I n γ β b :=
  stoppedCounterLaw_map_out (A.Galg I n) γ β hb n

/-- The stopped run makes at most `b` queries almost surely. -/
theorem stoppedAlgCounterLaw_queries_le (I : Indep α) (n γ β : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    ∀ᵐ t ∂(A.stoppedAlgCounterLaw I n γ β b), (stopQueries t : ℝ) ≤ b :=
  stoppedCounterLaw_queries_le (A.Galg I n) γ β hb n

/-- **`κ` independent stopped runs make at most `κ · b` queries**, almost surely. -/
theorem stopped_runs_queries_le_ae (I : Indep α) (n γ β : ℕ) {b : ℝ} (hb : 0 ≤ b) (κ : ℕ) :
    ∀ᵐ t ∂(Measure.pi fun _ : Fin κ => A.stoppedAlgCounterLaw I n γ β b),
      ∑ i, (stopQueries (t i) : ℝ) ≤ κ * b := by
  have h : ∀ i : Fin κ, ∀ᵐ t ∂(Measure.pi fun _ : Fin κ => A.stoppedAlgCounterLaw I n γ β b),
      (stopQueries (t i) : ℝ) ≤ b := fun i =>
    (measurePreserving_eval (fun _ : Fin κ => A.stoppedAlgCounterLaw I n γ β b)
      i).quasiMeasurePreserving.ae (stoppedAlgCounterLaw_queries_le I n γ β hb)
  filter_upwards [ae_all_iff.2 h] with t ht
  exact stopped_runs_queries_le t ht

/-- **Lemma `lem:budget` (budgeted run) for the run that stops.**  Let
`β ≥ 8 (1 + ε) K n / ε²`, `γ ≥ 2 ln(8|Q|) / ln(16/7)` and `b ≥ 8 γ β n |T| / (1 - ε)`.  The run
of the counter that stops with output `⊥` before a round that would exceed the budget of `b`
queries returns `ε`-accurate weights with probability at least `3/4`. -/
theorem stopped_counter_accurate {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {K : ℕ}
    (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t) {β : ℕ}
    (hβ : 8 * (1 + ε) * K * n ≤ β * ε ^ 2) {γ : ℕ}
    (hγ : 2 * Real.log (8 * Nat.card Q) / Real.log (16 / 7) ≤ γ) {b : ℝ}
    (hb : 8 * ((γ * β * n * Fintype.card A.Trans : ℝ) / (1 - ε)) ≤ b) :
    3 / 4 ≤ (A.stoppedAlgCounterLaw I n γ β b).real
      {t | ∃ W, stopOut t = some W ∧ Accurate I ε W} := by
  have hε : 0 < 1 - ε := by linarith
  have hd : 0 ≤ (γ * β * n * Fintype.card A.Trans : ℝ) / (1 - ε) :=
    div_nonneg (by positivity) hε.le
  have hb0 : 0 ≤ b := by linarith
  have h := budgeted_counter_accurate hn hreach hε0 hε1 hK hβ hγ hb
  rw [← stoppedAlgCounterLaw_map_out I n γ β hb0,
    map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete] at h
  exact h

/-- The outputs of `κ` independent stopped runs have the law of the outputs of `κ` independent
budgeted runs. -/
theorem stoppedRuns_map_out (I : Indep α) (n γ β : ℕ) {b : ℝ} (hb : 0 ≤ b) (κ : ℕ) :
    (Measure.pi fun _ : Fin κ => A.stoppedAlgCounterLaw I n γ β b).map
        (fun t i => stopOut (t i))
      = Measure.pi fun _ : Fin κ => A.budgetedCounterLaw I n γ β b := by
  rw [Measure.pi_map_pi (μ := fun _ : Fin κ => A.stoppedAlgCounterLaw I n γ β b)
    (f := fun _ => stopOut) fun _ => Measurable.of_discrete.aemeasurable]
  simp_rw [stoppedAlgCounterLaw_map_out I n γ β hb]

/-- **The preprocessing phase of Algorithm 4 with runs that stop.**  The law `preWeightLaw` of
the weights is the law of `medW` of the outputs of `κ` independent stopped runs of the
counter. -/
theorem preWeightLaw_eq_stopped (I : Indep α) (n γ β : ℕ) {b : ℝ} (hb : 0 ≤ b) (κ : ℕ) :
    A.preWeightLaw I n γ β b κ
      = (Measure.pi fun _ : Fin κ => A.stoppedAlgCounterLaw I n γ β b).map
          fun t => medW fun i => stopOut (t i) := by
  have hmeas : Measurable fun (t : Fin κ → Halting (CState A)) (i : Fin κ) => stopOut (t i) :=
    Measurable.of_eval fun i =>
      (Measurable.of_discrete : Measurable (stopOut (A := A))).comp (measurable_pi_apply i)
  have hae : AEMeasurable (medW (A := A) (κ := κ))
      ((Measure.pi fun _ : Fin κ => A.stoppedAlgCounterLaw I n γ β b).map
        fun t i => stopOut (t i)) := by
    rw [stoppedRuns_map_out I n γ β hb κ]
    exact aemeasurable_budgetedRuns I n γ β b medW
  unfold preWeightLaw
  rw [← stoppedRuns_map_out I n γ β hb κ,
    AEMeasurable.map_map_of_aemeasurable hae hmeas.aemeasurable]
  rfl

end LNFA

end CountingToSampling

/-! ## Axiom audit -/

#print axioms CountingToSampling.stoppedChainLaw_map_proj
#print axioms CountingToSampling.stoppedChainLaw_queries_le
#print axioms CountingToSampling.LNFA.counterLaw_eq_chainLaw
#print axioms CountingToSampling.LNFA.stoppedCounterLaw_eq
#print axioms CountingToSampling.LNFA.stoppedCounterLaw_map_proj
#print axioms CountingToSampling.LNFA.stoppedCounterLaw_map_out
#print axioms CountingToSampling.LNFA.stoppedCounterLaw_queries_le
#print axioms CountingToSampling.LNFA.stopStep_queries_le
#print axioms CountingToSampling.LNFA.stopPath_queries_le
#print axioms CountingToSampling.LNFA.stopPath_proj
#print axioms CountingToSampling.LNFA.stopPath_out
#print axioms CountingToSampling.LNFA.stopPath_queries_le_budgetCost
#print axioms CountingToSampling.LNFA.stopped_runs_queries_le
#print axioms CountingToSampling.LNFA.stopPath_runs_queries_le
#print axioms CountingToSampling.LNFA.stoppedAlgCounterLaw_map_out
#print axioms CountingToSampling.LNFA.stoppedAlgCounterLaw_queries_le
#print axioms CountingToSampling.LNFA.stopped_runs_queries_le_ae
#print axioms CountingToSampling.LNFA.stopped_counter_accurate
#print axioms CountingToSampling.LNFA.stoppedRuns_map_out
#print axioms CountingToSampling.LNFA.preWeightLaw_eq_stopped
