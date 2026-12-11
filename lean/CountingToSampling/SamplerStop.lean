import CountingToSampling.AttemptLiteralMore
import CountingToSampling.BudgetStop
import CountingToSampling.FinalTheorem

/-!
# The sampling phase of Algorithm 4 as a process that stops

Algorithm 4 of the paper runs, in its sampling phase, *for `j = 1, …, r`: `Attempt(h, M)` with
fresh randomness, aborting the sampler with `⊥` before exceeding `4r|T|` total sampling queries;
if the attempt returns a trace, return it.  Return `⊥`.*  `BudgetSampler.lean` models this as a
post-processing of `R` complete attempts (`budgetedFirst`, `budgetedQueries`), and
`AttemptLiteralMore.litBudgetSample_eq` still draws all `R` literal attempts first.  This file
defines the sampling phase as a sequential process that really stops, at the granularity of
single membership queries, and proves that the pair (output, number of queries asked) has the
law of `(budgetSampleOut, budgetSampleQueries)`.  It then composes it with the stopped counter
runs of `BudgetStop.lean` (Algorithm 4 after step 1) and with step 1 (`finalLaw`).

Standing hypotheses, as in `AttemptLiteral.lean`: `hn : ∀ q, A.level q ≤ n`,
`hp : A.LevelOrdered pairs` (the order in which an attempt processes the pairs
(transition, word)), and `0 < M`.

## Part 1: the sampling phase that stops

Definitions.

* `SampState T`: the state of the sampler: `run t` (running, `t` queries asked so far) or
  `done o t` (stopped with the result `o`, a word or `⊥ = none`, after `t` queries).
  `SampState.out`, `SampState.total`.  The number of remaining attempts is the recursion
  parameter of `iterBind` / `stoppedSampleState`.
* `sampUpdate c B t ab cnt y`: the update after an attempt that was started with `t` queries
  asked, cap `c = |T|·M` and global budget `B`, and ended with the flag `ab` ("aborted"), after
  `cnt` queries, with the output `y`: cut by the global budget (`ab` and `B - t < c`) gives
  `done ⊥ (t + cnt)`; a word gives `done (some w) (t + cnt)`; otherwise `run (t + cnt)`.
* `LNFA.sampAttemptLaw I W qF M pairs B t`: **one attempt** started with `t` queries asked: the
  literal generation `litLaw` of `AttemptLiteral.lean` with the query budget
  `min (|T|·M) (B - t)` (fresh coins; it aborts before the first query that is due while its
  counter equals the budget); if it aborted or `|S(qF)| > M` no index is drawn; otherwise a
  uniform index in `Fin M` is drawn and the output is `litOut` (the word of that index in
  insertion order, or `⊥`).
* `LNFA.sampKernel`: `sampAttemptLaw` in a state `run t`, a Dirac measure in a state `done o t`.
* `iterBind K r s`: `r` steps of the kernel `K` from `s` (a chain of `Measure.bind`);
  `LNFA.stoppedSampleState … B r st = iterBind (sampKernel … B) r st`.
* `LNFA.stoppedSampleLaw I W qF M pairs B R`: **the law of (output, total number of queries
  asked)** of the stopped sampling phase with `R` attempts, started in `run 0`.

Results.

* `sampAbsFold_spec`: deterministically, the stopped sequence of attempts (each described by the
  number `g` of queries of its complete run and its output `o` with the cap) ends with the
  output `budgetedFirst` and the total `budgetedQueries` of the outputs `o` and the costs
  `min g c`.  It rests on `budgetedFirst_head_lt/some/none`, `budgetedQueries_head_lt/some/none`
  (one attempt at a time) and covers every boundary case.
* `LNFA.litRun_eq_of_not_aborted`: a literal run that does not abort with the budget `b` is, on
  the same tape, the run with any budget `b' ≥ b` (same sample sets, counter, insertion list).
* `LNFA.sampStepTape_eq`, and the three cases on a tape `sampStepTape_cut` (cut by the global
  budget: `⊥`, total exactly `B`), `sampStepTape_cap` (cut by the cap: `|T|·M` more queries, go
  on), `sampStepTape_fit` (the attempt fits: it is the literal attempt with the cap `|T|·M`).
* `LNFA.sampAttemptLaw_eq_map`, `sampKernel_eq_map`, `stoppedSampleState_eq_map_pi`
  (with `iterBind_map_eq_map_pi`): the stopped process is a function of `R` independent pairs
  (tape, index).
* **`LNFA.stoppedSampleLaw_map`**:
  `stoppedSampleLaw I W qF M pairs B R = (sampleSpace n W M R).map fun x =>
  (Option.map CanWord.word (budgetSampleOut I n qF M B x), A.budgetSampleQueries I n qF M B x)`.
* **`LNFA.stoppedSampleLaw_map_out`**: its output law is
  `(budgetSampleLaw I n W qF M R B).map (Option.map CanWord.word)`.
* **`LNFA.stoppedSampleLaw_queries_le`**: almost surely it asks at most `B` queries.
  `stoppedSampleLaw_prob`.

## Part 2: Algorithm 4 after step 1

* `LNFA.StopOutcome A`: the outcome of a run (weights, output, total number of queries).
* `LNFA.stoppedPipelineLaw A I n pairs γ β b κ qF M R`: `κ` independent stopped runs of the
  counter (`stoppedAlgCounterLaw`), the weights `W = medW` of their outputs, then the stopped
  sampling phase with the cap `M W`, `R W` attempts and the global budget `4 · R W · |T|`; the
  total number of queries is `∑ i, stopQueries (t i)` plus that of the sampling phase.
* **`stoppedPipelineLaw_map_out`**: its output law is
  `(budgetPipelineLaw …).map (Option.map CanWord.word)` (by `preWeightLaw_eq_stopped`).
* **`stoppedPipelineLaw_queries_le`**: almost surely
  `queries ≤ κ b + 4 R(W) |T|` for the weights `W` of the run;
  `stoppedPipelineLaw_queries_le_of_le` (`≤ κ b + 4 r |T|` if `R W ≤ r` for all `W`),
  `stoppedPipelineLaw_queries_le_explicit` (parameters `Alg4.Mhat`, `Alg4.Rhat`; bound with
  `Alg4.R`, by `Alg4.Rhat_le`), `stoppedPipelineLaw_queries_le_bigO` (closed form).
* **`stopped_pipeline_uniform_explicit`**: the guarantee `≤ δ` of
  `adaptive_pipeline_uniform_explicit` for the output law of this process.
* `stoppedChainLaw_countableSupport`, `stoppedCounterLaw_countableSupport`: the stopped counter
  is carried by a countable set (needed for the measurability of the second phase).

## Part 3: the final algorithm

* `LNFA.stoppedFinalLaw A I F n₀ ω δ hne fpairs`: `stoppedPipelineLaw` on `finalAut` with the
  parameters of `finalLaw`; `finalDecodeWord hne`: the decoding of an output word.
* **`stoppedFinalLaw_map_out`**: the decoded output law is `finalLaw`.
* **`stoppedFinalLaw_queries_le`**, `stoppedFinalLaw_queries_le_bigO`: almost surely the bounds
  of `final_queries_le` and `final_queries_le_bigO`.
* `stopped_final_uniform`, `stopped_final_uniform_tv`: Theorem 10.1 for this process.

## Deviations and modelling choices

* **What is drawn when.**  A coin is flipped only inside a literal generation run, at a pair
  that passes the tests, in a run that has not aborted (`litNeed`).  After a run aborts it asks
  no query and flips no coin; the remaining pairs of the list are traversed as no-ops
  (`AttemptLiteral.lean`).  The index of an attempt is drawn only if the generation did not
  abort and `|S(qF)| ≤ M`.  Once the sampler has stopped (state `done`), the kernel is a Dirac
  measure: no later attempt is made.  The laws are chains of `Measure.bind`.
* **The count of queries** is a real count: `t + cnt`, where `cnt` is the counter of the
  literal run (`LitState.cnt`).  The total `B` after a cut by the global budget is a theorem
  (`sampStepTape_cut`), not a definition, and it uses the invariant `t ≤ B`.
* **Boundary cases.**  (a) An attempt that needs exactly its budget is not cut: the literal
  run aborts only when a further query is due (`sampStepTape_fit`, `≤`).  (b) Remaining budget
  equal to `|T|·M`: the budget of the attempt is `|T|·M`; if the attempt aborts, this is counted
  as a cut by its own cap, the sampler goes on with remaining budget `0`
  (`sampStepTape_cap`, `≤`).  The paper's wording ("aborting the sampler before exceeding
  `4r|T|`") leaves this case open; the reading chosen is the one of
  `budgetedFirst`/`budgetedQueries`, where such an attempt has cost `|T|·M`, the cumulative
  cost is `B ≤ B`, and the next attempts are still considered.  (c) Remaining budget `0`: the
  next attempt is started with the budget `0`; if its generation needs no query at all it is
  completed (and may return a word); otherwise it aborts before its first query, which is a cut
  by the global budget if `0 < |T|·M` (`⊥`, total `B`) and a cut by the cap if `|T|·M = 0`.
  (d) After the last attempt the output is `⊥` (`SampState.out (run t) = none`).
* **Words and canonical words.**  The process outputs a word (`Option (List α)`); the laws of
  the development are on canonical words, compared through the injective map
  `Option.map CanWord.word`, as in `AttemptLiteral.lean`.  In Part 3 the output word is decoded
  by `finalDecodeWord` (`wordToCan` and then `finalDecode`).
* **The order of the words** of an attempt is the insertion order (`litOut`); `budgetSampleOut`
  uses `Finset.equivFin`.  The two agree in law jointly with the tape
  (`IsEnumAttempt.map_prod_eq`), not on every tape; hence `stoppedSampleLaw_map` is an equality
  of laws, and the bound on the number of queries is an almost sure statement derived from it.
  The comparison with `budgetedFirst`/`budgetedQueries` *for the insertion order* is
  deterministic (`sampStepTape_eq`, `sampAbsFold_spec`).
* **The counter runs of Part 2** stop at the granularity of `BudgetStop.lean`: before a *round*
  that would exceed the budget `b`, the queries counted being those of the rounds completed
  (`stopQueries`).  They are `κ` independent runs (a product measure), not a sequential chain;
  their generation runs use tapes (`Galg`), see `FreshPipeline.lean` for fresh coins.  A
  refinement of the counter to single queries is not part of this file.
* **Hypotheses added in Parts 2 and 3**: `0 ≤ b` (as in `preWeightLaw_eq_stopped`) and positive
  caps `∀ W, 0 < M W` (for the explicit parameters this follows from `hco`, resp. from
  `finalAut_Mhat_pos`).  The bound on the number of queries is derived from the law equality of
  Part 1, so it is stated under `hn`, `hp` and the positivity of the caps as well.
* In `StopOutcome` the number of queries is a natural number; the bounds are stated in `ℝ`
  because the budget `b` of the counter is a real number.
* The generic lemmas `iterBind_map_eq_map_pi` and `pi_succ_map_bind_cons` are stated for a
  finite space of draws with measurable singletons (here `A.Tape n × Fin M`).

There is no `sorry` and no axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable section

namespace CountingToSampling

/-! ## The state of a sampling phase that may stop -/

/-- **The state of the sampling phase**: `run t`, the sampler is still running and has asked `t`
membership queries so far; `done o t`, the sampler has stopped with the result `o` (`some w`: a
word was returned; `none = ⊥`: the global budget is exhausted) after `t` queries. -/
inductive SampState (T : Type*) : Type _
  | run (total : ℕ) : SampState T
  | done (out : Option T) (total : ℕ) : SampState T

namespace SampState

variable {T : Type*}

/-- The discrete σ-algebra. -/
instance instMeasurableSpace : MeasurableSpace (SampState T) := ⊤

instance instDiscreteMeasurableSpace : DiscreteMeasurableSpace (SampState T) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- The result so far: the word returned, or `none = ⊥`. -/
def out : SampState T → Option T
  | run _ => none
  | done o _ => o

/-- The total number of membership queries asked so far. -/
def total : SampState T → ℕ
  | run t => t
  | done _ t => t

@[simp] lemma out_run (t : ℕ) : (run t : SampState T).out = none := rfl
@[simp] lemma out_done (o : Option T) (t : ℕ) : (done o t).out = o := rfl
@[simp] lemma total_run (t : ℕ) : (run t : SampState T).total = t := rfl
@[simp] lemma total_done (o : Option T) (t : ℕ) : (done o t).total = t := rfl

end SampState

section Update

variable {T : Type*}

/-- The state of the sampler after an attempt that was not cut by the global budget, when `t`
queries have been asked in total: stopped with the word of the attempt, or still running. -/
def sampAfter (t : ℕ) : Option T → SampState T
  | some w => SampState.done (some w) t
  | none => SampState.run t

/-- **The update of the sampling phase after one attempt.**  The attempt was started when `t`
queries had been asked, with the cap `c = |T|·M` and the global budget `B`, hence with the query
budget `min c (B - t)`; it ended with the flag `ab` ("aborted"), after `cnt` queries, with the
output `y`.

* If it aborted and `B - t < c`, it was cut by the global budget: the sampler stops with `⊥`.
* Otherwise, if it returned a word, the sampler stops and returns it.
* Otherwise (the attempt was cut by its own cap, or it finished and failed) the sampler goes on.

In all cases the `cnt` queries of the attempt are added to the total. -/
def sampUpdate (c B t : ℕ) (ab : Bool) (cnt : ℕ) (y : Option T) : SampState T :=
  if ab = true ∧ B - t < c then SampState.done none (t + cnt) else sampAfter (t + cnt) y

lemma sampUpdate_cut {c B t : ℕ} {ab : Bool} (h : ab = true ∧ B - t < c) (cnt : ℕ)
    (y : Option T) : sampUpdate c B t ab cnt y = SampState.done none (t + cnt) := by
  unfold sampUpdate
  rw [ite_eq_left h]

lemma sampUpdate_of_not_cut {c B t : ℕ} {ab : Bool} (h : ¬ (ab = true ∧ B - t < c)) (cnt : ℕ)
    (y : Option T) : sampUpdate c B t ab cnt y = sampAfter (t + cnt) y := by
  unfold sampUpdate
  rw [ite_eq_right h]

lemma sampUpdate_some {c B t : ℕ} {ab : Bool} (h : ¬ (ab = true ∧ B - t < c)) (cnt : ℕ)
    (w : T) : sampUpdate c B t ab cnt (some w) = SampState.done (some w) (t + cnt) :=
  sampUpdate_of_not_cut h cnt (some w)

lemma sampUpdate_none {c B t : ℕ} {ab : Bool} (h : ¬ (ab = true ∧ B - t < c)) (cnt : ℕ) :
    sampUpdate c B t ab cnt (none : Option T) = SampState.run (t + cnt) :=
  sampUpdate_of_not_cut h cnt none

/-- **One attempt of the stopped sampling phase, abstractly.**  The attempt is described by the
pair `y = (g, o)`: `g` is the number of queries that its complete generation run asks and `o` the
output of the attempt with the cap `c` (so `o = none` if `c < g`).  Run with the query budget
`min c (B - t)`, it aborts iff the budget is smaller than `g`, it asks `min g (budget)` queries,
and its output is `o` if it does not abort. -/
def sampAbsStep (c B : ℕ) : SampState T → ℕ × Option T → SampState T
  | SampState.run t, y =>
      sampUpdate c B t (decide (min c (B - t) < y.1)) (min y.1 (min c (B - t)))
        (if min c (B - t) < y.1 then none else y.2)
  | SampState.done o t, _ => SampState.done o t

/-- **Cut by the global budget.**  If the remaining global budget `B - t` is smaller than the
cap and smaller than the number of queries the attempt needs, the sampler stops with `⊥`, and
it has asked exactly `B` queries. -/
lemma sampAbsStep_cut {c B t : ℕ} (ht : t ≤ B) {y : ℕ × Option T} (h1 : B - t < c)
    (h2 : B - t < y.1) : sampAbsStep c B (SampState.run t) y = SampState.done none B := by
  have hA : decide (min c (B - t) < y.1) = true ∧ B - t < c := ⟨decide_eq_true (by omega), h1⟩
  show sampUpdate c B t (decide (min c (B - t) < y.1)) (min y.1 (min c (B - t)))
    (if min c (B - t) < y.1 then none else y.2) = SampState.done none B
  rw [sampUpdate_cut hA]
  congr 1
  omega

/-- **Cut by the cap of the attempt.**  If the cap `c` is at most the remaining global budget
(equality included) and the attempt needs more than `c` queries, the attempt asks `c` queries
and fails, and the sampler goes on. -/
lemma sampAbsStep_cap {c B t : ℕ} {y : ℕ × Option T} (h1 : c ≤ B - t) (h2 : c < y.1) :
    sampAbsStep c B (SampState.run t) y = SampState.run (t + c) := by
  have hA : ¬ (decide (min c (B - t) < y.1) = true ∧ B - t < c) := fun h => by omega
  have hlt : min c (B - t) < y.1 := by omega
  have hmin : min y.1 (min c (B - t)) = c := by omega
  show sampUpdate c B t (decide (min c (B - t) < y.1)) (min y.1 (min c (B - t)))
    (if min c (B - t) < y.1 then none else y.2) = SampState.run (t + c)
  rw [ite_eq_left hlt, sampUpdate_none hA, hmin]

/-- **An attempt that fits its budget is not cut**, also when it needs exactly the budget: if
the attempt needs at most `c` and at most `B - t` queries, it asks them all, and the sampler
stops with its word or goes on after its failure. -/
lemma sampAbsStep_fit {c B t : ℕ} {y : ℕ × Option T} (h1 : y.1 ≤ c) (h2 : y.1 ≤ B - t) :
    sampAbsStep c B (SampState.run t) y = sampAfter (t + y.1) y.2 := by
  have hnlt : ¬ min c (B - t) < y.1 := by omega
  have hA : ¬ (decide (min c (B - t) < y.1) = true ∧ B - t < c) :=
    fun h => hnlt (of_decide_eq_true h.1)
  have hmin : min y.1 (min c (B - t)) = y.1 := by omega
  show sampUpdate c B t (decide (min c (B - t) < y.1)) (min y.1 (min c (B - t)))
    (if min c (B - t) < y.1 then none else y.2) = sampAfter (t + y.1) y.2
  rw [ite_eq_right hnlt, hmin, sampUpdate_of_not_cut hA]

end Update

/-! ## Folding a step function over finitely many draws -/

section Fold

variable {S X X' : Type*}

/-- The state after the steps `step · (x 0)`, `step · (x 1)`, … from the state `s`. -/
def foldFin (step : S → X → S) : {R : ℕ} → S → (Fin R → X) → S
  | 0, s, _ => s
  | _ + 1, s, x => foldFin step (step s (x 0)) fun i => x i.succ

lemma foldFin_zero (step : S → X → S) (s : S) (x : Fin 0 → X) : foldFin step s x = s := rfl

lemma foldFin_succ (step : S → X → S) {R : ℕ} (s : S) (x : Fin (R + 1) → X) :
    foldFin step s x = foldFin step (step s (x 0)) fun i => x i.succ := rfl

/-- Folding over the images of the draws. -/
lemma foldFin_comp (step : S → X → S) (step' : S → X' → S) (g : X' → X)
    (h : ∀ s p, step s (g p) = step' s p) :
    ∀ {R : ℕ} (s : S) (x : Fin R → X'), foldFin step s (fun k => g (x k)) = foldFin step' s x
  | 0, _, _ => rfl
  | R + 1, s, x => by
    rw [foldFin_succ, foldFin_succ, h]
    exact foldFin_comp step step' g h _ fun i => x i.succ

end Fold

/-! ## `budgetedFirst` and `budgetedQueries`, one attempt at a time -/

section BudgetRec

variable {T T' : Type*} {R : ℕ}

lemma sum_Iic_zero_fin (c : Fin (R + 1) → ℕ) :
    ∑ j ∈ Finset.Iic (0 : Fin (R + 1)), c j = c 0 := by
  have h : Finset.Iic (0 : Fin (R + 1)) = {0} := by
    ext j
    rw [Finset.mem_Iic, Finset.mem_singleton, Fin.le_zero_iff]
  rw [h, Finset.sum_singleton]

lemma sum_Iic_succ_fin (c : Fin (R + 1) → ℕ) (k : Fin R) :
    ∑ j ∈ Finset.Iic k.succ, c j = c 0 + ∑ j ∈ Finset.Iic k, c j.succ := by
  have h1 : ∀ (m : ℕ) (f : Fin m → ℕ) (i : Fin m),
      ∑ j ∈ Finset.Iic i, f j = ∑ j, if j ≤ i then f j else 0 := by
    intro m f i
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j
    rw [Finset.mem_Iic, Finset.mem_filter]
    exact ⟨fun h => ⟨Finset.mem_univ _, h⟩, fun h => h.2⟩
  have h0 : (0 : Fin (R + 1)) ≤ k.succ := Fin.zero_le _
  rw [h1, h1, Fin.sum_univ_succ, ite_eq_left h0]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ≤ k
  · have hj' : j.succ ≤ k.succ := Fin.succ_le_succ_iff.2 hj
    rw [ite_eq_left hj, ite_eq_left hj']
  · have hj' : ¬ j.succ ≤ k.succ := fun h => hj (Fin.succ_le_succ_iff.1 h)
    rw [ite_eq_right hj, ite_eq_right hj']

/-- If the first attempt alone exceeds the budget, the budgeted sequence returns `⊥`. -/
lemma budgetedFirst_head_lt {B : ℕ} (o : Fin (R + 1) → Option T) (c : Fin (R + 1) → ℕ)
    (h : B < c 0) : budgetedFirst B o c = none := by
  unfold budgetedFirst
  rw [firstSome_eq_none_iff]
  intro k
  have h0 : c 0 ≤ ∑ j ∈ Finset.Iic k, c j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_Iic.2 (Fin.zero_le k))
  have hk : ¬ ∑ j ∈ Finset.Iic k, c j ≤ B := by omega
  show (if ∑ j ∈ Finset.Iic k, c j ≤ B then o k else none) = none
  rw [ite_eq_right hk]

/-- If the first attempt succeeds within the budget, its output is returned. -/
lemma budgetedFirst_head_some {B : ℕ} (o : Fin (R + 1) → Option T) (c : Fin (R + 1) → ℕ)
    {w : T} (ho : o 0 = some w) (h : c 0 ≤ B) : budgetedFirst B o c = some w := by
  rw [budgetedFirst_eq_some_iff]
  refine ⟨0, ho, fun j hj => absurd hj (Fin.not_lt_zero j), ?_⟩
  rw [sum_Iic_zero_fin]
  exact h

/-- If the first attempt fails within the budget, the budgeted sequence continues with the
other attempts and the remaining budget. -/
lemma budgetedFirst_head_none {B : ℕ} (o : Fin (R + 1) → Option T) (c : Fin (R + 1) → ℕ)
    (ho : o 0 = none) (h : c 0 ≤ B) :
    budgetedFirst B o c = budgetedFirst (B - c 0) (fun i => o i.succ) fun i => c i.succ := by
  unfold budgetedFirst
  have h0 : (fun k => if ∑ j ∈ Finset.Iic k, c j ≤ B then o k else none) 0 = none := by
    show (if ∑ j ∈ Finset.Iic (0 : Fin (R + 1)), c j ≤ B then o 0 else none) = none
    rw [ho, ite_self]
  rw [firstSome_succ_of_none _ h0]
  refine congrArg firstSome (funext fun k => ?_)
  show (if ∑ j ∈ Finset.Iic k.succ, c j ≤ B then o k.succ else none)
    = if ∑ j ∈ Finset.Iic k, c j.succ ≤ B - c 0 then o k.succ else none
  rw [sum_Iic_succ_fin]
  by_cases hk : ∑ j ∈ Finset.Iic k, c j.succ ≤ B - c 0
  · have hk' : c 0 + ∑ j ∈ Finset.Iic k, c j.succ ≤ B := by omega
    rw [ite_eq_left hk, ite_eq_left hk']
  · have hk' : ¬ c 0 + ∑ j ∈ Finset.Iic k, c j.succ ≤ B := by omega
    rw [ite_eq_right hk, ite_eq_right hk']

lemma mem_ranAttempts (o : Fin R → Option T) (k : Fin R) :
    k ∈ ranAttempts o ↔ ∀ j, j < k → o j = none := by
  classical
  rw [ranAttempts, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

lemma zero_mem_ranAttempts (o : Fin (R + 1) → Option T) : (0 : Fin (R + 1)) ∈ ranAttempts o :=
  (mem_ranAttempts o 0).2 fun j hj => absurd hj (Fin.not_lt_zero j)

/-- If the first attempt alone exceeds the budget, the budget is exhausted. -/
lemma budgetedQueries_head_lt {B : ℕ} (o : Fin (R + 1) → Option T) (c : Fin (R + 1) → ℕ)
    (h : B < c 0) : budgetedQueries B o c = B := by
  unfold budgetedQueries
  have h0 : c 0 ≤ ∑ k ∈ ranAttempts o, c k :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (zero_mem_ranAttempts o)
  exact min_eq_right (by omega)

/-- If the first attempt succeeds, it is the only attempt that is run. -/
lemma budgetedQueries_head_some {B : ℕ} (o : Fin (R + 1) → Option T) (c : Fin (R + 1) → ℕ)
    {w : T} (ho : o 0 = some w) : budgetedQueries B o c = min (c 0) B := by
  have hran : ranAttempts o = {0} := by
    ext k
    rw [mem_ranAttempts, Finset.mem_singleton]
    constructor
    · intro hk
      by_contra hk0
      have h0 := hk 0 (Fin.pos_iff_ne_zero.2 hk0)
      rw [ho] at h0
      exact Option.some_ne_none w h0
    · intro hk j hj
      rw [hk] at hj
      exact absurd hj (Fin.not_lt_zero j)
  unfold budgetedQueries
  rw [hran, Finset.sum_singleton]

/-- If the first attempt fails within the budget, its queries are added to those of the
budgeted sequence of the other attempts with the remaining budget. -/
lemma budgetedQueries_head_none {B : ℕ} (o : Fin (R + 1) → Option T) (c : Fin (R + 1) → ℕ)
    (ho : o 0 = none) (h : c 0 ≤ B) :
    budgetedQueries B o c
      = c 0 + budgetedQueries (B - c 0) (fun i => o i.succ) fun i => c i.succ := by
  classical
  have hran : ranAttempts o
      = insert 0 ((ranAttempts fun i => o i.succ).image Fin.succ) := by
    ext k
    rw [Finset.mem_insert, Finset.mem_image, mem_ranAttempts]
    constructor
    · intro hk
      rcases Fin.eq_zero_or_eq_succ k with hk0 | ⟨i, hi⟩
      · exact Or.inl hk0
      · refine Or.inr ⟨i, (mem_ranAttempts _ i).2 fun j hj => ?_, hi.symm⟩
        exact hk j.succ (by rw [hi]; exact Fin.succ_lt_succ_iff.2 hj)
    · rintro (hk0 | ⟨i, hi, hik⟩)
      · intro j hj
        rw [hk0] at hj
        exact absurd hj (Fin.not_lt_zero j)
      · intro j hj
        rcases Fin.eq_zero_or_eq_succ j with hj0 | ⟨l, hl⟩
        · rw [hj0]
          exact ho
        · rw [hl]
          refine (mem_ranAttempts _ i).1 hi l ?_
          rw [hl, ← hik] at hj
          exact Fin.succ_lt_succ_iff.1 hj
  have hnot : (0 : Fin (R + 1)) ∉ (ranAttempts fun i => o i.succ).image Fin.succ := by
    intro h0
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h0
    exact Fin.succ_ne_zero i hi
  have hsum : ∑ k ∈ ranAttempts o, c k
      = c 0 + ∑ k ∈ ranAttempts fun i => o i.succ, c k.succ := by
    rw [hran, Finset.sum_insert hnot,
      Finset.sum_image fun x _ y _ hxy => Fin.succ_injective R hxy]
  unfold budgetedQueries
  rw [hsum]
  show min (c 0 + ∑ k ∈ ranAttempts fun i => o i.succ, c k.succ) B
    = c 0 + min (∑ k ∈ ranAttempts fun i => o i.succ, c k.succ) (B - c 0)
  omega

/-- The attempts that are run do not change when the outputs are renamed. -/
lemma ranAttempts_map (g : T → T') (o : Fin R → Option T) :
    ranAttempts (fun k => Option.map g (o k)) = ranAttempts o := by
  ext k
  rw [mem_ranAttempts, mem_ranAttempts]
  exact forall₂_congr fun j _ => Option.map_eq_none_iff

/-- `budgetedQueries` does not change when the outputs are renamed. -/
lemma budgetedQueries_map (g : T → T') (B : ℕ) (o : Fin R → Option T) (c : Fin R → ℕ) :
    budgetedQueries B (fun k => Option.map g (o k)) c = budgetedQueries B o c := by
  unfold budgetedQueries
  rw [ranAttempts_map]

end BudgetRec

/-! ## The abstract stopped sequence is the budgeted sequence -/

section AbsFold

variable {T : Type*}

/-- A stopped sampler stays stopped. -/
lemma sampAbsFold_done (c B : ℕ) (o : Option T) (t : ℕ) :
    ∀ {R : ℕ} (y : Fin R → ℕ × Option T),
      foldFin (sampAbsStep c B) (SampState.done o t) y = SampState.done o t
  | 0, _ => rfl
  | _ + 1, y => sampAbsFold_done c B o t fun i => y i.succ

/-- **The stopped sequence of attempts computes `budgetedFirst` and `budgetedQueries`.**  Let
attempt `k` be described by `y k = (g, o)` (`g` queries for the complete run, output `o` with
the cap `c`, `o = none` if `c < g`).  Started with `t ≤ B` queries already asked, the stopped
sequence ends with the output `budgetedFirst (B - t)` and the total `t + budgetedQueries (B - t)`
of the outputs `o` and of the costs `min g c`. -/
theorem sampAbsFold_spec (c B : ℕ) :
    ∀ {R : ℕ} (y : Fin R → ℕ × Option T), (∀ k, c < (y k).1 → (y k).2 = none) →
      ∀ t, t ≤ B →
        (foldFin (sampAbsStep c B) (SampState.run t) y).out
            = budgetedFirst (B - t) (fun k => (y k).2) (fun k => min (y k).1 c) ∧
          (foldFin (sampAbsStep c B) (SampState.run t) y).total
            = t + budgetedQueries (B - t) (fun k => (y k).2) (fun k => min (y k).1 c)
  | 0, y, _, t, _ => by
    refine ⟨rfl, ?_⟩
    show t = t + budgetedQueries (B - t) (fun k => (y k).2) (fun k => min (y k).1 c)
    unfold budgetedQueries
    rw [Finset.eq_empty_of_isEmpty (ranAttempts fun k => (y k).2), Finset.sum_empty,
      Nat.zero_min, Nat.add_zero]
  | R + 1, y, hy, t, ht => by
    have ih := sampAbsFold_spec c B (fun i => y i.succ) (fun k => hy k.succ)
    have hfold : foldFin (sampAbsStep c B) (SampState.run t) y
        = foldFin (sampAbsStep c B) (sampAbsStep c B (SampState.run t) (y 0))
            (fun i => y i.succ) := rfl
    have hstep : sampAbsStep c B (SampState.run t) (y 0)
        = sampUpdate c B t (decide (min c (B - t) < (y 0).1)) (min (y 0).1 (min c (B - t)))
            (if min c (B - t) < (y 0).1 then none else (y 0).2) := rfl
    rw [hfold, hstep]
    by_cases hA : min c (B - t) < (y 0).1 ∧ B - t < c
    · -- the attempt is cut by the global budget
      have hA' : decide (min c (B - t) < (y 0).1) = true ∧ B - t < c :=
        ⟨decide_eq_true hA.1, hA.2⟩
      have hlt : B - t < min (y 0).1 c := by omega
      rw [sampUpdate_cut hA', sampAbsFold_done,
        budgetedFirst_head_lt (fun k => (y k).2) (fun k => min (y k).1 c) hlt,
        budgetedQueries_head_lt (fun k => (y k).2) (fun k => min (y k).1 c) hlt]
      refine ⟨rfl, ?_⟩
      show t + min (y 0).1 (min c (B - t)) = t + (B - t)
      omega
    · have hA' : ¬ (decide (min c (B - t) < (y 0).1) = true ∧ B - t < c) :=
        fun h => hA ⟨of_decide_eq_true h.1, h.2⟩
      have hcnt : min (y 0).1 (min c (B - t)) = min (y 0).1 c := by omega
      have hle : min (y 0).1 c ≤ B - t := by omega
      rw [hcnt]
      cases ho : (if min c (B - t) < (y 0).1 then none else (y 0).2) with
      | some w =>
        -- the attempt returns a word
        have hnlt : ¬ min c (B - t) < (y 0).1 := by
          intro hlt
          rw [ite_eq_left hlt] at ho
          exact Option.some_ne_none w ho.symm
        rw [ite_eq_right hnlt] at ho
        rw [sampUpdate_some hA', sampAbsFold_done,
          budgetedFirst_head_some (fun k => (y k).2) (fun k => min (y k).1 c) ho hle,
          budgetedQueries_head_some (fun k => (y k).2) (fun k => min (y k).1 c) ho]
        refine ⟨rfl, ?_⟩
        show t + min (y 0).1 c = t + min (min (y 0).1 c) (B - t)
        omega
      | none =>
        -- the attempt fails (cut by its own cap, or finished without a word)
        have ho' : (y 0).2 = none := by
          by_cases hlt : min c (B - t) < (y 0).1
          · exact hy 0 (by omega)
          · rwa [ite_eq_right hlt] at ho
        obtain ⟨ih1, ih2⟩ := ih (t + min (y 0).1 c) (by omega)
        rw [sampUpdate_none hA', ih1, ih2,
          budgetedFirst_head_none (fun k => (y k).2) (fun k => min (y k).1 c) ho' hle,
          budgetedQueries_head_none (fun k => (y k).2) (fun k => min (y k).1 c) ho' hle,
          Nat.sub_add_eq]
        exact ⟨rfl, Nat.add_assoc _ _ _⟩

end AbsFold

/-! ## Chains of independent draws -/

section Chain

variable {S X Y Z : Type*}

/-- A function of a pair of independent draws: draw the first, then the second. -/
lemma prod_map_eq_bind_map [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) (ν : Measure Y) [SFinite ν] {g : X × Y → Z} (hg : Measurable g) :
    (μ.prod ν).map g = μ.bind fun a => ν.map fun y => g (a, y) := by
  rw [Measure.prod_eq_of_sfinite,
    Measure.map_bind Measurable.map_prodMk_left.aemeasurable hg.aemeasurable]
  refine congrArg (Measure.bind μ) (funext fun a => ?_)
  exact Measure.map_map hg measurable_prodMk_left

/-- A function of `m + 1` independent draws: draw the coordinate `0` first, then the others. -/
lemma pi_succ_map_bind_cons [MeasurableSpace X] [MeasurableSpace Z] (μ : Measure X)
    [IsProbabilityMeasure μ] (m : ℕ) {g : (Fin (m + 1) → X) → Z} (hg : Measurable g) :
    (Measure.pi fun _ : Fin (m + 1) => μ).map g
      = μ.bind fun x => (Measure.pi fun _ : Fin m => μ).map fun v => g (Fin.cons x v) := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) 0
  have he : (Measure.pi fun _ : Fin (m + 1) => μ)
      = (μ.prod (Measure.pi fun _ : Fin m => μ)).map
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => X) 0).symm := by
    have h2 := hmp.symm.map_eq
    exact h2.symm
  rw [he, Measure.map_map hg (MeasurableEquiv.measurable _),
    prod_map_eq_bind_map _ _ (hg.comp (MeasurableEquiv.measurable _))]
  refine congrArg (Measure.bind μ) (funext fun x => ?_)
  refine congrArg (fun f => Measure.map f _) (funext fun v => ?_)
  exact congrArg g (Fin.insertNth_zero' x v)

variable [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- **A chain of `r` steps of the kernel `K`** from the state `s`: the law of the final state.
With `r + 1` steps to go, one step is made from `s` and the chain goes on from the new state
with `r` steps to go. -/
def iterBind (K : S → Measure S) : ℕ → S → Measure S
  | 0, s => Measure.dirac s
  | r + 1, s => (K s).bind (iterBind K r)

omit [DiscreteMeasurableSpace S] in
lemma iterBind_zero (K : S → Measure S) (s : S) : iterBind K 0 s = Measure.dirac s := rfl

omit [DiscreteMeasurableSpace S] in
lemma iterBind_succ (K : S → Measure S) (r : ℕ) (s : S) :
    iterBind K (r + 1) s = (K s).bind (iterBind K r) := rfl

/-- **A chain whose steps are functions of independent draws** is a function of the product
measure: if every step from `s` draws `x` from `P` and moves to `step s x`, the state after `R`
steps has the law of `foldFin step s` under `R` independent draws. -/
theorem iterBind_map_eq_map_pi [MeasurableSpace X] [Finite X] [MeasurableSingletonClass X]
    (P : Measure X) [IsProbabilityMeasure P] (step : S → X → S) :
    ∀ (R : ℕ) (s : S), iterBind (fun s => P.map (step s)) R s
      = (Measure.pi fun _ : Fin R => P).map (foldFin step s)
  | 0, s => by
    have h : foldFin step (R := 0) s = fun _ => s := funext fun _ => rfl
    rw [iterBind_zero, h, Measure.map_const, measure_univ, one_smul]
  | R + 1, s => by
    have hstep : Measurable (step s) := measurable_of_finite _
    have hfold : Measurable (foldFin step (R := R + 1) s) := measurable_of_finite _
    rw [iterBind_succ, Measure.bind_map hstep.aemeasurable Measurable.of_discrete.aemeasurable,
      pi_succ_map_bind_cons P R hfold]
    refine congrArg (Measure.bind P) (funext fun a => ?_)
    rw [iterBind_map_eq_map_pi P step R (step s a)]
    refine congrArg (fun f => Measure.map f _) (funext fun v => ?_)
    rw [foldFin_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]

end Chain

/-! ## The stopped chain is carried by a countable set -/

section StoppedSupport

variable {S : Type*}

/-- The states that a step of the stopped chain can reach from `t`, when the step of the chain
from `s` is carried by `C s`. -/
def stopSupp (cost : S → ℕ) (b : ℝ) (C : S → Set S) : Halting S → Set (Halting S)
  | Halting.run s => haltStep cost b s '' C s
  | Halting.halt q => {Halting.halt q}

lemma stopSupp_countable (cost : S → ℕ) (b : ℝ) {C : S → Set S} (hC : ∀ s, (C s).Countable)
    (t : Halting S) : (stopSupp cost b C t).Countable := by
  cases t with
  | run s => exact (hC s).image _
  | halt q => exact Set.countable_singleton _

variable [MeasurableSpace S] [DiscreteMeasurableSpace S]

lemma stopKernel_stopSupp_compl (cost : S → ℕ) (b : ℝ) {K : S → Measure S} {C : S → Set S}
    (hC0 : ∀ s, K s (C s)ᶜ = 0) (t : Halting S) :
    stopKernel cost b K t (stopSupp cost b C t)ᶜ = 0 := by
  cases t with
  | run s =>
    show (K s).map (haltStep cost b s) (haltStep cost b s '' C s)ᶜ = 0
    rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    refine measure_mono_null ?_ (hC0 s)
    intro x hx hxC
    exact hx ⟨x, hxC, rfl⟩
  | halt q =>
    have hmem : (Halting.halt q : Halting S) ∉ ({Halting.halt q} : Set (Halting S))ᶜ :=
      fun h => h (Set.mem_singleton _)
    show Measure.dirac (Halting.halt q) ({Halting.halt q} : Set (Halting S))ᶜ = 0
    rw [Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_of_notMem hmem]

/-- **A stopped chain whose steps are carried by countable sets is carried by a countable
set.** -/
theorem stoppedChainLaw_countableSupport (s₀ : S) (K : ℕ → S → Measure S)
    (hK : ∀ i s, CountableSupport (K i s)) (cost : S → ℕ) (b : ℝ) (n : ℕ) :
    CountableSupport (stoppedChainLaw s₀ K cost b n) := by
  induction n with
  | zero =>
    have hmem : (Halting.run s₀ : Halting S) ∉ ({Halting.run s₀} : Set (Halting S))ᶜ :=
      fun h => h (Set.mem_singleton _)
    refine ⟨{Halting.run s₀}, Set.countable_singleton _, ?_⟩
    rw [stoppedChainLaw_zero, Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Set.indicator_of_notMem hmem]
  | succ i ih =>
    obtain ⟨T, hT, hT0⟩ := ih
    choose C hC hC0 using hK i
    refine ⟨⋃ t ∈ T, stopSupp cost b C t,
      hT.biUnion fun t _ => stopSupp_countable cost b hC t, ?_⟩
    rw [stoppedChainLaw_succ,
      Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
      lintegral_eq_zero_iff Measurable.of_discrete]
    refine Filter.eventuallyEq_of_mem (mem_ae_iff.2 hT0) fun t ht => ?_
    show stopKernel cost b (K i) t (⋃ t ∈ T, stopSupp cost b C t)ᶜ = 0
    refine measure_mono_null ?_ (stopKernel_stopSupp_compl cost b hC0 t)
    intro x hx hxD
    exact hx (Set.mem_biUnion ht hxD)

end StoppedSupport

namespace LNFA

variable {α Q : Type*} [Finite α] [Finite Q] {A : LNFA α Q} {I : Indep α} {n : ℕ}
  {pairs : List (A.Trans × WordsLE α n)}

/-! ## Part 1: the sampling phase that stops -/

omit [Finite α] [Finite Q] in
/-- **A larger budget does not change a run that is not aborted.**  If the literal generation
with the query budget `b` has not aborted after the pairs `L`, the generation with a budget
`b' ≥ b` is in the same state (sample sets, counter and insertion list). -/
theorem litRun_eq_of_not_aborted {b b' : ℕ} (hbb : b ≤ b') (qF : Q) (ω : A.Tape n)
    (L : List (A.Trans × WordsLE α n)) (ha : (A.litRun I b qF ω L).aborted = false) :
    A.litRun I b' qF ω L = A.litRun I b qF ω L := by
  classical
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton L x ih =>
    have ha0 : (A.litRun I b qF ω L).aborted = false := by
      cases h : (A.litRun I b qF ω L).aborted with
      | false => rfl
      | true =>
        rw [litRun_concat, litStep_of_aborted h, h] at ha
        exact absurd ha (by decide)
    have hx : ¬ (x.2.1 ∈ (A.litRun I b qF ω L).fam x.1.src ∧ b ≤ (A.litRun I b qF ω L).cnt) := by
      intro hx
      rw [litRun_concat, litStep_of_abort ha0 hx] at ha
      exact absurd (show true = false from ha) (by decide)
    have hx' : ¬ (x.2.1 ∈ (A.litRun I b qF ω L).fam x.1.src
        ∧ b' ≤ (A.litRun I b qF ω L).cnt) := fun h => hx ⟨h.1, hbb.trans h.2⟩
    have hneed : A.litNeed I b' (A.litRun I b qF ω L) x
        ↔ A.litNeed I b (A.litRun I b qF ω L) x := by
      unfold litNeed
      exact ⟨fun h => ⟨h.1, hx, h.2.2⟩, fun h => ⟨h.1, hx', h.2.2⟩⟩
    have hcoin : (if A.litNeed I b' (A.litRun I b qF ω L) x then ω x else false)
        = (if A.litNeed I b (A.litRun I b qF ω L) x then ω x else false) := by
      by_cases hnd : A.litNeed I b (A.litRun I b qF ω L) x
      · rw [ite_eq_left hnd, ite_eq_left (hneed.2 hnd)]
      · rw [ite_eq_right hnd, ite_eq_right (fun h => hnd (hneed.1 h))]
    rw [litRun_concat b' qF ω L x, litRun_concat b qF ω L x, ih ha0, hcoin,
      litStep_of_step ha0 hx', litStep_of_step ha0 hx]

/-- **One attempt of the stopped sampling phase on a pair (tape, index).**  From `run t` the
literal generation is run on the tape with the query budget `min (|T|·M) (B - t)`, steps 2–9 of
Algorithm 2 are applied with the index, and the state is updated by `sampUpdate`.  From a
stopped state nothing happens. -/
def sampStepTape (I : Indep α) (qF : Q) (M : ℕ) (pairs : List (A.Trans × WordsLE α n)) (B : ℕ) :
    SampState (List α) → A.Tape n × Fin M → SampState (List α)
  | SampState.run t, p =>
      sampUpdate (Fintype.card A.Trans * M) B t
        (A.litRun I (min (Fintype.card A.Trans * M) (B - t)) qF p.1 pairs).aborted
        (A.litRun I (min (Fintype.card A.Trans * M) (B - t)) qF p.1 pairs).cnt
        (litOut qF M (A.litRun I (min (Fintype.card A.Trans * M) (B - t)) qF p.1 pairs) p.2)
  | SampState.done o t, _ => SampState.done o t

/-- **The attempt on a tape is the abstract attempt** of the pair (number of queries of the
complete generation, output of the literal attempt with the cap `|T|·M`): the run with the
budget `b = min (|T|·M) (B - t)` aborts iff `b < genQueries`, asks `min genQueries b` queries,
and if it does not abort it is the run with the budget `|T|·M`. -/
theorem sampStepTape_eq (hn : ∀ q, A.level q ≤ n) (hp : A.LevelOrdered pairs) (qF : Q)
    (M B : ℕ) (st : SampState (List α)) (p : A.Tape n × Fin M) :
    sampStepTape I qF M pairs B st p
      = sampAbsStep (Fintype.card A.Trans * M) B st
          (A.genQueries I p.1 n, litOutTape I qF M pairs p.1 p.2) := by
  cases st with
  | done o t => rfl
  | run t =>
    have hab := litRun_aborted_iff (I := I) hn hp (min (Fintype.card A.Trans * M) (B - t)) qF p.1
    have hcnt := litRun_cnt (I := I) hn hp (min (Fintype.card A.Trans * M) (B - t)) qF p.1
    show sampUpdate (Fintype.card A.Trans * M) B t
        (A.litRun I (min (Fintype.card A.Trans * M) (B - t)) qF p.1 pairs).aborted
        (A.litRun I (min (Fintype.card A.Trans * M) (B - t)) qF p.1 pairs).cnt
        (litOut qF M (A.litRun I (min (Fintype.card A.Trans * M) (B - t)) qF p.1 pairs) p.2)
      = sampUpdate (Fintype.card A.Trans * M) B t
          (decide (min (Fintype.card A.Trans * M) (B - t) < A.genQueries I p.1 n))
          (min (A.genQueries I p.1 n) (min (Fintype.card A.Trans * M) (B - t)))
          (if min (Fintype.card A.Trans * M) (B - t) < A.genQueries I p.1 n then none
            else litOutTape I qF M pairs p.1 p.2)
    rw [hcnt]
    by_cases hlt : min (Fintype.card A.Trans * M) (B - t) < A.genQueries I p.1 n
    · have ha : (A.litRun I (min (Fintype.card A.Trans * M) (B - t)) qF p.1 pairs).aborted
          = true := hab.2 hlt
      have hout : litOut qF M
          (A.litRun I (min (Fintype.card A.Trans * M) (B - t)) qF p.1 pairs) p.2 = none := by
        unfold litOut
        refine ite_eq_right fun h => ?_
        rw [ha] at h
        exact absurd h.1 (by decide)
      rw [ha, hout, ite_eq_left hlt, decide_eq_true hlt]
    · have ha : (A.litRun I (min (Fintype.card A.Trans * M) (B - t)) qF p.1 pairs).aborted
          = false := by
        cases h : (A.litRun I (min (Fintype.card A.Trans * M) (B - t)) qF p.1 pairs).aborted with
        | false => rfl
        | true => exact absurd (hab.1 h) hlt
      have hrun := litRun_eq_of_not_aborted (I := I)
        (min_le_left (Fintype.card A.Trans * M) (B - t)) qF p.1 pairs ha
      have hout : litOut qF M
          (A.litRun I (min (Fintype.card A.Trans * M) (B - t)) qF p.1 pairs) p.2
          = litOutTape I qF M pairs p.1 p.2 := by
        unfold litOutTape
        rw [hrun]
      rw [ha, hout, ite_eq_right hlt, decide_eq_false hlt]

/-- **Cut by the global budget, on a tape.**  If the remaining global budget is smaller than
`|T|·M` and smaller than the number of queries of the complete generation on the tape, the
sampler stops with `⊥` after exactly `B` queries. -/
theorem sampStepTape_cut (hn : ∀ q, A.level q ≤ n) (hp : A.LevelOrdered pairs) (qF : Q) (M : ℕ)
    {B t : ℕ} (ht : t ≤ B) (p : A.Tape n × Fin M) (h1 : B - t < Fintype.card A.Trans * M)
    (h2 : B - t < A.genQueries I p.1 n) :
    sampStepTape I qF M pairs B (SampState.run t) p = SampState.done none B := by
  rw [sampStepTape_eq hn hp]
  exact sampAbsStep_cut ht h1 h2

/-- **Cut by the cap of the attempt, on a tape.**  If `|T|·M` is at most the remaining global
budget (equality included) and the complete generation asks more than `|T|·M` queries, the
attempt asks `|T|·M` queries and the sampler goes on. -/
theorem sampStepTape_cap (hn : ∀ q, A.level q ≤ n) (hp : A.LevelOrdered pairs) (qF : Q) (M : ℕ)
    {B t : ℕ} (p : A.Tape n × Fin M) (h1 : Fintype.card A.Trans * M ≤ B - t)
    (h2 : Fintype.card A.Trans * M < A.genQueries I p.1 n) :
    sampStepTape I qF M pairs B (SampState.run t) p
      = SampState.run (t + Fintype.card A.Trans * M) := by
  rw [sampStepTape_eq hn hp]
  exact sampAbsStep_cap h1 h2

/-- **An attempt that fits its budget, on a tape**: if the complete generation asks at most
`|T|·M` and at most `B - t` queries (equality included), the attempt is the literal attempt with
the cap `|T|·M`: the sampler returns its word, or goes on after its failure. -/
theorem sampStepTape_fit (hn : ∀ q, A.level q ≤ n) (hp : A.LevelOrdered pairs) (qF : Q) (M : ℕ)
    {B t : ℕ} (p : A.Tape n × Fin M) (h1 : A.genQueries I p.1 n ≤ Fintype.card A.Trans * M)
    (h2 : A.genQueries I p.1 n ≤ B - t) :
    sampStepTape I qF M pairs B (SampState.run t) p
      = sampAfter (t + A.genQueries I p.1 n) (litOutTape I qF M pairs p.1 p.2) := by
  rw [sampStepTape_eq hn hp]
  exact sampAbsStep_fit (y := (A.genQueries I p.1 n, litOutTape I qF M pairs p.1 p.2)) h1 h2

/-- **One attempt of the stopped sampling phase**, started when `t` queries have been asked,
with the global budget `B`: Algorithm 2 run with the query budget `min (|T|·M) (B - t)`.

The generation is the literal one with fresh coins (`litLaw`): it aborts before the first query
that is due while its counter equals the budget.  If it aborted, or if `|S(qF)| > M`, the output
of the attempt is `⊥` and **no index is drawn**; otherwise the index is drawn uniformly from
`Fin M` and the output is that of steps 2–9 of Algorithm 2 (`litOut`).  The value is the state of
the sampler after the attempt (`sampUpdate`). -/
def sampAttemptLaw (I : Indep α) (W : ValidW A) (qF : Q) (M : ℕ)
    (pairs : List (A.Trans × WordsLE α n)) (B t : ℕ) : Measure (SampState (List α)) :=
  (litLaw I W (min (Fintype.card A.Trans * M) (B - t)) qF pairs).bind fun s =>
    if s.aborted = true ∨ M < (s.fam qF).card then
      Measure.dirac (sampUpdate (Fintype.card A.Trans * M) B t s.aborted s.cnt none)
    else
      (uniformFin M).map fun i =>
        sampUpdate (Fintype.card A.Trans * M) B t s.aborted s.cnt (litOut qF M s i)

/-- **The kernel of one attempt of the stopped sampling phase.**  In a running state an attempt
is made; in a stopped state nothing is drawn (the kernel is a Dirac measure): **no coin is
flipped, no index is drawn and no query is asked after the sampler has stopped**. -/
def sampKernel (I : Indep α) (W : ValidW A) (qF : Q) (M : ℕ)
    (pairs : List (A.Trans × WordsLE α n)) (B : ℕ) :
    SampState (List α) → Measure (SampState (List α))
  | SampState.run t => sampAttemptLaw I W qF M pairs B t
  | SampState.done o t => Measure.dirac (SampState.done o t)

/-- **The law of the state of the stopped sampling phase**: `stoppedSampleState … B r st` is the
law of the final state when `r` attempts remain and the current state is `st`. -/
def stoppedSampleState (I : Indep α) (W : ValidW A) (qF : Q) (M : ℕ)
    (pairs : List (A.Trans × WordsLE α n)) (B : ℕ) :
    ℕ → SampState (List α) → Measure (SampState (List α)) :=
  iterBind (sampKernel I W qF M pairs B)

/-- **The sampling phase of Algorithm 4 as a process that stops**: the law of the pair
(output, total number of membership queries asked) of `R` attempts with the cap `M` under the
global budget of `B` queries, started with no query asked. -/
def stoppedSampleLaw (I : Indep α) (W : ValidW A) (qF : Q) (M : ℕ)
    (pairs : List (A.Trans × WordsLE α n)) (B R : ℕ) : Measure (Option (List α) × ℕ) :=
  (stoppedSampleState I W qF M pairs B R (SampState.run 0)).map fun st => (st.out, st.total)

lemma stoppedSampleState_zero (W : ValidW A) (qF : Q) (M B : ℕ) (st : SampState (List α)) :
    stoppedSampleState I W qF M pairs B 0 st = Measure.dirac st := rfl

lemma stoppedSampleState_succ (W : ValidW A) (qF : Q) (M B r : ℕ) (st : SampState (List α)) :
    stoppedSampleState I W qF M pairs B (r + 1) st
      = (sampKernel I W qF M pairs B st).bind (stoppedSampleState I W qF M pairs B r) := rfl

/-- One attempt of the stopped sampling phase is a function of a random tape and an independent
uniform index. -/
theorem sampAttemptLaw_eq_map (W : ValidW A) (qF : Q) {M : ℕ} (hM0 : 0 < M)
    (hnd : pairs.Nodup) (B t : ℕ) :
    sampAttemptLaw I W qF M pairs B t
      = ((A.tapeMeasure W.h W.pos W.mono n).prod (uniformFin M)).map
          (sampStepTape I qF M pairs B (SampState.run t)) := by
  have hne : Nonempty (Fin M) := ⟨⟨0, hM0⟩⟩
  set G : LitState α Q → Fin M → SampState (List α) := fun s i =>
    sampUpdate (Fintype.card A.Trans * M) B t s.aborted s.cnt (litOut qF M s i) with hG
  have hker : (fun s : LitState α Q =>
        if s.aborted = true ∨ M < (s.fam qF).card then
          Measure.dirac (sampUpdate (Fintype.card A.Trans * M) B t s.aborted s.cnt none)
        else (uniformFin M).map (G s))
      = fun s => (uniformFin M).map fun i => G s i := by
    funext s
    by_cases hs : s.aborted = true ∨ M < (s.fam qF).card
    · have hconst : (fun i => G s i)
          = fun _ => sampUpdate (Fintype.card A.Trans * M) B t s.aborted s.cnt none := by
        funext i
        have hnone : litOut qF M s i = none := by
          unfold litOut
          refine ite_eq_right fun h => ?_
          rcases hs with hs | hs
          · rw [hs] at h
            exact absurd h.1 (by decide)
          · omega
        show sampUpdate (Fintype.card A.Trans * M) B t s.aborted s.cnt (litOut qF M s i) = _
        rw [hnone]
      rw [ite_eq_left hs, hconst, Measure.map_const, measure_univ, one_smul]
    · rw [ite_eq_right hs]
  have hGm : Measurable (fun p : LitState α Q × Fin M => G p.1 p.2) :=
    measurable_from_prod_countable_left fun _ => Measurable.of_discrete
  have hprod := prod_map_eq_bind_map
    (litLaw I W (min (Fintype.card A.Trans * M) (B - t)) qF pairs) (uniformFin M) hGm
  have htape := litLaw_prod_map (I := I) W (min (Fintype.card A.Trans * M) (B - t)) qF M hnd G
  show (litLaw I W (min (Fintype.card A.Trans * M) (B - t)) qF pairs).bind
      (fun s : LitState α Q =>
        if s.aborted = true ∨ M < (s.fam qF).card then
          Measure.dirac (sampUpdate (Fintype.card A.Trans * M) B t s.aborted s.cnt none)
        else (uniformFin M).map (G s)) = _
  rw [hker, ← hprod, htape]
  rfl

/-- The kernel of one attempt is the law of `sampStepTape` on a random tape and an independent
uniform index, in every state. -/
theorem sampKernel_eq_map (W : ValidW A) (qF : Q) {M : ℕ} (hM0 : 0 < M) (hnd : pairs.Nodup)
    (B : ℕ) (st : SampState (List α)) :
    sampKernel I W qF M pairs B st
      = ((A.tapeMeasure W.h W.pos W.mono n).prod (uniformFin M)).map
          (sampStepTape I qF M pairs B st) := by
  have hne : Nonempty (Fin M) := ⟨⟨0, hM0⟩⟩
  cases st with
  | run t => exact sampAttemptLaw_eq_map W qF hM0 hnd B t
  | done o t =>
    have h : sampStepTape I qF M pairs B (SampState.done o t)
        = fun _ => SampState.done o t := funext fun _ => rfl
    show Measure.dirac (SampState.done o t) = _
    rw [h, Measure.map_const, measure_univ, one_smul]

/-- **The stopped sampling phase on independent pairs (tape, index).**  The final state of the
stopped sampling phase with `R` attempts has the law of the fold of `sampStepTape` over `R`
independent pairs of a random tape and a uniform index. -/
theorem stoppedSampleState_eq_map_pi (W : ValidW A) (qF : Q) {M : ℕ} (hM0 : 0 < M)
    (hnd : pairs.Nodup) (B R : ℕ) (st : SampState (List α)) :
    stoppedSampleState I W qF M pairs B R st
      = (Measure.pi fun _ : Fin R =>
          (A.tapeMeasure W.h W.pos W.mono n).prod (uniformFin M)).map
          (foldFin (sampStepTape I qF M pairs B) st) := by
  have hne : Nonempty (Fin M) := ⟨⟨0, hM0⟩⟩
  have hK : sampKernel I W qF M pairs B = fun st =>
      ((A.tapeMeasure W.h W.pos W.mono n).prod (uniformFin M)).map
        (sampStepTape I qF M pairs B st) :=
    funext fun st => sampKernel_eq_map W qF hM0 hnd B st
  unfold stoppedSampleState
  rw [hK]
  exact iterBind_map_eq_map_pi _ _ R st

/-- **The stopped sampling phase has the law of the budgeted sampling phase, jointly with the
number of queries.**  Let all levels be at most `n`, let `pairs` satisfy the order hypothesis
and let `0 < M`.  The pair (output, total number of membership queries asked) of the sampling
phase that stops — `R` literal attempts one after the other, attempt `j` with the query budget
`min (|T|·M) (B - queries asked so far)` — has the law of
`(budgetSampleOut …, budgetSampleQueries …)` on `R` independent pairs (tape, index), the
canonical words being read as words. -/
theorem stoppedSampleLaw_map (hn : ∀ q, A.level q ≤ n) (W : ValidW A) (qF : Q) {M : ℕ}
    (hM0 : 0 < M) (hp : A.LevelOrdered pairs) (B R : ℕ) :
    stoppedSampleLaw I W qF M pairs B R
      = (sampleSpace n W M R).map fun x =>
          (Option.map CanWord.word (budgetSampleOut I n qF M B x),
            A.budgetSampleQueries I n qF M B x) := by
  classical
  have hne : Nonempty (Fin M) := ⟨⟨0, hM0⟩⟩
  have hFT : Fintype (A.Tape n) := Fintype.ofFinite _
  -- the data of one attempt: with the order of insertion, and with the order of `attemptOut`
  set g : A.Tape n × Fin M → ℕ × Option (List α) :=
    fun p => (A.genQueries I p.1 n, litOutTape I qF M pairs p.1 p.2) with hg
  set g' : A.Tape n × Fin M → ℕ × Option (List α) :=
    fun p => (A.genQueries I p.1 n, Option.map CanWord.word
      (attemptOut (A.algTermSet I qF) (A.algOk I n qF M) p.1 p.2 : Option (CanWord A I qF)))
    with hg'
  have hjoint : ((A.tapeMeasure W.h W.pos W.mono n).prod (uniformFin M)).map g
      = ((A.tapeMeasure W.h W.pos W.mono n).prod (uniformFin M)).map g' :=
    (litOutTape_isEnum hn hp qF M).map_prod_eq (A.tapeMeasure W.h W.pos W.mono n)
      (attemptOut_word_isEnum qF M) fun ω y => (A.genQueries I ω n, y)
  have hgm : Measurable g := measurable_of_finite _
  have hg'm : Measurable g' := measurable_of_finite _
  set Ψ : (Fin R → ℕ × Option (List α)) → Option (List α) × ℕ := fun y =>
    ((foldFin (sampAbsStep (Fintype.card A.Trans * M) B) (SampState.run 0) y).out,
      (foldFin (sampAbsStep (Fintype.card A.Trans * M) B) (SampState.run 0) y).total) with hΨ
  have hΨm : Measurable Ψ := Measurable.of_discrete
  -- the stopped process is a function of the `R` attempts in the order of insertion
  have h1 : stoppedSampleLaw I W qF M pairs B R
      = (Measure.pi fun _ : Fin R =>
          ((A.tapeMeasure W.h W.pos W.mono n).prod (uniformFin M)).map g).map Ψ := by
    have hpim : Measurable (fun (x : Fin R → A.Tape n × Fin M) (i : Fin R) => g (x i)) :=
      Measurable.of_eval fun k => hgm.comp (measurable_pi_apply k)
    unfold stoppedSampleLaw
    rw [stoppedSampleState_eq_map_pi W qF hM0 hp.nodup B R,
      Measure.map_map Measurable.of_discrete (measurable_of_finite _),
      ← Measure.pi_map_pi (μ := fun _ : Fin R =>
          (A.tapeMeasure W.h W.pos W.mono n).prod (uniformFin M))
        (f := fun _ => g) (fun _ => hgm.aemeasurable),
      Measure.map_map hΨm hpim]
    refine congrArg (fun f => Measure.map f _) (funext fun x => ?_)
    have hx : foldFin (sampStepTape I qF M pairs B) (SampState.run 0) x
        = foldFin (sampAbsStep (Fintype.card A.Trans * M) B) (SampState.run 0)
            (fun k => g (x k)) :=
      (foldFin_comp _ _ g (fun s p => (sampStepTape_eq hn hp qF M B s p).symm) _ x).symm
    show ((foldFin (sampStepTape I qF M pairs B) (SampState.run 0) x).out,
        (foldFin (sampStepTape I qF M pairs B) (SampState.run 0) x).total)
      = Ψ fun k => g (x k)
    rw [hx]
  -- the budgeted sampling phase is the same function of the attempts of `attemptOut`
  have h2 : (sampleSpace n W M R).map (fun x =>
        (Option.map CanWord.word (budgetSampleOut I n qF M B x),
          A.budgetSampleQueries I n qF M B x))
      = (Measure.pi fun _ : Fin R =>
          ((A.tapeMeasure W.h W.pos W.mono n).prod (uniformFin M)).map g').map Ψ := by
    have hpim : Measurable (fun (x : Fin R → A.Tape n × Fin M) (i : Fin R) => g' (x i)) :=
      Measurable.of_eval fun k => hg'm.comp (measurable_pi_apply k)
    unfold sampleSpace
    rw [← Measure.pi_map_pi (μ := fun _ : Fin R =>
          (A.tapeMeasure W.h W.pos W.mono n).prod (uniformFin M))
        (f := fun _ => g') (fun _ => hg'm.aemeasurable),
      Measure.map_map hΨm hpim]
    refine congrArg (fun f => Measure.map f _) (funext fun x => ?_)
    have hy : ∀ k, Fintype.card A.Trans * M < (g' (x k)).1 → (g' (x k)).2 = none := by
      intro k hk
      exact ((attemptOut_word_isEnum (I := I) (n := n) qF M).none_iff (x k).1 (x k).2).2
        fun h => absurd (genQueries_le_of_mem_algOk h.1) (not_le.2 hk)
    obtain ⟨hs1, hs2⟩ := sampAbsFold_spec (Fintype.card A.Trans * M) B (fun k => g' (x k)) hy 0
      (Nat.zero_le B)
    show (Option.map CanWord.word (budgetSampleOut I n qF M B x),
        A.budgetSampleQueries I n qF M B x)
      = ((foldFin (sampAbsStep (Fintype.card A.Trans * M) B) (SampState.run 0)
            fun k => g' (x k)).out,
          (foldFin (sampAbsStep (Fintype.card A.Trans * M) B) (SampState.run 0)
            fun k => g' (x k)).total)
    rw [hs1, hs2, Nat.sub_zero, Nat.zero_add]
    refine Prod.ext ?_ ?_
    · exact (budgetedFirst_map CanWord.word B (attemptOuts I n qF M x)
        fun k => A.attemptCost I n M (x k).1).symm
    · exact (budgetedQueries_map CanWord.word B (attemptOuts I n qF M x)
        fun k => A.attemptCost I n M (x k).1).symm
  rw [h1, h2, hjoint]

/-- **The output law of the stopped sampling phase** is `budgetSampleLaw`, the canonical words
being read as words. -/
theorem stoppedSampleLaw_map_out (hn : ∀ q, A.level q ≤ n) (W : ValidW A) (qF : Q) {M : ℕ}
    (hM0 : 0 < M) (hp : A.LevelOrdered pairs) (B R : ℕ) :
    (stoppedSampleLaw I W qF M pairs B R).map Prod.fst
      = (budgetSampleLaw I n W qF M R B).map (Option.map CanWord.word) := by
  rw [stoppedSampleLaw_map hn W qF hM0 hp B R]
  unfold budgetSampleLaw
  rw [Measure.map_map measurable_fst Measurable.of_discrete,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  rfl

/-- **The stopped sampling phase asks at most `B` membership queries**, almost surely. -/
theorem stoppedSampleLaw_queries_le (hn : ∀ q, A.level q ≤ n) (W : ValidW A) (qF : Q) {M : ℕ}
    (hM0 : 0 < M) (hp : A.LevelOrdered pairs) (B R : ℕ) :
    ∀ᵐ z ∂(stoppedSampleLaw I W qF M pairs B R), z.2 ≤ B := by
  rw [stoppedSampleLaw_map hn W qF hM0 hp B R,
    ae_map_iff Measurable.of_discrete.aemeasurable
      (measurableSet_le measurable_snd measurable_const)]
  exact ae_of_all _ fun x => budgetSampleQueries_le I n qF M B x

/-- The stopped sampling phase has a probability law. -/
theorem stoppedSampleLaw_prob (hn : ∀ q, A.level q ≤ n) (W : ValidW A) (qF : Q) {M : ℕ}
    (hM0 : 0 < M) (hp : A.LevelOrdered pairs) (B R : ℕ) :
    IsProbabilityMeasure (stoppedSampleLaw I W qF M pairs B R) := by
  have := sampleSpace_prob n W hM0 R
  rw [stoppedSampleLaw_map hn W qF hM0 hp B R]
  infer_instance

/-! ## Part 2: Algorithm 4 after step 1, with processes that stop -/

/-- The kernel of a round of the counter is carried by a countable set. -/
lemma roundKernel_countableSupport (G : ℕ → ValidW A → Measure (Q → ℕ)) (γ β i : ℕ)
    (s : CState A) : CountableSupport (roundKernel G γ β i s) := by
  refine ⟨Set.range (stepState (γ := γ) (β := β) (i + 1) s), Set.countable_range _, ?_⟩
  unfold roundKernel
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  have hempty : stepState (γ := γ) (β := β) (i + 1) s ⁻¹'
      (Set.range (stepState (γ := γ) (β := β) (i + 1) s))ᶜ = ∅ :=
    Set.eq_empty_of_forall_notMem fun runs hruns => hruns ⟨runs, rfl⟩
  rw [hempty, measure_empty]

/-- The law of the state of the stopped counter is carried by a countable set. -/
theorem stoppedCounterLaw_countableSupport (G : ℕ → ValidW A → Measure (Q → ℕ)) (γ β : ℕ)
    (b : ℝ) (i : ℕ) : CountableSupport (stoppedCounterLaw G γ β b i) := by
  rw [stoppedCounterLaw_eq]
  exact stoppedChainLaw_countableSupport _ _
    (fun j s => roundKernel_countableSupport G γ β j s) _ b i

/-- The law of the stopped run of the counter is carried by a countable set. -/
theorem stoppedAlgCounterLaw_countableSupport (I : Indep α) (n γ β : ℕ) (b : ℝ) :
    CountableSupport (A.stoppedAlgCounterLaw I n γ β b) :=
  stoppedCounterLaw_countableSupport (A.Galg I n) γ β b n

/-- **The outcome of a run of Algorithm 4 after step 1**: the weights computed by the
preprocessing phase, the output (a word, or `none = ⊥`) and the total number of membership
queries asked by the two phases. -/
structure StopOutcome (A : LNFA α Q) where
  /-- the weights computed by the preprocessing phase -/
  weights : ValidW A
  /-- the output of the sampling phase -/
  out : Option (List α)
  /-- the total number of membership queries asked -/
  queries : ℕ

/-- The discrete σ-algebra on the outcomes. -/
instance StopOutcome.instMeasurableSpace (A : LNFA α Q) : MeasurableSpace (StopOutcome A) := ⊤

instance StopOutcome.instDiscreteMeasurableSpace (A : LNFA α Q) :
    DiscreteMeasurableSpace (StopOutcome A) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- **The sampling phase that stops, after the preprocessing phase**: the weights are `W`, the
preprocessing phase has asked `q` queries; the stopped sampling phase is run with the cap
`M W`, `R W` attempts and the global budget `4 · R W · |T|`. -/
def stoppedSampleOutcome (I : Indep α) (pairs : List (A.Trans × WordsLE α n)) (qF : Q)
    (M R : ValidW A → ℕ) (W : ValidW A) (q : ℕ) : Measure (StopOutcome A) :=
  (stoppedSampleLaw I W qF (M W) pairs (4 * R W * Fintype.card A.Trans) (R W)).map
    fun z => ⟨W, z.1, q + z.2⟩

/-- **Algorithm 4 after step 1 as a process that stops.**  `κ` independent stopped runs of the
counter (`stoppedAlgCounterLaw`, budget `b` each); the weights `W = medW` of their outputs; then
the stopped sampling phase with the cap `M W`, `R W` attempts and the global budget
`4 · R W · |T|`.  The value is the outcome: the weights, the output and the total number of
queries asked (those of the `κ` stopped counter runs plus those of the sampling phase). -/
def stoppedPipelineLaw (A : LNFA α Q) (I : Indep α) (n : ℕ)
    (pairs : List (A.Trans × WordsLE α n)) (γ β : ℕ) (b : ℝ) (κ : ℕ) (qF : Q)
    (M R : ValidW A → ℕ) : Measure (StopOutcome A) :=
  (Measure.pi fun _ : Fin κ => A.stoppedAlgCounterLaw I n γ β b).bind fun t =>
    stoppedSampleOutcome I pairs qF M R (medW fun i => stopOut (t i)) (∑ i, stopQueries (t i))

/-- The kernel of the sampling phase is a.e. measurable for the `κ` stopped counter runs. -/
lemma aemeasurable_stoppedSampleOutcome (I : Indep α) (n : ℕ)
    (pairs : List (A.Trans × WordsLE α n)) (γ β : ℕ) (b : ℝ) (κ : ℕ) (qF : Q)
    (M R : ValidW A → ℕ) :
    AEMeasurable (fun t : Fin κ → Halting (CState A) =>
        stoppedSampleOutcome I pairs qF M R (medW fun i => stopOut (t i))
          (∑ i, stopQueries (t i)))
      (Measure.pi fun _ : Fin κ => A.stoppedAlgCounterLaw I n γ β b) :=
  aemeasurable_pi_of_countableSupport (stoppedAlgCounterLaw_countableSupport I n γ β b) _

/-- The output of the stopped sampling phase after the preprocessing phase has the law
`budgetSampleLaw`. -/
lemma stoppedSampleOutcome_map_out (hn : ∀ q, A.level q ≤ n) (hp : A.LevelOrdered pairs)
    (qF : Q) {M : ValidW A → ℕ} (hM0 : ∀ W, 0 < M W) (R : ValidW A → ℕ) (W : ValidW A)
    (q : ℕ) :
    (stoppedSampleOutcome I pairs qF M R W q).map StopOutcome.out
      = (budgetSampleLaw I n W qF (M W) (R W) (4 * R W * Fintype.card A.Trans)).map
          (Option.map CanWord.word) := by
  unfold stoppedSampleOutcome
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    ← stoppedSampleLaw_map_out hn W qF (hM0 W) hp]
  rfl

/-- **The output law of Algorithm 4 with processes that stop is `budgetPipelineLaw`**, the
canonical words being read as words.  All levels are at most `n`, `pairs` satisfies the order
hypothesis, `0 ≤ b` and the caps are positive. -/
theorem stoppedPipelineLaw_map_out (hn : ∀ q, A.level q ≤ n) (hp : A.LevelOrdered pairs)
    (γ β : ℕ) {b : ℝ} (hb : 0 ≤ b) (κ : ℕ) (qF : Q) {M : ValidW A → ℕ}
    (hM0 : ∀ W, 0 < M W) (R : ValidW A → ℕ) :
    (A.stoppedPipelineLaw I n pairs γ β b κ qF M R).map StopOutcome.out
      = (A.budgetPipelineLaw I n γ β b κ qF M R).map (Option.map CanWord.word) := by
  have hK := aemeasurable_stoppedSampleOutcome I n pairs γ β b κ qF M R
  have hmed : AEMeasurable (fun t : Fin κ → Halting (CState A) => medW fun i => stopOut (t i))
      (Measure.pi fun _ : Fin κ => A.stoppedAlgCounterLaw I n γ β b) :=
    aemeasurable_pi_of_countableSupport (stoppedAlgCounterLaw_countableSupport I n γ β b) _
  set κ' : ValidW A → Measure (Option (List α)) := fun W =>
    (budgetSampleLaw I n W qF (M W) (R W) (4 * R W * Fintype.card A.Trans)).map
      (Option.map CanWord.word) with hκ'
  calc (A.stoppedPipelineLaw I n pairs γ β b κ qF M R).map StopOutcome.out
      = (Measure.pi fun _ : Fin κ => A.stoppedAlgCounterLaw I n γ β b).bind
          (fun t => κ' (medW fun i => stopOut (t i))) := by
        unfold stoppedPipelineLaw
        rw [Measure.map_bind hK Measurable.of_discrete.aemeasurable]
        exact congrArg (Measure.bind _)
          (funext fun t => stoppedSampleOutcome_map_out hn hp qF hM0 R _ _)
    _ = ((Measure.pi fun _ : Fin κ => A.stoppedAlgCounterLaw I n γ β b).map
          fun t => medW fun i => stopOut (t i)).bind κ' :=
        (Measure.bind_map hmed Measurable.of_discrete.aemeasurable).symm
    _ = (A.preWeightLaw I n γ β b κ).bind κ' := by
        rw [← preWeightLaw_eq_stopped I n γ β hb κ]
    _ = (A.budgetPipelineLaw I n γ β b κ qF M R).map (Option.map CanWord.word) := by
        unfold budgetPipelineLaw
        rw [Measure.map_bind Measurable.of_discrete.aemeasurable
          Measurable.of_discrete.aemeasurable]

/-- **The number of queries of Algorithm 4 with processes that stop.**  Almost surely the total
number of membership queries is at most `κ b + 4 R(W) |T|`, where `W` are the weights computed
in that run. -/
theorem stoppedPipelineLaw_queries_le (hn : ∀ q, A.level q ≤ n) (hp : A.LevelOrdered pairs)
    (γ β : ℕ) {b : ℝ} (hb : 0 ≤ b) (κ : ℕ) (qF : Q) {M : ValidW A → ℕ}
    (hM0 : ∀ W, 0 < M W) (R : ValidW A → ℕ) :
    ∀ᵐ z ∂(A.stoppedPipelineLaw I n pairs γ β b κ qF M R),
      (z.queries : ℝ) ≤ κ * b + 4 * R z.weights * Fintype.card A.Trans := by
  have hK := aemeasurable_stoppedSampleOutcome I n pairs γ β b κ qF M R
  have hbad : MeasurableSet {z : StopOutcome A |
      ¬ (z.queries : ℝ) ≤ κ * b + 4 * R z.weights * Fintype.card A.Trans} :=
    MeasurableSet.of_discrete
  have hpre := stopped_runs_queries_le_ae (A := A) I n γ β hb κ
  have hzero : (fun t : Fin κ → Halting (CState A) =>
        stoppedSampleOutcome I pairs qF M R (medW fun i => stopOut (t i))
          (∑ i, stopQueries (t i))
          {z | ¬ (z.queries : ℝ) ≤ κ * b + 4 * R z.weights * Fintype.card A.Trans})
      =ᵐ[Measure.pi fun _ : Fin κ => A.stoppedAlgCounterLaw I n γ β b] fun _ => 0 := by
    filter_upwards [hpre] with t ht
    have hs := stoppedSampleLaw_queries_le (I := I) hn (medW fun i => stopOut (t i)) qF
      (hM0 (medW fun i => stopOut (t i))) hp
      (4 * R (medW fun i => stopOut (t i)) * Fintype.card A.Trans)
      (R (medW fun i => stopOut (t i)))
    unfold stoppedSampleOutcome
    rw [Measure.map_apply Measurable.of_discrete hbad]
    refine measure_mono_null ?_ (ae_iff.1 hs)
    intro z hz hle
    refine hz ?_
    have h2 : (z.2 : ℝ)
        ≤ ((4 * R (medW fun i => stopOut (t i)) * Fintype.card A.Trans : ℕ) : ℝ) := by
      exact_mod_cast hle
    show (((∑ i, stopQueries (t i)) + z.2 : ℕ) : ℝ)
      ≤ κ * b + 4 * R (medW fun i => stopOut (t i)) * Fintype.card A.Trans
    push_cast at h2 ⊢
    linarith
  rw [ae_iff]
  unfold stoppedPipelineLaw
  rw [Measure.bind_apply hbad hK, lintegral_congr_ae hzero, lintegral_zero]

/-- **The number of queries, uniform form.**  If `R W ≤ r` for all weights `W`, Algorithm 4 with
processes that stop asks at most `κ b + 4 r |T|` membership queries, almost surely. -/
theorem stoppedPipelineLaw_queries_le_of_le (hn : ∀ q, A.level q ≤ n)
    (hp : A.LevelOrdered pairs) (γ β : ℕ) {b : ℝ} (hb : 0 ≤ b) (κ : ℕ) (qF : Q)
    {M : ValidW A → ℕ} (hM0 : ∀ W, 0 < M W) {R : ValidW A → ℕ} {r : ℕ} (hr : ∀ W, R W ≤ r) :
    ∀ᵐ z ∂(A.stoppedPipelineLaw I n pairs γ β b κ qF M R),
      (z.queries : ℝ) ≤ κ * b + 4 * r * Fintype.card A.Trans := by
  filter_upwards [stoppedPipelineLaw_queries_le hn hp γ β hb κ qF hM0 R] with z hz
  have h1 : (R z.weights : ℝ) ≤ r := by exact_mod_cast hr z.weights
  have h2 : (0 : ℝ) ≤ Fintype.card A.Trans := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right h1 h2]

omit [Finite α] [Finite Q] in
/-- The caps `Alg4.Mhat` are positive when the final state is reachable from every state. -/
lemma Alg4.Mhat_pos_of_co (K n : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {qF : Q}
    (hco : ∀ q, ∃ v, A.Path q v qF) (W : ValidW A) : 0 < Alg4.Mhat K n δ qF W := by
  obtain ⟨v, hv⟩ := hco A.init
  have hM : 4 * Real.exp (-(Alg4.Mhat K n δ qF W : ℝ) / (2 * Bhat (1 / 2) K n (W.h qF)))
      ≤ δ / 4 :=
    cap_exp_le (Bhat_pos (by norm_num) (by norm_num) K n (W.one_le_of_path hv))
      (by positivity) (Nat.le_ceil _)
  exact cap_pos_of_exp_le hM (by linarith)

lemma Alg4.b_nonneg (A : LNFA α Q) (K n : ℕ) : 0 ≤ Alg4.b A K n := by
  unfold Alg4.b
  positivity

/-- **The number of queries with the explicit adaptive parameters of Algorithm 4**: almost
surely at most `κ b + 4 r |T|` membership queries, with `r = Alg4.R K n δ`, an upper bound for
the number `Alg4.Rhat` of attempts that are made. -/
theorem stoppedPipelineLaw_queries_le_explicit (hn : ∀ q, A.level q ≤ n)
    (hp : A.LevelOrdered pairs) (K : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {qF : Q}
    (hco : ∀ q, ∃ v, A.Path q v qF) :
    ∀ᵐ z ∂(A.stoppedPipelineLaw I n pairs (Alg4.γ Q) (Alg4.β K n) (Alg4.b A K n) (Alg4.κ δ) qF
        (Alg4.Mhat K n δ qF) (Alg4.Rhat K n δ qF)),
      (z.queries : ℝ)
        ≤ Alg4.κ δ * Alg4.b A K n + 4 * Alg4.R K n δ * Fintype.card A.Trans :=
  stoppedPipelineLaw_queries_le_of_le hn hp _ _ (Alg4.b_nonneg A K n) _ qF
    (Alg4.Mhat_pos_of_co K n hδ0 hδ1 hco) fun W => Alg4.Rhat_le K n hδ0 hδ1 qF W

/-- The probability of a canonical word, read as a word. -/
lemma map_word_real_some (qF : Q) (μ : Measure (Option (CanWord A I qF)))
    (u : CanWord A I qF) :
    (μ.map (Option.map CanWord.word)).real {some u.word} = μ.real {some u} := by
  rw [map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete]
  congr 1
  ext y
  constructor
  · intro hy
    exact optionMap_word_injective qF (Set.mem_singleton_iff.1 hy)
  · intro hy
    rw [Set.mem_singleton_iff.1 hy]
    rfl

/-- The probability of `⊥` does not change when the canonical words are read as words. -/
lemma map_word_real_none (qF : Q) (μ : Measure (Option (CanWord A I qF))) :
    (μ.map (Option.map CanWord.word)).real {none} = μ.real {none} := by
  rw [map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete]
  congr 1
  ext y
  constructor
  · intro hy
    exact Option.map_eq_none_iff.1 (Set.mem_singleton_iff.1 hy)
  · intro hy
    rw [Set.mem_singleton_iff.1 hy]
    rfl

/-- **Theorem `thm:e2e` for Algorithm 4 with processes that stop**, with the explicit adaptive
parameters: the output law of `stoppedPipelineLaw` is within `δ` of the uniform law on the
canonical words of `𝒯(qF)`. -/
theorem stopped_pipeline_uniform_explicit (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {K : ℕ}
    (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) {qF : Q} (hco : ∀ q, ∃ v, A.Path q v qF) (hp : A.LevelOrdered pairs) :
    (1 / 2) * (((A.stoppedPipelineLaw I n pairs (Alg4.γ Q) (Alg4.β K n) (Alg4.b A K n)
          (Alg4.κ δ) qF (Alg4.Mhat K n δ qF) (Alg4.Rhat K n δ qF)).map StopOutcome.out).real
            {none}
        + ∑ u : CanWord A I qF,
            |((A.stoppedPipelineLaw I n pairs (Alg4.γ Q) (Alg4.β K n) (Alg4.b A K n)
                (Alg4.κ δ) qF (Alg4.Mhat K n δ qF) (Alg4.Rhat K n δ qF)).map
                  StopOutcome.out).real {some u.word}
              - 1 / (A.C I qF : ℝ)|)
      ≤ δ := by
  rw [stoppedPipelineLaw_map_out hn hp _ _ (Alg4.b_nonneg A K n) _ qF
    (Alg4.Mhat_pos_of_co K n hδ0 hδ1 hco)]
  simp only [map_word_real_some, map_word_real_none]
  exact adaptive_pipeline_uniform_explicit hn hreach hK hδ0 hδ1 hco

/-- **The number of queries in closed form.**  For `0 < δ ≤ 1/2`, `K ≥ 1`, `n ≥ 1` and
`|Q| ≥ 2`, Algorithm 4 with processes that stop asks almost surely at most
`207360 · K n² |T| ln|Q| ln(1/δ) + 1072 · K n |T| ln²(1/δ)` membership queries. -/
theorem stoppedPipelineLaw_queries_le_bigO (hn : ∀ q, A.level q ≤ n)
    (hp : A.LevelOrdered pairs) {K : ℕ} (hK1 : 1 ≤ K) (hn1 : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 / 2) (hQ : 2 ≤ Nat.card Q) {qF : Q} (hco : ∀ q, ∃ v, A.Path q v qF) :
    ∀ᵐ z ∂(A.stoppedPipelineLaw I n pairs (Alg4.γ Q) (Alg4.β K n) (Alg4.b A K n) (Alg4.κ δ) qF
        (Alg4.Mhat K n δ qF) (Alg4.Rhat K n δ qF)),
      (z.queries : ℝ)
        ≤ 207360 * K * n ^ 2 * Fintype.card A.Trans * Real.log (Nat.card Q)
            * Real.log (1 / δ)
          + 1072 * K * n * Fintype.card A.Trans * Real.log (1 / δ) ^ 2 := by
  filter_upwards [stoppedPipelineLaw_queries_le_explicit (I := I) hn hp K hδ0 (by linarith) hco]
    with z hz
  have h2 := Alg4.preprocessing_queries_le A K n hδ0 hδ hQ
  have h3 := Alg4.sampling_queries_le A hK1 hn1 hδ0 hδ
  linarith

/-- Algorithm 4 with processes that stop has a probability law. -/
theorem stoppedPipelineLaw_prob (hn : ∀ q, A.level q ≤ n) (hp : A.LevelOrdered pairs)
    (γ β : ℕ) (b : ℝ) (κ : ℕ) (qF : Q) {M : ValidW A → ℕ} (hM0 : ∀ W, 0 < M W)
    (R : ValidW A → ℕ) :
    IsProbabilityMeasure (A.stoppedPipelineLaw I n pairs γ β b κ qF M R) := by
  refine isProbabilityMeasure_bind (aemeasurable_stoppedSampleOutcome I n pairs γ β b κ qF M R)
    (ae_of_all _ fun t => ?_)
  have := stoppedSampleLaw_prob (I := I) hn (medW fun i => stopOut (t i)) qF
    (hM0 (medW fun i => stopOut (t i))) hp
    (4 * R (medW fun i => stopOut (t i)) * Fintype.card A.Trans)
    (R (medW fun i => stopOut (t i)))
  unfold stoppedSampleOutcome
  infer_instance

/-! ## Part 3: the final algorithm -/

section Final

variable {F : Set Q} {n₀ : ℕ}

/-- **Algorithm 4 for the language as a process that stops**: `stoppedPipelineLaw` on the
automaton `finalAut` of step 1 (end marker, restriction to the states that reach the final
state), with `n = n₀ + 1`, `K = Alg4.Kw ω n` and the explicit adaptive parameters of
Algorithm 4.  `fpairs` is the order in which the attempts process the pairs (transition, word)
of `finalAut`. -/
def stoppedFinalLaw (A : LNFA α Q) (I : Indep α) (F : Set Q) (n₀ ω : ℕ) (δ : ℝ)
    (hne : (A.langTraces I F n₀).Nonempty)
    (fpairs : List ((A.finalAut F n₀ hne).Trans × WordsLE (Option α) (n₀ + 1))) :
    Measure (StopOutcome (A.finalAut F n₀ hne)) :=
  (A.finalAut F n₀ hne).stoppedPipelineLaw I.withMarker (n₀ + 1) fpairs
    (Alg4.γ ((A.withMarker F n₀).CoState none)) (Alg4.β (Alg4.Kw ω (n₀ + 1)) (n₀ + 1))
    (Alg4.b (A.finalAut F n₀ hne) (Alg4.Kw ω (n₀ + 1)) (n₀ + 1)) (Alg4.κ δ)
    (finalState A F n₀)
    (Alg4.Mhat (Alg4.Kw ω (n₀ + 1)) (n₀ + 1) δ (finalState A F n₀))
    (Alg4.Rhat (Alg4.Kw ω (n₀ + 1)) (n₀ + 1) δ (finalState A F n₀))

/-- **The decoding of the output word** of the final algorithm: the output word `w#` is read as
a canonical word of the final state of `finalAut` (`wordToCan`) and decoded to the trace `[w]`
of the language slice (`finalDecode`); `⊥` stays `⊥`. -/
def finalDecodeWord (hne : (A.langTraces I F n₀).Nonempty) (y : Option (List (Option α))) :
    Option (A.langTraces I F n₀) :=
  Option.map (finalDecode hne)
    (wordToCan (A.finalAut F n₀ hne) I.withMarker (finalState A F n₀) y)

/-- Decoding the word of a canonical word gives the trace of `finalDecode`. -/
lemma finalDecodeWord_map_word (hne : (A.langTraces I F n₀).Nonempty)
    (y : Option (CanWord (A.finalAut F n₀ hne) I.withMarker (finalState A F n₀))) :
    finalDecodeWord hne (Option.map CanWord.word y) = Option.map (finalDecode hne) y := by
  unfold finalDecodeWord
  rw [wordToCan_map_word]

/-- **The output law of the final algorithm with processes that stop is `finalLaw`**, after
decoding the output word.  All levels of `A` are at most `n₀`, the language slice is nonempty,
`0 < δ < 1` and `fpairs` satisfies the order hypothesis for `finalAut`. -/
theorem stoppedFinalLaw_map_out (hn : ∀ q, A.level q ≤ n₀)
    (hne : (A.langTraces I F n₀).Nonempty) (ω : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {fpairs : List ((A.finalAut F n₀ hne).Trans × WordsLE (Option α) (n₀ + 1))}
    (hp : (A.finalAut F n₀ hne).LevelOrdered fpairs) :
    (A.stoppedFinalLaw I F n₀ ω δ hne fpairs).map (fun z => finalDecodeWord hne z.out)
      = A.finalLaw I F n₀ ω δ hne := by
  have h := stoppedPipelineLaw_map_out (I := I.withMarker) (finalAut_level_le hn hne) hp
    (Alg4.γ ((A.withMarker F n₀).CoState none)) (Alg4.β (Alg4.Kw ω (n₀ + 1)) (n₀ + 1))
    (Alg4.b_nonneg (A.finalAut F n₀ hne) (Alg4.Kw ω (n₀ + 1)) (n₀ + 1)) (Alg4.κ δ)
    (finalState A F n₀) (finalAut_Mhat_pos hne ω hδ0 hδ1)
    (Alg4.Rhat (Alg4.Kw ω (n₀ + 1)) (n₀ + 1) δ (finalState A F n₀))
  have h1 : (A.stoppedFinalLaw I F n₀ ω δ hne fpairs).map (fun z => finalDecodeWord hne z.out)
      = ((A.stoppedFinalLaw I F n₀ ω δ hne fpairs).map StopOutcome.out).map
          (finalDecodeWord hne) := by
    rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    rfl
  rw [h1]
  unfold stoppedFinalLaw
  rw [h, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  unfold finalLaw
  exact congrArg (fun f => Measure.map f _) (funext fun y => finalDecodeWord_map_word hne y)

/-- **The number of queries of the final algorithm with processes that stop**: almost surely at
most `κ b + 4 r |T|` membership queries, the bound of `final_queries_le`
(`r = Alg4.R K n δ`, `n = n₀ + 1`, `K = Alg4.Kw ω n`, `|T|` the number of transitions of
`finalAut`). -/
theorem stoppedFinalLaw_queries_le (hn : ∀ q, A.level q ≤ n₀)
    (hne : (A.langTraces I F n₀).Nonempty) (ω : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {fpairs : List ((A.finalAut F n₀ hne).Trans × WordsLE (Option α) (n₀ + 1))}
    (hp : (A.finalAut F n₀ hne).LevelOrdered fpairs) :
    ∀ᵐ z ∂(A.stoppedFinalLaw I F n₀ ω δ hne fpairs),
      (z.queries : ℝ)
        ≤ Alg4.κ δ * Alg4.b (A.finalAut F n₀ hne) (Alg4.Kw ω (n₀ + 1)) (n₀ + 1)
          + 4 * Alg4.R (Alg4.Kw ω (n₀ + 1)) (n₀ + 1) δ
            * Fintype.card (A.finalAut F n₀ hne).Trans :=
  stoppedPipelineLaw_queries_le_of_le (I := I.withMarker) (finalAut_level_le hn hne) hp
    (Alg4.γ ((A.withMarker F n₀).CoState none)) (Alg4.β (Alg4.Kw ω (n₀ + 1)) (n₀ + 1))
    (Alg4.b_nonneg (A.finalAut F n₀ hne) (Alg4.Kw ω (n₀ + 1)) (n₀ + 1)) (Alg4.κ δ)
    (finalState A F n₀) (finalAut_Mhat_pos hne ω hδ0 hδ1)
    fun W => Alg4.Rhat_le (Alg4.Kw ω (n₀ + 1)) (n₀ + 1) hδ0 hδ1 (finalState A F n₀) W

/-- **The number of queries of the final algorithm in closed form**, the bound of
`final_queries_le_bigO`: for `0 < δ ≤ 1/2` and `ω ≥ 1`, almost surely at most
`207360 · K n² |T| ln|Q| ln(1/δ) + 1072 · K n |T| ln²(1/δ)` membership queries, where
`n = n₀ + 1`, `K = Alg4.Kw ω n`, and `|Q|`, `|T|` are the numbers of states and transitions of
`finalAut`. -/
theorem stoppedFinalLaw_queries_le_bigO (hn : ∀ q, A.level q ≤ n₀)
    (hne : (A.langTraces I F n₀).Nonempty) {ω : ℕ} (hω : 1 ≤ ω) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 / 2)
    {fpairs : List ((A.finalAut F n₀ hne).Trans × WordsLE (Option α) (n₀ + 1))}
    (hp : (A.finalAut F n₀ hne).LevelOrdered fpairs) :
    ∀ᵐ z ∂(A.stoppedFinalLaw I F n₀ ω δ hne fpairs),
      (z.queries : ℝ)
        ≤ 207360 * (Alg4.Kw ω (n₀ + 1) : ℕ) * ((n₀ + 1 : ℕ) : ℝ) ^ 2
            * Fintype.card (A.finalAut F n₀ hne).Trans
            * Real.log (Nat.card ((A.withMarker F n₀).CoState none)) * Real.log (1 / δ)
          + 1072 * (Alg4.Kw ω (n₀ + 1) : ℕ) * ((n₀ + 1 : ℕ) : ℝ)
            * Fintype.card (A.finalAut F n₀ hne).Trans * Real.log (1 / δ) ^ 2 := by
  filter_upwards [stoppedFinalLaw_queries_le (I := I) hn hne ω hδ0 (by linarith) hp] with z hz
  have h2 := Alg4.preprocessing_queries_le (A.finalAut F n₀ hne) (Alg4.Kw ω (n₀ + 1)) (n₀ + 1)
    hδ0 hδ (finalAut_two_le_card_states hne)
  have h3 := Alg4.sampling_queries_le (A.finalAut F n₀ hne)
    (Alg4.one_le_Kw hω (Nat.succ_pos n₀)) (Nat.succ_pos n₀) hδ0 hδ
  linarith

/-- **Theorem 10.1 for the language, for the algorithm with processes that stop.**  Under the
hypotheses of `final_uniform`, the decoded output law `Π` of `stoppedFinalLaw` satisfies
`(1/2) (Π {⊥} + ∑ t, |Π {t} - 1 / N|) ≤ δ`, where `N` is the number of traces of the language
slice. -/
theorem stopped_final_uniform (hn : ∀ q, A.level q ≤ n₀) (hreach : ∀ q, ∃ w, A.Reach q w)
    {ω : ℕ} (hω : 1 ≤ ω) (hI : I.WidthLE ω) (hne : (A.langTraces I F n₀).Nonempty) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {fpairs : List ((A.finalAut F n₀ hne).Trans × WordsLE (Option α) (n₀ + 1))}
    (hp : (A.finalAut F n₀ hne).LevelOrdered fpairs) :
    (1 / 2) * (((A.stoppedFinalLaw I F n₀ ω δ hne fpairs).map
            fun z => finalDecodeWord hne z.out).real {none}
        + ∑ t : A.langTraces I F n₀,
            |((A.stoppedFinalLaw I F n₀ ω δ hne fpairs).map
                fun z => finalDecodeWord hne z.out).real {some t}
              - 1 / ((A.langTraces I F n₀).ncard : ℝ)|)
      ≤ δ := by
  rw [stoppedFinalLaw_map_out hn hne ω hδ0 hδ1 hp]
  exact final_uniform hn hreach hω hI hne hδ0 hδ1

/-- **Theorem 10.1 for the language as a total variation distance, for the algorithm with
processes that stop**: the decoded output law is within total variation distance `δ` of the
uniform law on the traces of the language slice. -/
theorem stopped_final_uniform_tv (hn : ∀ q, A.level q ≤ n₀) (hreach : ∀ q, ∃ w, A.Reach q w)
    {ω : ℕ} (hω : 1 ≤ ω) (hI : I.WidthLE ω) (hne : (A.langTraces I F n₀).Nonempty) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {fpairs : List ((A.finalAut F n₀ hne).Trans × WordsLE (Option α) (n₀ + 1))}
    (hp : (A.finalAut F n₀ hne).LevelOrdered fpairs) :
    tvDist ((A.stoppedFinalLaw I F n₀ ω δ hne fpairs).map fun z => finalDecodeWord hne z.out)
        (uniformSome (A.langTraces I F n₀)) ≤ δ := by
  rw [stoppedFinalLaw_map_out hn hne ω hδ0 hδ1 hp]
  exact final_uniform_tv hn hreach hω hI hne hδ0 hδ1

end Final

end LNFA

end CountingToSampling

/-! ## Axiom audit -/

#print axioms CountingToSampling.sampAbsFold_spec
#print axioms CountingToSampling.iterBind_map_eq_map_pi
#print axioms CountingToSampling.stoppedChainLaw_countableSupport
#print axioms CountingToSampling.LNFA.litRun_eq_of_not_aborted
#print axioms CountingToSampling.LNFA.sampStepTape_eq
#print axioms CountingToSampling.LNFA.sampStepTape_cut
#print axioms CountingToSampling.LNFA.sampStepTape_cap
#print axioms CountingToSampling.LNFA.sampStepTape_fit
#print axioms CountingToSampling.LNFA.sampAttemptLaw_eq_map
#print axioms CountingToSampling.LNFA.sampKernel_eq_map
#print axioms CountingToSampling.LNFA.stoppedSampleState_eq_map_pi
#print axioms CountingToSampling.LNFA.stoppedSampleLaw_map
#print axioms CountingToSampling.LNFA.stoppedSampleLaw_map_out
#print axioms CountingToSampling.LNFA.stoppedSampleLaw_queries_le
#print axioms CountingToSampling.LNFA.stoppedSampleLaw_prob
#print axioms CountingToSampling.LNFA.stoppedCounterLaw_countableSupport
#print axioms CountingToSampling.LNFA.stoppedPipelineLaw_map_out
#print axioms CountingToSampling.LNFA.stoppedPipelineLaw_queries_le
#print axioms CountingToSampling.LNFA.stoppedPipelineLaw_queries_le_of_le
#print axioms CountingToSampling.LNFA.stoppedPipelineLaw_queries_le_explicit
#print axioms CountingToSampling.LNFA.stoppedPipelineLaw_queries_le_bigO
#print axioms CountingToSampling.LNFA.stopped_pipeline_uniform_explicit
#print axioms CountingToSampling.LNFA.stoppedPipelineLaw_prob
#print axioms CountingToSampling.LNFA.stoppedFinalLaw_map_out
#print axioms CountingToSampling.LNFA.stoppedFinalLaw_queries_le
#print axioms CountingToSampling.LNFA.stoppedFinalLaw_queries_le_bigO
#print axioms CountingToSampling.LNFA.stopped_final_uniform
#print axioms CountingToSampling.LNFA.stopped_final_uniform_tv
