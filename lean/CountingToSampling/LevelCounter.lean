import CountingToSampling.Counter
import CountingToSampling.Main

/-!
# The level-restart counter as an explicit probabilistic process

This file formalizes Algorithm 3 (`COUNT`) of the paper (Section "Counting with fresh
randomness") as a Markov chain on states `(weights, cost)` and proves its accuracy by induction
over the rounds, together with a bound on its expected number of membership queries.

Independence and conditioning are **not assumed**: they follow from the definition of the
process.  The law after round `i + 1` is `(law after round i).bind kernel`, where the kernel at
the state `s` is the pushforward of the round law `roundLaw G γ β (i + 1) s.weights` (a product
measure: `γ · β` fresh independent runs, whose law depends on the weights computed so far).  The
one-round estimate (`WTree.median_of_means_count_fail`, file `Counter`) is applied to each fixed
weight vector `s.weights`; no union over histories is taken.

## The process

* `ValidW A`: valid weights (positive, `h init = 1`, nondecreasing along transitions), with the
  discrete σ-algebra.  `ValidW.ones`: all weights `1`.
* `ValidW.g W q`: the maximum of `W.h p` over the transitions `(p, a, q)`; `1` if there is none.
* `work i W : ValidW A`: the working weights of round `i` (`W.h` below level `i`, `g` at level
  `i`).
* `Runs Q γ β = Fin γ → Fin β → (Q → ℕ)`: the set sizes of the `γ · β` runs of a round;
  `roundLaw G γ β i W`: their law, the product of `γ · β` copies of `G i (work i W)`.  The size
  law `G : ℕ → ValidW A → Measure (Q → ℕ)` of one generation run is a parameter.
* `A.Gmodel I i W'`: the model of the size law: the numbers of retained nodes of the canonical
  tree with the coin measure of `W'`, at the states of level at most `i`.
* `med`: a fixed choice of a median (`isMedian_med`); the proofs only use `IsMedian`.
* `update i W runs : ValidW A`: the weights after round `i`: unchanged below level `i`, and
  `max (g q) (g q · m(q))` at level `i`, where `m(q)` is the median of the `γ` batch means.
* `A.roundCost i runs`: the number of membership queries of round `i`.
* `CState A`: pairs `(weights, cost)`, with the discrete σ-algebra.
* `counterLaw G γ β i : Measure (CState A)`: the law of the state after `i` rounds.

## Results

Hypotheses: `[Finite α] [Finite Q]`; `hn : ∀ q, A.level q ≤ n`; every state is reachable,
`hreach : ∀ q, (A.traces I q).Nonempty`; `0 < ε`; a factorization bound
`hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t`; `1 ≤ β` and
`hβ : 8 * (1 + ε) * K * n ≤ β * ε ^ 2`; `γ` arbitrary.

* `counterLaw_prob`: `counterLaw G γ β i` is a probability measure if every `G i W'` is one.
* `work_spread`: the hypothesis `WTree.Spread` of the moment bound for the working weights.
* `round_accurate` (**L1**): one round with fixed weights that are accurate below level `i`
  makes the weight of each state of level `i` accurate, except with probability `(√(7/16))^γ`.
* `round_bad_le`, `counterLaw_bad_le`: the union bound over the states of a level, and the
  induction over the rounds.
* `counter_accurate` (**L2**, main theorem): after `n` rounds all weights are `ε`-accurate,
  except with probability `|Q| · (√(7/16))^γ`.  `counter_accurate_ge`, `counter_accurate_at`,
  `counter_accurate_delta` (probability `δ` for `γ ≥ 2 ln(|Q|/δ) / ln(16/7)`): corollaries.
* `lintegral_roundCost_le_transUpTo`, `lintegral_roundCost_le`: the expected cost of one round
  from weights that are accurate up to the previous level.
* `counter_cost` (**L3**): `E[cost · 1(accurate)] ≤ γ β n |T| / (1 - ε)`;
  `counter_cost_lintegral` is the `ℝ≥0∞` form, `counter_cost_integrable` the integrability.
  These only need `hn` and `ε < 1`.
* `counterLaw_congr`, `counterLaw_congr'`, `counterLaw_congr_work` (**L4**): the law of the
  counter only depends on the size law `G`.

The validity of the weights (first claim of the theorem of the paper) is part of the type:
the weights of a state of the counter are a `ValidW A`.

There is no `sorry` and no axiom beyond `propext`, `Classical.choice`, `Quot.sound`.

## Deviations from the suggested definitions

* `Gmodel` and `roundCost` take the automaton explicitly (`A.Gmodel I i W'`,
  `A.roundCost i runs`), and `Runs` takes the state type (`Runs Q γ β`): they cannot be inferred.
* `update`: **the initial state is never changed** (the condition for "unchanged" is
  `A.level q < i ∨ q = A.init`).  For `i ≥ 1` this is the suggested definition, since the
  initial state has level `0 < i`.  For `i = 0` the suggested definition would set
  `h init = max 1 (median of the batch means)`, which is not `1` in general, so it is not valid;
  round `0` does not occur in `counterLaw`.
* Above the current level `i`, `work` takes the maximum of `g` over all states and `update` the
  maximum of the new values over all states.  These values keep validity; the later rounds
  overwrite them, and no proof uses more of them than validity.
* The σ-algebras on `ValidW A` and `CState A` are ordinary (global) instances rather than scoped
  ones: both types are defined in this file, and a downstream file needs the instance on
  `CState A` to state anything about `counterLaw`.
* In `round_accurate` the hypothesis "accurate up to level `i - 1`" is written
  `∀ p, A.level p < i → …`, which is the same for `i ≥ 1`.
* Hypotheses that are not needed are omitted: `ε < 1` in L1 and L2, and everything except
  `hn` and `ε < 1` in L3.
* Helper definitions: `preds`, `newVal`, `stepState`, `sizes`, `AccAt`, `AccUpTo`, `transUpTo`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable section

namespace CountingToSampling

namespace LNFA

variable {α Q : Type*}

/-! ## Valid weights -/

/-- Valid weights: positive, `1` at the initial state, nondecreasing along transitions. -/
structure ValidW (A : LNFA α Q) where
  /-- the weight of a state -/
  h : Q → ℝ
  pos : ∀ q, 0 < h q
  mono : ∀ {p a q}, A.δ p a q → h p ≤ h q
  init : h A.init = 1

/-- The discrete σ-algebra on the weights. -/
instance ValidW.instMeasurableSpace (A : LNFA α Q) : MeasurableSpace (ValidW A) := ⊤

instance ValidW.instDiscreteMeasurableSpace (A : LNFA α Q) :
    DiscreteMeasurableSpace (ValidW A) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

namespace ValidW

variable {A : LNFA α Q}

/-- All weights equal to `1`: the weights before the first round. -/
def ones : ValidW A where
  h _ := 1
  pos _ := one_pos
  mono _ := le_rfl
  init := rfl

@[simp] lemma ones_h (q : Q) : (ones : ValidW A).h q = 1 := rfl

/-- The canonical tree with the weights `W`. -/
abbrev tree [Finite α] [Finite Q] (I : Indep α) (W : ValidW A) : WTree (A.Node I) :=
  A.canonTree I W.h W.pos W.mono

end ValidW

/-! ## The maximum over the predecessors -/

section Pred

variable [Finite Q] {A : LNFA α Q}

/-- The predecessors of a state. -/
def preds (A : LNFA α Q) (q : Q) : Finset Q := (Set.toFinite {p : Q | ∃ a, A.δ p a q}).toFinset

lemma mem_preds {p q : Q} : p ∈ A.preds q ↔ ∃ a, A.δ p a q := by
  simp [preds]

open Classical in
/-- `g(q)`: the maximum of `h(p)` over the transitions `(p, a, q)`; `1` if there is none. -/
def ValidW.g (W : ValidW A) (q : Q) : ℝ :=
  if hne : (A.preds q).Nonempty then (A.preds q).sup' hne W.h else 1

lemma ValidW.le_g (W : ValidW A) {p q : Q} {a : α} (hδ : A.δ p a q) : W.h p ≤ W.g q := by
  have hp : p ∈ A.preds q := mem_preds.2 ⟨a, hδ⟩
  rw [ValidW.g, dite_eq_left ⟨p, hp⟩]
  exact Finset.le_sup' W.h hp

lemma ValidW.g_pos (W : ValidW A) (q : Q) : 0 < W.g q := by
  unfold ValidW.g
  split_ifs with hne
  · obtain ⟨p, hp⟩ := hne
    exact (W.pos p).trans_le (Finset.le_sup' W.h hp)
  · exact one_pos

/-- `g(q) ≤ c` as soon as `1 ≤ c` and `h(p) ≤ c` for every predecessor `p` of `q`. -/
lemma ValidW.g_le (W : ValidW A) {q : Q} {c : ℝ} (h1 : 1 ≤ c)
    (hc : ∀ p a, A.δ p a q → W.h p ≤ c) : W.g q ≤ c := by
  unfold ValidW.g
  split_ifs with hne
  · refine Finset.sup'_le hne W.h fun p hp => ?_
    obtain ⟨a, hδ⟩ := mem_preds.1 hp
    exact hc p a hδ
  · exact h1

lemma ValidW.g_init (W : ValidW A) : W.g A.init = 1 := by
  have hne : ¬ (A.preds A.init).Nonempty := by
    rintro ⟨p, hp⟩
    obtain ⟨a, hδ⟩ := mem_preds.1 hp
    have := A.level_δ hδ
    rw [A.level_init] at this
    exact absurd this (Nat.succ_ne_zero _).symm
  rw [ValidW.g, dite_eq_right hne]

/-- The maximum of `g` over all states is at least `g(q)`. -/
lemma ValidW.g_le_iSup (W : ValidW A) (q : Q) : W.g q ≤ ⨆ p, W.g p :=
  le_ciSup (Set.finite_range _).bddAbove q

/-! ## The working weights of a round -/

/-- The working weights of round `i`: the current weight below level `i`, `g(q)` at level `i`,
and the maximum of `g` over all states above level `i` (a value that keeps validity). -/
def work (i : ℕ) (W : ValidW A) : ValidW A where
  h q := if A.level q < i then W.h q else if A.level q = i then W.g q else ⨆ p, W.g p
  pos q := by
    split_ifs
    · exact W.pos q
    · exact W.g_pos q
    · exact (W.g_pos A.init).trans_le (W.g_le_iSup A.init)
  mono := by
    intro p a q hδ
    have hlev := A.level_δ hδ
    by_cases h1 : A.level q < i
    · rw [ite_eq_left h1, ite_eq_left (by omega)]
      exact W.mono hδ
    · rw [ite_eq_right h1]
      by_cases h2 : A.level q = i
      · rw [ite_eq_left h2, ite_eq_left (by omega)]
        exact W.le_g hδ
      · rw [ite_eq_right h2, ite_eq_right (by omega)]
        split_ifs
        · exact W.g_le_iSup p
        · exact le_rfl
  init := by
    rw [A.level_init]
    split_ifs with h1 h2
    · exact W.init
    · exact W.g_init
    · omega

lemma work_h_of_lt {i : ℕ} (W : ValidW A) {q : Q} (hq : A.level q < i) :
    (work i W).h q = W.h q := ite_eq_left hq

lemma work_h_of_eq {i : ℕ} (W : ValidW A) {q : Q} (hq : A.level q = i) :
    (work i W).h q = W.g q := by
  show (if A.level q < i then W.h q else if A.level q = i then W.g q else ⨆ p, W.g p) = W.g q
  rw [ite_eq_right (by omega), ite_eq_left hq]

end Pred

/-! ## The randomness of a round and the update of the weights -/

/-- The randomness of a round: for each of the `γ` batches and each of the `β` runs of a batch,
the vector of the set sizes of the run. -/
abbrev Runs (Q : Type*) (γ β : ℕ) : Type _ := Fin γ → Fin β → (Q → ℕ)

/-- The law of the randomness of round `i`: `γ · β` independent runs, each with the size law
`G i` of the working weights of round `i`. -/
def roundLaw [Finite Q] {A : LNFA α Q} (G : ℕ → ValidW A → Measure (Q → ℕ)) (γ β i : ℕ)
    (W : ValidW A) : Measure (Runs Q γ β) :=
  Measure.pi fun _ : Fin γ => Measure.pi fun _ : Fin β => G i (work i W)

/-- Medians exist for every finite family indexed by `Fin γ`, also for `γ = 0`. -/
lemma exists_isMedian_fin {γ : ℕ} (f : Fin γ → ℝ) : ∃ m, IsMedian f m := by
  rcases Nat.eq_zero_or_pos γ with rfl | hγ
  · exact ⟨0, by simp [IsMedian]⟩
  · have : Nonempty (Fin γ) := ⟨⟨0, hγ⟩⟩
    exact exists_isMedian f

/-- **The median used by the algorithms**: the lower median of a family indexed by `Fin γ`
(`lowerMedian`, the least value `v` such that at least half of the values are `≤ v`; it is the
smallest median, `lowerMedian_le_of_isMedian`), and `0` if `γ = 0`. -/
def med {γ : ℕ} (f : Fin γ → ℝ) : ℝ :=
  if γ = 0 then 0 else lowerMedian f

lemma isMedian_med {γ : ℕ} (f : Fin γ → ℝ) : IsMedian f (med f) := by
  unfold med
  split_ifs with hγ
  · subst hγ
    simp [IsMedian]
  · have : Nonempty (Fin γ) := ⟨⟨0, Nat.pos_of_ne_zero hγ⟩⟩
    exact isMedian_lowerMedian f

/-- For `γ ≥ 1` the median used by the algorithms is the lower median. -/
lemma med_eq_lowerMedian {γ : ℕ} (hγ : γ ≠ 0) (f : Fin γ → ℝ) : med f = lowerMedian f := by
  unfold med
  rw [ite_eq_right hγ]

/-- The median used by the algorithms is the smallest median. -/
lemma med_le_of_isMedian {γ : ℕ} (hγ : γ ≠ 0) {f : Fin γ → ℝ} {m : ℝ} (hm : IsMedian f m) :
    med f ≤ m := by
  have : Nonempty (Fin γ) := ⟨⟨0, Nat.pos_of_ne_zero hγ⟩⟩
  rw [med_eq_lowerMedian hγ]
  exact lowerMedian_le_of_isMedian hm

section Update

variable [Finite Q] {A : LNFA α Q} {γ β : ℕ}

/-- The new weight of a state of the current level: `max (g q) (g q · m)`, where `m` is the
median of the `γ` batch means of the set sizes at `q`. -/
def newVal (W : ValidW A) (runs : Runs Q γ β) (q : Q) : ℝ :=
  max (W.g q) (W.g q * med fun b => (∑ j, (runs b j q : ℝ)) / β)

lemma g_le_newVal (W : ValidW A) (runs : Runs Q γ β) (q : Q) : W.g q ≤ newVal W runs q :=
  le_max_left _ _

lemma newVal_pos (W : ValidW A) (runs : Runs Q γ β) (q : Q) : 0 < newVal W runs q :=
  (W.g_pos q).trans_le (g_le_newVal W runs q)

lemma newVal_le_iSup (W : ValidW A) (runs : Runs Q γ β) (q : Q) :
    newVal W runs q ≤ ⨆ p, newVal W runs p :=
  le_ciSup (Set.finite_range _).bddAbove q

open Classical in
/-- The weights after round `i`: unchanged below level `i` (and at the initial state), the new
value `max (g q) (g q · m)` at level `i`, and the maximum of the new values over all states
above level `i` (a value that keeps validity; it is overwritten by the later rounds). -/
def update (i : ℕ) (W : ValidW A) (runs : Runs Q γ β) : ValidW A where
  h q := if A.level q < i ∨ q = A.init then W.h q
    else if A.level q = i then newVal W runs q else ⨆ p, newVal W runs p
  pos q := by
    split_ifs
    · exact W.pos q
    · exact newVal_pos W runs q
    · exact (newVal_pos W runs A.init).trans_le (newVal_le_iSup W runs A.init)
  mono := by
    intro p a q hδ
    have hlev := A.level_δ hδ
    have hq0 : q ≠ A.init := by
      rintro rfl
      rw [A.level_init] at hlev
      omega
    by_cases h1 : A.level q < i
    · have hq1 : A.level q < i ∨ q = A.init := Or.inl h1
      have hp1 : A.level p < i ∨ p = A.init := Or.inl (by omega)
      rw [ite_eq_left hq1, ite_eq_left hp1]
      exact W.mono hδ
    · have hq1 : ¬ (A.level q < i ∨ q = A.init) := by
        rintro (h | h)
        exacts [h1 h, hq0 h]
      rw [ite_eq_right hq1]
      by_cases h2 : A.level q = i
      · have hp1 : A.level p < i ∨ p = A.init := Or.inl (by omega)
        rw [ite_eq_left h2, ite_eq_left hp1]
        exact (W.le_g hδ).trans (g_le_newVal W runs q)
      · rw [ite_eq_right h2]
        split_ifs with h3 h4
        · rcases h3 with h3 | rfl
          · omega
          · rw [W.init, ← W.g_init]
            exact (g_le_newVal W runs A.init).trans (newVal_le_iSup W runs A.init)
        · exact newVal_le_iSup W runs p
        · exact le_rfl
  init := by rw [ite_eq_left (Or.inr rfl)]; exact W.init

lemma update_h_of_lt {i : ℕ} (W : ValidW A) (runs : Runs Q γ β) {q : Q} (hq : A.level q < i) :
    (update i W runs).h q = W.h q := ite_eq_left (Or.inl hq)

lemma update_h_of_eq {i : ℕ} (hi : 0 < i) (W : ValidW A) (runs : Runs Q γ β) {q : Q}
    (hq : A.level q = i) :
    (update i W runs).h q
      = max (W.g q) (W.g q * med fun b => (∑ j, (runs b j q : ℝ)) / β) := by
  classical
  have h1 : ¬ (A.level q < i ∨ q = A.init) := by
    rintro (h | rfl)
    · omega
    · rw [A.level_init] at hq
      omega
  show (if A.level q < i ∨ q = A.init then W.h q
    else if A.level q = i then newVal W runs q else ⨆ p, newVal W runs p) = _
  rw [ite_eq_right h1, ite_eq_left hq]
  rfl

end Update

/-! ## The process -/

section Process

variable [Finite α] [Finite Q]

/-- The model of the size law of one generation run of `i` levels under the weights `W'`: the
numbers of retained nodes of the canonical tree with the coin measure of `W'`, at the states of
level at most `i` (and `0` above). -/
def Gmodel (A : LNFA α Q) (I : Indep α) (i : ℕ) (W' : ValidW A) : Measure (Q → ℕ) :=
  (A.canonTree I W'.h W'.pos W'.mono).coins.map fun ξ q =>
    if A.level q ≤ i then (A.canonTree I W'.h W'.pos W'.mono).count (A.nodesAt I q) ξ else 0

/-- The number of membership queries of round `i`: for each run, the sum over the transitions
`τ` whose target has level at most `i` of the size of the set of the source of `τ`. -/
def roundCost (A : LNFA α Q) {γ β : ℕ} (i : ℕ) (runs : Runs Q γ β) : ℕ :=
  ∑ b, ∑ j, ∑ τ : A.Trans, if A.level τ.1.2.2 ≤ i then runs b j τ.1.1 else 0

/-- The state of the counter: the current weights and the number of queries made so far. -/
structure CState (A : LNFA α Q) where
  /-- the current weights -/
  weights : ValidW A
  /-- the number of membership queries made so far -/
  cost : ℕ

/-- The discrete σ-algebra on the states of the counter. -/
instance CState.instMeasurableSpace (A : LNFA α Q) : MeasurableSpace (CState A) := ⊤

instance CState.instDiscreteMeasurableSpace (A : LNFA α Q) :
    DiscreteMeasurableSpace (CState A) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

variable {A : LNFA α Q}

/-- The step of round `i` from the state `s` with the round randomness `runs`. -/
def stepState {γ β : ℕ} (i : ℕ) (s : CState A) (runs : Runs Q γ β) : CState A :=
  ⟨update i s.weights runs, s.cost + A.roundCost i runs⟩

/-- The law of the state of the counter after `i` rounds. -/
def counterLaw (G : ℕ → ValidW A → Measure (Q → ℕ)) (γ β : ℕ) : ℕ → Measure (CState A)
  | 0 => Measure.dirac ⟨ValidW.ones, 0⟩
  | i + 1 => (counterLaw G γ β i).bind fun s =>
      (roundLaw G γ β (i + 1) s.weights).map fun runs =>
        ⟨update (i + 1) s.weights runs, s.cost + A.roundCost (i + 1) runs⟩

@[simp] lemma counterLaw_zero (G : ℕ → ValidW A → Measure (Q → ℕ)) (γ β : ℕ) :
    counterLaw G γ β 0 = Measure.dirac ⟨ValidW.ones, 0⟩ := rfl

lemma counterLaw_succ (G : ℕ → ValidW A → Measure (Q → ℕ)) (γ β i : ℕ) :
    counterLaw G γ β (i + 1) = (counterLaw G γ β i).bind fun s =>
      (roundLaw G γ β (i + 1) s.weights).map (stepState (i + 1) s) := rfl

end Process

/-! ## Probability measures and congruence -/

section Prob

variable [Finite α] [Finite Q] {A : LNFA α Q}

instance Gmodel_prob (I : Indep α) (i : ℕ) (W' : ValidW A) :
    IsProbabilityMeasure (A.Gmodel I i W') := by
  unfold Gmodel
  infer_instance

instance roundLaw_prob (G : ℕ → ValidW A → Measure (Q → ℕ)) [∀ i W, IsProbabilityMeasure (G i W)]
    (γ β i : ℕ) (W : ValidW A) : IsProbabilityMeasure (roundLaw G γ β i W) := by
  unfold roundLaw
  infer_instance

/-- The law of the state of the counter is a probability measure, as soon as every size law
`G i W'` is a probability measure. -/
instance counterLaw_prob (G : ℕ → ValidW A → Measure (Q → ℕ))
    [∀ i W, IsProbabilityMeasure (G i W)] (γ β i : ℕ) :
    IsProbabilityMeasure (counterLaw G γ β i) := by
  induction i with
  | zero =>
    rw [counterLaw_zero]
    infer_instance
  | succ i ih =>
    rw [counterLaw_succ]
    exact isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
      (ae_of_all _ fun s => inferInstance)

/-- **L4, congruence.** The law of the counter only depends on the size law `G`. -/
theorem counterLaw_congr {G₁ G₂ : ℕ → ValidW A → Measure (Q → ℕ)} (h : G₁ = G₂) (γ β i : ℕ) :
    counterLaw G₁ γ β i = counterLaw G₂ γ β i := by
  rw [h]

/-- **L4, pointwise form.** -/
theorem counterLaw_congr' {G₁ G₂ : ℕ → ValidW A → Measure (Q → ℕ)}
    (h : ∀ i W, G₁ i W = G₂ i W) (γ β i : ℕ) :
    counterLaw G₁ γ β i = counterLaw G₂ γ β i :=
  counterLaw_congr (funext fun i => funext fun W => h i W) γ β i

/-- **L4, sharper form.** The law of the counter only depends on the size laws of the working
weights of the rounds `1, 2, …`. -/
theorem counterLaw_congr_work {G₁ G₂ : ℕ → ValidW A → Measure (Q → ℕ)}
    (h : ∀ i W, G₁ (i + 1) (work (i + 1) W) = G₂ (i + 1) (work (i + 1) W)) (γ β i : ℕ) :
    counterLaw G₁ γ β i = counterLaw G₂ γ β i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hr : ∀ s : CState A,
        roundLaw G₁ γ β (i + 1) s.weights = roundLaw G₂ γ β (i + 1) s.weights := fun s => by
      unfold roundLaw
      rw [h]
    rw [counterLaw_succ, counterLaw_succ, ih]
    simp_rw [hr]

end Prob

/-! ## Accuracy of one round -/

section Accuracy

variable [Finite α] [Finite Q] {A : LNFA α Q} {I : Indep α}

/-- The weights `W` are `ε`-accurate at the state `q`. -/
def AccAt (I : Indep α) (ε : ℝ) (W : ValidW A) (q : Q) : Prop :=
  (1 - ε) * (A.C I q : ℝ) ≤ W.h q ∧ W.h q ≤ (1 + ε) * (A.C I q : ℝ)

/-- The weights `W` are `ε`-accurate up to level `i`. -/
def AccUpTo (I : Indep α) (ε : ℝ) (i : ℕ) (W : ValidW A) : Prop :=
  ∀ q, A.level q ≤ i → AccAt I ε W q

omit [Finite α] [Finite Q] in
/-- The initial state is reached by exactly one trace. -/
lemma C_init (A : LNFA α Q) (I : Indep α) : A.C I A.init = 1 := by
  have h : A.traces I A.init = {1} := by
    ext t
    rw [Set.mem_singleton_iff]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [(hw.eq_init_of_level A.level_init).2]
      rfl
    · rintro rfl
      exact ⟨[], Reach.nil, rfl⟩
  rw [C, h, Set.ncard_singleton]

omit [Finite Q] in
lemma C_pos_of_nonempty {q : Q} (h : (A.traces I q).Nonempty) : 0 < A.C I q :=
  (Set.ncard_pos (A.traces_finite I q)).2 h

omit [Finite α] [Finite Q] in
/-- A factorization bound is at least `1`: the trivial factorization `t = 1 · t`. -/
lemma one_le_factBound {K : ℕ} (hreach : ∀ q, (A.traces I q).Nonempty)
    (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t) : 1 ≤ K := by
  obtain ⟨t, ht⟩ := hreach A.init
  obtain ⟨hfin, hcard⟩ := hK A.init 0 (Nat.zero_le _) t ht
  have hmem : ((1 : Trace I), t) ∈ {p : Trace I × Trace I | p.1.length = 0 ∧ p.1 * p.2 = t} :=
    ⟨Trace.length_one, one_mul t⟩
  have := (Set.ncard_pos hfin).2 ⟨_, hmem⟩
  omega

/-- If the weights are at most `(1 + ε) C` below level `i`, then `g(q) ≤ (1 + ε) C(q)` at every
reachable state `q` of level `i`. -/
lemma g_le_of_acc (hreach : ∀ q, (A.traces I q).Nonempty) {ε : ℝ} (hε0 : 0 ≤ ε) {i : ℕ}
    (W : ValidW A) (hacc : ∀ p, A.level p < i → W.h p ≤ (1 + ε) * (A.C I p : ℝ)) {q : Q}
    (hq : A.level q = i) : W.g q ≤ (1 + ε) * (A.C I q : ℝ) := by
  have hCq : (1 : ℝ) ≤ A.C I q := by exact_mod_cast C_pos_of_nonempty (hreach q)
  refine W.g_le (by nlinarith) fun p a hδ => ?_
  have hp : A.level p < i := by
    rw [← hq, A.level_δ hδ]
    exact Nat.lt_succ_self _
  have hC : (A.C I p : ℝ) ≤ A.C I q := by exact_mod_cast C_mono hδ
  exact (hacc p hp).trans (mul_le_mul_of_nonneg_left hC (by linarith))

/-- **The spread hypothesis for the working weights of a round.**  If the weights are at most
`(1 + ε) C` below level `i`, then for every state `q` of level `i` the canonical tree with the
working weights of round `i` satisfies `WTree.Spread` for the target set `nodesAt q`, with common
weight `g(q)`, spread constant `Λ = (1 + ε) K C(q) / g(q)` and path loss `i`. -/
theorem work_spread (hreach : ∀ q, (A.traces I q).Nonempty) {ε : ℝ} (hε0 : 0 ≤ ε) {K : ℕ}
    (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t) {i : ℕ} (W : ValidW A)
    (hacc : ∀ p, A.level p < i → W.h p ≤ (1 + ε) * (A.C I p : ℝ)) {q : Q}
    (hq : A.level q = i) :
    ((work i W).tree I).Spread (A.nodesAt I q) (W.g q)
      ((1 + ε) * K * (A.C I q : ℝ) / W.g q) i := by
  classical
  have hgpos := W.g_pos q
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast one_le_factBound hreach hK
  have hgle := g_le_of_acc hreach hε0 W hacc hq
  have hdesc : ∀ y, ((work i W).tree I).desc (A.nodesAt I q) y ≠ 0 →
      ∃ x ∈ A.nodesAt I q, ((work i W).tree I).Anc y x ∧ A.level y.state ≤ i := by
    intro y hy
    obtain ⟨x, hx, hyx⟩ := TreeAux.exists_of_desc_ne_zero _ hy
    have hle : A.level y.state ≤ A.level x.state := TreeAux.depth_le_of_anc _ hyx
    refine ⟨x, hx, hyx, ?_⟩
    rw [← hq, ← mem_nodesAt.1 hx]
    exact hle
  refine ⟨hgpos, fun x hx => ?_, fun a => ?_, fun p => ?_⟩
  · show (work i W).h x.state = W.g q
    rw [mem_nodesAt.1 hx, work_h_of_eq W hq]
  · rw [div_mul_cancel₀ _ hgpos.ne']
    show (work i W).h a.state * (((work i W).tree I).desc (A.nodesAt I q) a : ℝ) ≤ _
    by_cases hD : ((work i W).tree I).desc (A.nodesAt I q) a = 0
    · rw [hD, Nat.cast_zero, mul_zero]
      positivity
    · obtain ⟨x, hx, hax, hlev⟩ := hdesc a hD
      rcases lt_or_eq_of_le hlev with hlt | heq
      · rw [work_h_of_lt W hlt]
        have h5 : (A.C I a.state : ℝ) * (((work i W).tree I).desc (A.nodesAt I q) a : ℝ)
            ≤ K * A.C I q := by
          exact_mod_cast card_mul_desc_le (work i W).h (work i W).pos (work i W).mono K a q
            (hK q _ (hq ▸ hlev))
        calc W.h a.state * (((work i W).tree I).desc (A.nodesAt I q) a : ℝ)
            ≤ (1 + ε) * (A.C I a.state : ℝ)
                * (((work i W).tree I).desc (A.nodesAt I q) a : ℝ) :=
              mul_le_mul_of_nonneg_right (hacc _ hlt) (Nat.cast_nonneg _)
          _ = (1 + ε) * ((A.C I a.state : ℝ)
                * (((work i W).tree I).desc (A.nodesAt I q) a : ℝ)) := by ring
          _ ≤ (1 + ε) * (K * A.C I q) := mul_le_mul_of_nonneg_left h5 (by linarith)
          _ = (1 + ε) * K * A.C I q := by ring
      · have key : ∀ y ∈ A.nodesAt I q, ((work i W).tree I).Anc a y → y = a := by
          intro y hy hay
          refine (TreeAux.anc_depth_inj _ hay (((work i W).tree I).anc_refl y) ?_).symm
          show A.level a.state = A.level y.state
          rw [heq, mem_nodesAt.1 hy, hq]
        have hd1 : (((work i W).tree I).desc (A.nodesAt I q) a : ℝ) ≤ 1 := by
          have : ((work i W).tree I).desc (A.nodesAt I q) a ≤ 1 := by
            unfold WTree.desc
            refine Finset.card_le_one.2 fun y hy z hz => ?_
            obtain ⟨hy1, hy2⟩ := Finset.mem_filter.1 hy
            obtain ⟨hz1, hz2⟩ := Finset.mem_filter.1 hz
            rw [key y hy1 hy2, key z hz1 hz2]
          exact_mod_cast this
        have hxa : x = a := key x hx hax
        have haq : a.state = q := by rw [← hxa]; exact mem_nodesAt.1 hx
        rw [haq, work_h_of_eq W hq]
        have h0 : 0 ≤ (1 + ε) * (A.C I q : ℝ) := by positivity
        calc W.g q * (((work i W).tree I).desc (A.nodesAt I q) a : ℝ)
            ≤ W.g q * 1 := mul_le_mul_of_nonneg_left hd1 hgpos.le
          _ = W.g q := mul_one _
          _ ≤ (1 + ε) * (A.C I q : ℝ) := hgle
          _ ≤ (1 + ε) * K * A.C I q := by nlinarith
  · exact TreeAux.loss_le ((work i W).tree I) (A.nodesAt I q) i
      (fun y hy => by obtain ⟨_, _, _, h⟩ := hdesc y hy; exact h) p

/-- The vector of the set sizes of the run with coins `ξ`, at the states of level at most `i`. -/
def sizes (I : Indep α) (i : ℕ) (W' : ValidW A) (ξ : A.Node I → Bool) (q : Q) : ℕ :=
  if A.level q ≤ i then (W'.tree I).count (A.nodesAt I q) ξ else 0

lemma Gmodel_eq (I : Indep α) (i : ℕ) (W' : ValidW A) :
    A.Gmodel I i W' = (W'.tree I).coins.map (sizes I i W') := rfl

omit [Finite α] [Finite Q] in
/-- The product of pushforwards is the pushforward of the product, for `γ` batches of `β`
independent runs. -/
lemma pi_pi_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X)
    [IsProbabilityMeasure μ] {f : X → Y} (hf : Measurable f) (γ β : ℕ) :
    (Measure.pi fun _ : Fin γ => Measure.pi fun _ : Fin β => μ.map f)
      = (Measure.pi fun _ : Fin γ => Measure.pi fun _ : Fin β => μ).map
          fun ω b j => f (ω b j) := by
  have h1 : (Measure.pi fun _ : Fin β => μ.map f)
      = (Measure.pi fun _ : Fin β => μ).map fun x j => f (x j) :=
    (Measure.pi_map_pi (μ := fun _ : Fin β => μ) (f := fun _ => f)
      fun _ => hf.aemeasurable).symm
  rw [h1]
  have hf2 : Measurable fun (x : Fin β → X) (j : Fin β) => f (x j) :=
    Measurable.of_eval fun j => hf.comp (measurable_pi_apply j)
  exact (Measure.pi_map_pi (μ := fun _ : Fin γ => Measure.pi fun _ : Fin β => μ)
    (f := fun _ => fun (x : Fin β → X) j => f (x j)) fun _ => hf2.aemeasurable).symm

/-- The round law of the model is the pushforward of the coins of `γ · β` independent runs. -/
lemma roundLaw_Gmodel (I : Indep α) (γ β i : ℕ) (W : ValidW A) :
    roundLaw (A.Gmodel I) γ β i W
      = (Measure.pi fun _ : Fin γ => Measure.pi fun _ : Fin β =>
          ((work i W).tree I).coins).map fun ω b j => sizes I i (work i W) (ω b j) :=
  pi_pi_map _ Measurable.of_discrete γ β

/-- **L1: one round, fixed weights.**  If the weights `W` are `ε`-accurate below level `i ≥ 1`,
then for every state `q` of level `i` the weight of `q` after round `i` is `ε`-accurate, except
with probability `(√(7/16))^γ`. -/
theorem round_accurate {n : ℕ} (hn : ∀ q, A.level q ≤ n) (hreach : ∀ q, (A.traces I q).Nonempty)
    {ε : ℝ} (hε0 : 0 < ε) {K : ℕ}
    (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t) {β : ℕ} (hβ1 : 1 ≤ β)
    (hβ : 8 * (1 + ε) * K * n ≤ β * ε ^ 2) (γ : ℕ) {i : ℕ} (hi : 1 ≤ i) (W : ValidW A)
    (hacc : ∀ p, A.level p < i →
      (1 - ε) * (A.C I p : ℝ) ≤ W.h p ∧ W.h p ≤ (1 + ε) * (A.C I p : ℝ))
    {q : Q} (hq : A.level q = i) :
    (roundLaw (A.Gmodel I) γ β i W).real
        {runs | ¬ ((1 - ε) * (A.C I q : ℝ) ≤ (update i W runs).h q
          ∧ (update i W runs).h q ≤ (1 + ε) * (A.C I q : ℝ))}
      ≤ Real.sqrt (7 / 16) ^ γ := by
  classical
  have hsp := work_spread hreach hε0.le hK W (fun p hp => (hacc p hp).2) hq
  have hgle := g_le_of_acc hreach hε0.le W (fun p hp => (hacc p hp).2) hq
  have hgpos := W.g_pos q
  have hCq : (0 : ℝ) < A.C I q := by exact_mod_cast C_pos_of_nonempty (hreach q)
  have hroot : ((work i W).tree I).w ((work i W).tree I).root = 1 := (work i W).init
  have hcard : ((A.nodesAt I q).card : ℝ) = A.C I q := by rw [card_nodesAt]
  have hμ : 0 < ((A.nodesAt I q).card : ℝ) * ((work i W).tree I).w ((work i W).tree I).root
      / W.g q := by
    rw [hcard, hroot]
    positivity
  have hβε : 8 * ((1 + ε) * K * (A.C I q : ℝ) / W.g q * (i : ℝ))
      ≤ β * ε ^ 2 * (((A.nodesAt I q).card : ℝ)
        * ((work i W).tree I).w ((work i W).tree I).root / W.g q) := by
    rw [hcard, hroot]
    have hin : (i : ℝ) ≤ n := by exact_mod_cast hq ▸ hn q
    have h8 : 8 * (1 + ε) * K * i ≤ β * ε ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_left hin (by positivity)) hβ
    have hr : 0 ≤ (A.C I q : ℝ) / W.g q := by positivity
    calc 8 * ((1 + ε) * K * (A.C I q : ℝ) / W.g q * (i : ℝ))
        = 8 * (1 + ε) * K * i * ((A.C I q : ℝ) / W.g q) := by ring
      _ ≤ β * ε ^ 2 * ((A.C I q : ℝ) / W.g q) := mul_le_mul_of_nonneg_right h8 hr
      _ = β * ε ^ 2 * ((A.C I q : ℝ) * 1 / W.g q) := by ring
  have hfail := ((work i W).tree I).median_of_means_count_fail hsp γ hε0 hμ hβ1 hβε
  rw [roundLaw_Gmodel, map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete]
  refine (measureReal_mono ?_).trans hfail
  intro ω hω
  have hω' : ¬ ((1 - ε) * (A.C I q : ℝ)
        ≤ (update i W fun b j => sizes I i (work i W) (ω b j)).h q
      ∧ (update i W fun b j => sizes I i (work i W) (ω b j)).h q
        ≤ (1 + ε) * (A.C I q : ℝ)) := hω
  have hbm : (fun b => (∑ j, ((sizes I i (work i W) (ω b j) q : ℕ) : ℝ)) / β)
      = fun b => ((work i W).tree I).batchMean (A.nodesAt I q) β (ω b) := by
    funext b
    simp only [sizes, ite_eq_left hq.le, WTree.batchMean]
  have hupd : (update i W fun b j => sizes I i (work i W) (ω b j)).h q
      = max (W.g q) (W.g q * med fun b =>
          ((work i W).tree I).batchMean (A.nodesAt I q) β (ω b)) := by
    rw [update_h_of_eq hi W _ hq, hbm]
  refine ⟨med fun b => ((work i W).tree I).batchMean (A.nodesAt I q) β (ω b),
    isMedian_med _, fun hgood => hω' ?_⟩
  rw [hcard, hroot, mul_one] at hgood
  rw [hupd]
  exact ⟨hgood.1.trans (le_max_right _ _), max_le hgle hgood.2⟩


/-! ## Accuracy of the counter: induction over the rounds -/

omit [Finite α] [Finite Q] in
/-- Every valid weight vector is accurate at level `0`: the only state of level `0` is the
initial state, which is reached by one trace and has weight `1`. -/
lemma accUpTo_zero (hreach : ∀ q, (A.traces I q).Nonempty) {ε : ℝ} (hε0 : 0 ≤ ε)
    (W : ValidW A) : AccUpTo I ε 0 W := by
  intro q hq
  obtain ⟨t, w, hw, -⟩ := hreach q
  have hqi : q = A.init := (hw.eq_init_of_level (Nat.le_zero.1 hq)).1
  rw [hqi, AccAt, C_init, W.init, Nat.cast_one, mul_one, mul_one]
  constructor <;> linarith

omit [Finite α] in
/-- **Later rounds do not change the lower levels**: the weights after round `i + 1` agree with
the weights before it at every state of level at most `i`. -/
lemma accAt_update_iff {ε : ℝ} {γ β i : ℕ} (W : ValidW A) (runs : Runs Q γ β) {q : Q}
    (hq : A.level q ≤ i) : AccAt I ε (update (i + 1) W runs) q ↔ AccAt I ε W q := by
  unfold AccAt
  rw [update_h_of_lt W runs (Nat.lt_succ_of_le hq)]

omit [Finite α] in
/-- Accuracy up to level `i + 1` after round `i + 1` implies accuracy up to level `i` before
it. -/
lemma AccUpTo.of_update {ε : ℝ} {γ β i : ℕ} {W : ValidW A} {runs : Runs Q γ β}
    (h : AccUpTo I ε (i + 1) (update (i + 1) W runs)) : AccUpTo I ε i W :=
  fun q hq => (accAt_update_iff W runs hq).1 (h q (Nat.le_succ_of_le hq))

omit [Finite α] [Finite Q] in
private lemma le_ofReal_of_measureReal_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {s : Set Ω} {c : ℝ} (h : μ.real s ≤ c) : μ s ≤ ENNReal.ofReal c :=
  (ofReal_measureReal (measure_ne_top μ s)).ge.trans (ENNReal.ofReal_le_ofReal h)

/-- **One round, union bound over the states of the level.**  If the weights are accurate up to
level `i`, then after round `i + 1` they are accurate up to level `i + 1`, except with
probability `#{q : level q = i + 1} · (√(7/16))^γ`. -/
theorem round_bad_le {n : ℕ} (hn : ∀ q, A.level q ≤ n) (hreach : ∀ q, (A.traces I q).Nonempty)
    {ε : ℝ} (hε0 : 0 < ε) {K : ℕ}
    (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t) {β : ℕ} (hβ1 : 1 ≤ β)
    (hβ : 8 * (1 + ε) * K * n ≤ β * ε ^ 2) (γ i : ℕ) (W : ValidW A) (hW : AccUpTo I ε i W) :
    roundLaw (A.Gmodel I) γ β (i + 1) W {runs | ¬ AccUpTo I ε (i + 1) (update (i + 1) W runs)}
      ≤ ({q : Q | A.level q = i + 1}.ncard : ℝ≥0∞)
        * ENNReal.ofReal (Real.sqrt (7 / 16) ^ γ) := by
  classical
  have hsub : {runs : Runs Q γ β | ¬ AccUpTo I ε (i + 1) (update (i + 1) W runs)}
      ⊆ ⋃ q ∈ (Set.toFinite {q : Q | A.level q = i + 1}).toFinset,
          {runs | ¬ AccAt I ε (update (i + 1) W runs) q} := by
    intro runs hruns
    by_contra hcon
    refine hruns fun q hq => ?_
    rcases Nat.lt_or_ge (A.level q) (i + 1) with hlt | hge
    · exact (accAt_update_iff W runs (Nat.le_of_lt_succ hlt)).2 (hW q (Nat.le_of_lt_succ hlt))
    · by_contra hbad
      exact hcon (Set.mem_iUnion₂.2
        ⟨q, (Set.Finite.mem_toFinset _).2 (le_antisymm hq hge), hbad⟩)
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have hterm : ∀ q ∈ (Set.toFinite {q : Q | A.level q = i + 1}).toFinset,
      roundLaw (A.Gmodel I) γ β (i + 1) W {runs | ¬ AccAt I ε (update (i + 1) W runs) q}
        ≤ ENNReal.ofReal (Real.sqrt (7 / 16) ^ γ) := by
    intro q hq
    have hqe : A.level q = i + 1 := (Set.Finite.mem_toFinset _).1 hq
    exact le_ofReal_of_measureReal_le
      (round_accurate hn hreach hε0 hK hβ1 hβ γ (Nat.succ_le_succ (Nat.zero_le i)) W
        (fun p hp => hW p (Nat.le_of_lt_succ hp)) hqe)
  refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans (le_of_eq ?_)
  rw [nsmul_eq_mul, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]

/-- **Accuracy after `i` rounds.**  After `i` rounds the weights are accurate up to level `i`,
except with probability `#{q : 1 ≤ level q ≤ i} · (√(7/16))^γ`. -/
theorem counterLaw_bad_le {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {ε : ℝ} (hε0 : 0 < ε) {K : ℕ}
    (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t) {β : ℕ} (hβ1 : 1 ≤ β)
    (hβ : 8 * (1 + ε) * K * n ≤ β * ε ^ 2) (γ i : ℕ) :
    counterLaw (A.Gmodel I) γ β i {s | ¬ AccUpTo I ε i s.weights}
      ≤ ({q : Q | 1 ≤ A.level q ∧ A.level q ≤ i}.ncard : ℝ≥0∞)
        * ENNReal.ofReal (Real.sqrt (7 / 16) ^ γ) := by
  induction i with
  | zero =>
    have hmem : (⟨ValidW.ones, 0⟩ : CState A) ∉ {s : CState A | ¬ AccUpTo I ε 0 s.weights} :=
      fun h => h (accUpTo_zero hreach hε0.le _)
    rw [counterLaw_zero, Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Set.indicator_of_notMem hmem]
    exact zero_le
  | succ i ih =>
    have hpt : ∀ s : CState A,
        (roundLaw (A.Gmodel I) γ β (i + 1) s.weights).map (stepState (i + 1) s)
            {s' | ¬ AccUpTo I ε (i + 1) s'.weights}
          ≤ Set.indicator {s : CState A | ¬ AccUpTo I ε i s.weights} 1 s
            + ({q : Q | A.level q = i + 1}.ncard : ℝ≥0∞)
              * ENNReal.ofReal (Real.sqrt (7 / 16) ^ γ) := by
      intro s
      rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
      by_cases hs : AccUpTo I ε i s.weights
      · have hmem : s ∉ {s : CState A | ¬ AccUpTo I ε i s.weights} := fun h => h hs
        rw [Set.indicator_of_notMem hmem, zero_add]
        exact round_bad_le hn hreach hε0 hK hβ1 hβ γ i s.weights hs
      · have hmem : s ∈ {s : CState A | ¬ AccUpTo I ε i s.weights} := hs
        rw [Set.indicator_of_mem hmem]
        exact prob_le_one.trans le_self_add
    have hU : {q : Q | 1 ≤ A.level q ∧ A.level q ≤ i + 1}
        = {q : Q | 1 ≤ A.level q ∧ A.level q ≤ i} ∪ {q : Q | A.level q = i + 1} := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      omega
    have hdisj : Disjoint {q : Q | 1 ≤ A.level q ∧ A.level q ≤ i}
        {q : Q | A.level q = i + 1} := by
      rw [Set.disjoint_left]
      intro q h1 h2
      simp only [Set.mem_ofPred_eq] at h1 h2
      omega
    rw [counterLaw_succ,
      Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable]
    calc ∫⁻ s, (roundLaw (A.Gmodel I) γ β (i + 1) s.weights).map (stepState (i + 1) s)
            {s' | ¬ AccUpTo I ε (i + 1) s'.weights} ∂(counterLaw (A.Gmodel I) γ β i)
        ≤ ∫⁻ s, (Set.indicator {s : CState A | ¬ AccUpTo I ε i s.weights} 1 s
            + ({q : Q | A.level q = i + 1}.ncard : ℝ≥0∞)
              * ENNReal.ofReal (Real.sqrt (7 / 16) ^ γ)) ∂(counterLaw (A.Gmodel I) γ β i) :=
          lintegral_mono hpt
      _ = counterLaw (A.Gmodel I) γ β i {s | ¬ AccUpTo I ε i s.weights}
            + ({q : Q | A.level q = i + 1}.ncard : ℝ≥0∞)
              * ENNReal.ofReal (Real.sqrt (7 / 16) ^ γ) := by
          rw [lintegral_add_right _ measurable_const,
            lintegral_indicator_one MeasurableSet.of_discrete, lintegral_const, measure_univ,
            mul_one]
      _ ≤ ({q : Q | 1 ≤ A.level q ∧ A.level q ≤ i}.ncard : ℝ≥0∞)
              * ENNReal.ofReal (Real.sqrt (7 / 16) ^ γ)
            + ({q : Q | A.level q = i + 1}.ncard : ℝ≥0∞)
              * ENNReal.ofReal (Real.sqrt (7 / 16) ^ γ) := by
          gcongr
      _ = ({q : Q | 1 ≤ A.level q ∧ A.level q ≤ i + 1}.ncard : ℝ≥0∞)
              * ENNReal.ofReal (Real.sqrt (7 / 16) ^ γ) := by
          rw [hU, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), Nat.cast_add,
            add_mul]

/-- **L2, main theorem: accuracy of the counter.**  After `n` rounds the weights are
`ε`-accurate at every state, except with probability `|Q| · (√(7/16))^γ`. -/
theorem counter_accurate {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {ε : ℝ} (hε0 : 0 < ε) {K : ℕ}
    (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t) {β : ℕ} (hβ1 : 1 ≤ β)
    (hβ : 8 * (1 + ε) * K * n ≤ β * ε ^ 2) (γ : ℕ) :
    (counterLaw (A.Gmodel I) γ β n).real
        {s | ¬ ∀ q, (1 - ε) * (A.C I q : ℝ) ≤ s.weights.h q
          ∧ s.weights.h q ≤ (1 + ε) * (A.C I q : ℝ)}
      ≤ (Nat.card Q : ℝ) * Real.sqrt (7 / 16) ^ γ := by
  have hset : {s : CState A | ¬ ∀ q, (1 - ε) * (A.C I q : ℝ) ≤ s.weights.h q
        ∧ s.weights.h q ≤ (1 + ε) * (A.C I q : ℝ)}
      = {s | ¬ AccUpTo I ε n s.weights} := by
    ext s
    exact not_congr ⟨fun h q _ => h q, fun h q => h q (hn q)⟩
  rw [hset]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  refine (counterLaw_bad_le hn hreach hε0 hK hβ1 hβ γ n).trans ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  gcongr
  exact Set.ncard_le_card _


/-! ## The expected number of membership queries -/

omit [Finite α] in
/-- **Marginals of the round law.**  Every run of a round has the size law `G i (work i W)`. -/
lemma lintegral_roundLaw_eval (G : ℕ → ValidW A → Measure (Q → ℕ))
    [∀ i W, IsProbabilityMeasure (G i W)] (γ β i : ℕ) (W : ValidW A) (b : Fin γ) (j : Fin β)
    (f : (Q → ℕ) → ℝ≥0∞) :
    ∫⁻ runs, f (runs b j) ∂(roundLaw G γ β i W) = ∫⁻ x, f x ∂(G i (work i W)) := by
  have h1 := measurePreserving_eval
    (fun _ : Fin γ => Measure.pi fun _ : Fin β => G i (work i W)) b
  have h2 := measurePreserving_eval (fun _ : Fin β => G i (work i W)) j
  exact (h2.comp h1).lintegral_comp (f := f) Measurable.of_discrete

/-- **Expected set size.**  Under the model, the expected size of the set of a state `p` of
level at most `i` is `C(p) / h'(p)` (exact mean of the number of retained nodes; the root has
weight `1`). -/
lemma lintegral_Gmodel_eval (I : Indep α) (i : ℕ) (W' : ValidW A) {p : Q}
    (hp : A.level p ≤ i) :
    ∫⁻ x, (x p : ℝ≥0∞) ∂(A.Gmodel I i W') = ENNReal.ofReal ((A.C I p : ℝ) / W'.h p) := by
  have h1 : ∀ ξ : A.Node I → Bool, ((sizes I i W' ξ p : ℕ) : ℝ≥0∞)
      = ENNReal.ofReal (((W'.tree I).count (A.nodesAt I p) ξ : ℕ) : ℝ) := by
    intro ξ
    rw [sizes, ite_eq_left hp, ENNReal.ofReal_natCast]
  have h2 : ∫ ξ, (((W'.tree I).count (A.nodesAt I p) ξ : ℕ) : ℝ) ∂(W'.tree I).coins
      = (A.C I p : ℝ) / W'.h p := by
    rw [(W'.tree I).integral_count (hq := W'.h p)
      (fun x hx => by show W'.h x.state = W'.h p; rw [mem_nodesAt.1 hx]), card_nodesAt]
    show (A.C I p : ℝ) * W'.h A.init / W'.h p = _
    rw [W'.init, mul_one]
  rw [Gmodel_eq, lintegral_map Measurable.of_discrete Measurable.of_discrete]
  simp_rw [h1]
  rw [← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
    (ae_of_all _ fun ξ => Nat.cast_nonneg _), h2]

/-- The transitions into the levels at most `i` (the set `T_{≤ i}` of the paper). -/
def transUpTo (A : LNFA α Q) (i : ℕ) : Finset A.Trans :=
  Finset.univ.filter fun τ => A.level τ.1.2.2 ≤ i

/-- **Expected cost of one round.**  If `(1 - ε) C(p) ≤ h(p)` at every state `p` of level at
most `i`, then round `i + 1` makes at most `γ β |T_{≤ i+1}| / (1 - ε)` membership queries in
expectation, where `T_{≤ i+1}` is the set of the transitions into the levels at most `i + 1`. -/
theorem lintegral_roundCost_le_transUpTo {ε : ℝ} (hε1 : ε < 1) (γ β i : ℕ) (W : ValidW A)
    (hW : ∀ p, A.level p ≤ i → (1 - ε) * (A.C I p : ℝ) ≤ W.h p) :
    ∫⁻ runs, (A.roundCost (i + 1) runs : ℝ≥0∞) ∂(roundLaw (A.Gmodel I) γ β (i + 1) W)
      ≤ ENNReal.ofReal ((γ * β * (A.transUpTo (i + 1)).card : ℝ) / (1 - ε)) := by
  have hε : 0 < 1 - ε := by linarith
  have hterm : ∀ (b : Fin γ) (j : Fin β) (τ : A.Trans),
      ∫⁻ runs : Runs Q γ β,
          (((if A.level τ.1.2.2 ≤ i + 1 then runs b j τ.1.1 else 0 : ℕ)) : ℝ≥0∞)
          ∂(roundLaw (A.Gmodel I) γ β (i + 1) W)
        ≤ if A.level τ.1.2.2 ≤ i + 1 then ENNReal.ofReal (1 / (1 - ε)) else 0 := by
    intro b j τ
    by_cases hτ : A.level τ.1.2.2 ≤ i + 1
    · have hp : A.level τ.1.1 ≤ i := by
        have := A.level_δ τ.2
        omega
      simp only [hτ, ↓reduceIte]
      refine (lintegral_roundLaw_eval (A.Gmodel I) γ β (i + 1) W b j
        (fun x => (x τ.1.1 : ℝ≥0∞))).trans_le ?_
      rw [lintegral_Gmodel_eval I (i + 1) (work (i + 1) W) (Nat.le_succ_of_le hp),
        work_h_of_lt W (Nat.lt_succ_of_le hp)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_le_div_iff₀ (W.pos _) hε, one_mul, mul_comm]
      exact hW _ hp
    · simp only [hτ, ↓reduceIte, Nat.cast_zero, lintegral_zero]
      exact le_rfl
  have hcast : ∀ runs : Runs Q γ β, (A.roundCost (i + 1) runs : ℝ≥0∞)
      = ∑ b, ∑ j, ∑ τ : A.Trans,
          (((if A.level τ.1.2.2 ≤ i + 1 then runs b j τ.1.1 else 0 : ℕ)) : ℝ≥0∞) := by
    intro runs
    simp only [roundCost, Nat.cast_sum]
  have hsum : ∫⁻ runs, (A.roundCost (i + 1) runs : ℝ≥0∞)
        ∂(roundLaw (A.Gmodel I) γ β (i + 1) W)
      = ∑ b : Fin γ, ∑ j : Fin β, ∑ τ : A.Trans, ∫⁻ runs : Runs Q γ β,
          (((if A.level τ.1.2.2 ≤ i + 1 then runs b j τ.1.1 else 0 : ℕ)) : ℝ≥0∞)
          ∂(roundLaw (A.Gmodel I) γ β (i + 1) W) := by
    simp_rw [hcast]
    rw [lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
  rw [hsum]
  calc ∑ b : Fin γ, ∑ j : Fin β, ∑ τ : A.Trans, ∫⁻ runs : Runs Q γ β,
          (((if A.level τ.1.2.2 ≤ i + 1 then runs b j τ.1.1 else 0 : ℕ)) : ℝ≥0∞)
          ∂(roundLaw (A.Gmodel I) γ β (i + 1) W)
      ≤ ∑ _b : Fin γ, ∑ _j : Fin β, ∑ τ : A.Trans,
          (if A.level τ.1.2.2 ≤ i + 1 then ENNReal.ofReal (1 / (1 - ε)) else 0) :=
        Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun j _ =>
          Finset.sum_le_sum fun τ _ => hterm b j τ
    _ = ENNReal.ofReal ((γ * β * (A.transUpTo (i + 1)).card : ℝ) / (1 - ε)) := by
        have hnat : (γ * β * (A.transUpTo (i + 1)).card : ℝ) / (1 - ε)
            = ((γ * β * (A.transUpTo (i + 1)).card : ℕ) : ℝ) * (1 / (1 - ε)) := by
          push_cast
          ring
        rw [hnat, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        simp only [← Finset.sum_filter, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        unfold transUpTo
        push_cast
        ring

/-- **Expected cost of one round**, with the number of all transitions. -/
theorem lintegral_roundCost_le {ε : ℝ} (hε1 : ε < 1) (γ β i : ℕ) (W : ValidW A)
    (hW : ∀ p, A.level p ≤ i → (1 - ε) * (A.C I p : ℝ) ≤ W.h p) :
    ∫⁻ runs, (A.roundCost (i + 1) runs : ℝ≥0∞) ∂(roundLaw (A.Gmodel I) γ β (i + 1) W)
      ≤ ENNReal.ofReal ((γ * β * Fintype.card A.Trans : ℝ) / (1 - ε)) := by
  have hε : 0 < 1 - ε := by linarith
  have hc : ((A.transUpTo (i + 1)).card : ℝ) ≤ Fintype.card A.Trans := by
    exact_mod_cast Finset.card_le_univ _
  exact (lintegral_roundCost_le_transUpTo hε1 γ β i W hW).trans
    (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by positivity)) hε.le))

open Classical in
/-- **Expected cost after `i` rounds.**  The expected number of membership queries of the first
`i` rounds, on the event that the weights are accurate up to level `i`, is at most
`i · γ β |T| / (1 - ε)`. -/
theorem lintegral_cost_le {ε : ℝ} (hε1 : ε < 1) (γ β i : ℕ) :
    ∫⁻ s, (s.cost : ℝ≥0∞) * (if AccUpTo I ε i s.weights then 1 else 0)
        ∂(counterLaw (A.Gmodel I) γ β i)
      ≤ (i : ℝ≥0∞) * ENNReal.ofReal ((γ * β * Fintype.card A.Trans : ℝ) / (1 - ε)) := by
  induction i with
  | zero =>
    rw [counterLaw_zero, lintegral_dirac' _ Measurable.of_discrete]
    simp
  | succ i ih =>
    have hpt : ∀ s : CState A,
        ∫⁻ s', (s'.cost : ℝ≥0∞) * (if AccUpTo I ε (i + 1) s'.weights then 1 else 0)
            ∂((roundLaw (A.Gmodel I) γ β (i + 1) s.weights).map (stepState (i + 1) s))
          ≤ (s.cost : ℝ≥0∞) * (if AccUpTo I ε i s.weights then 1 else 0)
            + ENNReal.ofReal ((γ * β * Fintype.card A.Trans : ℝ) / (1 - ε)) := by
      intro s
      rw [lintegral_map Measurable.of_discrete Measurable.of_discrete]
      by_cases hs : AccUpTo I ε i s.weights
      · rw [ite_eq_left hs, mul_one]
        calc ∫⁻ runs, ((stepState (i + 1) s runs).cost : ℝ≥0∞)
                * (if AccUpTo I ε (i + 1) (stepState (i + 1) s runs).weights then 1 else 0)
                ∂(roundLaw (A.Gmodel I) γ β (i + 1) s.weights)
            ≤ ∫⁻ runs, ((s.cost : ℝ≥0∞) + (A.roundCost (i + 1) runs : ℝ≥0∞))
                ∂(roundLaw (A.Gmodel I) γ β (i + 1) s.weights) := by
              refine lintegral_mono fun runs => ?_
              show ((s.cost + A.roundCost (i + 1) runs : ℕ) : ℝ≥0∞) * _ ≤ _
              rw [Nat.cast_add]
              split_ifs
              · rw [mul_one]
              · rw [mul_zero]
                exact zero_le
          _ = (s.cost : ℝ≥0∞) + ∫⁻ runs, (A.roundCost (i + 1) runs : ℝ≥0∞)
                ∂(roundLaw (A.Gmodel I) γ β (i + 1) s.weights) := by
              rw [lintegral_add_right _ Measurable.of_discrete, lintegral_const, measure_univ,
                mul_one]
          _ ≤ (s.cost : ℝ≥0∞)
                + ENNReal.ofReal ((γ * β * Fintype.card A.Trans : ℝ) / (1 - ε)) := by
              gcongr
              exact lintegral_roundCost_le hε1 γ β i s.weights fun p hp => (hs p hp).1
      · have hzero : ∀ runs : Runs Q γ β, ((stepState (i + 1) s runs).cost : ℝ≥0∞)
            * (if AccUpTo I ε (i + 1) (stepState (i + 1) s runs).weights then 1 else 0)
            = 0 := by
          intro runs
          have hn : ¬ AccUpTo I ε (i + 1) (stepState (i + 1) s runs).weights :=
            fun h => hs (AccUpTo.of_update h)
          rw [ite_eq_right hn, mul_zero]
        simp_rw [hzero]
        rw [lintegral_zero]
        exact zero_le
    rw [counterLaw_succ, Measure.lintegral_bind Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable]
    calc ∫⁻ s, ∫⁻ s', (s'.cost : ℝ≥0∞) * (if AccUpTo I ε (i + 1) s'.weights then 1 else 0)
            ∂((roundLaw (A.Gmodel I) γ β (i + 1) s.weights).map (stepState (i + 1) s))
            ∂(counterLaw (A.Gmodel I) γ β i)
        ≤ ∫⁻ s, ((s.cost : ℝ≥0∞) * (if AccUpTo I ε i s.weights then 1 else 0)
            + ENNReal.ofReal ((γ * β * Fintype.card A.Trans : ℝ) / (1 - ε)))
            ∂(counterLaw (A.Gmodel I) γ β i) := lintegral_mono hpt
      _ = ∫⁻ s, (s.cost : ℝ≥0∞) * (if AccUpTo I ε i s.weights then 1 else 0)
            ∂(counterLaw (A.Gmodel I) γ β i)
            + ENNReal.ofReal ((γ * β * Fintype.card A.Trans : ℝ) / (1 - ε)) := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ (i : ℝ≥0∞) * ENNReal.ofReal ((γ * β * Fintype.card A.Trans : ℝ) / (1 - ε))
            + ENNReal.ofReal ((γ * β * Fintype.card A.Trans : ℝ) / (1 - ε)) := by
          gcongr
      _ = ((i + 1 : ℕ) : ℝ≥0∞)
            * ENNReal.ofReal ((γ * β * Fintype.card A.Trans : ℝ) / (1 - ε)) := by
          push_cast
          ring

open Classical in
/-- **L3, cost, `ℝ≥0∞` form.**  The expected number of membership queries of the counter, on
the event that the returned weights are `ε`-accurate, is at most `γ β n |T| / (1 - ε)`. -/
theorem counter_cost_lintegral {n : ℕ} (hn : ∀ q, A.level q ≤ n) {ε : ℝ} (hε1 : ε < 1)
    (γ β : ℕ) :
    ∫⁻ s, (s.cost : ℝ≥0∞) * (if (∀ q, (1 - ε) * (A.C I q : ℝ) ≤ s.weights.h q
        ∧ s.weights.h q ≤ (1 + ε) * (A.C I q : ℝ)) then 1 else 0)
        ∂(counterLaw (A.Gmodel I) γ β n)
      ≤ ENNReal.ofReal ((γ * β * n * Fintype.card A.Trans : ℝ) / (1 - ε)) := by
  have hε : 0 < 1 - ε := by linarith
  have hfun : ∀ s : CState A,
      (s.cost : ℝ≥0∞) * (if (∀ q, (1 - ε) * (A.C I q : ℝ) ≤ s.weights.h q
        ∧ s.weights.h q ≤ (1 + ε) * (A.C I q : ℝ)) then 1 else 0)
      = (s.cost : ℝ≥0∞) * (if AccUpTo I ε n s.weights then 1 else 0) := by
    intro s
    have hiff : (∀ q, (1 - ε) * (A.C I q : ℝ) ≤ s.weights.h q
        ∧ s.weights.h q ≤ (1 + ε) * (A.C I q : ℝ)) ↔ AccUpTo I ε n s.weights :=
      ⟨fun h q _ => h q, fun h q => h q (hn q)⟩
    rw [if_congr hiff rfl rfl]
  simp_rw [hfun]
  refine (lintegral_cost_le hε1 γ β n).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  ring

omit [Finite α] [Finite Q] in
private lemma ofReal_cost_ite (c : ℕ) (p : Prop) [Decidable p] :
    ENNReal.ofReal ((c : ℝ) * (if p then 1 else 0)) = (c : ℝ≥0∞) * (if p then 1 else 0) := by
  split_ifs
  · rw [mul_one, mul_one, ENNReal.ofReal_natCast]
  · rw [mul_zero, mul_zero, ENNReal.ofReal_zero]

omit [Finite α] [Finite Q] in
private lemma cost_ite_nonneg (c : ℕ) (p : Prop) [Decidable p] :
    0 ≤ (c : ℝ) * (if p then 1 else 0) := by
  refine mul_nonneg (Nat.cast_nonneg _) ?_
  split_ifs <;> norm_num

open Classical in
/-- The cost on the event of accuracy is integrable, so that the integral in `counter_cost` is a
genuine expectation. -/
theorem counter_cost_integrable {n : ℕ} (hn : ∀ q, A.level q ≤ n) {ε : ℝ} (hε1 : ε < 1)
    (γ β : ℕ) :
    Integrable (fun s : CState A => (s.cost : ℝ) *
        (if (∀ q, (1 - ε) * (A.C I q : ℝ) ≤ s.weights.h q
          ∧ s.weights.h q ≤ (1 + ε) * (A.C I q : ℝ)) then 1 else 0))
      (counterLaw (A.Gmodel I) γ β n) := by
  refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun s => cost_ite_nonneg _ _)]
  simp_rw [ofReal_cost_ite]
  exact (counter_cost_lintegral hn hε1 γ β).trans_lt ENNReal.ofReal_lt_top

open Classical in
/-- **L3, cost.**  The expected number of membership queries of the counter, on the event that
the returned weights are `ε`-accurate, is at most `γ β n |T| / (1 - ε)`. -/
theorem counter_cost {n : ℕ} (hn : ∀ q, A.level q ≤ n) {ε : ℝ} (hε1 : ε < 1) (γ β : ℕ) :
    ∫ s, (s.cost : ℝ) * (if (∀ q, (1 - ε) * (A.C I q : ℝ) ≤ s.weights.h q
        ∧ s.weights.h q ≤ (1 + ε) * (A.C I q : ℝ)) then 1 else 0)
        ∂(counterLaw (A.Gmodel I) γ β n)
      ≤ (γ * β * n * Fintype.card A.Trans : ℝ) / (1 - ε) := by
  have hε : 0 < 1 - ε := by linarith
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun s => cost_ite_nonneg _ _)
    Measurable.of_discrete.aestronglyMeasurable]
  simp_rw [ofReal_cost_ite]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (counter_cost_lintegral hn hε1 γ β)

/-! ## Corollaries of the accuracy theorem -/

/-- **L2, success form.**  After `n` rounds the weights are `ε`-accurate at every state with
probability at least `1 - |Q| · (√(7/16))^γ`. -/
theorem counter_accurate_ge {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {ε : ℝ} (hε0 : 0 < ε) {K : ℕ}
    (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t) {β : ℕ} (hβ1 : 1 ≤ β)
    (hβ : 8 * (1 + ε) * K * n ≤ β * ε ^ 2) (γ : ℕ) :
    1 - (Nat.card Q : ℝ) * Real.sqrt (7 / 16) ^ γ ≤
      (counterLaw (A.Gmodel I) γ β n).real
        {s | ∀ q, (1 - ε) * (A.C I q : ℝ) ≤ s.weights.h q
          ∧ s.weights.h q ≤ (1 + ε) * (A.C I q : ℝ)} := by
  have h := counter_accurate hn hreach hε0 hK hβ1 hβ γ
  have hcompl : {s : CState A | ¬ ∀ q, (1 - ε) * (A.C I q : ℝ) ≤ s.weights.h q
        ∧ s.weights.h q ≤ (1 + ε) * (A.C I q : ℝ)}
      = {s : CState A | ∀ q, (1 - ε) * (A.C I q : ℝ) ≤ s.weights.h q
        ∧ s.weights.h q ≤ (1 + ε) * (A.C I q : ℝ)}ᶜ := rfl
  rw [hcompl, probReal_compl_eq_one_sub MeasurableSet.of_discrete] at h
  linarith

/-- **The estimate of one state.**  After `n` rounds the weight of a fixed state `qF` is within
relative error `ε` of `C(qF) = |𝒯(qF)|`, except with probability `|Q| · (√(7/16))^γ`. -/
theorem counter_accurate_at {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {ε : ℝ} (hε0 : 0 < ε) {K : ℕ}
    (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t) {β : ℕ} (hβ1 : 1 ≤ β)
    (hβ : 8 * (1 + ε) * K * n ≤ β * ε ^ 2) (γ : ℕ) (qF : Q) :
    (counterLaw (A.Gmodel I) γ β n).real
        {s | ¬ ((1 - ε) * (A.C I qF : ℝ) ≤ s.weights.h qF
          ∧ s.weights.h qF ≤ (1 + ε) * (A.C I qF : ℝ))}
      ≤ (Nat.card Q : ℝ) * Real.sqrt (7 / 16) ^ γ := by
  refine (measureReal_mono ?_).trans (counter_accurate hn hreach hε0 hK hβ1 hβ γ)
  intro s hs hall
  exact hs (hall qF)

omit [Finite α] [Finite Q] in
/-- The choice of `γ`: `N · (√(7/16))^γ ≤ δ` as soon as `γ ≥ 2 ln(N/δ) / ln(16/7)`. -/
lemma mul_sqrt_pow_le_of_log_le {N : ℕ} {δ : ℝ} (hδ : 0 < δ) {γ : ℕ}
    (hγ : 2 * Real.log (N / δ) / Real.log (16 / 7) ≤ γ) :
    (N : ℝ) * Real.sqrt (7 / 16) ^ γ ≤ δ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Nat.cast_zero, zero_mul]
    exact hδ.le
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hL : 0 < Real.log (16 / 7) := Real.log_pos (by norm_num)
  have hs : 0 < Real.sqrt (7 / 16) := Real.sqrt_pos.2 (by norm_num)
  have hlog : Real.log (Real.sqrt (7 / 16)) = -(Real.log (16 / 7) / 2) := by
    rw [Real.log_sqrt (by norm_num), show (7 / 16 : ℝ) = (16 / 7)⁻¹ by norm_num, Real.log_inv]
    ring
  have hlog' : Real.log (δ / N) = -Real.log (N / δ) := by
    rw [← Real.log_inv, inv_div]
  have h1 : 2 * Real.log (N / δ) ≤ γ * Real.log (16 / 7) := (div_le_iff₀ hL).1 hγ
  have h2 : Real.sqrt (7 / 16) ^ γ ≤ δ / N := by
    rw [← Real.log_le_log_iff (pow_pos hs γ) (div_pos hδ hN'), Real.log_pow, hlog, hlog']
    linarith
  calc (N : ℝ) * Real.sqrt (7 / 16) ^ γ ≤ N * (δ / N) :=
        mul_le_mul_of_nonneg_left h2 hN'.le
    _ = δ := mul_div_cancel₀ _ hN'.ne'

/-- **Theorem (counter), accuracy with the parameters of the paper.**  If
`β ≥ 8 (1 + ε) K n / ε²` and `γ ≥ 2 ln(|Q| / δ) / ln(16/7)`, then after `n` rounds the weights
are `ε`-accurate at every state, except with probability `δ`. -/
theorem counter_accurate_delta {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {ε : ℝ} (hε0 : 0 < ε) {K : ℕ}
    (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t) {β : ℕ} (hβ1 : 1 ≤ β)
    (hβ : 8 * (1 + ε) * K * n ≤ β * ε ^ 2) {δ : ℝ} (hδ : 0 < δ) {γ : ℕ}
    (hγ : 2 * Real.log (Nat.card Q / δ) / Real.log (16 / 7) ≤ γ) :
    (counterLaw (A.Gmodel I) γ β n).real
        {s | ¬ ∀ q, (1 - ε) * (A.C I q : ℝ) ≤ s.weights.h q
          ∧ s.weights.h q ≤ (1 + ε) * (A.C I q : ℝ)}
      ≤ δ :=
  (counter_accurate hn hreach hε0 hK hβ1 hβ γ).trans (mul_sqrt_pow_le_of_log_le hδ hγ)

end Accuracy

end LNFA

end CountingToSampling

#print axioms CountingToSampling.LNFA.counterLaw_prob
#print axioms CountingToSampling.LNFA.work_spread
#print axioms CountingToSampling.LNFA.round_accurate
#print axioms CountingToSampling.LNFA.round_bad_le
#print axioms CountingToSampling.LNFA.counterLaw_bad_le
#print axioms CountingToSampling.LNFA.counter_accurate
#print axioms CountingToSampling.LNFA.counter_accurate_ge
#print axioms CountingToSampling.LNFA.counter_accurate_at
#print axioms CountingToSampling.LNFA.counter_accurate_delta
#print axioms CountingToSampling.LNFA.lintegral_roundCost_le_transUpTo
#print axioms CountingToSampling.LNFA.lintegral_roundCost_le
#print axioms CountingToSampling.LNFA.lintegral_cost_le
#print axioms CountingToSampling.LNFA.counter_cost_lintegral
#print axioms CountingToSampling.LNFA.counter_cost_integrable
#print axioms CountingToSampling.LNFA.counter_cost
#print axioms CountingToSampling.LNFA.counterLaw_congr
#print axioms CountingToSampling.LNFA.counterLaw_congr'
#print axioms CountingToSampling.LNFA.counterLaw_congr_work
