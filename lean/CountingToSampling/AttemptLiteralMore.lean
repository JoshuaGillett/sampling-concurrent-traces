import CountingToSampling.AttemptExact
import CountingToSampling.AttemptLiteral
import CountingToSampling.BudgetSampler

/-!
# The sampler theorems for Algorithm 2 as written

`AttemptLiteral.lean` defines the attempt of the paper literally (`litAttemptLaw`: fresh coins,
abort before the query that would exceed `|T| · M`, the word of index `i` in order of
insertion) and proves that its output law is that of `algAttemptLaw`, the attempt used in the
other files (`litAttemptLaw_eq`, `litAttempt_joint_law`).  `AttemptExact.lean` states Lemma
`lem:attempt`, Theorem `thm:bias` and Lemma `lem:rep` for `algAttemptLaw`.  This file transfers
them to the literal attempt, and does the same for repetition and for the budgeted sampling
phase of Algorithm 4.

Standing hypotheses, as in `AttemptLiteral.lean`: `hn : ∀ q, A.level q ≤ n` and
`hp : A.LevelOrdered pairs` (the pairs (transition, word) are processed level by level).

## What is proved

* **`lit_attempt_eq`** (Lemma `lem:attempt`):
  `Pr[literal Attempt returns u] = (1 - a_u) / (M · h(qF))`.
* `lit_success_eq`: the success probability of the literal attempt is `algSuccessProb`.
* **`lit_thm_bias`** (Theorem `thm:bias`, (i) and (ii)) for the literal attempt.
* `firstSome_map`, `budgetedFirst_map`: `firstSome` and `budgetedFirst` commute with a map on
  the outputs.
* **`litSample_eq`** (Lemma `lem:rep`): the first success among `R` independent literal
  attempts has the law of `algSampleLaw`, the canonical words being read as words.
* **`litBudgetSample_eq`** (step 4 of Algorithm 4): `R` independent literal runs with a uniform
  index each, combined by `budgetedFirst B` with the query counters of the literal runs, have
  the law of `budgetSampleLaw`, the object of the final theorems.

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open MeasureTheory ProbabilityTheory

noncomputable section

namespace CountingToSampling

section Aux

variable {T T' : Type*}

/-- `firstSome` commutes with a map on the outputs. -/
lemma firstSome_map (g : T → T') : ∀ {R : ℕ} (x : Fin R → Option T),
    firstSome (fun i => Option.map g (x i)) = Option.map g (firstSome x)
  | 0, _ => rfl
  | R + 1, x => by
    cases h : x 0 with
    | some t =>
      rw [firstSome_succ_of_some x h,
        firstSome_succ_of_some (fun i => Option.map g (x i)) (t := g t) (by simp [h])]
      rfl
    | none =>
      rw [firstSome_succ_of_none x h,
        firstSome_succ_of_none (fun i => Option.map g (x i)) (by simp [h])]
      exact firstSome_map g fun i => x i.succ

/-- `budgetedFirst` commutes with a map on the outputs. -/
lemma budgetedFirst_map (g : T → T') {R : ℕ} (B : ℕ) (o : Fin R → Option T) (c : Fin R → ℕ) :
    budgetedFirst B (fun k => Option.map g (o k)) c = Option.map g (budgetedFirst B o c) := by
  unfold budgetedFirst
  rw [← firstSome_map g]
  refine congrArg firstSome (funext fun k => ?_)
  by_cases h : ∑ j ∈ Finset.Iic k, c j ≤ B
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
    rfl

end Aux

namespace LNFA

variable {α Q : Type*} [Finite α] [Finite Q] {A : LNFA α Q} {I : Indep α} {n : ℕ}
  {pairs : List (A.Trans × WordsLE α n)}

/-- **Lemma `lem:attempt` for the literal algorithm.** -/
theorem lit_attempt_eq (hn : ∀ q, A.level q ≤ n) (W : ValidW A) (qF : Q) (M : ℕ)
    (hp : A.LevelOrdered pairs) (u : CanWord A I qF) :
    (litAttemptLaw I W qF M pairs).real {some u.word}
      = (1 - algAbortProb I n W qF M u) / (M * W.h qF) := by
  rw [litAttemptLaw_real_some hn W qF M hp u, alg_attempt_eq hn W qF M u]

/-- The success probability of the literal algorithm is `algSuccessProb`. -/
theorem lit_success_eq (hn : ∀ q, A.level q ≤ n) (W : ValidW A) (qF : Q) (M : ℕ)
    (hp : A.LevelOrdered pairs) :
    1 - (litAttemptLaw I W qF M pairs).real {none} = algSuccessProb I n W qF M := by
  rw [litAttemptLaw_real_none hn W qF M hp]
  rfl

/-- **Theorem `thm:bias` (i), (ii) for the literal algorithm.** -/
theorem lit_thm_bias (hn : ∀ q, A.level q ≤ n) (W : ValidW A) (qF : Q) {Bbar : ℝ}
    (hp : A.LevelOrdered pairs)
    (hadm : ∀ q, (q = qF ∨ ∃ a q', A.δ q a q') → ∃ Λ L : ℝ,
      (A.canonTree I W.h W.pos W.mono).Spread (A.nodesAt I q) (W.h q) Λ L ∧
        (A.canonTree I W.h W.pos W.mono).bound (A.nodesAt I q) (W.h q) Λ L ≤ Bbar)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) {M : ℕ} (hM : 2 * Bbar * Real.log (4 / η) ≤ M)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hacc : Accurate I ε W) :
    (1 - η) / ((1 + ε) * M) ≤ 1 - (litAttemptLaw I W qF M pairs).real {none} ∧
      (1 / 2) * ∑ u : CanWord A I qF,
        |(litAttemptLaw I W qF M pairs).real {some u.word}
            / (1 - (litAttemptLaw I W qF M pairs).real {none}) - 1 / (A.C I qF : ℝ)| ≤ η := by
  obtain ⟨-, h⟩ := thm_bias hn W qF hadm hη0 hη1 hM
  obtain ⟨h1, -, h3⟩ := h ε hε0 hε1 hacc
  rw [lit_success_eq hn W qF M hp]
  refine ⟨h1, ?_⟩
  have hrw : ∀ u : CanWord A I qF,
      (litAttemptLaw I W qF M pairs).real {some u.word} / algSuccessProb I n W qF M
        = algCondOut I n W qF M u := fun u => by
    rw [litAttemptLaw_real_some hn W qF M hp u]
    rfl
  simp only [hrw]
  exact h3

/-- **Repetition of the literal attempt** (Lemma `lem:rep`): `R` independent literal attempts,
first success, have the law of `algSampleLaw` with the canonical words read as words. -/
theorem litSample_eq (hn : ∀ q, A.level q ≤ n) (W : ValidW A) (qF : Q) {M : ℕ} (hM0 : 0 < M)
    (hp : A.LevelOrdered pairs) (R : ℕ) :
    (Measure.pi fun _ : Fin R => litAttemptLaw I W qF M pairs).map firstSome
      = (algSampleLaw I n W qF M R).map (Option.map CanWord.word) := by
  have hprob := algAttemptLaw_prob I n W qF hM0
  rw [litAttemptLaw_eq hn W qF M hp]
  unfold algSampleLaw
  have hpi : (Measure.pi fun _ : Fin R =>
        (algAttemptLaw I n W qF M).map (Option.map CanWord.word))
      = (Measure.pi fun _ : Fin R => algAttemptLaw I n W qF M).map
          (fun x i => Option.map CanWord.word (x i)) := by
    symm
    exact Measure.pi_map_pi (μ := fun _ : Fin R => algAttemptLaw I n W qF M)
      (f := fun _ => Option.map CanWord.word) (fun _ => Measurable.of_discrete.aemeasurable)
  rw [hpi, Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  refine congrArg (fun f => Measure.map f _) (funext fun x => ?_)
  exact firstSome_map CanWord.word x

/-- **The budgeted sampling phase with literal attempts** (step 4 of Algorithm 4): `R`
independent runs of the literal Algorithm 2 (final state of the truncated generation with fresh
coins, and a uniform index), combined by `budgetedFirst` with the query counters of the literal
runs, have the law of `budgetSampleLaw`, the canonical words being read as words. -/
theorem litBudgetSample_eq (hn : ∀ q, A.level q ≤ n) (W : ValidW A) (qF : Q) {M : ℕ}
    (hM0 : 0 < M) (hp : A.LevelOrdered pairs) (R B : ℕ) :
    (Measure.pi fun _ : Fin R =>
        (litLaw I W (Fintype.card A.Trans * M) qF pairs).prod (uniformFin M)).map
        (fun x => budgetedFirst B (fun k => litOut qF M (x k).1 (x k).2) fun k => (x k).1.cnt)
      = (budgetSampleLaw I n W qF M R B).map (Option.map CanWord.word) := by
  classical
  have hne : Nonempty (Fin M) := ⟨⟨0, hM0⟩⟩
  have hlit : IsProbabilityMeasure (litLaw I W (Fintype.card A.Trans * M) qF pairs) := by
    unfold litLaw
    infer_instance
  -- one attempt: (output, cost)
  set g : LitState α Q × Fin M → Option (List α) × ℕ :=
    fun p => (litOut qF M p.1 p.2, p.1.cnt) with hg
  set g' : A.Tape n × Fin M → Option (List α) × ℕ :=
    fun p => (Option.map CanWord.word
      (attemptOut (A.algTermSet I qF) (A.algOk I n qF M) p.1 p.2 : Option (CanWord A I qF)),
      A.attemptCost I n M p.1) with hg'
  have hjoint : ((litLaw I W (Fintype.card A.Trans * M) qF pairs).prod (uniformFin M)).map g
      = ((A.tapeMeasure W.h W.pos W.mono n).prod (uniformFin M)).map g' :=
    litAttempt_joint_law hn W qF M hp
  have hgm : Measurable g := measurable_from_prod_countable_left fun _ => Measurable.of_discrete
  have hg'm : Measurable g' := Measurable.of_discrete
  set F : (Fin R → Option (List α) × ℕ) → Option (List α) :=
    fun y => budgetedFirst B (fun k => (y k).1) fun k => (y k).2 with hF
  have hFm : Measurable F := Measurable.of_discrete
  have h1 : (Measure.pi fun _ : Fin R =>
        (litLaw I W (Fintype.card A.Trans * M) qF pairs).prod (uniformFin M)).map
        (fun x => budgetedFirst B (fun k => litOut qF M (x k).1 (x k).2) fun k => (x k).1.cnt)
      = (Measure.pi fun _ : Fin R =>
          ((litLaw I W (Fintype.card A.Trans * M) qF pairs).prod (uniformFin M)).map g).map F := by
    have hpim : Measurable (fun (x : Fin R → LitState α Q × Fin M) (i : Fin R) => g (x i)) :=
      Measurable.of_eval fun k => hgm.comp (measurable_pi_apply k)
    rw [← Measure.pi_map_pi (μ := fun _ : Fin R =>
        (litLaw I W (Fintype.card A.Trans * M) qF pairs).prod (uniformFin M))
        (f := fun _ => g) (fun _ => hgm.aemeasurable),
      Measure.map_map hFm hpim]
    rfl
  have h2 : (budgetSampleLaw I n W qF M R B).map (Option.map CanWord.word)
      = (Measure.pi fun _ : Fin R =>
          ((A.tapeMeasure W.h W.pos W.mono n).prod (uniformFin M)).map g').map F := by
    have hpim : Measurable (fun (x : Fin R → A.Tape n × Fin M) (i : Fin R) => g' (x i)) :=
      Measurable.of_eval fun k => hg'm.comp (measurable_pi_apply k)
    unfold budgetSampleLaw sampleSpace
    rw [← Measure.pi_map_pi (μ := fun _ : Fin R =>
        (A.tapeMeasure W.h W.pos W.mono n).prod (uniformFin M))
        (f := fun _ => g') (fun _ => hg'm.aemeasurable),
      Measure.map_map hFm hpim,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    refine congrArg (fun f => Measure.map f _) (funext fun x => ?_)
    show Option.map CanWord.word (budgetSampleOut I n qF M B x) = _
    unfold budgetSampleOut attemptOuts
    exact (budgetedFirst_map CanWord.word B _ _).symm
  rw [h1, h2, hjoint]

end LNFA

end CountingToSampling

#print axioms CountingToSampling.LNFA.lit_attempt_eq
#print axioms CountingToSampling.LNFA.lit_success_eq
#print axioms CountingToSampling.LNFA.lit_thm_bias
#print axioms CountingToSampling.LNFA.litSample_eq
#print axioms CountingToSampling.LNFA.litBudgetSample_eq
