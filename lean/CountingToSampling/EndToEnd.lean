import CountingToSampling.AlgorithmEquiv
import CountingToSampling.LevelCounter
import CountingToSampling.Width

/-!
# End to end: the algorithm (generation procedure + level-restart counter + sampler)

This file composes the modules of the project into one correctness theorem about the actual
algorithm:

* the imperative generation procedure `LNFA.generate` on a random tape (`Algorithm`), whose law
  is the law of the percolation model (`AlgorithmEquiv`);
* the level-restart counter `counterLaw` (`LevelCounter`), run with the set sizes of the
  imperative procedure;
* the size-weighted accept–reject sampler `attemptLaw` and its repetition `firstSome`
  (`Sampler`), run on the output of the imperative procedure.

## Setting

`[Finite α] [Finite Q]`, `A : LNFA α Q`, `I : Indep α`, `n : ℕ` a bound on the levels
(`hn : ∀ q, A.level q ≤ n`; `n` is the length of the tape), `qF` the final state, `M` the cap of
the sampler, `R` the number of attempts, `γ`, `β` the numbers of batches and of runs per batch
of the counter.

## Definitions

* `CanWord A I qF`: the output type, the canonical words of the nodes with state `qF`.
  `u.word` is the word; `canWordEquiv`, `card_CanWord`: they are in bijection with the nodes of
  state `qF`, so there are `C(qF)` of them; `CanWord.trace_bijective`: they represent the traces
  of `𝒯(qF)` bijectively.
* `A.algTermSet I qF ω`: the sample set `S(qF)` returned by the generation procedure on the tape
  `ω`, as a set of canonical words (`algTermSet_image_word`: it is all of `S(qF)`).
* `A.algOk I n qF M`: the no-abort event (`|S(qF)| ≤ M` and at most `|δ| · M` queries).
* `algAttemptLaw I n W qF M`: the output law of one attempt with the weights `W : ValidW A`
  (`attemptLaw` of `Sampler` on the tape space with the law `tapeMeasure`).
* `algSampleLaw I n W qF M R`: the output law of `R` independent attempts (first success);
  `algSampleLaw_eq_map_pi`: it is the law of the first success among `R` attempts run on `R`
  independent pairs (tape, index).
* `A.Galg I n`: the size law of the imperative procedure; `A.algCounterLaw I n γ β`: the law of
  the state of the counter run with the imperative procedure, after `n` rounds.
* `A.pipelineLaw I n γ β qF M R`: the output law of the whole algorithm: the counter, then `R`
  attempts with the weights it returns (`pipelineLaw_real`: the probability of an output is the
  average over the state of the counter).

## Results

* `mixture_tv_le`: the total-variation quantity of a mixture `ν.bind κ` is at most `a + b` if
  it is at most `a` for the components in a set `G` and `ν Gᶜ ≤ b`.
* **C1** `Galg_eq_Gmodel`, `algCounterLaw_eq`: the counter with the imperative procedure has the
  law of the counter of the model; `alg_counter_accurate`, `alg_counter_cost`: its accuracy and
  its expected cost.
* Transfer: `canWordOf_mem_algTermSet_iff`, `mem_algOk_iff`, `tape_real_coinsOfTape`, `alg_incl`,
  `alg_abort`: the events of a run on a tape are the events of the model for the node coins
  read off the tape, and have the same probability.
* **C2** `alg_attempt_prob_bounds`: one attempt outputs every canonical word with probability
  in `[(1 - η) / (M h(qF)), 1 / (M h(qF))]`.
* **C3** `alg_sampler_uniform`: `R` attempts are within `η + f ^ R` of uniform, and
  `f ≤ 1 - (1 - η) / ((1 + ε) M)`.
* **C4** `pipeline_uniform` (main theorem): the output of the whole algorithm is within total
  variation distance `|Q| (√(7/16))^γ + η + (1 - (1 - η) / ((1 + ε) M))^R` of the uniform law.
  `pipeline_uniform_delta`: the same with `δ` for the first term, for
  `γ ≥ 2 ln(|Q| / δ) / ln(16/7)`.
* **C5** `pipeline_uniform_width`: the main theorem with `K = ⌊(n / ω + 1) ^ (ω - 1)⌋` for an
  independence relation of width at most `ω ≥ 1`, without hypothesis on `K`.
* **C6** `alg_counter_cost`; `genQueries_le_of_mem_algOk`: a run that does not abort asks at
  most `|δ| · M` membership queries.

There is no `sorry` and no axiom beyond `propext`, `Classical.choice`, `Quot.sound`.

## Deviations from the suggested statements (none changes the meaning)

* The automaton, the independence relation and the tape length are explicit arguments where
  they cannot be inferred: `A.algTermSet I qF ω`, `A.algOk I n qF M`,
  `algAttemptLaw I n W qF M`, `algSampleLaw I n W qF M R`, `A.Galg I n`,
  `A.algCounterLaw I n γ β`, `A.pipelineLaw I n γ β qF M R`.
* `CanWord` is a definition (not a reducible abbreviation), so the word of `u : CanWord A I qF`
  is written `u.word` (definitionally `u.1`); `algTermSet` is stated with `u.word`.
* `genQueries_le_of_mem_algOk` is stated in `ℕ` (the definition of `algOk` has the casts to
  `ℝ`).
* Additions: `CanWord.trace_bijective`, `algTermSet_image_word`, `card_algTermSet`,
  `algSampleLaw_eq_map_pi`, `pipelineLaw_real`, `pipelineLaw_prob`, `pipeline_uniform_delta`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable section

namespace CountingToSampling

/-! ## The total-variation quantity of a mixture -/

section Mixture

variable {S T : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S] [Fintype T]

omit [Fintype T] in
/-- The probability of a point under a mixture is the average of the probabilities. -/
theorem bind_real_singleton (ν : Measure S) (κ : S → Measure (Option T))
    [∀ s, IsFiniteMeasure (κ s)] (y : Option T) :
    (ν.bind κ).real {y} = ∫ s, (κ s).real {y} ∂ν := by
  rw [measureReal_def,
    Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable]
  exact (integral_toReal Measurable.of_discrete.aemeasurable
    (ae_of_all _ fun s => measure_lt_top _ _)).symm

/-- **Mixture lemma.**  Let `ν` be a probability measure on a discrete space `S` and `κ s` a
probability measure on `Option T` for every `s`.  If the total-variation quantity
`(1/2) (κ s {none} + ∑ u, |κ s {some u} - c|)` (the distance to the uniform law, `c = 1 / |T|`)
is at most `a` for `s` in a set `G` and `ν Gᶜ ≤ b`, then the quantity of the mixture `ν.bind κ`
is at most `a + b`. -/
theorem mixture_tv_le (ν : Measure S) [IsProbabilityMeasure ν] (κ : S → Measure (Option T))
    [∀ s, IsProbabilityMeasure (κ s)] {c a b : ℝ} (hc : (Fintype.card T : ℝ) * c = 1)
    (ha : 0 ≤ a) (G : Set S)
    (hG : ∀ s ∈ G, (1 / 2) * ((κ s).real {none} + ∑ u, |(κ s).real {some u} - c|) ≤ a)
    (hb : ν.real Gᶜ ≤ b) :
    (1 / 2) * ((ν.bind κ).real {none} + ∑ u, |(ν.bind κ).real {some u} - c|) ≤ a + b := by
  classical
  have hc0 : 0 ≤ c := by
    by_contra hneg
    have h1 : (Fintype.card T : ℝ) * c ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (not_le.1 hneg).le
    linarith
  -- every bounded function on `S` is integrable
  have hint : ∀ (f : S → ℝ) (C : ℝ), (∀ s, |f s| ≤ C) → Integrable f ν := fun f C hf =>
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable C
      (ae_of_all _ fun s => by rw [Real.norm_eq_abs]; exact hf s)
  have h0 : ∀ (y : Option T) (s : S), 0 ≤ (κ s).real {y} := fun _ _ => measureReal_nonneg
  have h1 : ∀ (y : Option T) (s : S), (κ s).real {y} ≤ 1 := fun _ _ => measureReal_le_one
  have htot : ∀ s, (κ s).real {none} + ∑ u, (κ s).real {some u} = 1 := by
    intro s
    have h := sum_measureReal_singleton (μ := κ s) (Finset.univ : Finset (Option T))
    rw [Fintype.sum_option, Finset.coe_univ, probReal_univ] at h
    exact h
  have hi_y : ∀ y : Option T, Integrable (fun s => (κ s).real {y}) ν := fun y =>
    hint _ 1 fun s => by rw [abs_of_nonneg (h0 y s)]; exact h1 y s
  have hi_abs : ∀ u : T, Integrable (fun s => |(κ s).real {some u} - c|) ν := fun u =>
    hint _ (1 + c) fun s => by
      rw [abs_abs]
      exact abs_le.2 ⟨by linarith [h0 (some u) s], by linarith [h1 (some u) s]⟩
  have hi_sum : Integrable (fun s => ∑ u, |(κ s).real {some u} - c|) ν :=
    integrable_finsetSum _ fun u _ => hi_abs u
  -- the quantity of `κ s` is at most `1`
  have hF1 : ∀ s, (1 / 2) * ((κ s).real {none} + ∑ u, |(κ s).real {some u} - c|) ≤ 1 := by
    intro s
    have hsum : ∑ u, |(κ s).real {some u} - c| ≤ ∑ u, ((κ s).real {some u} + c) :=
      Finset.sum_le_sum fun u _ =>
        abs_le.2 ⟨by linarith [h0 (some u) s], by linarith [h0 (some u) s]⟩
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc] at hsum
    have := htot s
    linarith
  have hi_F : Integrable
      (fun s => (1 / 2) * ((κ s).real {none} + ∑ u, |(κ s).real {some u} - c|)) ν :=
    ((hi_y none).add hi_sum).const_mul (1 / 2)
  -- step 1: the quantity of the mixture is at most the average of the quantities
  have hstep1 : (1 / 2) * ((ν.bind κ).real {none} + ∑ u, |(ν.bind κ).real {some u} - c|)
      ≤ ∫ s, (1 / 2) * ((κ s).real {none} + ∑ u, |(κ s).real {some u} - c|) ∂ν := by
    have hsome : ∀ u : T,
        |(ν.bind κ).real {some u} - c| ≤ ∫ s, |(κ s).real {some u} - c| ∂ν := by
      intro u
      have hsub : (ν.bind κ).real {some u} - c = ∫ s, ((κ s).real {some u} - c) ∂ν := by
        rw [integral_sub (hi_y (some u)) (integrable_const c), integral_const, probReal_univ,
          one_smul, bind_real_singleton]
      rw [hsub]
      exact abs_integral_le_integral_abs
    rw [integral_const_mul, integral_add (hi_y none) hi_sum,
      integral_finsetSum _ fun u _ => hi_abs u, bind_real_singleton]
    have := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => hsome u
    linarith
  -- step 2: the average is at most `a + ν Gᶜ`
  have hstep2 : ∫ s, (1 / 2) * ((κ s).real {none} + ∑ u, |(κ s).real {some u} - c|) ∂ν
      ≤ a + b := by
    have hle : ∀ s, (1 / 2) * ((κ s).real {none} + ∑ u, |(κ s).real {some u} - c|)
        ≤ a + Gᶜ.indicator (fun _ => (1 : ℝ)) s := by
      intro s
      by_cases hs : s ∈ G
      · rw [Set.indicator_of_notMem (show s ∉ Gᶜ from fun h => h hs), add_zero]
        exact hG s hs
      · rw [Set.indicator_of_mem (show s ∈ Gᶜ from hs)]
        linarith [hF1 s]
    have hi_ind : Integrable (fun s => Gᶜ.indicator (fun _ => (1 : ℝ)) s) ν :=
      (integrable_const (1 : ℝ)).indicator MeasurableSet.of_discrete
    calc ∫ s, (1 / 2) * ((κ s).real {none} + ∑ u, |(κ s).real {some u} - c|) ∂ν
        ≤ ∫ s, (a + Gᶜ.indicator (fun _ => (1 : ℝ)) s) ∂ν :=
          integral_mono hi_F ((integrable_const a).add hi_ind) hle
      _ = a + ν.real Gᶜ := by
          rw [integral_add (integrable_const a) hi_ind, integral_const, probReal_univ, one_smul,
            integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, mul_one]
      _ ≤ a + b := by linarith
  exact hstep1.trans hstep2

end Mixture

namespace LNFA

variable {α Q : Type*} [Finite α] [Finite Q]

/-! ## The output type: canonical words -/

/-- **The output type of the sampler**: the canonical words of the traces of `𝒯(qF)`, i.e. the
canonical words of the nodes of the canonical tree with state `qF`. -/
def CanWord (A : LNFA α Q) (I : Indep α) (qF : Q) : Type _ :=
  {u : List α // ∃ x ∈ A.nodesAt I qF, x.can = u}

instance (A : LNFA α Q) (I : Indep α) (qF : Q) : Finite (CanWord A I qF) := by
  have hfin : {u : List α | ∃ x ∈ A.nodesAt I qF, x.can = u}.Finite :=
    ((A.nodesAt I qF).finite_toSet.image Node.can).subset fun u ⟨x, hx, hu⟩ => ⟨x, hx, hu⟩
  exact hfin.to_subtype

instance (A : LNFA α Q) (I : Indep α) (qF : Q) : Fintype (CanWord A I qF) := Fintype.ofFinite _

variable {A : LNFA α Q} {I : Indep α}

/-- The canonical word of a target (a node with state `qF`). -/
def canWordOf {qF : Q} (t : A.Tgt I qF) : CanWord A I qF := ⟨t.1.can, t.1, t.2, rfl⟩

/-- The underlying word of a canonical word. -/
def CanWord.word {qF : Q} (u : CanWord A I qF) : List α := u.1

lemma CanWord.word_injective (qF : Q) :
    Function.Injective (CanWord.word (A := A) (I := I) (qF := qF)) :=
  fun _ _ h => Subtype.ext h

@[simp] lemma canWordOf_word {qF : Q} (t : A.Tgt I qF) : (canWordOf t).word = t.1.can := rfl

lemma canWordOf_injective (qF : Q) :
    Function.Injective (canWordOf (A := A) (I := I) (qF := qF)) := by
  intro t s h
  have hcan : t.1.can = s.1.can := congrArg CanWord.word h
  exact Subtype.ext (Node.can_inj ((mem_nodesAt.1 t.2).trans (mem_nodesAt.1 s.2).symm) hcan)

lemma canWordOf_surjective (qF : Q) :
    Function.Surjective (canWordOf (A := A) (I := I) (qF := qF)) := by
  rintro ⟨u, x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩

/-- The canonical words of `𝒯(qF)` are in bijection with the nodes of state `qF`. -/
def canWordEquiv (A : LNFA α Q) (I : Indep α) (qF : Q) : A.Tgt I qF ≃ CanWord A I qF :=
  Equiv.ofBijective canWordOf ⟨canWordOf_injective qF, canWordOf_surjective qF⟩

/-- There are `C(qF) = |𝒯(qF)|` canonical words. -/
theorem card_CanWord (A : LNFA α Q) (I : Indep α) (qF : Q) :
    Fintype.card (CanWord A I qF) = A.C I qF :=
  (Fintype.card_congr (canWordEquiv A I qF).symm).trans (A.card_Tgt I qF)

/-- A canonical word of `𝒯(qF)` reaches `qF`. -/
lemma CanWord.reach {qF : Q} (u : CanWord A I qF) : A.Reach qF u.word := by
  obtain ⟨t, rfl⟩ := canWordOf_surjective qF u
  have h := t.1.reach_can
  rw [mem_nodesAt.1 t.2] at h
  exact h

/-- The trace of a canonical word, an element of `𝒯(qF)`. -/
def CanWord.trace {qF : Q} (u : CanWord A I qF) : A.traces I qF :=
  ⟨Trace.mk I u.word, mk_mem_traces u.reach⟩

/-- **The canonical words of `𝒯(qF)` represent the traces of `𝒯(qF)` bijectively**: the uniform
law on `CanWord A I qF` is the uniform law on `𝒯(qF)`. -/
theorem CanWord.trace_bijective (qF : Q) :
    Function.Bijective (CanWord.trace (A := A) (I := I) (qF := qF)) := by
  constructor
  · intro u v h
    obtain ⟨t, rfl⟩ := canWordOf_surjective qF u
    obtain ⟨s, rfl⟩ := canWordOf_surjective qF v
    have h' : Trace.mk I t.1.can = Trace.mk I s.1.can := congrArg Subtype.val h
    rw [t.1.mk_can, s.1.mk_can] at h'
    have hts : t = s :=
      Subtype.ext (Node.ext ((mem_nodesAt.1 t.2).trans (mem_nodesAt.1 s.2).symm) h')
    rw [hts]
  · rintro ⟨t, ht⟩
    refine ⟨canWordOf ⟨⟨(qF, t), ht⟩, mem_nodesAt.2 rfl⟩, Subtype.ext ?_⟩
    exact Node.mk_can _

/-! ## Definitions: the algorithmic sampler, counter and pipeline -/

open Classical in
/-- The terminal set of a run of the generation procedure on the tape `ω`: the sample set
`S(qF)` after `n` levels, as a set of canonical words (see `algTermSet_image_word`). -/
def algTermSet (A : LNFA α Q) (I : Indep α) {n : ℕ} (qF : Q) (ω : A.Tape n) :
    Finset (CanWord A I qF) :=
  Finset.univ.filter fun u => u.word ∈ A.generate I ω n qF

/-- The no-abort event of a run: at most `M` words in `S(qF)` and at most `|δ| · M` membership
queries. -/
def algOk (A : LNFA α Q) (I : Indep α) (n : ℕ) (qF : Q) (M : ℕ) : Set (A.Tape n) :=
  {ω | (A.generate I ω n qF).card ≤ M ∧
    (A.genQueries I ω n : ℝ) ≤ (Fintype.card A.Trans : ℝ) * M}

/-- **One attempt of the algorithmic sampler** with the weights `W`: run the generation
procedure on a random tape; abort outside `algOk`; draw a uniform index in `Fin M` and output
the word of `S(qF)` with that index, if there is one. -/
def algAttemptLaw (I : Indep α) (n : ℕ) (W : ValidW A) (qF : Q) (M : ℕ) :
    Measure (Option (CanWord A I qF)) :=
  attemptLaw (A.tapeMeasure W.h W.pos W.mono n) (A.algTermSet I qF) (A.algOk I n qF M) M

/-- **`R` attempts of the algorithmic sampler**: the output of the first successful attempt,
`none` if all of them fail. -/
def algSampleLaw (I : Indep α) (n : ℕ) (W : ValidW A) (qF : Q) (M R : ℕ) :
    Measure (Option (CanWord A I qF)) :=
  (Measure.pi fun _ : Fin R => algAttemptLaw I n W qF M).map firstSome

/-- The size law of the imperative generation procedure, run for `i` levels on a random tape
of length `n` with the weights `W'`. -/
def Galg (A : LNFA α Q) (I : Indep α) (n : ℕ) : ℕ → ValidW A → Measure (Q → ℕ) :=
  fun i W' => (A.tapeMeasure W'.h W'.pos W'.mono n).map fun ω q => (A.generate I ω i q).card

/-- **The counter run with the imperative generation procedure**, after `n` rounds. -/
def algCounterLaw (A : LNFA α Q) (I : Indep α) (n γ β : ℕ) : Measure (CState A) :=
  counterLaw (A.Galg I n) γ β n

/-- **The whole algorithm**: the counter computes the weights; then `R` sampling attempts with
fresh tapes and these weights. -/
def pipelineLaw (A : LNFA α Q) (I : Indep α) (n γ β : ℕ) (qF : Q) (M R : ℕ) :
    Measure (Option (CanWord A I qF)) :=
  (A.algCounterLaw I n γ β).bind fun s => algSampleLaw I n s.weights qF M R

/-! ## Probability measures -/

instance tapeMeasure_prob (h : Q → ℝ) (hpos : ∀ q, 0 < h q)
    (hmono : ∀ {p a q}, A.δ p a q → h p ≤ h q) (N : ℕ) :
    IsProbabilityMeasure (A.tapeMeasure h hpos hmono N) := by
  unfold tapeMeasure
  infer_instance

instance Galg_prob (I : Indep α) (n i : ℕ) (W' : ValidW A) :
    IsProbabilityMeasure (A.Galg I n i W') := by
  unfold Galg
  infer_instance

instance algCounterLaw_prob (I : Indep α) (n γ β : ℕ) :
    IsProbabilityMeasure (A.algCounterLaw I n γ β) := by
  unfold algCounterLaw
  infer_instance

/-- One attempt has a probability law (for `0 < M`). -/
lemma algAttemptLaw_prob (I : Indep α) (n : ℕ) (W : ValidW A) (qF : Q) {M : ℕ} (hM0 : 0 < M) :
    IsProbabilityMeasure (algAttemptLaw I n W qF M) := by
  have : Fintype (A.Tape n) := Fintype.ofFinite _
  exact isProbabilityMeasure_attemptLaw _ _ _ hM0

/-- `R` attempts have a probability law (for `0 < M`). -/
lemma algSampleLaw_prob (I : Indep α) (n : ℕ) (W : ValidW A) (qF : Q) {M : ℕ} (hM0 : 0 < M)
    (R : ℕ) : IsProbabilityMeasure (algSampleLaw I n W qF M R) := by
  have := algAttemptLaw_prob I n W qF hM0
  unfold algSampleLaw
  infer_instance

/-- The output of the whole algorithm has a probability law (for `0 < M`). -/
lemma pipelineLaw_prob (I : Indep α) (n γ β : ℕ) (qF : Q) {M : ℕ} (hM0 : 0 < M) (R : ℕ) :
    IsProbabilityMeasure (A.pipelineLaw I n γ β qF M R) :=
  isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
    (ae_of_all _ fun s => algSampleLaw_prob I n s.weights qF hM0 R)

/-- The probability of an output of `R` attempts, as the probability of an event of the `R`
independent attempts. -/
lemma algSampleLaw_real (I : Indep α) (n : ℕ) (W : ValidW A) (qF : Q) (M R : ℕ)
    (y : Option (CanWord A I qF)) :
    (algSampleLaw I n W qF M R).real {y}
      = (Measure.pi fun _ : Fin R => algAttemptLaw I n W qF M).real {x | firstSome x = y} := by
  unfold algSampleLaw
  rw [map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete]
  rfl

/-- **`R` attempts use `R` independent pairs (tape, index).**  The law of the output of `R`
attempts is the law of the first successful attempt among `R` attempts run on independent
tapes with independent uniform indices. -/
theorem algSampleLaw_eq_map_pi (I : Indep α) (n : ℕ) (W : ValidW A) (qF : Q) {M : ℕ}
    (hM0 : 0 < M) (R : ℕ) :
    algSampleLaw I n W qF M R
      = (Measure.pi fun _ : Fin R =>
            (A.tapeMeasure W.h W.pos W.mono n).prod (uniformFin M)).map
          fun x => firstSome fun k =>
            attemptOut (A.algTermSet I qF) (A.algOk I n qF M) (x k).1 (x k).2 := by
  have hne : Nonempty (Fin M) := ⟨⟨0, hM0⟩⟩
  have hmeas : Measurable (fun p : A.Tape n × Fin M =>
      attemptOut (A.algTermSet I qF) (A.algOk I n qF M) p.1 p.2) := Measurable.of_discrete
  have h1 : (Measure.pi fun _ : Fin R => algAttemptLaw I n W qF M)
      = (Measure.pi fun _ : Fin R =>
            (A.tapeMeasure W.h W.pos W.mono n).prod (uniformFin M)).map
          fun x k => attemptOut (A.algTermSet I qF) (A.algOk I n qF M) (x k).1 (x k).2 :=
    (Measure.pi_map_pi
      (μ := fun _ : Fin R => (A.tapeMeasure W.h W.pos W.mono n).prod (uniformFin M))
      (f := fun _ => fun p : A.Tape n × Fin M =>
        attemptOut (A.algTermSet I qF) (A.algOk I n qF M) p.1 p.2)
      fun _ => hmeas.aemeasurable).symm
  have hmeas2 : Measurable (fun (x : Fin R → A.Tape n × Fin M) (k : Fin R) =>
      attemptOut (A.algTermSet I qF) (A.algOk I n qF M) (x k).1 (x k).2) :=
    Measurable.of_eval fun k => hmeas.comp (measurable_pi_apply k)
  unfold algSampleLaw
  rw [h1, Measure.map_map Measurable.of_discrete hmeas2]
  rfl

/-! ## C1: the counter with the imperative procedure is the counter of the model -/

/-- **C1.**  The size law of the imperative generation procedure is the size law of the
model. -/
theorem Galg_eq_Gmodel {n : ℕ} (hn : ∀ q, A.level q ≤ n) (i : ℕ) (W' : ValidW A) :
    A.Galg I n i W' = A.Gmodel I i W' :=
  generate_card_law' hn i

/-- **C1.**  The counter run with the imperative generation procedure has the law of the
counter of the model. -/
theorem algCounterLaw_eq {n : ℕ} (hn : ∀ q, A.level q ≤ n) (γ β : ℕ) :
    A.algCounterLaw I n γ β = counterLaw (A.Gmodel I) γ β n :=
  counterLaw_congr' (Galg_eq_Gmodel hn) γ β n

/-- **C1, accuracy of the algorithmic counter.**  After `n` rounds the weights are `ε`-accurate
at every state, except with probability `|Q| · (√(7/16))^γ`. -/
theorem alg_counter_accurate {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {ε : ℝ} (hε0 : 0 < ε) {K : ℕ}
    (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t) {β : ℕ} (hβ1 : 1 ≤ β)
    (hβ : 8 * (1 + ε) * K * n ≤ β * ε ^ 2) (γ : ℕ) :
    (A.algCounterLaw I n γ β).real
        {s | ¬ ∀ q, (1 - ε) * (A.C I q : ℝ) ≤ s.weights.h q
          ∧ s.weights.h q ≤ (1 + ε) * (A.C I q : ℝ)}
      ≤ (Nat.card Q : ℝ) * Real.sqrt (7 / 16) ^ γ := by
  rw [algCounterLaw_eq hn]
  exact counter_accurate hn hreach hε0 hK hβ1 hβ γ

open Classical in
/-- **C1/C6, cost of the algorithmic counter.**  The expected number of membership queries of
the counter, on the event that the returned weights are `ε`-accurate, is at most
`γ β n |δ| / (1 - ε)`. -/
theorem alg_counter_cost {n : ℕ} (hn : ∀ q, A.level q ≤ n) {ε : ℝ} (hε1 : ε < 1) (γ β : ℕ) :
    ∫ s, (s.cost : ℝ) * (if (∀ q, (1 - ε) * (A.C I q : ℝ) ≤ s.weights.h q
        ∧ s.weights.h q ≤ (1 + ε) * (A.C I q : ℝ)) then 1 else 0)
        ∂(A.algCounterLaw I n γ β)
      ≤ (γ * β * n * Fintype.card A.Trans : ℝ) / (1 - ε) := by
  rw [algCounterLaw_eq hn]
  exact counter_cost hn hε1 γ β

/-! ## Transfer from the tape to the coins of the canonical tree -/

section Transfer

variable {n : ℕ}

lemma mem_algTermSet {qF : Q} {ω : A.Tape n} {u : CanWord A I qF} :
    u ∈ A.algTermSet I qF ω ↔ u.word ∈ A.generate I ω n qF := by
  classical
  unfold algTermSet
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

open Classical in
/-- The terminal set is exactly the sample set `S(qF)` returned by the procedure: every word of
`S(qF)` is a canonical word of `𝒯(qF)`. -/
lemma algTermSet_image_word (qF : Q) (ω : A.Tape n) :
    (A.algTermSet I qF ω).image CanWord.word = A.generate I ω n qF := by
  ext w
  rw [Finset.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact mem_algTermSet.1 hu
  · intro hw
    obtain ⟨x, hx, hcan⟩ := exists_can_of_mem_generate ω hw
    exact ⟨⟨w, x, mem_nodesAt.2 hx, hcan⟩, mem_algTermSet.2 hw, rfl⟩

/-- The terminal set has the size of the sample set `S(qF)`. -/
lemma card_algTermSet (qF : Q) (ω : A.Tape n) :
    (A.algTermSet I qF ω).card = (A.generate I ω n qF).card := by
  classical
  rw [← algTermSet_image_word qF ω,
    Finset.card_image_of_injective _ (CanWord.word_injective qF)]

/-- On the no-abort event the terminal set has at most `M` elements. -/
lemma card_algTermSet_le_of_mem_algOk {qF : Q} {M : ℕ} {ω : A.Tape n}
    (hω : ω ∈ A.algOk I n qF M) : (A.algTermSet I qF ω).card ≤ M := by
  rw [card_algTermSet]
  exact hω.1

/-- **C6.**  On the no-abort event a run asks at most `|δ| · M` membership queries. -/
lemma genQueries_le_of_mem_algOk {qF : Q} {M : ℕ} {ω : A.Tape n}
    (hω : ω ∈ A.algOk I n qF M) : A.genQueries I ω n ≤ Fintype.card A.Trans * M := by
  have h : (A.genQueries I ω n : ℝ) ≤ (Fintype.card A.Trans : ℝ) * M := hω.2
  exact_mod_cast h

/-- The canonical word of a target is in the terminal set of the run on the tape `ω` iff the
target is retained under the node coins read off `ω`. -/
lemma canWordOf_mem_algTermSet_iff (hn : ∀ q, A.level q ≤ n) (W : ValidW A) {qF : Q}
    (ω : A.Tape n) (t : A.Tgt I qF) :
    canWordOf t ∈ A.algTermSet I qF ω ↔
      t ∈ A.termSet I W.h W.pos W.mono qF (A.coinsOfTape I ω) := by
  rw [mem_algTermSet, mem_termSet,
    generate_eq_modelFamily (h := W.h) (hpos := W.pos) (hmono := W.mono) hn ω (hn qF),
    mem_modelFamily]
  constructor
  · rintro ⟨x, hx, hret, hcan⟩
    have hxt : x = t.1 := Node.can_inj (hx.trans (mem_nodesAt.1 t.2).symm) hcan
    rw [← hxt]
    exact hret
  · intro h
    exact ⟨t.1, mem_nodesAt.1 t.2, h, rfl⟩

/-- The run on the tape `ω` does not abort iff the model run with the node coins read off `ω`
does not abort. -/
lemma mem_algOk_iff (hn : ∀ q, A.level q ≤ n) (W : ValidW A) (qF : Q) (M : ℕ) (ω : A.Tape n) :
    ω ∈ A.algOk I n qF M ↔ A.coinsOfTape I ω ∈ A.okSet I W.h W.pos W.mono qF M := by
  show (A.generate I ω n qF).card ≤ M ∧
      (A.genQueries I ω n : ℝ) ≤ (Fintype.card A.Trans : ℝ) * M ↔
    (A.canonTree I W.h W.pos W.mono).count (A.nodesAt I qF) (A.coinsOfTape I ω) ≤ M ∧
      A.queries I W.h W.pos W.mono (A.coinsOfTape I ω) ≤ (Fintype.card A.Trans : ℝ) * M
  rw [generate_eq_modelFamily (h := W.h) (hpos := W.pos) (hmono := W.mono) hn ω (hn qF),
    card_modelFamily, genQueries_eq_queries (h := W.h) (hpos := W.pos) (hmono := W.mono) hn ω]

/-- **Transfer principle for events**: an event of the node coins read off the tape has, under
the law of the tape, the probability of the event under the coin measure of the canonical
tree. -/
lemma tape_real_coinsOfTape (hn : ∀ q, A.level q ≤ n) (W : ValidW A)
    (F : Set (A.Node I → Bool)) :
    (A.tapeMeasure W.h W.pos W.mono n).real {ω | A.coinsOfTape I ω ∈ F} =
      (A.canonTree I W.h W.pos W.mono).coins.real F := by
  rw [← map_coinsOfTape hn,
    map_measureReal_apply (measurable_of_finite (A.coinsOfTape I)) (Set.toFinite _).measurableSet]
  rfl

/-- **Inclusion probability** of the algorithmic run: every canonical word of `𝒯(qF)` is in the
sample set `S(qF)` with probability `1 / h(qF)`. -/
lemma alg_incl (hn : ∀ q, A.level q ≤ n) (W : ValidW A) (qF : Q) (u : CanWord A I qF) :
    (A.tapeMeasure W.h W.pos W.mono n).real {ω | u ∈ A.algTermSet I qF ω} = 1 / W.h qF := by
  obtain ⟨t, rfl⟩ := canWordOf_surjective qF u
  have hset : {ω : A.Tape n | canWordOf t ∈ A.algTermSet I qF ω}
      = {ω | A.coinsOfTape I ω ∈ {ξ | t ∈ A.termSet I W.h W.pos W.mono qF ξ}} := by
    ext ω
    exact canWordOf_mem_algTermSet_iff hn W ω t
  rw [hset, tape_real_coinsOfTape hn W, coins_mem_termSet, W.init]

/-- **Conditional abort probability** of the algorithmic run: given that the word `u` is in the
sample set `S(qF)`, the run aborts with probability at most `4 exp (-M / (2 Bbar))`. -/
lemma alg_abort (hn : ∀ q, A.level q ≤ n) (W : ValidW A) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hh : ∀ q', (A.traces I q').Nonempty →
      (1 - ε) * (A.C I q' : ℝ) ≤ W.h q' ∧ W.h q' ≤ (1 + ε) * (A.C I q' : ℝ))
    {K : ℕ} (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t)
    (qF : Q) (M : ℕ) (u : CanWord A I qF) :
    (A.tapeMeasure W.h W.pos W.mono n).real
        ({ω | u ∈ A.algTermSet I qF ω} \ A.algOk I n qF M)
      ≤ 4 * Real.exp (-(M : ℝ) / (2 * Bbar ε K n)) * (1 / W.h qF) := by
  obtain ⟨t, rfl⟩ := canWordOf_surjective qF u
  have hset : {ω : A.Tape n | canWordOf t ∈ A.algTermSet I qF ω} \ A.algOk I n qF M
      = {ω | A.coinsOfTape I ω ∈ {ξ | t ∈ A.termSet I W.h W.pos W.mono qF ξ}
          \ A.okSet I W.h W.pos W.mono qF M} := by
    ext ω
    exact and_congr (canWordOf_mem_algTermSet_iff hn W ω t)
      (not_congr (mem_algOk_iff hn W qF M ω))
  rw [hset, tape_real_coinsOfTape hn W]
  exact coins_abort_le W.init hε0 hε1 hh hK hn qF M t

end Transfer

/-! ## C2: one attempt of the algorithmic sampler -/

/-- **C2: output probabilities of one attempt of the algorithmic sampler.**  Let `W` be valid
weights that are `(1 ± ε)`-accurate, `K` a factorization bound, `n` a bound on the levels (the
length of the tape) and `4 exp (-M / (2 Bbar)) ≤ η`.  Then one attempt (generation procedure on
a random tape, abort test, uniform index) outputs every canonical word of `𝒯(qF)` with
probability between `(1 - η) / (M h(qF))` and `1 / (M h(qF))`. -/
theorem alg_attempt_prob_bounds {n : ℕ} (hn : ∀ q, A.level q ≤ n) (W : ValidW A) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hh : ∀ q', (1 - ε) * (A.C I q' : ℝ) ≤ W.h q' ∧ W.h q' ≤ (1 + ε) * (A.C I q' : ℝ))
    {K : ℕ} (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t)
    (qF : Q) {M : ℕ} {η : ℝ} (hη : 4 * Real.exp (-(M : ℝ) / (2 * Bbar ε K n)) ≤ η)
    (u : CanWord A I qF) :
    (1 - η) / (M * W.h qF) ≤ (algAttemptLaw I n W qF M).real {some u} ∧
      (algAttemptLaw I n W qF M).real {some u} ≤ 1 / (M * W.h qF) := by
  classical
  have hFT : Fintype (A.Tape n) := Fintype.ofFinite _
  have hq : 0 < W.h qF := W.pos qF
  have hp : 0 < 1 / W.h qF := one_div_pos.2 hq
  have ha0 : 0 ≤ (A.tapeMeasure W.h W.pos W.mono n).real
      ({ω | u ∈ A.algTermSet I qF ω} \ A.algOk I n qF M) / (1 / W.h qF) :=
    div_nonneg measureReal_nonneg hp.le
  have haη : (A.tapeMeasure W.h W.pos W.mono n).real
      ({ω | u ∈ A.algTermSet I qF ω} \ A.algOk I n qF M) / (1 / W.h qF) ≤ η :=
    (div_le_iff₀ hp).2 ((alg_abort hn W hε0 hε1 (fun q' _ => hh q') hK qF M u).trans
      (mul_le_mul_of_nonneg_right hη hp.le))
  have hval : (algAttemptLaw I n W qF M).real {some u}
      = (1 / W.h qF / M) * (1 - (A.tapeMeasure W.h W.pos W.mono n).real
          ({ω | u ∈ A.algTermSet I qF ω} \ A.algOk I n qF M) / (1 / W.h qF)) :=
    attempt_some_of_inclusion (A.tapeMeasure W.h W.pos W.mono n) (A.algTermSet I qF)
      (A.algOk I n qF M) (fun ω hω => card_algTermSet_le_of_mem_algOk hω) hp u
      (alg_incl hn W qF u)
  have hc : 1 / W.h qF / (M : ℝ) = 1 / (M * W.h qF) := by rw [div_div, mul_comm]
  have hc0 : 0 ≤ 1 / ((M : ℝ) * W.h qF) := by positivity
  rw [hval, hc]
  constructor
  · rw [div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) hc0
  · exact mul_le_of_le_one_right hc0 (by linarith)

/-! ## C3: the repeated algorithmic sampler -/

/-- **C3: the repeated algorithmic sampler is almost uniform.**  Under the hypotheses of
`alg_attempt_prob_bounds`, with `0 < M` and `η < 1`: the output of `R` independent attempts
(`none` if all of them fail) is within total variation distance `η + f ^ R` of the uniform law
on the canonical words of `𝒯(qF)`, where `f` is the failure probability of one attempt, and
`f ≤ 1 - (1 - η) / ((1 + ε) M)`. -/
theorem alg_sampler_uniform {n : ℕ} (hn : ∀ q, A.level q ≤ n) (W : ValidW A) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hh : ∀ q', (1 - ε) * (A.C I q' : ℝ) ≤ W.h q' ∧ W.h q' ≤ (1 + ε) * (A.C I q' : ℝ))
    {K : ℕ} (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t)
    (qF : Q) {M : ℕ} (hM0 : 0 < M) {η : ℝ}
    (hη : 4 * Real.exp (-(M : ℝ) / (2 * Bbar ε K n)) ≤ η) (hη1 : η < 1) (R : ℕ) :
    (1 / 2) * ((algSampleLaw I n W qF M R).real {none}
        + ∑ u : CanWord A I qF,
            |(algSampleLaw I n W qF M R).real {some u} - 1 / (A.C I qF : ℝ)|)
      ≤ η + (algAttemptLaw I n W qF M).real {none} ^ R ∧
    (algAttemptLaw I n W qF M).real {none} ≤ 1 - (1 - η) / ((1 + ε) * M) := by
  classical
  have hFT : Fintype (A.Tape n) := Fintype.ofFinite _
  have hq : 0 < W.h qF := W.pos qF
  have hp : 0 < 1 / W.h qF := one_div_pos.2 hq
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM0
  have hη0 : 0 ≤ η := le_trans (by positivity) hη
  -- accuracy and positivity of `h qF` force `𝒯(qF)` to be nonempty
  have hC : 0 < A.C I qF := by
    rcases Nat.eq_zero_or_pos (A.C I qF) with h0 | h0
    · have h1 := (hh qF).2
      rw [h0, Nat.cast_zero, mul_zero] at h1
      exact absurd hq (not_lt.2 h1)
    · exact h0
  have hne : Nonempty (CanWord A I qF) := by
    rw [← Fintype.card_pos_iff, card_CanWord]
    exact hC
  have hM : ∀ ω ∈ A.algOk I n qF M, (A.algTermSet I qF ω).card ≤ M :=
    fun ω hω => card_algTermSet_le_of_mem_algOk hω
  have hincl : ∀ u : CanWord A I qF, (A.tapeMeasure W.h W.pos W.mono n).real
      {ω | u ∈ A.algTermSet I qF ω} = 1 / W.h qF := alg_incl hn W qF
  have habort : ∀ u : CanWord A I qF, (A.tapeMeasure W.h W.pos W.mono n).real
      ({ω | u ∈ A.algTermSet I qF ω} \ A.algOk I n qF M) ≤ η * (1 / W.h qF) := fun u =>
    (alg_abort hn W hε0 hε1 (fun q' _ => hh q') hK qF M u).trans
      (mul_le_mul_of_nonneg_right hη hp.le)
  constructor
  · have htv := sampler_tv_le (A.tapeMeasure W.h W.pos W.mono n) (A.algTermSet I qF)
      (A.algOk I n qF M) hM0 hM hp hη0 hη1 hincl habort R
    rw [card_CanWord] at htv
    simp only [algSampleLaw_real]
    exact htv
  · have hnone := attempt_none_le (A.tapeMeasure W.h W.pos W.mono n) (A.algTermSet I qF)
      (A.algOk I n qF M) hM0 hM hp hincl habort
    rw [card_CanWord] at hnone
    refine hnone.trans (sub_le_sub_left ?_ 1)
    have hacc : W.h qF ≤ (1 + ε) * (A.C I qF : ℝ) := (hh qF).2
    have hε' : (0 : ℝ) < 1 + ε := by linarith
    have hkey : 1 / ((1 + ε) * (M : ℝ)) ≤ 1 / W.h qF / M * (A.C I qF : ℝ) := by
      rw [div_div, div_mul_eq_mul_div, one_mul,
        div_le_div_iff₀ (mul_pos hε' hMpos) (mul_pos hq hMpos), one_mul]
      calc W.h qF * (M : ℝ) ≤ (1 + ε) * (A.C I qF : ℝ) * M :=
            mul_le_mul_of_nonneg_right hacc hMpos.le
        _ = (A.C I qF : ℝ) * ((1 + ε) * M) := by ring
    calc (1 - η) / ((1 + ε) * (M : ℝ)) = 1 / ((1 + ε) * (M : ℝ)) * (1 - η) := by ring
      _ ≤ 1 / W.h qF / M * (A.C I qF : ℝ) * (1 - η) :=
          mul_le_mul_of_nonneg_right hkey (by linarith)

/-! ## C4: the whole algorithm -/

/-- The probability of an output of the whole algorithm is the average, over the state returned
by the counter, of the probability of that output under `R` attempts with the weights of the
state. -/
theorem pipelineLaw_real (I : Indep α) (n γ β : ℕ) (qF : Q) {M : ℕ} (hM0 : 0 < M) (R : ℕ)
    (y : Option (CanWord A I qF)) :
    (A.pipelineLaw I n γ β qF M R).real {y}
      = ∫ s, (algSampleLaw I n s.weights qF M R).real {y} ∂(A.algCounterLaw I n γ β) := by
  have hprob : ∀ s : CState A, IsProbabilityMeasure (algSampleLaw I n s.weights qF M R) :=
    fun s => algSampleLaw_prob I n s.weights qF hM0 R
  exact bind_real_singleton (A.algCounterLaw I n γ β)
    (fun s => algSampleLaw I n s.weights qF M R) y

/-- **C4, main theorem: the whole algorithm samples almost uniformly.**

Let `A` be a layered automaton all of whose states are reachable and have level at most `n`
(the length of the tape), `K` a factorization bound, `0 < ε < 1`, `β ≥ 8 (1 + ε) K n / ε²`,
`0 < M` and `4 exp (-M / (2 Bbar)) ≤ η < 1`.  Run the level-restart counter with the imperative
generation procedure (`γ` batches of `β` runs per level) and then `R` attempts of the
accept–reject sampler with the weights returned by the counter and fresh tapes.  The output
(`none` if all attempts fail) is within total variation distance
`|Q| (√(7/16))^γ + η + (1 - (1 - η) / ((1 + ε) M))^R` of the uniform law on the canonical words
of the traces of `𝒯(qF)`. -/
theorem pipeline_uniform {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {K : ℕ}
    (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t) {β : ℕ} (hβ1 : 1 ≤ β)
    (hβ : 8 * (1 + ε) * K * n ≤ β * ε ^ 2) (γ : ℕ) (qF : Q) {M : ℕ} (hM0 : 0 < M) {η : ℝ}
    (hη : 4 * Real.exp (-(M : ℝ) / (2 * Bbar ε K n)) ≤ η) (hη1 : η < 1) (R : ℕ) :
    (1 / 2) * ((A.pipelineLaw I n γ β qF M R).real {none}
        + ∑ u : CanWord A I qF,
            |(A.pipelineLaw I n γ β qF M R).real {some u} - 1 / (A.C I qF : ℝ)|)
      ≤ (Nat.card Q : ℝ) * Real.sqrt (7 / 16) ^ γ + η
        + (1 - (1 - η) / ((1 + ε) * M)) ^ R := by
  have hCpos : (0 : ℝ) < A.C I qF := by exact_mod_cast C_pos_of_nonempty (hreach qF)
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM0
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM0
  have hη0 : 0 ≤ η := le_trans (by positivity) hη
  have hprob : ∀ s : CState A, IsProbabilityMeasure (algSampleLaw I n s.weights qF M R) :=
    fun s => algSampleLaw_prob I n s.weights qF hM0 R
  -- the bound on the failure probability of one attempt is nonnegative
  have hfbar : 0 ≤ 1 - (1 - η) / ((1 + ε) * M) := by
    have hden : (0 : ℝ) < (1 + ε) * M := mul_pos (by linarith) hMpos
    have h1 : (1 - η) / ((1 + ε) * M) ≤ 1 := by
      rw [div_le_one hden]
      nlinarith
    linarith
  have hc : (Fintype.card (CanWord A I qF) : ℝ) * (1 / (A.C I qF : ℝ)) = 1 := by
    rw [card_CanWord, mul_one_div, div_self hCpos.ne']
  -- mixture over the state of the counter: accurate weights / inaccurate weights
  have key := mixture_tv_le (A.algCounterLaw I n γ β)
    (fun s => algSampleLaw I n s.weights qF M R) hc (add_nonneg hη0 (pow_nonneg hfbar R))
    {s | ∀ q, (1 - ε) * (A.C I q : ℝ) ≤ s.weights.h q
      ∧ s.weights.h q ≤ (1 + ε) * (A.C I q : ℝ)}
    (fun s hs => by
      obtain ⟨h1, h2⟩ := alg_sampler_uniform hn s.weights hε0.le hε1 hs hK qF hM0 hη hη1 R
      exact h1.trans (add_le_add le_rfl (pow_le_pow_left₀ measureReal_nonneg h2 R)))
    (alg_counter_accurate hn hreach hε0 hK hβ1 hβ γ)
  have hdef : A.pipelineLaw I n γ β qF M R
      = (A.algCounterLaw I n γ β).bind fun s => algSampleLaw I n s.weights qF M R := rfl
  rw [hdef]
  linarith

/-- **C4 with the parameters of the paper.**  If moreover `γ ≥ 2 ln(|Q| / δ) / ln(16/7)`, the
output of the whole algorithm is within total variation distance
`δ + η + (1 - (1 - η) / ((1 + ε) M))^R` of the uniform law. -/
theorem pipeline_uniform_delta {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {K : ℕ}
    (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t) {β : ℕ} (hβ1 : 1 ≤ β)
    (hβ : 8 * (1 + ε) * K * n ≤ β * ε ^ 2) {δ : ℝ} (hδ : 0 < δ) {γ : ℕ}
    (hγ : 2 * Real.log (Nat.card Q / δ) / Real.log (16 / 7) ≤ γ) (qF : Q) {M : ℕ} (hM0 : 0 < M)
    {η : ℝ} (hη : 4 * Real.exp (-(M : ℝ) / (2 * Bbar ε K n)) ≤ η) (hη1 : η < 1) (R : ℕ) :
    (1 / 2) * ((A.pipelineLaw I n γ β qF M R).real {none}
        + ∑ u : CanWord A I qF,
            |(A.pipelineLaw I n γ β qF M R).real {some u} - 1 / (A.C I qF : ℝ)|)
      ≤ δ + η + (1 - (1 - η) / ((1 + ε) * M)) ^ R := by
  have h1 := pipeline_uniform hn hreach hε0 hε1 hK hβ1 hβ γ qF hM0 hη hη1 R
  have h2 : (Nat.card Q : ℝ) * Real.sqrt (7 / 16) ^ γ ≤ δ := mul_sqrt_pow_le_of_log_le hδ hγ
  linarith

/-! ## C5: the factorization bound discharged by the width -/

omit [Finite α] [Finite Q] in
/-- The Dilworth bound `K = ⌊(n / ω + 1) ^ (ω - 1)⌋` for the factorization number of the traces
of an automaton all of whose levels are at most `n`, when the independence relation has width
at most `ω ≥ 1`. -/
lemma factBound_width_of_level_le {n : ℕ} (hn : ∀ q, A.level q ≤ n) {ω : ℕ} (hω : 1 ≤ ω)
    (hI : I.WidthLE ω) :
    ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q,
      I.FactBound ⌊((n : ℝ) / ω + 1) ^ (ω - 1)⌋₊ j t :=
  fun q j _ t ht =>
    Indep.factBound_width hω hI n j t ((length_of_mem_traces ht).le.trans (hn q))

/-- **C5: the main theorem with the factorization bound discharged by the width.**  If every
set of pairwise independent letters has at most `ω ≥ 1` elements, `pipeline_uniform` holds with
`K = ⌊(n / ω + 1) ^ (ω - 1)⌋` and no hypothesis on `K`. -/
theorem pipeline_uniform_width {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {ω : ℕ}
    (hω : 1 ≤ ω) (hI : I.WidthLE ω) {β : ℕ} (hβ1 : 1 ≤ β)
    (hβ : 8 * (1 + ε) * ((⌊((n : ℝ) / ω + 1) ^ (ω - 1)⌋₊ : ℕ) : ℝ) * n ≤ β * ε ^ 2) (γ : ℕ)
    (qF : Q) {M : ℕ} (hM0 : 0 < M) {η : ℝ}
    (hη : 4 * Real.exp (-(M : ℝ) / (2 * Bbar ε ⌊((n : ℝ) / ω + 1) ^ (ω - 1)⌋₊ n)) ≤ η)
    (hη1 : η < 1) (R : ℕ) :
    (1 / 2) * ((A.pipelineLaw I n γ β qF M R).real {none}
        + ∑ u : CanWord A I qF,
            |(A.pipelineLaw I n γ β qF M R).real {some u} - 1 / (A.C I qF : ℝ)|)
      ≤ (Nat.card Q : ℝ) * Real.sqrt (7 / 16) ^ γ + η
        + (1 - (1 - η) / ((1 + ε) * M)) ^ R :=
  pipeline_uniform hn hreach hε0 hε1 (factBound_width_of_level_le hn hω hI) hβ1 hβ γ qF hM0 hη
    hη1 R

end LNFA

end CountingToSampling

/-! ## Axiom audit -/

#print axioms CountingToSampling.mixture_tv_le
#print axioms CountingToSampling.LNFA.card_CanWord
#print axioms CountingToSampling.LNFA.Galg_eq_Gmodel
#print axioms CountingToSampling.LNFA.algCounterLaw_eq
#print axioms CountingToSampling.LNFA.alg_counter_accurate
#print axioms CountingToSampling.LNFA.alg_counter_cost
#print axioms CountingToSampling.LNFA.alg_attempt_prob_bounds
#print axioms CountingToSampling.LNFA.alg_sampler_uniform
#print axioms CountingToSampling.LNFA.pipeline_uniform
#print axioms CountingToSampling.LNFA.pipeline_uniform_delta
#print axioms CountingToSampling.LNFA.pipeline_uniform_width
#print axioms CountingToSampling.LNFA.CanWord.trace_bijective
#print axioms CountingToSampling.LNFA.algTermSet_image_word
#print axioms CountingToSampling.LNFA.algSampleLaw_eq_map_pi
#print axioms CountingToSampling.LNFA.pipelineLaw_real
#print axioms CountingToSampling.LNFA.pipelineLaw_prob
#print axioms CountingToSampling.LNFA.genQueries_le_of_mem_algOk
