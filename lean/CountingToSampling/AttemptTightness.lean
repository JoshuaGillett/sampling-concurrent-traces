import CountingToSampling.AttemptExact
import CountingToSampling.TightRemark
import CountingToSampling.TightBinaryMoments

/-!
# Tightness, stated for the sampler

The tightness results of the earlier files (`TightBinaryMoments.lean`, `TightCapWidth.lean`,
`TightRemark.lean`) are statements about the size `X = |S(q_n)|` of the terminal set under the
coin measure.  The paper states their consequences for the sampler of Section "Sampling from
frozen counts".  This file proves those consequences, for the coin model (`sampleLaw`, `okSet`
of `Main.lean`) and for the procedure (`algAttemptLaw`, `algOk` of `EndToEnd.lean`).

## 1. Survival limits every selection rule (paragraph "A critical branching process")

* `rule_success_le_survival`: on any probability space, a rule whose output, when it is
  `some t`, is a member of the terminal set `S`, satisfies
  `Pr[output ≠ ⊥] ≤ Pr[S ≠ ∅]`.
* `attempt_success_le_survival`: `Attempt` is such a rule, for every abort event and every cap
  `M`.  `LNFA.rule_success_le_survival_coins`, `LNFA.rule_success_le_survival_alg`,
  `LNFA.sample_success_le_survival`, `LNFA.alg_success_le_survival`: the same for the terminal
  set of a layered automaton, in the coin model and for the generation procedure on a random
  tape.
* On the binary tree with exact weights (`Tight.tree 1 n`): `Tight.binary_rule_success_le`,
  `Tight.binary_alg_rule_success_le` (every rule), `Tight.binary_sample_success_le`,
  `Tight.binary_alg_success_le`, `Tight.binary_algSuccessProb_le` (`Attempt`, every cap `M`):
  the success probability is at most `4 / (n + 4)`.

## 2. A small cap makes the sampler abort (remark after Corollary `cor:cap`)

On `Tight.tree ω n`, `n ≥ 1`, let `τ = pnode u` be a node at the last state written with
letters of the last index, and `E = E[X | τ ∈ R]` (`WTree.meanGiven`).  For every cap `M` with
`(M : ℝ) < E / 2`:

* `Tight.size_abort_ge_of_cap_lt`: `Pr[τ ∈ R, X > M] ≥ c_ω² / 8 · Pr[τ ∈ R]`;
* `Tight.coins_abort_ge_of_cap_lt`, `Tight.coinAbortProb_ge_of_cap_lt`: the abort event of the
  sampler (the complement of `okSet … M`) has conditional probability at least `c_ω² / 8`
  given `τ ∈ R`;
* `Tight.algAbortProb_ge_of_cap_lt`: the same for the procedure, `a_τ ≥ c_ω² / 8`
  (`Tight.alg_abort_ge_of_cap_lt`: written with the events of the tape and `algOk`);
  `Tight.alg_attempt_top_le`: hence `Pr[Attempt returns τ] ≤ (1 - c_ω²/8) / (M h(q_n))`;
* `Tight.cap_lt_half_mean_of_lt_pow`, `Tight.algAbortProb_ge_of_cap_lt_pow`: every
  `M < (ω-1)! / (4 (2ω-1)!) · n^ω` is such a cap (`E / 2 = Ω_ω(n^ω)`).

Here `c_ω = Tight.cω ω = (ω-1)! / ((2ω-1)! 2^(ω+1))`.

## 3. The comparison of return probabilities (same remark)

`LNFA.sizeOkSet`, `LNFA.sizeSampleLaw`: the attempt of the coin model that rejects on the
terminal size only (`ok = {X ≤ M}`); `LNFA.algSizeOk`, `LNFA.algSizeAttemptLaw`: the same for
the procedure; `LNFA.sizeSample_eq`: it returns the target `t` with probability
`(1 - Pr[X > M | t ∈ R]) / (M h(qF))`; `LNFA.algSizeAttemptLaw_canWordOf`: the two attempts
return corresponding outputs with the same probability.

On `Tight.tree ω n`, with `τ = pnode u` (last index) and `τ' = bnode u'` (first index), both at
the last state:

* `Tight.sizeSample_top_le`: `Pr[return τ] ≤ (1 - c_ω²/8) / (M h(q_n))` for `M < E/2`, `n ≥ 1`;
* `Tight.sizeSample_bot_ge`: `Pr[return τ'] ≥ (1 - (2 + n/ω)/M) / (M h(q_n))` for every `M`;
* `Tight.sizeSample_compare`:
  `Pr[return τ] · (1 - (2 + n/ω)/M) ≤ (1 - c_ω²/8) · Pr[return τ']`;
* `Tight.sizeSample_top_lt_bot`: if `M ≥ 1` and `(2 + n/ω)/M < c_ω²/8`, then
  `Pr[return τ] < Pr[return τ']`; `Tight.sizeSample_top_le_ratio`: under the same condition
  `Pr[return τ] ≤ ρ · Pr[return τ']` with `ρ = (1 - c_ω²/8) / (1 - (2 + n/ω)/M) < 1`;
* `Tight.sizeSample_top_le_factor`: if `(2 + n/ω)/M ≤ c_ω²/16`, then
  `Pr[return τ] ≤ κ_ω · Pr[return τ']` with `κ_ω = (1 - c_ω²/8) / (1 - c_ω²/16) < 1`
  (`Tight.biasFactor`, `Tight.biasFactor_lt_one`), a constant depending only on `ω`;
* `Tight.exists_cap_in_regime`: for `ω ≥ 2` and `n > 41 / c_ω³` such a cap exists (the regime
  `n ≪ M < E/2` is not empty), and `Tight.size_rejection_biased` is the resulting statement;
* `Tight.algSize_top_le`, `Tight.algSize_bot_ge`, `Tight.algSize_top_lt_bot`,
  `Tight.algSize_top_le_factor`: the same for the procedure.

## Deviations from the wording of the paper, and hypotheses

* Indices are `0, …, ω-1`: "index `ω`" is `top ω` and "index `1`" is `bot ω`.  The node `τ` of
  Proposition `prop:tight` is `pnode u hu.le` for a Bool-word `u` of length `n` (every node at
  the last state whose trace uses only letters of the last index has this form, see
  `Tight.prop_tight`), and `τ'` is `Remark.bnode u' hu'.le`.  As targets of the sampler they are
  `Tight.ptgt u hu` and `Tight.btgt u' hu'`; `LNFA.canWordOf` turns them into outputs of the
  procedure.
* The exact weights are `Tight.exactW ω n : ValidW (aut ω n)` (`h = C`); the tape has length
  `n`.  `h(q_n)` is written `hC ω n (Fin.last n)`; it is `C(q_n) = 2^n · C(n+ω-1, ω-1)`
  (`Tight.hC_eq`).
* `n ≥ 1` is needed for the constant `c_ω` (as in `Tight.cap_tight_const`).  `c_ω` is the
  explicit constant of `TightCapWidth.lean`; the paper only says "a positive constant depending
  only on `ω`".
* The comparison of return probabilities is for terminal-size rejection alone, as in the paper:
  the query-cap test is not part of `sizeSampleLaw`.  The upper bound for `τ` also holds for the
  full attempt (`Tight.alg_attempt_top_le`), the lower bound for `τ'` is proved only without the
  query-cap test.
* "By a constant factor for `n ≪ M < E/2`" is made explicit as: `(2 + n/ω)/M ≤ c_ω²/16` and
  `M < E/2` imply the factor `κ_ω < 1`.  `Tight.exists_cap_in_regime` needs `ω ≥ 2` (the paper
  states the asymmetry for `ω ≥ 2`; for `ω = 1` the first and the last index coincide) and the
  explicit threshold `n > 41 / c_ω³`.
* In `rule_success_le_survival` and its instances the rule may use any additional randomness:
  the probability space `Ω` is arbitrary, the coins (or the tape) are a measurable map on it
  with the law of the model.

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable section

namespace CountingToSampling

/-! ## 1. Survival limits every selection rule -/

section Rule

variable {Ω T : Type*}

/-- **Survival limits every selection rule.**  On any probability space, let `S` be the random
terminal set and `out` any rule whose output, when it is `some t`, is a member of `S`.  Then
`Pr[output ≠ ⊥] ≤ Pr[S ≠ ∅]`. -/
theorem rule_success_le_survival [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (S : Ω → Finset T) (out : Ω → Option T) (hout : ∀ x t, out x = some t → t ∈ S x) :
    P.real {x | out x ≠ none} ≤ P.real {x | (S x).Nonempty} := by
  refine measureReal_mono fun x hx => ?_
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 hx
  exact ⟨t, hout x t ht⟩

/-- An attempt outputs a member of the terminal set. -/
theorem attemptOut_mem {S : Ω → Finset T} {ok : Set Ω} {M : ℕ} {x : Ω} {i : Fin M} {t : T}
    (h : attemptOut S ok x i = some t) : t ∈ S x := by
  unfold attemptOut at h
  split_ifs at h with hi
  have h1 : ((S x).equivFin.symm ⟨i, hi.2⟩ : T) = t := Option.some.inj h
  exact h1 ▸ ((S x).equivFin.symm ⟨i, hi.2⟩).2

/-- **`Attempt` is a selection rule**: whatever the abort event and the cap `M`, one attempt
succeeds with probability at most `Pr[S ≠ ∅]`. -/
theorem attempt_success_le_survival [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (S : Ω → Finset T) (ok : Set Ω) (M : ℕ) :
    (attemptLaw P S ok M).real {none}ᶜ ≤ P.real {x | (S x).Nonempty} := by
  have hmeas : Measurable (fun p : Ω × Fin M => attemptOut S ok p.1 p.2) := Measurable.of_discrete
  rw [attemptLaw, map_measureReal_apply hmeas MeasurableSet.of_discrete]
  rcases Nat.eq_zero_or_pos M with rfl | hM0
  · have hempty : (fun p : Ω × Fin 0 => attemptOut S ok p.1 p.2) ⁻¹' {none}ᶜ = ∅ :=
      Set.eq_empty_of_isEmpty _
    rw [hempty, measureReal_empty]
    exact measureReal_nonneg
  · have hne : Nonempty (Fin M) := ⟨⟨0, hM0⟩⟩
    have hsub : (fun p : Ω × Fin M => attemptOut S ok p.1 p.2) ⁻¹' {none}ᶜ
        ⊆ {x | (S x).Nonempty} ×ˢ (Set.univ : Set (Fin M)) := by
      rintro ⟨x, i⟩ hp
      obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 hp
      exact ⟨⟨t, attemptOut_mem ht⟩, Set.mem_univ _⟩
    calc (P.prod (uniformFin M)).real
          ((fun p : Ω × Fin M => attemptOut S ok p.1 p.2) ⁻¹' {none}ᶜ)
        ≤ (P.prod (uniformFin M)).real ({x | (S x).Nonempty} ×ˢ (Set.univ : Set (Fin M))) :=
          measureReal_mono hsub
      _ = P.real {x | (S x).Nonempty} * (uniformFin M).real Set.univ := by
          rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
          rfl
      _ = P.real {x | (S x).Nonempty} := by rw [probReal_univ, mul_one]

end Rule

namespace LNFA

section Survival

variable {α Q : Type*} [Finite α] [Finite Q] {A : LNFA α Q} {I : Indep α} {h : Q → ℝ}
  {hpos : ∀ q, 0 < h q} {hmono : ∀ {p a q}, A.δ p a q → h p ≤ h q}

/-- The terminal set is nonempty iff some node of state `qF` is retained. -/
lemma termSet_nonempty_iff {qF : Q} {ξ : A.Node I → Bool} :
    (A.termSet I h hpos hmono qF ξ).Nonempty
      ↔ (A.canonTree I h hpos hmono).count (A.nodesAt I qF) ξ ≠ 0 := by
  rw [← card_termSet qF ξ]
  exact Finset.card_ne_zero.symm

/-- The sample set `S(qF)` of a run on the tape `ω` has the size of the terminal set of the
coin model for the node coins read off `ω`. -/
lemma card_generate_eq_count {n : ℕ} (hn : ∀ q, A.level q ≤ n) (W : ValidW A) (qF : Q)
    (ω : A.Tape n) :
    (A.generate I ω n qF).card
      = (A.canonTree I W.h W.pos W.mono).count (A.nodesAt I qF) (A.coinsOfTape I ω) := by
  rw [generate_eq_modelFamily (h := W.h) (hpos := W.pos) (hmono := W.mono) hn ω (hn qF),
    card_modelFamily]

/-- **Every selection rule, coin model.**  Let the node coins `ξ` be a random variable with the
law of the coin model on some probability space, and `out` a rule that outputs `⊥` or a retained
node of state `qF`.  Then `Pr[output ≠ ⊥] ≤ Pr[S(qF) ≠ ∅]`. -/
theorem rule_success_le_survival_coins {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ξ : Ω → A.Node I → Bool) (hξ : Measurable ξ)
    (hlaw : P.map ξ = (A.canonTree I h hpos hmono).coins) (qF : Q)
    (out : Ω → Option (A.Node I))
    (hout : ∀ x y, out x = some y →
      y ∈ A.nodesAt I qF ∧ (A.canonTree I h hpos hmono).Retained (ξ x) y) :
    P.real {x | out x ≠ none}
      ≤ (A.canonTree I h hpos hmono).coins.real
          {c | (A.canonTree I h hpos hmono).count (A.nodesAt I qF) c ≠ 0} := by
  classical
  have hsub : {x | out x ≠ none}
      ⊆ ξ ⁻¹' {c | (A.canonTree I h hpos hmono).count (A.nodesAt I qF) c ≠ 0} := by
    intro x hx
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hx
    obtain ⟨hy1, hy2⟩ := hout x y hy
    show (A.canonTree I h hpos hmono).count (A.nodesAt I qF) (ξ x) ≠ 0
    rw [WTree.count]
    exact Finset.card_ne_zero.2 ⟨y, Finset.mem_filter.2 ⟨hy1, hy2⟩⟩
  calc P.real {x | out x ≠ none}
      ≤ P.real (ξ ⁻¹' {c | (A.canonTree I h hpos hmono).count (A.nodesAt I qF) c ≠ 0}) :=
        measureReal_mono hsub
    _ = (P.map ξ).real {c | (A.canonTree I h hpos hmono).count (A.nodesAt I qF) c ≠ 0} :=
        (map_measureReal_apply hξ MeasurableSet.of_discrete).symm
    _ = _ := by rw [hlaw]

/-- **`Attempt`, coin model**: one attempt succeeds with probability at most
`Pr[S(qF) ≠ ∅]`, for every cap `M`. -/
theorem sample_success_le_survival (qF : Q) (M : ℕ) :
    (A.sampleLaw I h hpos hmono qF M).real {none}ᶜ
      ≤ (A.canonTree I h hpos hmono).coins.real
          {c | (A.canonTree I h hpos hmono).count (A.nodesAt I qF) c ≠ 0} := by
  classical
  refine (attempt_success_le_survival _ _ _ M).trans (le_of_eq ?_)
  congr 1
  ext c
  exact termSet_nonempty_iff

end Survival

section SurvivalAlg

variable {α Q : Type*} [Finite α] [Finite Q] {A : LNFA α Q} {I : Indep α}

/-- **Every selection rule, procedure.**  Let the tape be a random variable with the law
`tapeMeasure` of the weights `W` on some probability space, and `out` a rule that outputs `⊥` or
a word of the sample set `S(qF)` of the generation run on that tape.  Then
`Pr[output ≠ ⊥] ≤ Pr[S(qF) ≠ ∅]`. -/
theorem rule_success_le_survival_alg {n : ℕ} (hn : ∀ q, A.level q ≤ n) (W : ValidW A)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (tape : Ω → A.Tape n) (htape : Measurable tape)
    (hlaw : P.map tape = A.tapeMeasure W.h W.pos W.mono n) (qF : Q)
    (out : Ω → Option (List α))
    (hout : ∀ x w, out x = some w → w ∈ A.generate I (tape x) n qF) :
    P.real {x | out x ≠ none}
      ≤ (A.canonTree I W.h W.pos W.mono).coins.real
          {c | (A.canonTree I W.h W.pos W.mono).count (A.nodesAt I qF) c ≠ 0} := by
  have hsub : {x | out x ≠ none}
      ⊆ tape ⁻¹' {ω | A.coinsOfTape I ω ∈
          {c | (A.canonTree I W.h W.pos W.mono).count (A.nodesAt I qF) c ≠ 0}} := by
    intro x hx
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 hx
    show (A.canonTree I W.h W.pos W.mono).count (A.nodesAt I qF) (A.coinsOfTape I (tape x)) ≠ 0
    rw [← card_generate_eq_count hn W qF (tape x)]
    exact Finset.card_ne_zero.2 ⟨w, hout x w hw⟩
  calc P.real {x | out x ≠ none}
      ≤ P.real (tape ⁻¹' {ω | A.coinsOfTape I ω ∈
          {c | (A.canonTree I W.h W.pos W.mono).count (A.nodesAt I qF) c ≠ 0}}) :=
        measureReal_mono hsub
    _ = (P.map tape).real {ω | A.coinsOfTape I ω ∈
          {c | (A.canonTree I W.h W.pos W.mono).count (A.nodesAt I qF) c ≠ 0}} :=
        (map_measureReal_apply htape (Set.toFinite _).measurableSet).symm
    _ = _ := by rw [hlaw, tape_real_coinsOfTape hn W]

/-- **`Attempt`, procedure**: one attempt of the sampler succeeds with probability at most
`Pr[S(qF) ≠ ∅]`, for every cap `M`. -/
theorem alg_success_le_survival {n : ℕ} (hn : ∀ q, A.level q ≤ n) (W : ValidW A) (qF : Q)
    (M : ℕ) :
    (algAttemptLaw I n W qF M).real {none}ᶜ
      ≤ (A.canonTree I W.h W.pos W.mono).coins.real
          {c | (A.canonTree I W.h W.pos W.mono).count (A.nodesAt I qF) c ≠ 0} := by
  classical
  have hFT : Fintype (A.Tape n) := Fintype.ofFinite _
  rw [algAttemptLaw]
  refine (attempt_success_le_survival _ _ _ M).trans (le_of_eq ?_)
  have hset : {ω : A.Tape n | (A.algTermSet I qF ω).Nonempty}
      = {ω | A.coinsOfTape I ω ∈
          {c | (A.canonTree I W.h W.pos W.mono).count (A.nodesAt I qF) c ≠ 0}} := by
    ext ω
    show (A.algTermSet I qF ω).Nonempty
      ↔ (A.canonTree I W.h W.pos W.mono).count (A.nodesAt I qF) (A.coinsOfTape I ω) ≠ 0
    rw [← card_generate_eq_count hn W qF ω, ← card_algTermSet qF ω]
    exact Finset.card_ne_zero.symm
  rw [hset, tape_real_coinsOfTape hn W]

end SurvivalAlg

/-! ## The attempt that rejects on the terminal size only -/

section SizeOnly

variable {α Q : Type*} [Finite α] [Finite Q] {A : LNFA α Q} {I : Indep α} {h : Q → ℝ}
  {hpos : ∀ q, 0 < h q} {hmono : ∀ {p a q}, A.δ p a q → h p ≤ h q}

/-- The no-abort event of the attempt that rejects on the terminal size only: at most `M`
retained targets. -/
def sizeOkSet (A : LNFA α Q) (I : Indep α) (h : Q → ℝ) (hpos : ∀ q, 0 < h q)
    (hmono : ∀ {p a q}, A.δ p a q → h p ≤ h q) (qF : Q) (M : ℕ) : Set (A.Node I → Bool) :=
  {ω | (A.canonTree I h hpos hmono).count (A.nodesAt I qF) ω ≤ M}

/-- The output law of one attempt that rejects on the terminal size only (no query-cap test),
in the coin model. -/
def sizeSampleLaw (A : LNFA α Q) (I : Indep α) (h : Q → ℝ) (hpos : ∀ q, 0 < h q)
    (hmono : ∀ {p a q}, A.δ p a q → h p ≤ h q) (qF : Q) (M : ℕ) :
    Measure (Option (A.Tgt I qF)) :=
  attemptLaw (A.canonTree I h hpos hmono).coins (A.termSet I h hpos hmono qF)
    (A.sizeOkSet I h hpos hmono qF M) M

/-- The conditional probability that the terminal-size test rejects (`X > M`), given that the
target `t` is retained. -/
def sizeAbortProb (A : LNFA α Q) (I : Indep α) (h : Q → ℝ) (hpos : ∀ q, 0 < h q)
    (hmono : ∀ {p a q}, A.δ p a q → h p ≤ h q) (qF : Q) (M : ℕ) (t : A.Tgt I qF) : ℝ :=
  (A.canonTree I h hpos hmono).coins.real
      ({ω | (A.canonTree I h hpos hmono).Retained ω t.1} ∩
        {ω | (M : ℝ) < ((A.canonTree I h hpos hmono).count (A.nodesAt I qF) ω : ℝ)})
    / (A.canonTree I h hpos hmono).coins.real {ω | (A.canonTree I h hpos hmono).Retained ω t.1}

/-- The sampler rejects whenever the terminal-size test does. -/
lemma okSet_subset_sizeOkSet (qF : Q) (M : ℕ) :
    A.okSet I h hpos hmono qF M ⊆ A.sizeOkSet I h hpos hmono qF M :=
  fun _ hω => hω.1

/-- **One attempt with terminal-size rejection only** returns the target `t` with probability
`(1 - Pr[X > M | t ∈ R]) / (M · h(qF))`. -/
theorem sizeSample_eq (h_init : h A.init = 1) (qF : Q) (M : ℕ) (t : A.Tgt I qF) :
    (A.sizeSampleLaw I h hpos hmono qF M).real {some t}
      = (1 - A.sizeAbortProb I h hpos hmono qF M t) / (M * h qF) := by
  classical
  have hp : 0 < 1 / h qF := one_div_pos.2 (hpos qF)
  have hset : {ω | t ∈ A.termSet I h hpos hmono qF ω}
      = {ω | (A.canonTree I h hpos hmono).Retained ω t.1} := by
    ext ω
    exact mem_termSet
  have hincl : (A.canonTree I h hpos hmono).coins.real {ω | t ∈ A.termSet I h hpos hmono qF ω}
      = 1 / h qF := by
    rw [coins_mem_termSet, h_init]
  have hincl' : (A.canonTree I h hpos hmono).coins.real
      {ω | (A.canonTree I h hpos hmono).Retained ω t.1} = 1 / h qF := by
    rw [← hset]
    exact hincl
  have hM : ∀ ω ∈ A.sizeOkSet I h hpos hmono qF M, (A.termSet I h hpos hmono qF ω).card ≤ M :=
    fun ω hω => by
      rw [card_termSet]
      exact hω
  have hval := attempt_some_of_inclusion (A.canonTree I h hpos hmono).coins
    (A.termSet I h hpos hmono qF) (A.sizeOkSet I h hpos hmono qF M) hM hp t hincl
  have hdiff : {ω | t ∈ A.termSet I h hpos hmono qF ω} \ A.sizeOkSet I h hpos hmono qF M
      = {ω | (A.canonTree I h hpos hmono).Retained ω t.1} ∩
        {ω | (M : ℝ) < ((A.canonTree I h hpos hmono).count (A.nodesAt I qF) ω : ℝ)} := by
    ext ω
    constructor
    · rintro ⟨h1, h2⟩
      have h2' : ¬ (A.canonTree I h hpos hmono).count (A.nodesAt I qF) ω ≤ M := h2
      refine ⟨mem_termSet.1 h1, ?_⟩
      show (M : ℝ) < ((A.canonTree I h hpos hmono).count (A.nodesAt I qF) ω : ℝ)
      exact_mod_cast not_le.1 h2'
    · rintro ⟨h1, h2⟩
      have h2' : (M : ℝ) < ((A.canonTree I h hpos hmono).count (A.nodesAt I qF) ω : ℝ) := h2
      refine ⟨mem_termSet.2 h1, fun hle => ?_⟩
      have hle' : (A.canonTree I h hpos hmono).count (A.nodesAt I qF) ω ≤ M := hle
      have hle'' : ((A.canonTree I h hpos hmono).count (A.nodesAt I qF) ω : ℝ) ≤ M := by
        exact_mod_cast hle'
      linarith
  rw [sizeSampleLaw, hval, hdiff, sizeAbortProb, hincl']
  ring

end SizeOnly

section SizeOnlyAlg

variable {α Q : Type*} [Finite α] [Finite Q] {A : LNFA α Q} {I : Indep α}

/-- The no-abort event of the procedure when only the terminal size is tested: at most `M`
words in `S(qF)`. -/
def algSizeOk (A : LNFA α Q) (I : Indep α) (n : ℕ) (qF : Q) (M : ℕ) : Set (A.Tape n) :=
  {ω | (A.generate I ω n qF).card ≤ M}

/-- **One attempt of the procedure with terminal-size rejection only**: run the generation
procedure on a random tape, return `⊥` if `|S(qF)| > M`, otherwise draw a uniform index in
`Fin M` and output the word of `S(qF)` with that index, if there is one. -/
def algSizeAttemptLaw (I : Indep α) (n : ℕ) (W : ValidW A) (qF : Q) (M : ℕ) :
    Measure (Option (CanWord A I qF)) :=
  attemptLaw (A.tapeMeasure W.h W.pos W.mono n) (A.algTermSet I qF) (A.algSizeOk I n qF M) M

/-- The sampler rejects whenever the terminal-size test does. -/
lemma algOk_subset_algSizeOk (I : Indep α) (n : ℕ) (qF : Q) (M : ℕ) :
    A.algOk I n qF M ⊆ A.algSizeOk I n qF M :=
  fun _ hω => hω.1

/-- The procedure with terminal-size rejection only returns the canonical word of a target with
the probability that the coin model returns the target. -/
theorem algSizeAttemptLaw_canWordOf {n : ℕ} (hn : ∀ q, A.level q ≤ n) (W : ValidW A) (qF : Q)
    (M : ℕ) (t : A.Tgt I qF) :
    (algSizeAttemptLaw I n W qF M).real {some (canWordOf t)}
      = (A.sizeSampleLaw I W.h W.pos W.mono qF M).real {some t} := by
  classical
  have hFT : Fintype (A.Tape n) := Fintype.ofFinite _
  have hM1 : ∀ ω ∈ A.algSizeOk I n qF M, (A.algTermSet I qF ω).card ≤ M := fun ω hω => by
    rw [card_algTermSet]
    exact hω
  have hM2 : ∀ ξ ∈ A.sizeOkSet I W.h W.pos W.mono qF M,
      (A.termSet I W.h W.pos W.mono qF ξ).card ≤ M := fun ξ hξ => by
    rw [card_termSet]
    exact hξ
  have hset : A.algSizeOk I n qF M ∩ {ω | canWordOf t ∈ A.algTermSet I qF ω}
      = {ω | A.coinsOfTape I ω ∈ A.sizeOkSet I W.h W.pos W.mono qF M ∩
          {ξ | t ∈ A.termSet I W.h W.pos W.mono qF ξ}} := by
    ext ω
    refine and_congr ?_ (canWordOf_mem_algTermSet_iff hn W ω t)
    show (A.generate I ω n qF).card ≤ M
      ↔ (A.canonTree I W.h W.pos W.mono).count (A.nodesAt I qF) (A.coinsOfTape I ω) ≤ M
    rw [card_generate_eq_count hn W qF ω]
  rw [algSizeAttemptLaw, sizeSampleLaw, attempt_some _ _ _ hM1, attempt_some _ _ _ hM2, hset,
    tape_real_coinsOfTape hn W]

end SizeOnlyAlg

end LNFA

namespace Tight

variable {ω n : ℕ}

/-! ## The instance: exact weights, targets -/

/-- Every state of `aut ω n` has level at most `n`. -/
lemma level_le_n (ω n : ℕ) (q : Fin (n + 1)) : (aut ω n).level q ≤ n :=
  Nat.lt_succ_iff.1 q.isLt

/-- The exact weights `h = C` of `aut ω n`, as valid weights. -/
abbrev exactW (ω n : ℕ) [NeZero ω] : LNFA.ValidW (aut ω n) where
  h := hC ω n
  pos := hC_pos ω n
  mono := fun h => hC_mono h
  init := hC_init ω n

/-- The canonical tree of the exact weights is `tree ω n`. -/
lemma canonTree_exactW (ω n : ℕ) [NeZero ω] :
    (aut ω n).canonTree (ind ω) (exactW ω n).h (exactW ω n).pos (exactW ω n).mono = tree ω n :=
  rfl

/-- The node `pnode u` (the Bool-word `u` written with letters of the last index), as a target
of the sampler at the last state. -/
def ptgt [NeZero ω] (u : List Bool) (hu : u.length = n) : (aut ω n).Tgt (ind ω) (Fin.last n) :=
  ⟨pnode u hu.le, LNFA.mem_nodesAt.2 (Fin.ext (by rw [pnode_state_val, Fin.val_last]; exact hu))⟩

/-- The node `bnode u'` (the Bool-word `u'` written with letters of the first index), as a
target of the sampler at the last state. -/
def btgt [NeZero ω] (u' : List Bool) (hu' : u'.length = n) :
    (aut ω n).Tgt (ind ω) (Fin.last n) :=
  ⟨Remark.bnode u' hu'.le,
    LNFA.mem_nodesAt.2 (Fin.ext (by rw [Remark.bnode_state_val, Fin.val_last]; exact hu'))⟩

@[simp] lemma ptgt_val [NeZero ω] (u : List Bool) (hu : u.length = n) :
    (ptgt (ω := ω) u hu).1 = pnode u hu.le := rfl

@[simp] lemma btgt_val [NeZero ω] (u' : List Bool) (hu' : u'.length = n) :
    (btgt (ω := ω) u' hu').1 = Remark.bnode u' hu'.le := rfl

/-- The output of the procedure that corresponds to `τ = pnode u` is the canonical word of the
trace `u` written with letters of the last index. -/
lemma canWordOf_ptgt_trace [NeZero ω] (u : List Bool) (hu : u.length = n) :
    ((LNFA.canWordOf (ptgt (ω := ω) u hu)).trace : Trace (ind ω))
      = Trace.mk (ind ω) (u.map (Prod.mk (top ω))) :=
  (LNFA.Node.mk_can (pnode u hu.le)).trans (pnode_trace u hu.le)

/-- The output of the procedure that corresponds to `τ' = bnode u'` is the canonical word of the
trace `u'` written with letters of the first index. -/
lemma canWordOf_btgt_trace [NeZero ω] (u' : List Bool) (hu' : u'.length = n) :
    ((LNFA.canWordOf (btgt (ω := ω) u' hu')).trace : Trace (ind ω))
      = Trace.mk (ind ω) (u'.map (Prod.mk (Remark.bot ω))) :=
  (LNFA.Node.mk_can (Remark.bnode u' hu'.le)).trans (Remark.bnode_trace u' hu'.le)

/-! ## 1. The binary tree: every selection rule succeeds with probability at most `4/(n+4)` -/

/-- **Survival limits every selection rule on the binary tree, coin model.**  Let the node
coins `ξ` of the complete binary tree with exact weights (`tree 1 n`) be a random variable on
some probability space, and `out` any rule that outputs `⊥` or a member of the terminal set (a
retained node at the last state).  Then the rule succeeds with probability at most
`4 / (n + 4)`. -/
theorem binary_rule_success_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (n : ℕ) (ξ : Ω → (aut 1 n).Node (ind 1) → Bool) (hξ : Measurable ξ)
    (hlaw : P.map ξ = (tree 1 n).coins) (out : Ω → Option ((aut 1 n).Node (ind 1)))
    (hout : ∀ x y, out x = some y →
      y ∈ (aut 1 n).nodesAt (ind 1) (Fin.last n) ∧ (tree 1 n).Retained (ξ x) y) :
    P.real {x | out x ≠ none} ≤ 4 / ((n : ℝ) + 4) :=
  (LNFA.rule_success_le_survival_coins P ξ hξ hlaw (Fin.last n) out hout).trans
    prop_binary_survival

/-- **Survival limits every selection rule on the binary tree, procedure.**  Let the tape of
the generation procedure with the exact weights of `aut 1 n` be a random variable on some
probability space, and `out` any rule that outputs `⊥` or a word of the sample set `S(q_n)` of
the run on that tape.  Then the rule succeeds with probability at most `4 / (n + 4)`. -/
theorem binary_alg_rule_success_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (n : ℕ) (tape : Ω → (aut 1 n).Tape n) (htape : Measurable tape)
    (hlaw : P.map tape
      = (aut 1 n).tapeMeasure (exactW 1 n).h (exactW 1 n).pos (exactW 1 n).mono n)
    (out : Ω → Option (List (Sig 1)))
    (hout : ∀ x w, out x = some w → w ∈ (aut 1 n).generate (ind 1) (tape x) n (Fin.last n)) :
    P.real {x | out x ≠ none} ≤ 4 / ((n : ℝ) + 4) :=
  (LNFA.rule_success_le_survival_alg (level_le_n 1 n) (exactW 1 n) P tape htape hlaw
    (Fin.last n) out hout).trans prop_binary_survival

/-- **`Attempt` on the binary tree, coin model**: for every cap `M`, one attempt succeeds with
probability at most `4 / (n + 4)`. -/
theorem binary_sample_success_le (n M : ℕ) :
    ((aut 1 n).sampleLaw (ind 1) (hC 1 n) (hC_pos 1 n) (fun h => hC_mono h) (Fin.last n)
        M).real {none}ᶜ ≤ 4 / ((n : ℝ) + 4) :=
  (LNFA.sample_success_le_survival (Fin.last n) M).trans prop_binary_survival

/-- **`Attempt` on the binary tree, procedure**: for every cap `M`, one attempt of the sampler
with the exact weights succeeds with probability at most `4 / (n + 4)`. -/
theorem binary_alg_success_le (n M : ℕ) :
    (LNFA.algAttemptLaw (ind 1) n (exactW 1 n) (Fin.last n) M).real {none}ᶜ
      ≤ 4 / ((n : ℝ) + 4) :=
  (LNFA.alg_success_le_survival (level_le_n 1 n) (exactW 1 n) (Fin.last n) M).trans
    prop_binary_survival

/-- The same with the success probability `σ` of `AttemptExact.lean` (`M ≥ 1`). -/
theorem binary_algSuccessProb_le (n : ℕ) {M : ℕ} (hM0 : 0 < M) :
    LNFA.algSuccessProb (ind 1) n (exactW 1 n) (Fin.last n) M ≤ 4 / ((n : ℝ) + 4) := by
  rw [LNFA.algSuccessProb_eq_compl (ind 1) n (exactW 1 n) (Fin.last n) hM0]
  exact binary_alg_success_le n M

/-! ## 2. A small cap makes the sampler abort -/

/-- **Terminal-size test.**  On the instance of Proposition 7.1 with `n ≥ 1`, for every cap
`M < E / 2`, `E = E[X | τ ∈ R]`: given that `τ` is retained, the terminal set has more than
`M` elements with probability at least `c_ω² / 8`. -/
theorem size_abort_ge_of_cap_lt (ω n : ℕ) [NeZero ω] (hn : 1 ≤ n) (u : List Bool)
    (hu : u.length = n) (M : ℕ)
    (hM : (M : ℝ)
      < (tree ω n).meanGiven ((aut ω n).nodesAt (ind ω) (Fin.last n)) (pnode u hu.le) / 2) :
    cω ω ^ 2 / 8 * (tree ω n).coins.real {c | (tree ω n).Retained c (pnode u hu.le)}
      ≤ (tree ω n).coins.real ({c | (tree ω n).Retained c (pnode u hu.le)} ∩
          {c | (M : ℝ) < ((tree ω n).count ((aut ω n).nodesAt (ind ω) (Fin.last n)) c : ℝ)}) := by
  refine le_trans (cap_tight_const ω n hn u hu) (measureReal_mono ?_)
  intro c hc
  have hc2 : (tree ω n).meanGiven ((aut ω n).nodesAt (ind ω) (Fin.last n)) (pnode u hu.le) / 2
      < ((tree ω n).count ((aut ω n).nodesAt (ind ω) (Fin.last n)) c : ℝ) := hc.2
  refine ⟨hc.1, ?_⟩
  show (M : ℝ) < ((tree ω n).count ((aut ω n).nodesAt (ind ω) (Fin.last n)) c : ℝ)
  exact hM.trans hc2

/-- **A small cap makes the sampler abort, coin model.**  On the instance of Proposition 7.1
with `n ≥ 1`, for every cap `M < E / 2`: the abort event of the sampler (the complement of
`okSet … M`) has probability at least `c_ω² / 8 · Pr[τ ∈ R]` on the event `τ ∈ R`. -/
theorem coins_abort_ge_of_cap_lt (ω n : ℕ) [NeZero ω] (hn : 1 ≤ n) (u : List Bool)
    (hu : u.length = n) (M : ℕ)
    (hM : (M : ℝ)
      < (tree ω n).meanGiven ((aut ω n).nodesAt (ind ω) (Fin.last n)) (pnode u hu.le) / 2) :
    cω ω ^ 2 / 8 * (tree ω n).coins.real {c | (tree ω n).Retained c (pnode u hu.le)}
      ≤ (tree ω n).coins.real ({c | (tree ω n).Retained c (pnode u hu.le)} \
          (aut ω n).okSet (ind ω) (hC ω n) (hC_pos ω n) (fun h => hC_mono h) (Fin.last n) M) := by
  refine le_trans (size_abort_ge_of_cap_lt ω n hn u hu M hM) (measureReal_mono ?_)
  intro c hc
  have hc2 : (M : ℝ) < ((tree ω n).count ((aut ω n).nodesAt (ind ω) (Fin.last n)) c : ℝ) := hc.2
  refine ⟨hc.1, fun hok => ?_⟩
  have h1 : (tree ω n).count ((aut ω n).nodesAt (ind ω) (Fin.last n)) c ≤ M := hok.1
  have h2 : ((tree ω n).count ((aut ω n).nodesAt (ind ω) (Fin.last n)) c : ℝ) ≤ M := by
    exact_mod_cast h1
  linarith

/-- **A small cap makes the sampler abort, coin model, conditional form**:
`Pr[abort | τ ∈ R] ≥ c_ω² / 8` for every cap `M < E / 2`. -/
theorem coinAbortProb_ge_of_cap_lt (ω n : ℕ) [NeZero ω] (hn : 1 ≤ n) (u : List Bool)
    (hu : u.length = n) (M : ℕ)
    (hM : (M : ℝ)
      < (tree ω n).meanGiven ((aut ω n).nodesAt (ind ω) (Fin.last n)) (pnode u hu.le) / 2) :
    cω ω ^ 2 / 8
      ≤ (aut ω n).coinAbortProb (ind ω) (hC ω n) (hC_pos ω n) (fun h => hC_mono h) (Fin.last n)
          M (ptgt u hu) := by
  have hset : {c | ptgt u hu ∈ (aut ω n).termSet (ind ω) (hC ω n) (hC_pos ω n)
        (fun h => hC_mono h) (Fin.last n) c}
      = {c | (tree ω n).Retained c (pnode u hu.le)} := by
    ext c
    exact LNFA.mem_termSet
  rw [LNFA.coinAbortProb, hset]
  exact (le_div_iff₀ ((tree ω n).coins_real_retained_pos _)).2
    (coins_abort_ge_of_cap_lt ω n hn u hu M hM)

/-- **A small cap makes the sampler abort, procedure.**  For the generation procedure with the
exact weights of `aut ω n`, `n ≥ 1`, and every cap `M < E / 2`: given that the canonical word
of `τ` is in the sample set `S(q_n)`, one of the two truncation tests of `Attempt` rejects with
probability `a_τ ≥ c_ω² / 8`. -/
theorem algAbortProb_ge_of_cap_lt (ω n : ℕ) [NeZero ω] (hn : 1 ≤ n) (u : List Bool)
    (hu : u.length = n) (M : ℕ)
    (hM : (M : ℝ)
      < (tree ω n).meanGiven ((aut ω n).nodesAt (ind ω) (Fin.last n)) (pnode u hu.le) / 2) :
    cω ω ^ 2 / 8
      ≤ LNFA.algAbortProb (ind ω) n (exactW ω n) (Fin.last n) M
          (LNFA.canWordOf (ptgt u hu)) := by
  rw [LNFA.algAbortProb_canWordOf (level_le_n ω n)]
  exact coinAbortProb_ge_of_cap_lt ω n hn u hu M hM

/-- **A small cap makes the sampler abort, procedure, in terms of the events**: for every cap
`M < E / 2`, the event "the canonical word of `τ` is in `S(q_n)` and the run is rejected"
(outside `algOk`) has probability at least `c_ω² / 8` times the probability that the word is in
`S(q_n)`. -/
theorem alg_abort_ge_of_cap_lt (ω n : ℕ) [NeZero ω] (hn : 1 ≤ n) (u : List Bool)
    (hu : u.length = n) (M : ℕ)
    (hM : (M : ℝ)
      < (tree ω n).meanGiven ((aut ω n).nodesAt (ind ω) (Fin.last n)) (pnode u hu.le) / 2) :
    cω ω ^ 2 / 8
        * ((aut ω n).tapeMeasure (exactW ω n).h (exactW ω n).pos (exactW ω n).mono n).real
            {t | LNFA.canWordOf (ptgt u hu) ∈ (aut ω n).algTermSet (ind ω) (Fin.last n) t}
      ≤ ((aut ω n).tapeMeasure (exactW ω n).h (exactW ω n).pos (exactW ω n).mono n).real
          ({t | LNFA.canWordOf (ptgt u hu) ∈ (aut ω n).algTermSet (ind ω) (Fin.last n) t}
            \ (aut ω n).algOk (ind ω) n (Fin.last n) M) := by
  have h := algAbortProb_ge_of_cap_lt ω n hn u hu M hM
  have hp : 0 < ((aut ω n).tapeMeasure (exactW ω n).h (exactW ω n).pos (exactW ω n).mono n).real
      {t | LNFA.canWordOf (ptgt u hu) ∈ (aut ω n).algTermSet (ind ω) (Fin.last n) t} := by
    rw [LNFA.alg_incl (level_le_n ω n) (exactW ω n) (Fin.last n)]
    exact one_div_pos.2 (hC_pos ω n _)
  rw [LNFA.algAbortProb] at h
  exact (le_div_iff₀ hp).1 h

/-- Hence the sampler with a cap `M < E / 2` returns `τ` with probability at most
`(1 - c_ω²/8) / (M · h(q_n))`. -/
theorem alg_attempt_top_le (ω n : ℕ) [NeZero ω] (hn : 1 ≤ n) (u : List Bool)
    (hu : u.length = n) (M : ℕ)
    (hM : (M : ℝ)
      < (tree ω n).meanGiven ((aut ω n).nodesAt (ind ω) (Fin.last n)) (pnode u hu.le) / 2) :
    (LNFA.algAttemptLaw (ind ω) n (exactW ω n) (Fin.last n) M).real
        {some (LNFA.canWordOf (ptgt u hu))}
      ≤ (1 - cω ω ^ 2 / 8) / (M * hC ω n (Fin.last n)) := by
  rw [LNFA.alg_attempt_eq (level_le_n ω n)]
  exact div_le_div_of_nonneg_right
    (by linarith [algAbortProb_ge_of_cap_lt ω n hn u hu M hM])
    (mul_nonneg (Nat.cast_nonneg M) (hC_pos ω n _).le)

/-- `E / 2 = Ω_ω(n^ω)`: every `M < (ω-1)! / (4 (2ω-1)!) · n^ω` is a cap below `E / 2`. -/
theorem cap_lt_half_mean_of_lt_pow (ω n : ℕ) [NeZero ω] (u : List Bool) (hu : u.length = n)
    {M : ℝ}
    (hM : M < ((ω - 1).factorial : ℝ) / (4 * ((2 * ω - 1).factorial : ℝ)) * (n : ℝ) ^ ω) :
    M < (tree ω n).meanGiven ((aut ω n).nodesAt (ind ω) (Fin.last n)) (pnode u hu.le) / 2 := by
  have h1 := meanGiven_ge_pow ω n u hu
  have h2 : ((ω - 1).factorial : ℝ) / (4 * ((2 * ω - 1).factorial : ℝ)) * (n : ℝ) ^ ω
      = ((ω - 1).factorial : ℝ) / ((2 * ω - 1).factorial : ℝ) * (n : ℝ) ^ ω / 2 / 2 := by
    have h3 : ((2 * ω - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    field_simp
    ring
  rw [h2] at hM
  linarith

/-- **The cap scale `Ω_ω(n^ω)`**: for every cap `M < (ω-1)! / (4 (2ω-1)!) · n^ω`, the sampler
aborts with conditional probability at least `c_ω² / 8` given `τ ∈ S(q_n)`. -/
theorem algAbortProb_ge_of_cap_lt_pow (ω n : ℕ) [NeZero ω] (hn : 1 ≤ n) (u : List Bool)
    (hu : u.length = n) (M : ℕ)
    (hM : (M : ℝ) < ((ω - 1).factorial : ℝ) / (4 * ((2 * ω - 1).factorial : ℝ)) * (n : ℝ) ^ ω) :
    cω ω ^ 2 / 8
      ≤ LNFA.algAbortProb (ind ω) n (exactW ω n) (Fin.last n) M
          (LNFA.canWordOf (ptgt u hu)) :=
  algAbortProb_ge_of_cap_lt ω n hn u hu M (cap_lt_half_mean_of_lt_pow ω n u hu hM)

/-! ## 3. The comparison of return probabilities under terminal-size rejection -/

lemma cω_le_one (ω : ℕ) : cω ω ≤ 1 := by
  unfold cω
  have h1 : (0 : ℝ) < ((2 * ω - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h2 : ((ω - 1).factorial : ℝ) ≤ ((2 * ω - 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  have h3 : ((ω - 1).factorial : ℝ) / ((2 * ω - 1).factorial : ℝ) ≤ 1 := (div_le_one h1).2 h2
  have h4 : (1 : ℝ) ≤ 2 ^ (ω + 1) := one_le_pow₀ (by norm_num)
  exact (div_le_one (by positivity)).2 (h3.trans h4)

lemma cω_sq_le_one (ω : ℕ) : cω ω ^ 2 ≤ 1 := pow_le_one₀ (cω_pos ω).le (cω_le_one ω)

/-- The constant `κ_ω = (1 - c_ω²/8) / (1 - c_ω²/16)`; it depends only on `ω` and is smaller
than `1`. -/
def biasFactor (ω : ℕ) : ℝ := (1 - cω ω ^ 2 / 8) / (1 - cω ω ^ 2 / 16)

lemma biasFactor_pos (ω : ℕ) : 0 < biasFactor ω := by
  have h := cω_sq_le_one ω
  unfold biasFactor
  exact div_pos (by linarith) (by linarith)

lemma biasFactor_lt_one (ω : ℕ) : biasFactor ω < 1 := by
  have h := cω_sq_le_one ω
  have hpos : 0 < cω ω ^ 2 := pow_pos (cω_pos ω) 2
  unfold biasFactor
  rw [div_lt_one (by linarith)]
  linarith

/-- Given `τ ∈ R`, the terminal-size test rejects with probability at least `c_ω² / 8`, for
every cap `M < E / 2` (`n ≥ 1`). -/
theorem sizeAbortProb_top_ge (ω n : ℕ) [NeZero ω] (hn : 1 ≤ n) (u : List Bool)
    (hu : u.length = n) (M : ℕ)
    (hM : (M : ℝ)
      < (tree ω n).meanGiven ((aut ω n).nodesAt (ind ω) (Fin.last n)) (pnode u hu.le) / 2) :
    cω ω ^ 2 / 8
      ≤ (aut ω n).sizeAbortProb (ind ω) (hC ω n) (hC_pos ω n) (fun h => hC_mono h) (Fin.last n)
          M (ptgt u hu) := by
  rw [LNFA.sizeAbortProb]
  exact (le_div_iff₀ ((tree ω n).coins_real_retained_pos _)).2
    (size_abort_ge_of_cap_lt ω n hn u hu M hM)

/-- Given `τ' ∈ R`, the terminal-size test rejects with probability at most `(2 + n/ω) / M`
(Markov's inequality and `E[X | τ' ∈ R] ≤ 2 + n/ω`). -/
theorem sizeAbortProb_bot_le (ω n : ℕ) [NeZero ω] (u' : List Bool) (hu' : u'.length = n)
    {M : ℕ} (hM0 : 0 < M) :
    (aut ω n).sizeAbortProb (ind ω) (hC ω n) (hC_pos ω n) (fun h => hC_mono h) (Fin.last n)
        M (btgt u' hu') ≤ (2 + (n : ℝ) / ω) / M := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM0
  rw [LNFA.sizeAbortProb]
  exact (div_le_iff₀ ((tree ω n).coins_real_retained_pos _)).2
    (Remark.markov_of_bot_lt _ (Remark.tproj_bnode u' hu'.le) hMpos)

/-- **Return probability of `τ` under terminal-size rejection**: for `M < E / 2` and `n ≥ 1`,
`Pr[return τ] ≤ (1 - c_ω²/8) / (M · h(q_n))`. -/
theorem sizeSample_top_le (ω n : ℕ) [NeZero ω] (hn : 1 ≤ n) (u : List Bool)
    (hu : u.length = n) (M : ℕ)
    (hM : (M : ℝ)
      < (tree ω n).meanGiven ((aut ω n).nodesAt (ind ω) (Fin.last n)) (pnode u hu.le) / 2) :
    ((aut ω n).sizeSampleLaw (ind ω) (hC ω n) (hC_pos ω n) (fun h => hC_mono h) (Fin.last n)
        M).real {some (ptgt u hu)}
      ≤ (1 - cω ω ^ 2 / 8) / (M * hC ω n (Fin.last n)) := by
  rw [LNFA.sizeSample_eq (hC_init ω n)]
  exact div_le_div_of_nonneg_right
    (by linarith [sizeAbortProb_top_ge ω n hn u hu M hM])
    (mul_nonneg (Nat.cast_nonneg M) (hC_pos ω n _).le)

/-- **Return probability of `τ'` under terminal-size rejection**: for every cap `M`,
`Pr[return τ'] ≥ (1 - (2 + n/ω)/M) / (M · h(q_n))`. -/
theorem sizeSample_bot_ge (ω n : ℕ) [NeZero ω] (u' : List Bool) (hu' : u'.length = n) (M : ℕ) :
    (1 - (2 + (n : ℝ) / ω) / M) / (M * hC ω n (Fin.last n))
      ≤ ((aut ω n).sizeSampleLaw (ind ω) (hC ω n) (hC_pos ω n) (fun h => hC_mono h) (Fin.last n)
          M).real {some (btgt u' hu')} := by
  rcases Nat.eq_zero_or_pos M with rfl | hM0
  · simp only [Nat.cast_zero, zero_mul, div_zero]
    exact measureReal_nonneg
  · rw [LNFA.sizeSample_eq (hC_init ω n)]
    exact div_le_div_of_nonneg_right
      (by linarith [sizeAbortProb_bot_le ω n u' hu' hM0])
      (mul_nonneg (Nat.cast_nonneg M) (hC_pos ω n _).le)

/-- **The comparison, product form.**  Under terminal-size rejection with a cap `M < E / 2`
(`n ≥ 1`): `Pr[return τ] · (1 - (2 + n/ω)/M) ≤ (1 - c_ω²/8) · Pr[return τ']`. -/
theorem sizeSample_compare (ω n : ℕ) [NeZero ω] (hn : 1 ≤ n) (u u' : List Bool)
    (hu : u.length = n) (hu' : u'.length = n) (M : ℕ)
    (hM : (M : ℝ)
      < (tree ω n).meanGiven ((aut ω n).nodesAt (ind ω) (Fin.last n)) (pnode u hu.le) / 2) :
    ((aut ω n).sizeSampleLaw (ind ω) (hC ω n) (hC_pos ω n) (fun h => hC_mono h) (Fin.last n)
          M).real {some (ptgt u hu)} * (1 - (2 + (n : ℝ) / ω) / M)
      ≤ (1 - cω ω ^ 2 / 8)
        * ((aut ω n).sizeSampleLaw (ind ω) (hC ω n) (hC_pos ω n) (fun h => hC_mono h) (Fin.last n)
            M).real {some (btgt u' hu')} := by
  have h1 := sizeSample_top_le ω n hn u hu M hM
  have h2 := sizeSample_bot_ge ω n u' hu' M
  have ha : 0 ≤ 1 - cω ω ^ 2 / 8 := by linarith [cω_sq_le_one ω]
  rcases le_or_gt (1 - (2 + (n : ℝ) / ω) / M) 0 with hb | hb
  · exact (mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg hb).trans
      (mul_nonneg ha measureReal_nonneg)
  · calc ((aut ω n).sizeSampleLaw (ind ω) (hC ω n) (hC_pos ω n) (fun h => hC_mono h) (Fin.last n)
            M).real {some (ptgt u hu)} * (1 - (2 + (n : ℝ) / ω) / M)
        ≤ (1 - cω ω ^ 2 / 8) / (M * hC ω n (Fin.last n)) * (1 - (2 + (n : ℝ) / ω) / M) :=
          mul_le_mul_of_nonneg_right h1 hb.le
      _ = (1 - cω ω ^ 2 / 8) * ((1 - (2 + (n : ℝ) / ω) / M) / (M * hC ω n (Fin.last n))) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 ha

/-- **The comparison, strict form.**  If `1 ≤ M < E / 2` and `(2 + n/ω)/M < c_ω²/8` (`n ≥ 1`),
terminal-size rejection alone makes the attempt return `τ` with smaller probability than
`τ'`. -/
theorem sizeSample_top_lt_bot (ω n : ℕ) [NeZero ω] (hn : 1 ≤ n) (u u' : List Bool)
    (hu : u.length = n) (hu' : u'.length = n) {M : ℕ} (hM0 : 0 < M)
    (hM : (M : ℝ)
      < (tree ω n).meanGiven ((aut ω n).nodesAt (ind ω) (Fin.last n)) (pnode u hu.le) / 2)
    (hreg : (2 + (n : ℝ) / ω) / M < cω ω ^ 2 / 8) :
    ((aut ω n).sizeSampleLaw (ind ω) (hC ω n) (hC_pos ω n) (fun h => hC_mono h) (Fin.last n)
          M).real {some (ptgt u hu)}
      < ((aut ω n).sizeSampleLaw (ind ω) (hC ω n) (hC_pos ω n) (fun h => hC_mono h) (Fin.last n)
          M).real {some (btgt u' hu')} := by
  have hD : 0 < (M : ℝ) * hC ω n (Fin.last n) :=
    mul_pos (by exact_mod_cast hM0) (hC_pos ω n _)
  calc ((aut ω n).sizeSampleLaw (ind ω) (hC ω n) (hC_pos ω n) (fun h => hC_mono h) (Fin.last n)
          M).real {some (ptgt u hu)}
      ≤ (1 - cω ω ^ 2 / 8) / (M * hC ω n (Fin.last n)) := sizeSample_top_le ω n hn u hu M hM
    _ < (1 - (2 + (n : ℝ) / ω) / M) / (M * hC ω n (Fin.last n)) :=
        div_lt_div_of_pos_right (by linarith) hD
    _ ≤ _ := sizeSample_bot_ge ω n u' hu' M

/-- **The comparison, explicit factor.**  If `M < E / 2` and `(2 + n/ω)/M < c_ω²/8` (`n ≥ 1`),
then `Pr[return τ] ≤ ρ · Pr[return τ']` with the factor
`ρ = (1 - c_ω²/8) / (1 - (2 + n/ω)/M) < 1`. -/
theorem sizeSample_top_le_ratio (ω n : ℕ) [NeZero ω] (hn : 1 ≤ n) (u u' : List Bool)
    (hu : u.length = n) (hu' : u'.length = n) (M : ℕ)
    (hM : (M : ℝ)
      < (tree ω n).meanGiven ((aut ω n).nodesAt (ind ω) (Fin.last n)) (pnode u hu.le) / 2)
    (hreg : (2 + (n : ℝ) / ω) / M < cω ω ^ 2 / 8) :
    ((aut ω n).sizeSampleLaw (ind ω) (hC ω n) (hC_pos ω n) (fun h => hC_mono h) (Fin.last n)
          M).real {some (ptgt u hu)}
        ≤ (1 - cω ω ^ 2 / 8) / (1 - (2 + (n : ℝ) / ω) / M)
          * ((aut ω n).sizeSampleLaw (ind ω) (hC ω n) (hC_pos ω n) (fun h => hC_mono h)
              (Fin.last n) M).real {some (btgt u' hu')} ∧
      (1 - cω ω ^ 2 / 8) / (1 - (2 + (n : ℝ) / ω) / M) < 1 := by
  have hcmp := sizeSample_compare ω n hn u u' hu hu' M hM
  have hb0 : 0 < 1 - (2 + (n : ℝ) / ω) / M := by linarith [cω_sq_le_one ω]
  constructor
  · rw [div_mul_eq_mul_div, le_div_iff₀ hb0]
    exact hcmp
  · rw [div_lt_one hb0]
    linarith

/-- **The comparison, constant factor.**  If `M < E / 2` and `(2 + n/ω)/M ≤ c_ω²/16`
(`n ≥ 1`), terminal-size rejection alone makes the attempt return `τ` less often than `τ'` by
the constant factor `κ_ω = (1 - c_ω²/8) / (1 - c_ω²/16) < 1`. -/
theorem sizeSample_top_le_factor (ω n : ℕ) [NeZero ω] (hn : 1 ≤ n) (u u' : List Bool)
    (hu : u.length = n) (hu' : u'.length = n) (M : ℕ)
    (hM : (M : ℝ)
      < (tree ω n).meanGiven ((aut ω n).nodesAt (ind ω) (Fin.last n)) (pnode u hu.le) / 2)
    (hreg : (2 + (n : ℝ) / ω) / M ≤ cω ω ^ 2 / 16) :
    ((aut ω n).sizeSampleLaw (ind ω) (hC ω n) (hC_pos ω n) (fun h => hC_mono h) (Fin.last n)
          M).real {some (ptgt u hu)}
      ≤ biasFactor ω
        * ((aut ω n).sizeSampleLaw (ind ω) (hC ω n) (hC_pos ω n) (fun h => hC_mono h) (Fin.last n)
            M).real {some (btgt u' hu')} := by
  have hcmp := sizeSample_compare ω n hn u u' hu hu' M hM
  have hb0 : 0 < 1 - cω ω ^ 2 / 16 := by linarith [cω_sq_le_one ω]
  have h0 : 0 ≤ ((aut ω n).sizeSampleLaw (ind ω) (hC ω n) (hC_pos ω n) (fun h => hC_mono h)
      (Fin.last n) M).real {some (ptgt u hu)} := measureReal_nonneg
  have h1 : ((aut ω n).sizeSampleLaw (ind ω) (hC ω n) (hC_pos ω n) (fun h => hC_mono h)
        (Fin.last n) M).real {some (ptgt u hu)} * (1 - cω ω ^ 2 / 16)
      ≤ ((aut ω n).sizeSampleLaw (ind ω) (hC ω n) (hC_pos ω n) (fun h => hC_mono h)
        (Fin.last n) M).real {some (ptgt u hu)} * (1 - (2 + (n : ℝ) / ω) / M) :=
    mul_le_mul_of_nonneg_left (by linarith) h0
  rw [biasFactor, div_mul_eq_mul_div, le_div_iff₀ hb0]
  exact h1.trans hcmp

/-- **The regime `n ≪ M < E/2` is not empty.**  For `ω ≥ 2` and `n > 41 / c_ω³` there is a cap
`M ≥ 1` with `M < E / 2` and `(2 + n/ω)/M ≤ c_ω²/16`. -/
theorem exists_cap_in_regime (ω n : ℕ) [NeZero ω] (hω : 2 ≤ ω) (hn : 41 / cω ω ^ 3 < n)
    (u : List Bool) (hu : u.length = n) :
    ∃ M : ℕ, 0 < M ∧
      (M : ℝ)
        < (tree ω n).meanGiven ((aut ω n).nodesAt (ind ω) (Fin.last n)) (pnode u hu.le) / 2 ∧
      (2 + (n : ℝ) / ω) / M ≤ cω ω ^ 2 / 16 := by
  have hc := cω_pos ω
  have hc1 := cω_le_one ω
  have hc2 : 0 < cω ω ^ 2 := pow_pos hc 2
  have hc3 : 0 < cω ω ^ 3 := pow_pos hc 3
  have hc2le : cω ω ^ 2 ≤ 1 := cω_sq_le_one ω
  -- `n` is large
  have hn3 : 41 < cω ω ^ 3 * n := by
    rw [div_lt_iff₀ hc3] at hn
    linarith
  have hn1 : (1 : ℝ) ≤ n := by
    have : cω ω ^ 3 * (n : ℝ) ≤ 1 * n :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ hc.le hc1) (Nat.cast_nonneg n)
    linarith
  have hω2 : (2 : ℝ) ≤ ω := by exact_mod_cast hω
  have hωpos : (0 : ℝ) < ω := by linarith
  -- the cap
  set x : ℝ := 16 * (2 + (n : ℝ) / ω) / cω ω ^ 2 with hx
  have hnω : (n : ℝ) / ω ≤ n / 2 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hω2
  have hx0 : 0 < x := by positivity
  have hxle : x ≤ 40 * n / cω ω ^ 2 := by
    rw [hx]
    exact div_le_div_of_nonneg_right (by linarith) hc2.le
  have hceil1 : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
  have hceil2 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0.le
  refine ⟨⌈x⌉₊, Nat.ceil_pos.2 hx0, ?_, ?_⟩
  · -- `⌈x⌉ < x + 1 ≤ 41 n / c² < 2 c n² ≤ E / 2`
    have h1 : x + 1 ≤ 41 * n / cω ω ^ 2 := by
      have h2 : (1 : ℝ) ≤ n / cω ω ^ 2 := by
        rw [le_div_iff₀ hc2]
        linarith
      have h3 : 41 * (n : ℝ) / cω ω ^ 2 = 40 * n / cω ω ^ 2 + n / cω ω ^ 2 := by ring
      linarith
    have h4 : 41 * (n : ℝ) / cω ω ^ 2 < 2 * cω ω * (n : ℝ) ^ 2 := by
      rw [div_lt_iff₀ hc2]
      have h5 : 41 * (n : ℝ) < cω ω ^ 3 * n * n := by nlinarith
      nlinarith [mul_pos hc (pow_pos (lt_of_lt_of_le zero_lt_one hn1) 2)]
    have h6 : 2 * cω ω * (n : ℝ) ^ 2
        ≤ (tree ω n).meanGiven ((aut ω n).nodesAt (ind ω) (Fin.last n)) (pnode u hu.le) / 2 := by
      have h7 := meanGiven_ge_pow ω n u hu
      have hfact : ((ω - 1).factorial : ℝ) / ((2 * ω - 1).factorial : ℝ)
          = cω ω * 2 ^ (ω + 1) := by
        unfold cω
        field_simp
      have hpow2 : (8 : ℝ) ≤ 2 ^ (ω + 1) := by
        have : (2 : ℝ) ^ 3 ≤ 2 ^ (ω + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      have hpown : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ ω := pow_le_pow_right₀ hn1 hω
      have hn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
      rw [hfact] at h7
      have h8 : cω ω * 8 * (n : ℝ) ^ 2 ≤ cω ω * 2 ^ (ω + 1) * (n : ℝ) ^ ω :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow2 hc.le) hpown hn2 (by positivity)
      linarith
    linarith
  · rw [div_le_iff₀ (hx0.trans_le hceil1)]
    have h1 : 2 + (n : ℝ) / ω = cω ω ^ 2 / 16 * x := by
      rw [hx]
      field_simp
    rw [h1]
    exact mul_le_mul_of_nonneg_left hceil1 (by positivity)

/-- **Terminal-size rejection alone is a bias** (the remark after Corollary `cor:cap`).  For
`ω ≥ 2` and `n > 41 / c_ω³` there is a cap `M ≥ 1` with `M < E / 2` for which the attempt with
terminal-size rejection returns `τ` less often than `τ'` by the constant factor `κ_ω < 1`. -/
theorem size_rejection_biased (ω n : ℕ) [NeZero ω] (hω : 2 ≤ ω) (hn : 41 / cω ω ^ 3 < n)
    (u u' : List Bool) (hu : u.length = n) (hu' : u'.length = n) :
    ∃ M : ℕ, 0 < M ∧
      (M : ℝ)
        < (tree ω n).meanGiven ((aut ω n).nodesAt (ind ω) (Fin.last n)) (pnode u hu.le) / 2 ∧
      ((aut ω n).sizeSampleLaw (ind ω) (hC ω n) (hC_pos ω n) (fun h => hC_mono h) (Fin.last n)
            M).real {some (ptgt u hu)}
        ≤ biasFactor ω
          * ((aut ω n).sizeSampleLaw (ind ω) (hC ω n) (hC_pos ω n) (fun h => hC_mono h)
              (Fin.last n) M).real {some (btgt u' hu')} ∧
      biasFactor ω < 1 := by
  obtain ⟨M, hM0, hM, hreg⟩ := exists_cap_in_regime ω n hω hn u hu
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0, Nat.cast_zero] at hn
      exact absurd hn (not_lt.2 (div_nonneg (by norm_num) (pow_pos (cω_pos ω) 3).le))
    · exact h0
  exact ⟨M, hM0, hM, sizeSample_top_le_factor ω n hn1 u u' hu hu' M hM hreg, biasFactor_lt_one ω⟩

/-! ### The same for the procedure -/

/-- **Return probability of `τ`, procedure with terminal-size rejection only.** -/
theorem algSize_top_le (ω n : ℕ) [NeZero ω] (hn : 1 ≤ n) (u : List Bool) (hu : u.length = n)
    (M : ℕ)
    (hM : (M : ℝ)
      < (tree ω n).meanGiven ((aut ω n).nodesAt (ind ω) (Fin.last n)) (pnode u hu.le) / 2) :
    (LNFA.algSizeAttemptLaw (ind ω) n (exactW ω n) (Fin.last n) M).real
        {some (LNFA.canWordOf (ptgt u hu))}
      ≤ (1 - cω ω ^ 2 / 8) / (M * hC ω n (Fin.last n)) := by
  rw [LNFA.algSizeAttemptLaw_canWordOf (level_le_n ω n)]
  exact sizeSample_top_le ω n hn u hu M hM

/-- **Return probability of `τ'`, procedure with terminal-size rejection only.** -/
theorem algSize_bot_ge (ω n : ℕ) [NeZero ω] (u' : List Bool) (hu' : u'.length = n) (M : ℕ) :
    (1 - (2 + (n : ℝ) / ω) / M) / (M * hC ω n (Fin.last n))
      ≤ (LNFA.algSizeAttemptLaw (ind ω) n (exactW ω n) (Fin.last n) M).real
          {some (LNFA.canWordOf (btgt u' hu'))} := by
  rw [LNFA.algSizeAttemptLaw_canWordOf (level_le_n ω n)]
  exact sizeSample_bot_ge ω n u' hu' M

/-- **The comparison for the procedure, strict form.** -/
theorem algSize_top_lt_bot (ω n : ℕ) [NeZero ω] (hn : 1 ≤ n) (u u' : List Bool)
    (hu : u.length = n) (hu' : u'.length = n) {M : ℕ} (hM0 : 0 < M)
    (hM : (M : ℝ)
      < (tree ω n).meanGiven ((aut ω n).nodesAt (ind ω) (Fin.last n)) (pnode u hu.le) / 2)
    (hreg : (2 + (n : ℝ) / ω) / M < cω ω ^ 2 / 8) :
    (LNFA.algSizeAttemptLaw (ind ω) n (exactW ω n) (Fin.last n) M).real
        {some (LNFA.canWordOf (ptgt u hu))}
      < (LNFA.algSizeAttemptLaw (ind ω) n (exactW ω n) (Fin.last n) M).real
          {some (LNFA.canWordOf (btgt u' hu'))} := by
  rw [LNFA.algSizeAttemptLaw_canWordOf (level_le_n ω n),
    LNFA.algSizeAttemptLaw_canWordOf (level_le_n ω n)]
  exact sizeSample_top_lt_bot ω n hn u u' hu hu' hM0 hM hreg

/-- **The comparison for the procedure, constant factor**: for `M < E / 2` and
`(2 + n/ω)/M ≤ c_ω²/16`, the procedure with terminal-size rejection only returns `τ` less often
than `τ'` by the factor `κ_ω < 1`. -/
theorem algSize_top_le_factor (ω n : ℕ) [NeZero ω] (hn : 1 ≤ n) (u u' : List Bool)
    (hu : u.length = n) (hu' : u'.length = n) (M : ℕ)
    (hM : (M : ℝ)
      < (tree ω n).meanGiven ((aut ω n).nodesAt (ind ω) (Fin.last n)) (pnode u hu.le) / 2)
    (hreg : (2 + (n : ℝ) / ω) / M ≤ cω ω ^ 2 / 16) :
    (LNFA.algSizeAttemptLaw (ind ω) n (exactW ω n) (Fin.last n) M).real
        {some (LNFA.canWordOf (ptgt u hu))}
      ≤ biasFactor ω
        * (LNFA.algSizeAttemptLaw (ind ω) n (exactW ω n) (Fin.last n) M).real
            {some (LNFA.canWordOf (btgt u' hu'))} := by
  rw [LNFA.algSizeAttemptLaw_canWordOf (level_le_n ω n),
    LNFA.algSizeAttemptLaw_canWordOf (level_le_n ω n)]
  exact sizeSample_top_le_factor ω n hn u u' hu hu' M hM hreg

end Tight

end CountingToSampling

/-! ## Axiom audit -/

#print axioms CountingToSampling.rule_success_le_survival
#print axioms CountingToSampling.attempt_success_le_survival
#print axioms CountingToSampling.LNFA.rule_success_le_survival_coins
#print axioms CountingToSampling.LNFA.rule_success_le_survival_alg
#print axioms CountingToSampling.LNFA.sample_success_le_survival
#print axioms CountingToSampling.LNFA.alg_success_le_survival
#print axioms CountingToSampling.LNFA.sizeSample_eq
#print axioms CountingToSampling.LNFA.algSizeAttemptLaw_canWordOf
#print axioms CountingToSampling.Tight.binary_rule_success_le
#print axioms CountingToSampling.Tight.binary_alg_rule_success_le
#print axioms CountingToSampling.Tight.binary_sample_success_le
#print axioms CountingToSampling.Tight.binary_alg_success_le
#print axioms CountingToSampling.Tight.binary_algSuccessProb_le
#print axioms CountingToSampling.Tight.size_abort_ge_of_cap_lt
#print axioms CountingToSampling.Tight.coins_abort_ge_of_cap_lt
#print axioms CountingToSampling.Tight.coinAbortProb_ge_of_cap_lt
#print axioms CountingToSampling.Tight.algAbortProb_ge_of_cap_lt
#print axioms CountingToSampling.Tight.alg_abort_ge_of_cap_lt
#print axioms CountingToSampling.Tight.alg_attempt_top_le
#print axioms CountingToSampling.Tight.algAbortProb_ge_of_cap_lt_pow
#print axioms CountingToSampling.Tight.sizeSample_top_le
#print axioms CountingToSampling.Tight.sizeSample_bot_ge
#print axioms CountingToSampling.Tight.sizeSample_compare
#print axioms CountingToSampling.Tight.sizeSample_top_lt_bot
#print axioms CountingToSampling.Tight.sizeSample_top_le_ratio
#print axioms CountingToSampling.Tight.sizeSample_top_le_factor
#print axioms CountingToSampling.Tight.exists_cap_in_regime
#print axioms CountingToSampling.Tight.size_rejection_biased
#print axioms CountingToSampling.Tight.algSize_top_le
#print axioms CountingToSampling.Tight.algSize_bot_ge
#print axioms CountingToSampling.Tight.algSize_top_lt_bot
#print axioms CountingToSampling.Tight.algSize_top_le_factor
