import CountingToSampling.AdaptiveCost

/-!
# One attempt of the sampler: the exact identity, the bias theorem, and repetition

This file closes the gaps between Section "Sampling from frozen counts" of the paper
(`lem:attempt`, `thm:bias`, `lem:rep`; §8 of the proof notes) and the earlier files, which
proved two-sided bounds and special cases.  Everything is about the actual procedure
(`algAttemptLaw`, `algSampleLaw` of `EndToEnd.lean`: the generation procedure on a random tape,
the two truncation tests `algOk`, a uniform index), and, where it is used later, about the coin
model of `Main.lean` (`sampleLaw`, `okSet`).

## Definitions

* `algAbortProb I n W qF M u`: the number `a_u` of Lemma `lem:attempt`,
  `Pr[u ∈ S(qF) and the run aborts] / Pr[u ∈ S(qF)]`, the conditional probability that one of
  the two truncation tests rejects, given that the canonical word `u` is in the sample set.
  `coinAbortProb` is the same number in the coin model; `algAbortProb_canWordOf`: they agree.
* `algSuccessProb I n W qF M`: the success probability `σ = 1 - Pr[output = ⊥]` of one attempt
  (`algSuccessProb_eq_compl`: it is the probability of `{none}ᶜ`; `algSuccessProb_eq_sum`: it is
  the sum of the output probabilities).
* `algCondOut I n W qF M u`: the output law conditioned on success,
  `π(u) = Pr[output = u] / σ` (`algCondOut_eq_cond`: it is Mathlib's conditional measure
  `cond (algAttemptLaw …) {none}ᶜ` at `{some u}`; `sum_algCondOut`: it sums to `1`).

## Results

* **Lemma `lem:attempt`** `alg_attempt_eq`: for valid weights `W`, every cap `M` and every
  canonical word `u` of `𝒯(qF)`,
  `Pr[Attempt returns u] = (1 - a_u) / (M · h(qF))`.  No accuracy assumption.
  `sample_attempt_eq` is the same identity in the coin model.
  The remark after the lemma: `alg_attempt_eq_of_abortProb_zero`,
  `alg_attempt_eq_of_no_truncation` (if the truncation tests reject with probability `0`, every
  canonical word is returned with the same probability `1 / (M · h(qF))`).
* **Theorem `thm:bias`, first claim** `alg_abortProb_le` (and `coinAbortProb_le`,
  `coins_abort_le_of_spread_at_sources` in the coin model): if admissible `Λ`, `L` with
  `B = μ + Λ L ≤ B̄` exist for `qF` and for the source of every transition, `0 < η` and
  `M ≥ 2 B̄ ln(4/η)`, then `a_u ≤ η` for every `u`.  Valid weights only.
* **Theorem `thm:bias` (i)** `alg_success_ge`: `σ ≥ (1 - η) / ((1 + ε) M)`;
  `alg_success_le`: `σ ≤ 1 / ((1 - ε) M)`; `alg_success_theta`: for `M = ⌈2 B̄ ln(4/η)⌉`,
  `(1-η) / ((1+ε) (2 B̄ ln(4/η) + 1)) ≤ σ ≤ 1 / ((1-ε) · 2 B̄ ln(4/η))`, the explicit form of
  "the success probability is `Θ(1 / (B̄ log(1/η)))`".
* **Theorem `thm:bias` (ii)** `alg_cond_tv_le`: `(1/2) ∑_u |π(u) - 1/C(qF)| ≤ η`.
* `thm_bias`: the first claim, (i), the upper bound on `σ` and (ii) in one statement with the
  hypotheses of the paper.
* **Lemma `lem:rep`** `one_sub_pow_le_exp_neg`: `(1 - σ)^r ≤ e^{-rσ}`; `alg_repeat_tv_le`:
  the output `Π` of at most `r` attempts satisfies
  `(1/2)(Π(⊥) + ∑_u |Π(u) - 1/C(qF)|) ≤ η + (1-σ)^r ≤ η + e^{-rσ}`;
  `alg_repeat_tv_le_exp`: hence `≤ η + exp(-r (1-η) / ((1+ε) M))` for accurate weights.

## Deviations from the wording of the paper, and hypotheses

* The standing hypothesis `hn : ∀ q, A.level q ≤ n` says that the tape is long enough for the
  automaton (`n` is the number of levels the procedure runs).
* The outputs are the canonical words `u : CanWord A I qF`; they are in bijection with the nodes
  of `N_{qF}` and with the traces of `𝒯(qF)` (`canWordEquiv`, `CanWord.trace_bijective`).
* As in `EndToEnd.lean`, an attempt runs the whole generation procedure and then applies the two
  tests (more than `|T| M` queries, more than `M` words in `S(qF)`); this is the coupling used in
  the proof of the lemma.
* "Admissible `Λ` and `L` with `B ≤ B̄` for `qF` and for the source of every transition" is the
  hypothesis `∀ q, (q = qF ∨ ∃ a q', A.δ q a q') → ∃ Λ L, Spread (nodesAt q) (h q) Λ L ∧
  bound (nodesAt q) (h q) Λ L ≤ B̄` (`WTree.Spread`, `WTree.bound` of `Tree.lean`).  `0 < B̄` is
  not assumed: it follows from the existence of a word `u`.
* Hypotheses that the paper states and the proofs do not use are omitted: `η < 1` in the first
  claim; `0 ≤ σ` in `(1-σ)^r ≤ e^{-rσ}`; accuracy in (ii) and in `lem:rep` (only `a_u ≤ η`,
  `0 ≤ η < 1` and `M ≥ 1` are used).  For (i) only `h(qF) ≤ (1+ε) C(qF)` and `0 ≤ ε` are used,
  for `σ ≤ 1/((1-ε) M)` only `(1-ε) C(qF) ≤ h(qF)` and `ε < 1`.
* `M ≥ 1` (`0 < M`) is a hypothesis wherever `σ` is used (the paper fixes an integer `M ≥ 1`);
  in `thm_bias` it is derived from `M ≥ 2 B̄ ln(4/η)`.  The identity `alg_attempt_eq` holds for
  every `M` (both sides are `0` for `M = 0`).
* Part (iii) of `thm:bias` (expected and worst-case number of queries) is not in this file; see
  `integral_genQueries_le` (`BudgetSampler.lean`) and `attemptCost_le`.

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable section

namespace CountingToSampling

/-! ## Two elementary facts -/

/-- **Lemma `lem:rep`, second inequality**: `(1 - σ)^r ≤ e^{-rσ}` for `σ ≤ 1`. -/
theorem one_sub_pow_le_exp_neg {σ : ℝ} (hσ1 : σ ≤ 1) (r : ℕ) :
    (1 - σ) ^ r ≤ Real.exp (-(r * σ)) := by
  have h := pow_le_pow_left₀ (sub_nonneg.2 hσ1) (Real.one_sub_le_exp_neg σ) r
  rwa [← Real.exp_natCast_mul, mul_neg] at h

/-- For a probability law on `Option T`, the probability of success is the sum of the
probabilities of the outputs. -/
theorem one_sub_none_eq_sum {T : Type*} [Fintype T] (μ : Measure (Option T))
    [IsProbabilityMeasure μ] : 1 - μ.real {none} = ∑ t, μ.real {some t} := by
  have h := sum_measureReal_singleton (μ := μ) (Finset.univ : Finset (Option T))
  rw [Fintype.sum_option, Finset.coe_univ, probReal_univ] at h
  linarith

/-- The constant `B = μ + Λ L` of a nonempty target set is positive. -/
private lemma spread_bound_pos {N : Type*} [Fintype N] {T : WTree N} {S : Finset N}
    {hq Λ L : ℝ} (h : T.Spread S hq Λ L) {x : N} (hx : x ∈ S) : 0 < T.bound S hq Λ L := by
  have hcard : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.2 ⟨x, hx⟩
  have h1 : 0 < (S.card : ℝ) * T.w T.root / hq := div_pos (mul_pos hcard (T.w_pos _)) h.hq_pos
  have h2 : 0 ≤ Λ * L := mul_nonneg h.Λ_nonneg h.L_nonneg
  unfold WTree.bound
  linarith

namespace LNFA

/-! ## The coin model -/

section Model

variable {α Q : Type*} [Finite α] [Finite Q] {A : LNFA α Q} {I : Indep α} {h : Q → ℝ}
  {hpos : ∀ q, 0 < h q} {hmono : ∀ {p a q}, A.δ p a q → h p ≤ h q}

/-- The conditional abort probability of the coin model: the probability that the target `t` is
retained and the run aborts, divided by the probability that `t` is retained. -/
def coinAbortProb (A : LNFA α Q) (I : Indep α) (h : Q → ℝ) (hpos : ∀ q, 0 < h q)
    (hmono : ∀ {p a q}, A.δ p a q → h p ≤ h q) (qF : Q) (M : ℕ) (t : A.Tgt I qF) : ℝ :=
  (A.canonTree I h hpos hmono).coins.real
      ({ω | t ∈ A.termSet I h hpos hmono qF ω} \ A.okSet I h hpos hmono qF M)
    / (A.canonTree I h hpos hmono).coins.real {ω | t ∈ A.termSet I h hpos hmono qF ω}

lemma coinAbortProb_nonneg (qF : Q) (M : ℕ) (t : A.Tgt I qF) :
    0 ≤ A.coinAbortProb I h hpos hmono qF M t :=
  div_nonneg measureReal_nonneg measureReal_nonneg

/-- With `h init = 1` the target is retained with probability `1 / h(qF)`. -/
lemma coinAbortProb_eq (h_init : h A.init = 1) (qF : Q) (M : ℕ) (t : A.Tgt I qF) :
    A.coinAbortProb I h hpos hmono qF M t
      = (A.canonTree I h hpos hmono).coins.real
          ({ω | t ∈ A.termSet I h hpos hmono qF ω} \ A.okSet I h hpos hmono qF M)
        / (1 / h qF) := by
  rw [coinAbortProb, coins_mem_termSet, h_init]

/-- **Lemma `lem:attempt` in the coin model.**  One attempt outputs the target `t` with
probability exactly `(1 - a_t) / (M · h(qF))`. -/
theorem sample_attempt_eq (h_init : h A.init = 1) (qF : Q) (M : ℕ) (t : A.Tgt I qF) :
    (A.sampleLaw I h hpos hmono qF M).real {some t}
      = (1 - A.coinAbortProb I h hpos hmono qF M t) / (M * h qF) := by
  classical
  have hp : 0 < 1 / h qF := one_div_pos.2 (hpos qF)
  have hincl : (A.canonTree I h hpos hmono).coins.real {ω | t ∈ A.termSet I h hpos hmono qF ω}
      = 1 / h qF := by
    rw [coins_mem_termSet, h_init]
  have hval := attempt_some_of_inclusion (A.canonTree I h hpos hmono).coins
    (A.termSet I h hpos hmono qF) (A.okSet I h hpos hmono qF M)
    (fun ω hω => card_termSet_le_of_mem_okSet hω) hp t hincl
  rw [hval, coinAbortProb_eq h_init]
  ring

/-- **The abort bound of the coin model with the hypotheses of `thm:bias`.**  Suppose that for
`qF` and for the source of every transition there are admissible `Λ`, `L` with
`B = μ + Λ L ≤ B̄`.  Then, given that the target `t` is retained, the run aborts with probability
at most `4 exp (-M / (2 B̄))`: one term `2 exp (-M / (2 B̄))` for the size of the terminal set
(Corollary `cor:tail`) and one for the number of queries, which is a sum over the transitions of
the sizes of the sets of their sources (Corollary `cor:total`).  No other state is used. -/
theorem coins_abort_le_of_spread_at_sources (h_init : h A.init = 1) (qF : Q) {B : ℝ}
    (hadm : ∀ q, (q = qF ∨ ∃ a q', A.δ q a q') → ∃ Λ L : ℝ,
      (A.canonTree I h hpos hmono).Spread (A.nodesAt I q) (h q) Λ L ∧
        (A.canonTree I h hpos hmono).bound (A.nodesAt I q) (h q) Λ L ≤ B)
    (M : ℕ) (t : A.Tgt I qF) :
    (A.canonTree I h hpos hmono).coins.real
        ({ω | t ∈ A.termSet I h hpos hmono qF ω} \ A.okSet I h hpos hmono qF M)
      ≤ 4 * Real.exp (-(M : ℝ) / (2 * B)) * (1 / h qF) := by
  obtain ⟨ΛF, LF, hF, hBF⟩ := hadm qF (Or.inl rfl)
  have hsrc : ∀ j : A.Trans, ∃ Λ L : ℝ,
      (A.canonTree I h hpos hmono).Spread (A.nodesAt I j.1.1) (h j.1.1) Λ L ∧
        (A.canonTree I h hpos hmono).bound (A.nodesAt I j.1.1) (h j.1.1) Λ L ≤ B :=
    fun j => hadm j.1.1 (Or.inr ⟨j.1.2.1, j.1.2.2, j.2⟩)
  choose Λ L hT hBT using hsrc
  have hB : 0 < B := lt_of_lt_of_le (spread_bound_pos hF t.2) hBF
  have hc : 0 ≤ 2 * Real.exp (-(M : ℝ) / (2 * B)) := by positivity
  refine (coins_abort_le_of_tails h_init qF M t hc ?_ fun hJ => ?_).trans (le_of_eq (by ring))
  · have := (A.canonTree I h hpos hmono).total_tail_bound (J := Unit)
      (fun _ => A.nodesAt I qF) (fun _ => h qF) (fun _ => ΛF) (fun _ => LF)
      (fun _ => hF) hB (fun _ => hBF) t.1 (M : ℝ)
    simpa only [Fintype.card_unit, Nat.cast_one, one_mul, Finset.univ_unique,
      Finset.sum_singleton] using this
  · exact (A.canonTree I h hpos hmono).total_tail_bound (J := A.Trans)
      (fun j => A.nodesAt I j.1.1) (fun j => h j.1.1) Λ L hT hB hBT t.1 (M : ℝ)

/-- **Theorem `thm:bias`, first claim, in the coin model**: `a_t ≤ η` for
`M ≥ 2 B̄ ln(4/η)`. -/
theorem coinAbortProb_le (h_init : h A.init = 1) (qF : Q) {B : ℝ}
    (hadm : ∀ q, (q = qF ∨ ∃ a q', A.δ q a q') → ∃ Λ L : ℝ,
      (A.canonTree I h hpos hmono).Spread (A.nodesAt I q) (h q) Λ L ∧
        (A.canonTree I h hpos hmono).bound (A.nodesAt I q) (h q) Λ L ≤ B)
    {η : ℝ} (hη0 : 0 < η) {M : ℕ} (hM : 2 * B * Real.log (4 / η) ≤ M) (t : A.Tgt I qF) :
    A.coinAbortProb I h hpos hmono qF M t ≤ η := by
  obtain ⟨ΛF, LF, hF, hBF⟩ := hadm qF (Or.inl rfl)
  have hB : 0 < B := lt_of_lt_of_le (spread_bound_pos hF t.2) hBF
  have hp : 0 < 1 / h qF := one_div_pos.2 (hpos qF)
  rw [coinAbortProb_eq h_init, div_le_iff₀ hp]
  exact (coins_abort_le_of_spread_at_sources h_init qF hadm M t).trans
    (mul_le_mul_of_nonneg_right (cap_exp_le hB hη0 hM) hp.le)

end Model

/-! ## The procedure -/

section Alg

variable {α Q : Type*} [Finite α] [Finite Q] {A : LNFA α Q} {I : Indep α}

/-- **The conditional abort probability `a_u` of Lemma `lem:attempt`**: the probability that
the canonical word `u` is in the sample set `S(qF)` and one of the two truncation tests rejects
the run, divided by the probability that `u` is in `S(qF)`. -/
def algAbortProb (I : Indep α) (n : ℕ) (W : ValidW A) (qF : Q) (M : ℕ) (u : CanWord A I qF) :
    ℝ :=
  (A.tapeMeasure W.h W.pos W.mono n).real ({ω | u ∈ A.algTermSet I qF ω} \ A.algOk I n qF M)
    / (A.tapeMeasure W.h W.pos W.mono n).real {ω | u ∈ A.algTermSet I qF ω}

/-- **The success probability `σ` of one attempt.** -/
def algSuccessProb (I : Indep α) (n : ℕ) (W : ValidW A) (qF : Q) (M : ℕ) : ℝ :=
  1 - (algAttemptLaw I n W qF M).real {none}

/-- **The output law of one attempt conditioned on success**, `π(u) = Pr[output = u] / σ`. -/
def algCondOut (I : Indep α) (n : ℕ) (W : ValidW A) (qF : Q) (M : ℕ) (u : CanWord A I qF) : ℝ :=
  (algAttemptLaw I n W qF M).real {some u} / algSuccessProb I n W qF M

lemma algAbortProb_nonneg (I : Indep α) (n : ℕ) (W : ValidW A) (qF : Q) (M : ℕ)
    (u : CanWord A I qF) : 0 ≤ algAbortProb I n W qF M u :=
  div_nonneg measureReal_nonneg measureReal_nonneg

lemma algAbortProb_le_one (I : Indep α) (n : ℕ) (W : ValidW A) (qF : Q) (M : ℕ)
    (u : CanWord A I qF) : algAbortProb I n W qF M u ≤ 1 :=
  div_le_one_of_le₀ (measureReal_mono Set.sdiff_subset) measureReal_nonneg

/-- The word `u` is in the sample set with probability `1 / h(qF)`. -/
lemma algAbortProb_eq {n : ℕ} (hn : ∀ q, A.level q ≤ n) (W : ValidW A) (qF : Q) (M : ℕ)
    (u : CanWord A I qF) :
    algAbortProb I n W qF M u
      = (A.tapeMeasure W.h W.pos W.mono n).real
          ({ω | u ∈ A.algTermSet I qF ω} \ A.algOk I n qF M) / (1 / W.h qF) := by
  rw [algAbortProb, alg_incl hn W qF u]

/-- The conditional abort probability of the procedure is the one of the coin model. -/
theorem algAbortProb_canWordOf {n : ℕ} (hn : ∀ q, A.level q ≤ n) (W : ValidW A) (qF : Q)
    (M : ℕ) (t : A.Tgt I qF) :
    algAbortProb I n W qF M (canWordOf t) = A.coinAbortProb I W.h W.pos W.mono qF M t := by
  rw [algAbortProb_eq hn, coinAbortProb_eq W.init, alg_abort_eq_coins hn W qF M t]

/-- A bound on `a_u` in the form used by the earlier files. -/
lemma abort_le_of_algAbortProb_le {n : ℕ} (hn : ∀ q, A.level q ≤ n) (W : ValidW A) (qF : Q)
    {M : ℕ} {η : ℝ} {u : CanWord A I qF} (ha : algAbortProb I n W qF M u ≤ η) :
    (A.tapeMeasure W.h W.pos W.mono n).real
        ({ω | u ∈ A.algTermSet I qF ω} \ A.algOk I n qF M) ≤ η * (1 / W.h qF) := by
  rw [algAbortProb_eq hn] at ha
  exact (div_le_iff₀ (one_div_pos.2 (W.pos qF))).1 ha

/-! ### Lemma `lem:attempt` -/

/-- **Lemma `lem:attempt` (one attempt).**  For valid weights `W` and every canonical word `u`
of `𝒯(qF)`,
`Pr[Attempt returns u] = (1 - a_u) / (M · h(qF))`, where `a_u = algAbortProb I n W qF M u` is
the conditional probability that one of the two truncation tests rejects, given `u ∈ S(qF)`.
The weights need not be accurate. -/
theorem alg_attempt_eq {n : ℕ} (hn : ∀ q, A.level q ≤ n) (W : ValidW A) (qF : Q) (M : ℕ)
    (u : CanWord A I qF) :
    (algAttemptLaw I n W qF M).real {some u}
      = (1 - algAbortProb I n W qF M u) / (M * W.h qF) := by
  classical
  have hFT : Fintype (A.Tape n) := Fintype.ofFinite _
  have hp : 0 < 1 / W.h qF := one_div_pos.2 (W.pos qF)
  have hval : (algAttemptLaw I n W qF M).real {some u}
      = (1 / W.h qF / M) * (1 - (A.tapeMeasure W.h W.pos W.mono n).real
          ({ω | u ∈ A.algTermSet I qF ω} \ A.algOk I n qF M) / (1 / W.h qF)) :=
    attempt_some_of_inclusion (A.tapeMeasure W.h W.pos W.mono n) (A.algTermSet I qF)
      (A.algOk I n qF M) (fun ω hω => card_algTermSet_le_of_mem_algOk hω) hp u
      (alg_incl hn W qF u)
  rw [hval, algAbortProb_eq hn]
  ring

/-- **The remark after `lem:attempt`**: a word that is never truncated (`a_u = 0`) is returned
with probability `1 / (M · h(qF))`. -/
theorem alg_attempt_eq_of_abortProb_zero {n : ℕ} (hn : ∀ q, A.level q ≤ n) (W : ValidW A)
    (qF : Q) (M : ℕ) (u : CanWord A I qF) (h0 : algAbortProb I n W qF M u = 0) :
    (algAttemptLaw I n W qF M).real {some u} = 1 / (M * W.h qF) := by
  rw [alg_attempt_eq hn, h0, sub_zero]

/-- **The remark after `lem:attempt`**: if no truncation occurs (the truncation tests reject
with probability `0`), every canonical word of `𝒯(qF)` is returned with the same probability
`1 / (M · h(qF))`, whatever the valid weights are. -/
theorem alg_attempt_eq_of_no_truncation {n : ℕ} (hn : ∀ q, A.level q ≤ n) (W : ValidW A)
    (qF : Q) (M : ℕ)
    (hno : (A.tapeMeasure W.h W.pos W.mono n).real (A.algOk I n qF M)ᶜ = 0)
    (u : CanWord A I qF) :
    (algAttemptLaw I n W qF M).real {some u} = 1 / (M * W.h qF) := by
  refine alg_attempt_eq_of_abortProb_zero hn W qF M u ?_
  have hle : (A.tapeMeasure W.h W.pos W.mono n).real
      ({ω | u ∈ A.algTermSet I qF ω} \ A.algOk I n qF M) ≤ 0 :=
    hno ▸ measureReal_mono fun ω hω => hω.2
  rw [algAbortProb, le_antisymm hle measureReal_nonneg, zero_div]

/-! ### Theorem `thm:bias`, first claim -/

/-- **Theorem `thm:bias`, first claim.**  Let `W` be valid weights.  Suppose that for `qF` and
for the source of every transition there are admissible `Λ` and `L` with
`B = μ + Λ L ≤ B̄`.  Let `0 < η` and `M ≥ 2 B̄ ln(4/η)`.  Then `a_u ≤ η` for every canonical
word `u` of `𝒯(qF)`.  The weights need not be accurate, and nothing is assumed about the states
that are neither `qF` nor the source of a transition. -/
theorem alg_abortProb_le {n : ℕ} (hn : ∀ q, A.level q ≤ n) (W : ValidW A) (qF : Q) {Bbar : ℝ}
    (hadm : ∀ q, (q = qF ∨ ∃ a q', A.δ q a q') → ∃ Λ L : ℝ,
      (A.canonTree I W.h W.pos W.mono).Spread (A.nodesAt I q) (W.h q) Λ L ∧
        (A.canonTree I W.h W.pos W.mono).bound (A.nodesAt I q) (W.h q) Λ L ≤ Bbar)
    {η : ℝ} (hη0 : 0 < η) {M : ℕ} (hM : 2 * Bbar * Real.log (4 / η) ≤ M)
    (u : CanWord A I qF) : algAbortProb I n W qF M u ≤ η := by
  obtain ⟨t, rfl⟩ := canWordOf_surjective qF u
  rw [algAbortProb_canWordOf hn]
  exact coinAbortProb_le W.init qF hadm hη0 hM t

/-! ### Theorem `thm:bias` (i) and (ii) -/

/-- The success probability is the probability of the event "the output is not `⊥`". -/
theorem algSuccessProb_eq_compl (I : Indep α) (n : ℕ) (W : ValidW A) (qF : Q) {M : ℕ}
    (hM0 : 0 < M) :
    algSuccessProb I n W qF M = (algAttemptLaw I n W qF M).real {none}ᶜ :=
  (algAttemptLaw_compl_none I n W qF hM0).symm

/-- The success probability is the sum of the output probabilities. -/
theorem algSuccessProb_eq_sum (I : Indep α) (n : ℕ) (W : ValidW A) (qF : Q) {M : ℕ}
    (hM0 : 0 < M) :
    algSuccessProb I n W qF M
      = ∑ u : CanWord A I qF, (algAttemptLaw I n W qF M).real {some u} := by
  have := algAttemptLaw_prob I n W qF hM0
  exact one_sub_none_eq_sum _

lemma algSuccessProb_le_one (I : Indep α) (n : ℕ) (W : ValidW A) (qF : Q) (M : ℕ) :
    algSuccessProb I n W qF M ≤ 1 :=
  sub_le_self _ measureReal_nonneg

lemma algSuccessProb_nonneg (I : Indep α) (n : ℕ) (W : ValidW A) (qF : Q) {M : ℕ}
    (hM0 : 0 < M) : 0 ≤ algSuccessProb I n W qF M := by
  rw [algSuccessProb_eq_compl I n W qF hM0]
  exact measureReal_nonneg

/-- `π` is the conditional law of the output given success, in the sense of Mathlib's
conditional measure. -/
theorem algCondOut_eq_cond (I : Indep α) (n : ℕ) (W : ValidW A) (qF : Q) {M : ℕ} (hM0 : 0 < M)
    (u : CanWord A I qF) :
    algCondOut I n W qF M u
      = (ProbabilityTheory.cond (algAttemptLaw I n W qF M) {none}ᶜ).real {some u} := by
  have hinter : ({none}ᶜ : Set (Option (CanWord A I qF))) ∩ {some u} = {some u} := by
    refine Set.inter_eq_right.2 fun x hx => ?_
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    exact Option.some_ne_none u
  rw [algCondOut, algSuccessProb_eq_compl I n W qF hM0, measureReal_def (cond _ _),
    cond_apply MeasurableSet.of_discrete, hinter, ENNReal.toReal_mul, ENNReal.toReal_inv,
    div_eq_inv_mul]
  rfl

/-- **Theorem `thm:bias` (i).**  If `h(qF) ≤ (1 + ε) C(qF)` and `a_u ≤ η < 1` for every `u`,
one attempt succeeds with probability `σ ≥ (1 - η) / ((1 + ε) M)`. -/
theorem alg_success_ge {n : ℕ} (hn : ∀ q, A.level q ≤ n) (W : ValidW A) {ε : ℝ} (hε0 : 0 ≤ ε)
    (qF : Q) (hF : W.h qF ≤ (1 + ε) * (A.C I qF : ℝ)) {M : ℕ} (hM0 : 0 < M) {η : ℝ}
    (hη1 : η < 1) (ha : ∀ u : CanWord A I qF, algAbortProb I n W qF M u ≤ η) :
    (1 - η) / ((1 + ε) * M) ≤ algSuccessProb I n W qF M := by
  have hC : 0 < A.C I qF := by
    rcases Nat.eq_zero_or_pos (A.C I qF) with h0 | h0
    · rw [h0, Nat.cast_zero, mul_zero] at hF
      exact absurd (W.pos qF) (not_lt.2 hF)
    · exact h0
  have hne : Nonempty (CanWord A I qF) := by
    rw [← Fintype.card_pos_iff, card_CanWord]
    exact hC
  obtain ⟨u0⟩ := hne
  have hη0 : 0 ≤ η := (algAbortProb_nonneg I n W qF M u0).trans (ha u0)
  rw [algSuccessProb_eq_compl I n W qF hM0]
  exact alg_success_ge_of_abort hn W hε0 qF hC hF hM0 hη0 hη1
    fun u => abort_le_of_algAbortProb_le hn W qF (ha u)

/-- **The success probability from above.**  If `(1 - ε) C(qF) ≤ h(qF)`, `ε < 1`, one attempt
succeeds with probability `σ ≤ 1 / ((1 - ε) M)`.  With `alg_success_ge`: for accurate weights
and `M = Θ(B̄ log(1/η))` the success probability is `Θ(1 / (B̄ log(1/η)))`. -/
theorem alg_success_le {n : ℕ} (hn : ∀ q, A.level q ≤ n) (W : ValidW A) {ε : ℝ} (hε1 : ε < 1)
    (qF : Q) (hF : (1 - ε) * (A.C I qF : ℝ) ≤ W.h qF) {M : ℕ} (hM0 : 0 < M) :
    algSuccessProb I n W qF M ≤ 1 / ((1 - ε) * M) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM0
  have hε : 0 < 1 - ε := by linarith
  have hq : 0 < W.h qF := W.pos qF
  have hle : ∀ u : CanWord A I qF,
      (algAttemptLaw I n W qF M).real {some u} ≤ 1 / ((M : ℝ) * W.h qF) := fun u => by
    rw [alg_attempt_eq hn W qF M u]
    exact div_le_div_of_nonneg_right (by linarith [algAbortProb_nonneg I n W qF M u])
      (mul_pos hMpos hq).le
  rw [algSuccessProb_eq_sum I n W qF hM0]
  calc ∑ u : CanWord A I qF, (algAttemptLaw I n W qF M).real {some u}
      ≤ ∑ _u : CanWord A I qF, 1 / ((M : ℝ) * W.h qF) := Finset.sum_le_sum fun u _ => hle u
    _ = (A.C I qF : ℝ) / ((M : ℝ) * W.h qF) := by
        rw [Finset.sum_const, Finset.card_univ, card_CanWord, nsmul_eq_mul]
        ring
    _ ≤ 1 / ((1 - ε) * M) := by
        rw [div_le_div_iff₀ (mul_pos hMpos hq) (mul_pos hε hMpos)]
        nlinarith [mul_le_mul_of_nonneg_left hF hMpos.le]

/-- **Theorem `thm:bias` (ii).**  If `M ≥ 1` and `a_u ≤ η` for every `u`, with `0 ≤ η < 1`,
then the output law `π` of one attempt conditioned on success satisfies
`(1/2) ∑_u |π(u) - 1/C(qF)| ≤ η`.  The weights need not be accurate. -/
theorem alg_cond_tv_le {n : ℕ} (hn : ∀ q, A.level q ≤ n) (W : ValidW A) (qF : Q) {M : ℕ}
    (hM0 : 0 < M) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1)
    (ha : ∀ u : CanWord A I qF, algAbortProb I n W qF M u ≤ η) :
    (1 / 2) * ∑ u : CanWord A I qF, |algCondOut I n W qF M u - 1 / (A.C I qF : ℝ)| ≤ η := by
  rcases isEmpty_or_nonempty (CanWord A I qF) with hE | hne
  · rw [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
    exact hη0
  · have hMpos : (0 : ℝ) < M := by exact_mod_cast hM0
    have hc : 0 < 1 / ((M : ℝ) * W.h qF) := one_div_pos.2 (mul_pos hMpos (W.pos qF))
    have htv := tv_le hc hη0 hη1 (fun u => algAbortProb I n W qF M u)
      (fun u => algAbortProb_nonneg I n W qF M u) ha
    rw [card_CanWord] at htv
    have hval : ∀ u : CanWord A I qF, (algAttemptLaw I n W qF M).real {some u}
        = 1 / ((M : ℝ) * W.h qF) * (1 - algAbortProb I n W qF M u) := fun u => by
      rw [alg_attempt_eq hn W qF M u]
      ring
    have hσ : algSuccessProb I n W qF M
        = ∑ s : CanWord A I qF, 1 / ((M : ℝ) * W.h qF) * (1 - algAbortProb I n W qF M s) := by
      rw [algSuccessProb_eq_sum I n W qF hM0]
      exact Finset.sum_congr rfl fun u _ => hval u
    refine le_of_eq_of_le ?_ htv
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [algCondOut, hσ, hval u]

/-- `π` is a probability vector when the success probability is positive. -/
theorem sum_algCondOut (I : Indep α) (n : ℕ) (W : ValidW A) (qF : Q) {M : ℕ} (hM0 : 0 < M)
    (hσ : 0 < algSuccessProb I n W qF M) :
    ∑ u : CanWord A I qF, algCondOut I n W qF M u = 1 := by
  simp only [algCondOut]
  rw [← Finset.sum_div, ← algSuccessProb_eq_sum I n W qF hM0, div_self hσ.ne']

/-- **Theorem `thm:bias`** (first claim, (i), the matching upper bound on `σ`, and (ii)) with
the hypotheses of the paper.  Let `W` be valid weights.  Suppose that for `qF` and for the
source of every transition there are admissible `Λ` and `L` with `B = μ + Λ L ≤ B̄`.  Let
`0 < η < 1` and `M ≥ 2 B̄ ln(4/η)`.  Then `a_u ≤ η` for every `u`.  If moreover `W` is
`ε`-accurate with `0 < ε < 1`, then `(1-η) / ((1+ε) M) ≤ σ ≤ 1 / ((1-ε) M)` and
`(1/2) ∑_u |π(u) - 1/C(qF)| ≤ η`. -/
theorem thm_bias {n : ℕ} (hn : ∀ q, A.level q ≤ n) (W : ValidW A) (qF : Q) {Bbar : ℝ}
    (hadm : ∀ q, (q = qF ∨ ∃ a q', A.δ q a q') → ∃ Λ L : ℝ,
      (A.canonTree I W.h W.pos W.mono).Spread (A.nodesAt I q) (W.h q) Λ L ∧
        (A.canonTree I W.h W.pos W.mono).bound (A.nodesAt I q) (W.h q) Λ L ≤ Bbar)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) {M : ℕ} (hM : 2 * Bbar * Real.log (4 / η) ≤ M) :
    (∀ u : CanWord A I qF, algAbortProb I n W qF M u ≤ η) ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 → Accurate I ε W →
        (1 - η) / ((1 + ε) * M) ≤ algSuccessProb I n W qF M ∧
        algSuccessProb I n W qF M ≤ 1 / ((1 - ε) * M) ∧
        (1 / 2) * ∑ u : CanWord A I qF, |algCondOut I n W qF M u - 1 / (A.C I qF : ℝ)| ≤ η := by
  have ha : ∀ u : CanWord A I qF, algAbortProb I n W qF M u ≤ η :=
    alg_abortProb_le hn W qF hadm hη0 hM
  refine ⟨ha, fun ε hε0 hε1 hacc => ?_⟩
  -- accuracy gives a word, hence `0 < B̄` and `0 < M`
  have hM0 : 0 < M := by
    have hC : 0 < A.C I qF := C_pos_of_nonempty (nonempty_of_accurate W.pos hacc qF)
    obtain ⟨x, hx⟩ : (A.nodesAt I qF).Nonempty := by
      rw [← Finset.card_pos, card_nodesAt]
      exact hC
    obtain ⟨ΛF, LF, hF, hBF⟩ := hadm qF (Or.inl rfl)
    have hB : 0 < Bbar := lt_of_lt_of_le (spread_bound_pos hF hx) hBF
    have hlog : 0 < Real.log (4 / η) := Real.log_pos (by rw [lt_div_iff₀ hη0]; linarith)
    have hpos : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hM
    exact_mod_cast hpos
  exact ⟨alg_success_ge hn W hε0.le qF (hacc qF).2 hM0 hη1 ha,
    alg_success_le hn W hε1 qF (hacc qF).1 hM0,
    alg_cond_tv_le hn W qF hM0 hη0.le hη1 ha⟩

/-- **The success probability is `Θ(1 / (B̄ log(1/η)))`**, explicit form.  Under the hypotheses
of `thm_bias` with `ε`-accurate weights and the cap `M = ⌈2 B̄ ln(4/η)⌉`,
`(1-η) / ((1+ε) (2 B̄ ln(4/η) + 1)) ≤ σ ≤ 1 / ((1-ε) · 2 B̄ ln(4/η))`. -/
theorem alg_success_theta {n : ℕ} (hn : ∀ q, A.level q ≤ n) (W : ValidW A) (qF : Q) {Bbar : ℝ}
    (hadm : ∀ q, (q = qF ∨ ∃ a q', A.δ q a q') → ∃ Λ L : ℝ,
      (A.canonTree I W.h W.pos W.mono).Spread (A.nodesAt I q) (W.h q) Λ L ∧
        (A.canonTree I W.h W.pos W.mono).bound (A.nodesAt I q) (W.h q) Λ L ≤ Bbar)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hacc : Accurate I ε W) :
    (1 - η) / ((1 + ε) * (2 * Bbar * Real.log (4 / η) + 1))
        ≤ algSuccessProb I n W qF ⌈2 * Bbar * Real.log (4 / η)⌉₊ ∧
      algSuccessProb I n W qF ⌈2 * Bbar * Real.log (4 / η)⌉₊
        ≤ 1 / ((1 - ε) * (2 * Bbar * Real.log (4 / η))) := by
  have hC : 0 < A.C I qF := C_pos_of_nonempty (nonempty_of_accurate W.pos hacc qF)
  obtain ⟨x, hx⟩ : (A.nodesAt I qF).Nonempty := by
    rw [← Finset.card_pos, card_nodesAt]
    exact hC
  obtain ⟨ΛF, LF, hF, hBF⟩ := hadm qF (Or.inl rfl)
  have hB : 0 < Bbar := lt_of_lt_of_le (spread_bound_pos hF hx) hBF
  have hlog : 0 < Real.log (4 / η) := Real.log_pos (by rw [lt_div_iff₀ hη0]; linarith)
  have hx0 : 0 < 2 * Bbar * Real.log (4 / η) := by positivity
  have hle : 2 * Bbar * Real.log (4 / η) ≤ (⌈2 * Bbar * Real.log (4 / η)⌉₊ : ℝ) := Nat.le_ceil _
  have hlt : (⌈2 * Bbar * Real.log (4 / η)⌉₊ : ℝ) < 2 * Bbar * Real.log (4 / η) + 1 :=
    Nat.ceil_lt_add_one hx0.le
  have hMpos : (0 : ℝ) < (⌈2 * Bbar * Real.log (4 / η)⌉₊ : ℝ) := hx0.trans_le hle
  obtain ⟨-, h2⟩ := thm_bias hn W qF hadm hη0 hη1 hle
  obtain ⟨h3, h4, -⟩ := h2 ε hε0 hε1 hacc
  have hε' : 0 < 1 + ε := by linarith
  have hε'' : 0 < 1 - ε := by linarith
  have hη' : 0 ≤ 1 - η := by linarith
  constructor
  · refine le_trans ?_ h3
    exact div_le_div_of_nonneg_left hη' (mul_pos hε' hMpos)
      (mul_le_mul_of_nonneg_left hlt.le hε'.le)
  · refine h4.trans ?_
    exact div_le_div_of_nonneg_left zero_le_one (mul_pos hε'' hx0)
      (mul_le_mul_of_nonneg_left hle hε''.le)

/-! ### Lemma `lem:rep` -/

/-- **Lemma `lem:rep`, the first display.**  Run independent attempts until one succeeds, at
most `r` times, and return `⊥` if none does.  If `M ≥ 1` and `a_u ≤ η` for every `u`, with
`0 ≤ η < 1`, the output law `Π` satisfies
`(1/2) (Π(⊥) + ∑_u |Π(u) - 1/C(qF)|) ≤ η + (1 - σ)^r ≤ η + e^{-rσ}`,
where `σ` is the success probability of one attempt.  The weights need not be accurate. -/
theorem alg_repeat_tv_le {n : ℕ} (hn : ∀ q, A.level q ≤ n) (W : ValidW A) (qF : Q) {M : ℕ}
    (hM0 : 0 < M) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1)
    (ha : ∀ u : CanWord A I qF, algAbortProb I n W qF M u ≤ η) (r : ℕ) :
    (1 / 2) * ((algSampleLaw I n W qF M r).real {none}
        + ∑ u : CanWord A I qF,
            |(algSampleLaw I n W qF M r).real {some u} - 1 / (A.C I qF : ℝ)|)
      ≤ η + (1 - algSuccessProb I n W qF M) ^ r ∧
    η + (1 - algSuccessProb I n W qF M) ^ r
      ≤ η + Real.exp (-(r * algSuccessProb I n W qF M)) := by
  classical
  have hFT : Fintype (A.Tape n) := Fintype.ofFinite _
  refine ⟨?_, add_le_add le_rfl
    (one_sub_pow_le_exp_neg (algSuccessProb_le_one I n W qF M) r)⟩
  have hf : 1 - algSuccessProb I n W qF M = (algAttemptLaw I n W qF M).real {none} :=
    sub_sub_cancel _ _
  rw [hf]
  rcases isEmpty_or_nonempty (CanWord A I qF) with hE | hne
  · -- no word at all: every attempt fails
    have hprob := algAttemptLaw_prob I n W qF hM0
    have hprobR := algSampleLaw_prob I n W qF hM0 r
    have huniv : ({none} : Set (Option (CanWord A I qF))) = Set.univ := by
      refine Set.eq_univ_of_forall fun x => ?_
      cases x with
      | none => rfl
      | some u => exact (hE.false u).elim
    have h1 : (algAttemptLaw I n W qF M).real {none} = 1 := by rw [huniv, probReal_univ]
    have h2 : (algSampleLaw I n W qF M r).real {none} ≤ 1 := measureReal_le_one
    rw [Finset.univ_eq_empty, Finset.sum_empty, h1, one_pow]
    linarith
  · have hp : 0 < 1 / W.h qF := one_div_pos.2 (W.pos qF)
    have hMcard : ∀ ω ∈ A.algOk I n qF M, (A.algTermSet I qF ω).card ≤ M :=
      fun ω hω => card_algTermSet_le_of_mem_algOk hω
    have htv := sampler_tv_le (A.tapeMeasure W.h W.pos W.mono n) (A.algTermSet I qF)
      (A.algOk I n qF M) hM0 hMcard hp hη0 hη1 (alg_incl hn W qF)
      (fun u => abort_le_of_algAbortProb_le hn W qF (ha u)) r
    rw [card_CanWord] at htv
    simp only [algSampleLaw_real]
    exact htv

/-- **Lemma `lem:rep` for accurate weights**: with `h(qF) ≤ (1 + ε) C(qF)`, the output of at
most `r` attempts is within `η + exp(-r (1 - η) / ((1 + ε) M))` of uniform. -/
theorem alg_repeat_tv_le_exp {n : ℕ} (hn : ∀ q, A.level q ≤ n) (W : ValidW A) {ε : ℝ}
    (hε0 : 0 ≤ ε) (qF : Q) (hF : W.h qF ≤ (1 + ε) * (A.C I qF : ℝ)) {M : ℕ} (hM0 : 0 < M)
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1)
    (ha : ∀ u : CanWord A I qF, algAbortProb I n W qF M u ≤ η) (r : ℕ) :
    (1 / 2) * ((algSampleLaw I n W qF M r).real {none}
        + ∑ u : CanWord A I qF,
            |(algSampleLaw I n W qF M r).real {some u} - 1 / (A.C I qF : ℝ)|)
      ≤ η + Real.exp (-(r * ((1 - η) / ((1 + ε) * M)))) := by
  obtain ⟨h1, h2⟩ := alg_repeat_tv_le hn W qF hM0 hη0 hη1 ha r
  refine (h1.trans h2).trans (add_le_add le_rfl (Real.exp_le_exp.2 ?_))
  rw [neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (alg_success_ge hn W hε0 qF hF hM0 hη1 ha) (Nat.cast_nonneg r)

end Alg

end LNFA

end CountingToSampling

/-! ## Axiom audit -/

#print axioms CountingToSampling.one_sub_pow_le_exp_neg
#print axioms CountingToSampling.LNFA.sample_attempt_eq
#print axioms CountingToSampling.LNFA.coins_abort_le_of_spread_at_sources
#print axioms CountingToSampling.LNFA.coinAbortProb_le
#print axioms CountingToSampling.LNFA.algAbortProb_canWordOf
#print axioms CountingToSampling.LNFA.alg_attempt_eq
#print axioms CountingToSampling.LNFA.alg_attempt_eq_of_abortProb_zero
#print axioms CountingToSampling.LNFA.alg_attempt_eq_of_no_truncation
#print axioms CountingToSampling.LNFA.alg_abortProb_le
#print axioms CountingToSampling.LNFA.algCondOut_eq_cond
#print axioms CountingToSampling.LNFA.sum_algCondOut
#print axioms CountingToSampling.LNFA.alg_success_ge
#print axioms CountingToSampling.LNFA.alg_success_le
#print axioms CountingToSampling.LNFA.alg_cond_tv_le
#print axioms CountingToSampling.LNFA.thm_bias
#print axioms CountingToSampling.LNFA.alg_success_theta
#print axioms CountingToSampling.LNFA.alg_repeat_tv_le
#print axioms CountingToSampling.LNFA.alg_repeat_tv_le_exp
