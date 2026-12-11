import CountingToSampling.AttemptLiteralMore
import CountingToSampling.AttemptBiasFull
import CountingToSampling.BinarySymmetry
import CountingToSampling.TightOptimal
import CountingToSampling.ZetaLoss
import CountingToSampling.PaperForms

/-!
# Paper forms: sampling from frozen counts, and tightness

This file states, in the paper's own form, the claims of the following parts of the paper
(version 2), and proves them from the library:

* **Section 6** (Algorithm 2 `Attempt`, the paragraph after it, Lemma 6.1, Theorem 6.2, the
  closing paragraph) and **Appendix A.19** (Lemma A.18, repetition);
* **Section 5.1** (tightness) and **Appendices A.15–A.18** (Propositions A.15, A.16, Corollary
  A.17, and the consequences in A.18).

Nothing here is new mathematics.  The earlier files prove these results for `algAttemptLaw`
(complete run, tests applied afterwards) and in product form (`E[f ; τ ∈ R] ≤ c · Pr[τ ∈ R]`).
Here the statements are about Algorithm 2 as written (`litAttemptLaw` of `AttemptLiteral.lean`:
fresh coins, abort before query `|T|·M + 1`, size test, uniform index, insertion order) and use
Mathlib's conditional measure `μ[|A]`.

## Section 6 and Appendix A.19 (namespace `LNFA`)

Standing hypotheses: `hn : ∀ q, A.level q ≤ n` (the tape is long enough) and
`hp : A.LevelOrdered pairs` (the pairs (transition, word) are processed level by level).

* `litTruncated I qF M pairs ω`: on the tape `ω`, one of the two truncation tests of the literal
  run returns `⊥` (abort before query `|T|·M + 1`, or `|S(qF)| > M`).
  `litTruncated_iff_not_mem_algOk`: this is the event that the complete run on the same tape
  makes more than `|T|·M` queries or ends with more than `M` words (the coupling in the proof
  of Lemma 6.1).
* `algAbortProb_eq_cond`, `algAbortProb_eq_cond_litTruncated`: the number `a_x` of the library
  is `Pr[either truncation test returns ⊥ | x ∈ R]`.
* **`paper_lemma_6_1`** (Lemma 6.1): `Pr[Attempt returns x] = (1 - a_x) / (M h(qF))`.
* `lit_existsUnique_index`, `lit_out_none_of_truncated` (Lemma 6.1, last sentence; it needs the
  hypothesis that no truncation test returns `⊥`).
* `lit_index_accept`, `lit_index_some` (the paragraph after Algorithm 2).
* **`paper_thm_6_2`** (Theorem 6.2): `a_x ≤ η`, and (i), (ii), (iii) for accurate weights.
  `litAttemptLaw_cond_real_some`: `π` as a conditional measure;
  `litAttemptLaw_real_some_eq_zero`: no other word is returned;
  `lit_expected_queries_le`, `lit_queries_le_ae`: item (iii) alone;
  `integral_genQueries_eq`: `E W = ∑_e C(src e) / h(src e)` (the display in its proof).
* `algCondOut_eq_ratio`, `algCondOut_ge` (the display in the proof of (ii)).
* `litRepeatSpace`, `litRepeatOut`, `litRepeatQueries`: at most `r` independent literal
  attempts, the output of the first success, and the total number of queries.
  **`paper_lemma_A18`** (Lemma A.18 and the closing paragraph of Section 6);
  `litRepeat_real_none`, `litRepeat_real_some` (`Π(⊥) = (1-σ)^r`,
  `Π(t) = π(t) (1 - (1-σ)^r)`); `litRepeat_real_some_eq_zero`;
  `litRepeat_expected_queries_le`.

## Tightness (namespaces `WTree`, `Tight`)

* `WTree.meanGiven_eq_integral_cond`: `meanGiven` is `E[X | τ ∈ R]`.
  **`WTree.paper_cor_A17`** (Corollary A.17), for every weighted tree.
* **`Tight.paper_prop_A15`** (Proposition A.15); `Tight.choose_ratio_eq_prod`,
  `Tight.desc_pnode_eq` (two claims of its proof).
* **`Tight.paper_prop_A16`** (Proposition A.16, for every `k`);
  `WTree.binary_moment_uncond`, `WTree.binary_moment_symm`, `Tight.paper_prop_A16_symm` (the
  symmetry identity of its proof); `Tight.paper_binary_cond_mean`,
  `Tight.paper_binary_moment_factor`, `Tight.paper_binary_lit_success_le` (Section 5.1).
* Appendix A.18: `Tight.paper_A18_bound_le`, `Tight.paper_A18_mean_ge`,
  `Tight.algAbortProb_ge_of_cap_lt_all`, **`Tight.paper_A18_abort_ge`**,
  `Tight.paper_A18_mu_le`, `Tight.paper_A18_mean_bot_le`, `Tight.paper_A18_abort_bot_le`,
  `Tight.paper_A18_lit_factor`, `Tight.paper_A18_lit_asymmetric`.

## Deviations from the wording of the paper

* Outputs are words; `x ∈ N_{qF}` is a canonical word `u : CanWord A I qF`, and "`x ∈ R`" is
  the event `u ∈ algTermSet` (the word is in `S(qF)` of the complete run on the same tape).
* The index of Algorithm 2 is `i : Fin M` (`0 ≤ i < M`); "`i ≤ |S(qF)|`" is `i < |S(qF)|`.
* The constant `c_ω` of A.18 is `Tight.cω ω = (ω-1)! / ((2ω-1)! 2^(ω+1))`; the paper does not
  give its value.  `E` is `WTree.meanGiven`; "`n ≪ M < E/2`" is the pair of conditions
  `M < E/2` and `2 (2 + n/ω)/M ≤ c_ω²/16`; the constant factor is `Tight.biasFactor ω < 1`.
* `1 + O(k²/n)` is `1 + 9k²/n`; `n(n-1)⋯(n-k+1)` is `n.descFactorial k`.
* Indices of letter groups are `0, …, ω-1`: "index `ω`" is `Tight.top ω`, "index `1`" is
  `Tight.Remark.bot ω`.

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable section

namespace CountingToSampling

namespace LNFA

/-! ## Section 6: Algorithm 2, Lemma 6.1 -/

section Sec6

variable {α Q : Type*} [Finite α] [Finite Q] {A : LNFA α Q} {I : Indep α} {n : ℕ}
  {pairs : List (A.Trans × WordsLE α n)}

/-- **Paper, Algorithm 2, lines 1–4** ("either truncation test returns `⊥`").  The event, for
the literal procedure run on the tape `ω`, that one of its two truncation tests returns `⊥`:
the generation is aborted before query `|T|·M + 1` (line 1), or the terminal set of the
truncated run has more than `M` words (lines 2–4). -/
def litTruncated (I : Indep α) (qF : Q) (M : ℕ) (pairs : List (A.Trans × WordsLE α n))
    (ω : A.Tape n) : Prop :=
  (A.litRun I (Fintype.card A.Trans * M) qF ω pairs).aborted = true ∨
    M < ((A.litRun I (Fintype.card A.Trans * M) qF ω pairs).fam qF).card

/-- **Paper, proof of Lemma 6.1** (the coupling of the truncated and the complete run on the
same coins).  A truncation test of the literal procedure returns `⊥` on the tape `ω` iff the
complete run on `ω` makes more than `|T|·M` queries or ends with more than `M` words in
`S(qF)`, that is, iff `ω ∉ algOk`. -/
theorem litTruncated_iff_not_mem_algOk (hn : ∀ q, A.level q ≤ n) (hp : A.LevelOrdered pairs)
    (qF : Q) (M : ℕ) (ω : A.Tape n) :
    litTruncated I qF M pairs ω ↔ ω ∉ A.algOk I n qF M := by
  have hab := litRun_aborted_iff (I := I) hn hp (Fintype.card A.Trans * M) qF ω
  unfold litTruncated
  constructor
  · rintro (ha | hlt) hω
    · exact absurd (genQueries_le_of_mem_algOk hω) (not_le.2 (hab.1 ha))
    · by_cases ha : (A.litRun I (Fintype.card A.Trans * M) qF ω pairs).aborted = true
      · exact absurd (genQueries_le_of_mem_algOk hω) (not_le.2 (hab.1 ha))
      · rw [litRun_fam hn hp _ qF ω (Bool.eq_false_iff.2 ha)] at hlt
        exact absurd hω.1 (not_le.2 hlt)
  · intro hω
    by_cases ha : (A.litRun I (Fintype.card A.Trans * M) qF ω pairs).aborted = true
    · exact Or.inl ha
    · right
      rw [litRun_fam hn hp _ qF ω (Bool.eq_false_iff.2 ha)]
      by_contra hle
      have hq : A.genQueries I ω n ≤ Fintype.card A.Trans * M :=
        not_lt.1 fun h => ha (hab.2 h)
      exact hω ⟨not_lt.1 hle, by exact_mod_cast hq⟩

/-- **Paper, Lemma 6.1, the definition of `a_x`**: `algAbortProb` is the conditional
probability, given that `u` is in the terminal set `S(qF)` of the complete run, that the
complete run fails one of the two tests (Mathlib's conditional measure). -/
theorem algAbortProb_eq_cond (I : Indep α) (n : ℕ) (W : ValidW A) (qF : Q) (M : ℕ)
    (u : CanWord A I qF) :
    algAbortProb I n W qF M u
      = ((A.tapeMeasure W.h W.pos W.mono n)[|{ω | u ∈ A.algTermSet I qF ω}]).real
          (A.algOk I n qF M)ᶜ := by
  rw [algAbortProb, measureReal_def (cond _ _), cond_apply MeasurableSet.of_discrete,
    ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul]
  rfl

/-- **Paper, Lemma 6.1, the definition of `a_x`, for Algorithm 2 as written**:
`a_x = Pr[either truncation test returns ⊥ | x ∈ R]`, where the truncated run and the complete
run use the same coins and `x ∈ R` is the event that the canonical word of `x` is in the
terminal set of the complete run. -/
theorem algAbortProb_eq_cond_litTruncated (hn : ∀ q, A.level q ≤ n) (W : ValidW A) (qF : Q)
    (M : ℕ) (hp : A.LevelOrdered pairs) (u : CanWord A I qF) :
    algAbortProb I n W qF M u
      = ((A.tapeMeasure W.h W.pos W.mono n)[|{ω | u ∈ A.algTermSet I qF ω}]).real
          {ω | litTruncated I qF M pairs ω} := by
  have hset : {ω : A.Tape n | litTruncated I qF M pairs ω} = (A.algOk I n qF M)ᶜ := by
    ext ω
    exact litTruncated_iff_not_mem_algOk hn hp qF M ω
  rw [hset, algAbortProb_eq_cond]

/-- **Paper, Lemma 6.1 (one attempt)**, for Algorithm 2 as written and with `a_x` as the paper
defines it.  For valid weights `W`, every cap `M` and every canonical word `u` of `𝒯(qF)`,
`Pr[Attempt returns u] = (1 - a_u) / (M · h(qF))` with
`a_u = Pr[either truncation test returns ⊥ | u ∈ S(qF) in the complete run]`. -/
theorem paper_lemma_6_1 (hn : ∀ q, A.level q ≤ n) (W : ValidW A) (qF : Q) (M : ℕ)
    (hp : A.LevelOrdered pairs) (u : CanWord A I qF) :
    (litAttemptLaw I W qF M pairs).real {some u.word}
      = (1 - ((A.tapeMeasure W.h W.pos W.mono n)[|{ω | u ∈ A.algTermSet I qF ω}]).real
            {ω | litTruncated I qF M pairs ω}) / (M * W.h qF) := by
  rw [lit_attempt_eq hn W qF M hp u, algAbortProb_eq_cond_litTruncated hn W qF M hp u]

/-- **Paper, Lemma 6.1, last sentence** ("every retained trace is assigned to exactly one of
the `M` indices"), with the hypothesis that it needs: on a run in which no truncation test
returns `⊥`, every word of the terminal set is returned for exactly one index `i`. -/
theorem lit_existsUnique_index (hn : ∀ q, A.level q ≤ n) (hp : A.LevelOrdered pairs) (qF : Q)
    (M : ℕ) {ω : A.Tape n} (hω : ¬ litTruncated I qF M pairs ω) {u : CanWord A I qF}
    (hu : u ∈ A.algTermSet I qF ω) :
    ∃! i : Fin M, litOutTape I qF M pairs ω i = some u.word := by
  have hen := litOutTape_isEnum (I := I) (pairs := pairs) hn hp qF M
  have hok : ω ∈ A.algOk I n qF M := by
    by_contra h
    exact hω ((litTruncated_iff_not_mem_algOk hn hp qF M ω).2 h)
  obtain ⟨i, hi⟩ := (hen.exists_iff ω u.word).2 ⟨hok, mem_algTermSet.1 hu⟩
  exact ⟨i, hi, fun j hj => hen.inj ω j i u.word hj hi⟩

/-- **Paper, Lemma 6.1, last sentence, the other case**: on a run in which a truncation test
returns `⊥`, no index returns a word. -/
theorem lit_out_none_of_truncated (hn : ∀ q, A.level q ≤ n) (hp : A.LevelOrdered pairs)
    (qF : Q) (M : ℕ) {ω : A.Tape n} (hω : litTruncated I qF M pairs ω) (i : Fin M) :
    litOutTape I qF M pairs ω i = none := by
  have hen := litOutTape_isEnum (I := I) (pairs := pairs) hn hp qF M
  exact (hen.none_iff ω i).2 fun h => (litTruncated_iff_not_mem_algOk hn hp qF M ω).1 hω h.1

/-- **Paper, the paragraph after Algorithm 2** ("with probability `|S(qF)|/M` the uniform-index
step accepts the set").  On a run in which no truncation test returns `⊥`, the uniform index
`i` returns a word with probability `|S(qF)| / M`. -/
theorem lit_index_accept (hn : ∀ q, A.level q ≤ n) (hp : A.LevelOrdered pairs) (qF : Q)
    (M : ℕ) {ω : A.Tape n} (hω : ¬ litTruncated I qF M pairs ω) :
    (uniformFin M).real {i | litOutTape I qF M pairs ω i ≠ none}
      = ((A.generate I ω n qF).card : ℝ) / M := by
  have hen := litOutTape_isEnum (I := I) (pairs := pairs) hn hp qF M
  have hok : ω ∈ A.algOk I n qF M := by
    by_contra h
    exact hω ((litTruncated_iff_not_mem_algOk hn hp qF M ω).2 h)
  have hset : {i : Fin M | litOutTape I qF M pairs ω i ≠ none}
      = ↑(Finset.univ.filter fun i : Fin M => (i : ℕ) < (A.generate I ω n qF).card) := by
    ext i
    constructor
    · intro hi
      have h : ω ∈ A.algOk I n qF M ∧ (i : ℕ) < (A.generate I ω n qF).card := by
        by_contra hcon
        exact hi ((hen.none_iff ω i).2 hcon)
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h.2⟩)
    · intro hi hnone
      exact (hen.none_iff ω i).1 hnone ⟨hok, (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2⟩
  rw [hset, measureReal_def, uniformOn_univ, Measure.count_apply_finset, Fin.card_filter_val_lt,
    min_eq_right hok.1, Fintype.card_fin, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]

/-- **Paper, the paragraph after Algorithm 2** ("in which case we select an element from the
set uniformly").  On a run in which no truncation test returns `⊥`, the uniform index returns
each word of the terminal set with probability `1 / M`, the same for all of them. -/
theorem lit_index_some (hn : ∀ q, A.level q ≤ n) (hp : A.LevelOrdered pairs) (qF : Q)
    (M : ℕ) {ω : A.Tape n} (hω : ¬ litTruncated I qF M pairs ω) {u : CanWord A I qF}
    (hu : u ∈ A.algTermSet I qF ω) :
    (uniformFin M).real {i | litOutTape I qF M pairs ω i = some u.word} = 1 / M := by
  have hen := litOutTape_isEnum (I := I) (pairs := pairs) hn hp qF M
  have hok : ω ∈ A.algOk I n qF M := by
    by_contra h
    exact hω ((litTruncated_iff_not_mem_algOk hn hp qF M ω).2 h)
  have hmem : ω ∈ A.algOk I n qF M ∩ {ω | u.word ∈ A.generate I ω n qF} :=
    ⟨hok, mem_algTermSet.1 hu⟩
  rw [measureReal_def, hen.uniformFin_some ω u.word, Set.indicator_of_mem hmem,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

/-! ## Section 6: Theorem 6.2 -/

/-- The literal attempt has a probability law (for `M ≥ 1`). -/
private lemma litAttemptLaw_prob (hn : ∀ q, A.level q ≤ n) (W : ValidW A) (qF : Q) {M : ℕ}
    (hM0 : 0 < M) (hp : A.LevelOrdered pairs) :
    IsProbabilityMeasure (litAttemptLaw I W qF M pairs) := by
  have := algAttemptLaw_prob I n W qF hM0
  rw [litAttemptLaw_eq hn W qF M hp]
  infer_instance

/-- **Paper, Theorem 6.2(i), the number `σ`**: the success probability of the literal attempt,
as the probability of the event "the output is not `⊥`", is `algSuccessProb`. -/
theorem litAttemptLaw_real_compl_none (hn : ∀ q, A.level q ≤ n) (W : ValidW A) (qF : Q)
    {M : ℕ} (hM0 : 0 < M) (hp : A.LevelOrdered pairs) :
    (litAttemptLaw I W qF M pairs).real {none}ᶜ = algSuccessProb I n W qF M := by
  have := litAttemptLaw_prob (I := I) hn W qF hM0 hp
  rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete, lit_success_eq hn W qF M hp]

/-- **Paper, Theorem 6.2(ii), the law `π`**: the output law of the literal attempt conditioned
on success (Mathlib's conditional measure) gives the canonical word `u` the probability
`algCondOut … u`. -/
theorem litAttemptLaw_cond_real_some (hn : ∀ q, A.level q ≤ n) (W : ValidW A) (qF : Q)
    {M : ℕ} (hM0 : 0 < M) (hp : A.LevelOrdered pairs) (u : CanWord A I qF) :
    ((litAttemptLaw I W qF M pairs)[|{none}ᶜ]).real {some u.word} = algCondOut I n W qF M u := by
  have hinter : ({none}ᶜ : Set (Option (List α))) ∩ {some u.word} = {some u.word} := by
    refine Set.inter_eq_right.2 fun x hx => ?_
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    exact Option.some_ne_none u.word
  rw [measureReal_def, cond_apply MeasurableSet.of_discrete, hinter, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def,
    litAttemptLaw_real_compl_none hn W qF hM0 hp, litAttemptLaw_real_some hn W qF M hp u,
    inv_mul_eq_div]
  rfl

/-- **Paper, Theorem 6.2**: a word that is not the canonical word of a trace of `𝒯(qF)` is
never returned by the literal attempt, so the sums over the canonical words in (i), (ii) and in
Lemma A.18 are sums over all outputs. -/
theorem litAttemptLaw_real_some_eq_zero (hn : ∀ q, A.level q ≤ n) (W : ValidW A) (qF : Q)
    (M : ℕ) (hp : A.LevelOrdered pairs) {w : List α}
    (hw : ∀ u : CanWord A I qF, u.word ≠ w) :
    (litAttemptLaw I W qF M pairs).real {some w} = 0 := by
  rw [litAttemptLaw_eq hn W qF M hp,
    map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete]
  have hempty : Option.map (CanWord.word (A := A) (I := I) (qF := qF)) ⁻¹' {some w} = ∅ := by
    ext y
    constructor
    · intro hy
      obtain ⟨u, -, hu⟩ := Option.map_eq_some_iff.1 (Set.mem_singleton_iff.1 hy)
      exact hw u hu
    · intro hy
      exact absurd hy (Set.notMem_empty y)
  rw [hempty, measureReal_empty]

/-- **Paper, Theorem 6.2(iii), first claim, for Algorithm 2 as written**: if
`(1 - ε) C(q) ≤ h(q)` at every state, `ε < 1`, the expected number of membership queries made
by one literal attempt (the counter `cnt` of the truncated run with fresh coins) is at most
`|T| / (1 - ε)`. -/
theorem lit_expected_queries_le (hn : ∀ q, A.level q ≤ n) (W : ValidW A) {ε : ℝ}
    (hε1 : ε < 1) (hW : ∀ q, (1 - ε) * (A.C I q : ℝ) ≤ W.h q) (qF : Q) (M : ℕ)
    (hp : A.LevelOrdered pairs) :
    ∫ s, (s.cnt : ℝ) ∂(litLaw I W (Fintype.card A.Trans * M) qF pairs)
      ≤ (Fintype.card A.Trans : ℝ) / (1 - ε) := by
  rw [litLaw_eq_map_litRun W _ qF hp.nodup,
    integral_map (measurable_of_finite _).aemeasurable
      (Measurable.of_discrete).aestronglyMeasurable]
  have h : ∀ ω : A.Tape n,
      ((A.litRun I (Fintype.card A.Trans * M) qF ω pairs).cnt : ℝ)
        = (A.attemptCost I n M ω : ℝ) := fun ω => by
    rw [litRun_cnt_eq_attemptCost hn hp M qF ω]
  simp_rw [h]
  exact integral_attemptCost_le hn W hε1 hW M

/-- **Paper, Theorem 6.2(iii), second claim, for Algorithm 2 as written**: one literal attempt
never makes more than `|T| · M` membership queries (almost surely under the law of the fresh
coins; `litRun_cnt_le` is the statement for every tape). -/
theorem lit_queries_le_ae (W : ValidW A) (qF : Q) (M : ℕ) (hp : A.LevelOrdered pairs) :
    ∀ᵐ s ∂(litLaw I W (Fintype.card A.Trans * M) qF pairs),
      s.cnt ≤ Fintype.card A.Trans * M := by
  rw [litLaw_eq_map_litRun W _ qF hp.nodup,
    ae_map_iff (measurable_of_finite _).aemeasurable MeasurableSet.of_discrete]
  exact ae_of_all _ fun ω => litRun_cnt_le _ qF ω pairs

/-- **Paper, proof of Theorem 6.2(iii), the display** (`E W = ∑_{e ∈ T} C(src e) / h(src e)`):
for valid weights, the expected number of membership queries of a complete run of the
generation is the sum over the transitions of `C(src e) / h(src e)`.  No accuracy
assumption. -/
theorem integral_genQueries_eq (hn : ∀ q, A.level q ≤ n) (W : ValidW A) :
    ∫ ω, (A.genQueries I ω n : ℝ) ∂(A.tapeMeasure W.h W.pos W.mono n)
      = ∑ τ : A.Trans, (A.C I τ.src : ℝ) / W.h τ.src := by
  have h1 : ∫ ω, (A.genQueries I ω n : ℝ) ∂(A.tapeMeasure W.h W.pos W.mono n)
      = ∫ ξ, A.queries I W.h W.pos W.mono ξ ∂(A.canonTree I W.h W.pos W.mono).coins := by
    rw [← map_coinsOfTape hn, integral_map (measurable_of_finite _).aemeasurable
      (measurable_of_finite _).aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun ω => genQueries_eq_queries hn ω)
  rw [h1]
  unfold queries
  rw [integral_finsetSum _ fun τ _ => Integrable.of_finite]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [(A.canonTree I W.h W.pos W.mono).integral_count (hq := W.h τ.1.1)
      (fun x hx => by show W.h x.state = W.h τ.1.1; rw [mem_nodesAt.1 hx]), card_nodesAt]
  show (A.C I τ.1.1 : ℝ) * W.h A.init / W.h τ.1.1 = (A.C I τ.1.1 : ℝ) / W.h τ.1.1
  rw [W.init, mul_one]

/-- Under the hypotheses of Theorem 6.2 with accurate weights, the cap is at least `1`. -/
private lemma cap_pos_of_adm (W : ValidW A) (qF : Q) {Bbar : ℝ}
    (hadm : ∀ q, (q = qF ∨ ∃ a q', A.δ q a q') → ∃ Λ L : ℝ,
      (A.canonTree I W.h W.pos W.mono).Spread (A.nodesAt I q) (W.h q) Λ L ∧
        (A.canonTree I W.h W.pos W.mono).bound (A.nodesAt I q) (W.h q) Λ L ≤ Bbar)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) {M : ℕ} (hM : 2 * Bbar * Real.log (4 / η) ≤ M)
    {ε : ℝ} (hacc : Accurate I ε W) : 0 < M := by
  have hC : 0 < A.C I qF := C_pos_of_nonempty (nonempty_of_accurate W.pos hacc qF)
  have hne : (A.nodesAt I qF).Nonempty := by
    rw [← Finset.card_pos, card_nodesAt]
    exact hC
  obtain ⟨ΛF, LF, hF, hBF⟩ := hadm qF (Or.inl rfl)
  have hB : 0 < Bbar := lt_of_lt_of_le (WTree.bound_pos_of_nonempty _ hF hne) hBF
  have hlog : 0 < Real.log (4 / η) := Real.log_pos (by rw [lt_div_iff₀ hη0]; linarith)
  have hpos : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hM
  exact_mod_cast hpos

/-- **Paper, Theorem 6.2 (bias and success probability)**, the whole statement, for Algorithm 2
as written.  Let `W` be valid.  Assume that for `qF` and for the source of every transition
there are admissible `Λ`, `L` (Definition 4.1) with `B = μ + Λ L ≤ B̄`.  Let `0 < η < 1` and
`M ≥ 2 B̄ ln(4/η)`.  Then `a_u ≤ η` for every canonical word `u` of `𝒯(qF)`, where `a_u` is
the conditional probability that a truncation test of the literal run returns `⊥`, given
`u ∈ S(qF)` in the complete run.  If moreover `W` is `ε`-accurate with `0 < ε < 1`:

* (i) the literal attempt succeeds with probability `σ ≥ (1 - η) / ((1 + ε) M)`;
* (ii) its output law `π` conditioned on success satisfies `(1/2) ∑_u |π(u) - 1/C(qF)| ≤ η`;
* (iii) the expected number of membership queries of one literal attempt is at most
  `|T| / (1 - ε)`, and the number of queries is never more than `|T| · M`. -/
theorem paper_thm_6_2 (hn : ∀ q, A.level q ≤ n) (W : ValidW A) (qF : Q) {Bbar : ℝ}
    (hp : A.LevelOrdered pairs)
    (hadm : ∀ q, (q = qF ∨ ∃ a q', A.δ q a q') → ∃ Λ L : ℝ,
      (A.canonTree I W.h W.pos W.mono).Spread (A.nodesAt I q) (W.h q) Λ L ∧
        (A.canonTree I W.h W.pos W.mono).bound (A.nodesAt I q) (W.h q) Λ L ≤ Bbar)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) {M : ℕ} (hM : 2 * Bbar * Real.log (4 / η) ≤ M) :
    (∀ u : CanWord A I qF,
        ((A.tapeMeasure W.h W.pos W.mono n)[|{ω | u ∈ A.algTermSet I qF ω}]).real
          {ω | litTruncated I qF M pairs ω} ≤ η) ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 → Accurate I ε W →
        (1 - η) / ((1 + ε) * M) ≤ (litAttemptLaw I W qF M pairs).real {none}ᶜ ∧
        (1 / 2) * ∑ u : CanWord A I qF,
            |((litAttemptLaw I W qF M pairs)[|{none}ᶜ]).real {some u.word}
              - 1 / (A.C I qF : ℝ)| ≤ η ∧
        ∫ s, (s.cnt : ℝ) ∂(litLaw I W (Fintype.card A.Trans * M) qF pairs)
            ≤ (Fintype.card A.Trans : ℝ) / (1 - ε) ∧
        ∀ᵐ s ∂(litLaw I W (Fintype.card A.Trans * M) qF pairs),
          s.cnt ≤ Fintype.card A.Trans * M := by
  obtain ⟨ha, h⟩ := thm_bias hn W qF hadm hη0 hη1 hM
  refine ⟨fun u => ?_, fun ε hε0 hε1 hacc => ?_⟩
  · rw [← algAbortProb_eq_cond_litTruncated hn W qF M hp u]
    exact ha u
  · obtain ⟨h1, -, h3⟩ := h ε hε0 hε1 hacc
    have hM0 : 0 < M := cap_pos_of_adm W qF hadm hη0 hη1 hM hacc
    refine ⟨?_, ?_, lit_expected_queries_le hn W hε1 (fun q => (hacc q).1) qF M hp,
      lit_queries_le_ae W qF M hp⟩
    · rw [litAttemptLaw_real_compl_none hn W qF hM0 hp]
      exact h1
    · simp_rw [litAttemptLaw_cond_real_some hn W qF hM0 hp]
      exact h3

/-- **Paper, proof of Theorem 6.2(ii), the display**: `π(u) = (1 - a_u) / ∑_v (1 - a_v)`.  In
particular the conditional law depends on the weights only through the numbers `a_u` (the
remark after Lemma 6.1). -/
theorem algCondOut_eq_ratio (hn : ∀ q, A.level q ≤ n) (W : ValidW A) (qF : Q) {M : ℕ}
    (hM0 : 0 < M) (u : CanWord A I qF) :
    algCondOut I n W qF M u
      = (1 - algAbortProb I n W qF M u)
        / ∑ v : CanWord A I qF, (1 - algAbortProb I n W qF M v) := by
  have hMh : (M : ℝ) * W.h qF ≠ 0 :=
    (mul_pos (by exact_mod_cast hM0) (W.pos qF)).ne'
  rw [algCondOut, algSuccessProb_eq_sum I n W qF hM0]
  simp_rw [alg_attempt_eq hn W qF M]
  rw [← Finset.sum_div, div_div_div_cancel_right₀ hMh]

/-- **Paper, proof of Theorem 6.2(ii), the display**: if `a_v ≤ η < 1` for every `v`, then
`π(u) ≥ (1 - η) / N` with `N = C(qF)`. -/
theorem algCondOut_ge (hn : ∀ q, A.level q ≤ n) (W : ValidW A) (qF : Q) {M : ℕ}
    (hM0 : 0 < M) {η : ℝ} (hη1 : η < 1)
    (ha : ∀ v : CanWord A I qF, algAbortProb I n W qF M v ≤ η) (u : CanWord A I qF) :
    (1 - η) / (A.C I qF : ℝ) ≤ algCondOut I n W qF M u := by
  have hN : (0 : ℝ) < (A.C I qF : ℝ) := by
    have : 0 < Fintype.card (CanWord A I qF) := Fintype.card_pos_iff.2 ⟨u⟩
    rw [card_CanWord] at this
    exact_mod_cast this
  have hle : ∑ v : CanWord A I qF, (1 - algAbortProb I n W qF M v) ≤ (A.C I qF : ℝ) := by
    calc ∑ v : CanWord A I qF, (1 - algAbortProb I n W qF M v)
        ≤ ∑ _v : CanWord A I qF, (1 : ℝ) :=
          Finset.sum_le_sum fun v _ => by linarith [algAbortProb_nonneg I n W qF M v]
      _ = (A.C I qF : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, card_CanWord, nsmul_eq_mul, mul_one]
  have hpos : 0 < ∑ v : CanWord A I qF, (1 - algAbortProb I n W qF M v) :=
    Finset.sum_pos (fun v _ => by linarith [ha v]) ⟨u, Finset.mem_univ u⟩
  rw [algCondOut_eq_ratio hn W qF hM0 u, div_le_div_iff₀ hN hpos]
  have h1 : (1 - η) * ∑ v : CanWord A I qF, (1 - algAbortProb I n W qF M v)
      ≤ (1 - η) * (A.C I qF : ℝ) := mul_le_mul_of_nonneg_left hle (by linarith)
  have h2 : (1 - η) * (A.C I qF : ℝ) ≤ (1 - algAbortProb I n W qF M u) * (A.C I qF : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith [ha u]) hN.le
  linarith

end Sec6

end LNFA

/-! ## Lemma A.18 (repetition) and the closing paragraph of Section 6 -/

/-- The total cost of attempts run until the first success is monotone in the cost of one
attempt, and depends on the outputs only through the event "the output is `⊥`". -/
private lemma repeatCost_le_of_le {Ω T T' : Type*} {R : ℕ} {out : Ω → Option T}
    {out' : Ω → Option T'} {cost cost' : Ω → ℝ} (hout : ∀ p, out p = none ↔ out' p = none)
    (hcost : ∀ p, cost p ≤ cost' p) (x : Fin R → Ω) :
    repeatCost out cost x ≤ repeatCost out' cost' x := by
  classical
  unfold repeatCost
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases h : ∀ j, j < k → out (x j) = none
  · have h' : ∀ j, j < k → out' (x j) = none := fun j hj => (hout _).1 (h j hj)
    rw [ite_eq_left h, ite_eq_left h']
    exact hcost _
  · have h' : ¬ ∀ j, j < k → out' (x j) = none := fun h' => h fun j hj => (hout _).2 (h' j hj)
    rw [ite_eq_right h, ite_eq_right h']

namespace LNFA

section Repetition

variable {α Q : Type*} [Finite α] [Finite Q] {A : LNFA α Q} {I : Indep α} {n : ℕ}
  {pairs : List (A.Trans × WordsLE α n)}

/-- **Paper, Lemma A.18** ("run independent attempts ..., at most `r` times").  The
probability space of `r` independent attempts of Algorithm 2 as written: for each attempt, the
final state of the truncated generation with fresh coins and an independent uniform index. -/
def litRepeatSpace (I : Indep α) (W : ValidW A) (qF : Q) (M : ℕ)
    (pairs : List (A.Trans × WordsLE α n)) (r : ℕ) : Measure (Fin r → LitState α Q × Fin M) :=
  Measure.pi fun _ : Fin r =>
    (litLaw I W (Fintype.card A.Trans * M) qF pairs).prod (uniformFin M)

/-- **Paper, Lemma A.18** ("until one succeeds ..., and return `⊥` if none does").  The output
of the repetition: the output of the first successful attempt, `⊥` if all `r` attempts fail. -/
def litRepeatOut (qF : Q) (M : ℕ) {r : ℕ} (x : Fin r → LitState α Q × Fin M) :
    Option (List α) :=
  firstSome fun k => litOut qF M (x k).1 (x k).2

/-- **Paper, Lemma A.18** ("the total number of membership queries").  The attempts are run in
order until the first success; an attempt that is run pays the number `cnt` of membership
queries that its truncated generation asked. -/
def litRepeatQueries (qF : Q) (M : ℕ) {r : ℕ} (x : Fin r → LitState α Q × Fin M) : ℝ :=
  repeatCost (fun p : LitState α Q × Fin M => litOut qF M p.1 p.2) (fun p => (p.1.cnt : ℝ)) x

/-- Reading canonical words as words does not change the probability of an output. -/
private lemma optWord_real_some {qF : Q} (μ : Measure (Option (CanWord A I qF)))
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

/-- Reading canonical words as words does not change the probability of `⊥`. -/
private lemma optWord_real_none {qF : Q} (μ : Measure (Option (CanWord A I qF))) :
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

/-- **Paper, Lemma A.18, the law `Π`**: the output law of the repetition of the literal attempt
is `algSampleLaw`, the canonical words being read as words. -/
theorem litRepeat_map_out (hn : ∀ q, A.level q ≤ n) (W : ValidW A) (qF : Q) {M : ℕ}
    (hM0 : 0 < M) (hp : A.LevelOrdered pairs) (r : ℕ) :
    (litRepeatSpace I W qF M pairs r).map (litRepeatOut qF M)
      = (algSampleLaw I n W qF M r).map (Option.map CanWord.word) := by
  have hne : Nonempty (Fin M) := ⟨⟨0, hM0⟩⟩
  have hlit : IsProbabilityMeasure (litLaw I W (Fintype.card A.Trans * M) qF pairs) := by
    unfold litLaw
    infer_instance
  have hgm : Measurable (fun p : LitState α Q × Fin M => litOut qF M p.1 p.2) :=
    measurable_from_prod_countable_left fun _ => Measurable.of_discrete
  have hpim : Measurable (fun (x : Fin r → LitState α Q × Fin M) (i : Fin r) =>
      litOut qF M (x i).1 (x i).2) :=
    Measurable.of_eval fun k => hgm.comp (measurable_pi_apply k)
  rw [← litSample_eq hn W qF hM0 hp r]
  unfold litRepeatSpace litAttemptLaw
  rw [← Measure.pi_map_pi (μ := fun _ : Fin r =>
      (litLaw I W (Fintype.card A.Trans * M) qF pairs).prod (uniformFin M))
      (f := fun _ => fun p : LitState α Q × Fin M => litOut qF M p.1 p.2)
      (fun _ => hgm.aemeasurable),
    Measure.map_map Measurable.of_discrete hpim]
  rfl

/-- **Paper, proof of Lemma A.18**: `Π(⊥) = (1 - σ)^r`. -/
theorem litRepeat_real_none (hn : ∀ q, A.level q ≤ n) (W : ValidW A) (qF : Q) {M : ℕ}
    (hM0 : 0 < M) (hp : A.LevelOrdered pairs) (r : ℕ) :
    ((litRepeatSpace I W qF M pairs r).map (litRepeatOut qF M)).real {none}
      = (1 - (litAttemptLaw I W qF M pairs).real {none}ᶜ) ^ r := by
  have := algAttemptLaw_prob I n W qF hM0
  rw [litRepeat_map_out hn W qF hM0 hp r, optWord_real_none, algSampleLaw_real,
    litAttemptLaw_real_compl_none hn W qF hM0 hp, algSuccessProb, sub_sub_cancel]
  exact repeat_none (algAttemptLaw I n W qF M) r

/-- **Paper, proof of Lemma A.18, and the closing paragraph of Section 6**:
`Π(t) = π(t) (1 - (1 - σ)^r)`, so the conditional law of the output of the repetition, given
that some attempt succeeds, is `π`. -/
theorem litRepeat_real_some (hn : ∀ q, A.level q ≤ n) (W : ValidW A) (qF : Q) {M : ℕ}
    (hM0 : 0 < M) (hp : A.LevelOrdered pairs)
    (hσ : 0 < (litAttemptLaw I W qF M pairs).real {none}ᶜ) (r : ℕ) (u : CanWord A I qF) :
    ((litRepeatSpace I W qF M pairs r).map (litRepeatOut qF M)).real {some u.word}
      = ((litAttemptLaw I W qF M pairs)[|{none}ᶜ]).real {some u.word}
        * (1 - (1 - (litAttemptLaw I W qF M pairs).real {none}ᶜ) ^ r) := by
  have := algAttemptLaw_prob I n W qF hM0
  rw [litAttemptLaw_real_compl_none hn W qF hM0 hp] at hσ
  have hf : (algAttemptLaw I n W qF M).real {none} < 1 := by
    unfold algSuccessProb at hσ
    linarith
  rw [litRepeat_map_out hn W qF hM0 hp r, optWord_real_some, algSampleLaw_real,
    litAttemptLaw_cond_real_some hn W qF hM0 hp u,
    litAttemptLaw_real_compl_none hn W qF hM0 hp, algCondOut, algSuccessProb, sub_sub_cancel]
  refine (repeat_some_geom (algAttemptLaw I n W qF M) r u hf).trans ?_
  ring

/-- **Paper, Lemma A.18**: a word that is not the canonical word of a trace of `𝒯(qF)` is never
the output of the repetition, so the sum over the canonical words in the lemma is the sum over
all outputs. -/
theorem litRepeat_real_some_eq_zero (hn : ∀ q, A.level q ≤ n) (W : ValidW A) (qF : Q)
    {M : ℕ} (hM0 : 0 < M) (hp : A.LevelOrdered pairs) (r : ℕ) {w : List α}
    (hw : ∀ u : CanWord A I qF, u.word ≠ w) :
    ((litRepeatSpace I W qF M pairs r).map (litRepeatOut qF M)).real {some w} = 0 := by
  rw [litRepeat_map_out hn W qF hM0 hp r,
    map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete]
  have hempty : Option.map (CanWord.word (A := A) (I := I) (qF := qF)) ⁻¹' {some w} = ∅ := by
    ext y
    constructor
    · intro hy
      obtain ⟨u, -, hu⟩ := Option.map_eq_some_iff.1 (Set.mem_singleton_iff.1 hy)
      exact hw u hu
    · intro hy
      exact absurd hy (Set.notMem_empty y)
  rw [hempty, measureReal_empty]

/-- **Paper, Lemma A.18, second claim, for Algorithm 2 as written.**  Let `W` be valid with
`(1 - ε) C(q) ≤ h(q)` at every state, `ε < 1`, and let the success probability `σ` of one
attempt be positive.  Then the expected total number of membership queries of the repetition
is at most `|T| / ((1 - ε) σ)`, for every `r`. -/
theorem litRepeat_expected_queries_le (hn : ∀ q, A.level q ≤ n) (W : ValidW A) {ε : ℝ}
    (hε1 : ε < 1) (hW : ∀ q, (1 - ε) * (A.C I q : ℝ) ≤ W.h q) (qF : Q) {M : ℕ} (hM0 : 0 < M)
    (hp : A.LevelOrdered pairs) (hσ : 0 < (litAttemptLaw I W qF M pairs).real {none}ᶜ)
    (r : ℕ) :
    ∫ x, litRepeatQueries qF M x ∂(litRepeatSpace I W qF M pairs r)
      ≤ (Fintype.card A.Trans : ℝ)
        / ((1 - ε) * (litAttemptLaw I W qF M pairs).real {none}ᶜ) := by
  classical
  have hne : Nonempty (Fin M) := ⟨⟨0, hM0⟩⟩
  have hlit : IsProbabilityMeasure (litLaw I W (Fintype.card A.Trans * M) qF pairs) := by
    unfold litLaw
    infer_instance
  have hprob := sampleSpace_prob n W hM0 r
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
  set F : (Fin r → Option (List α) × ℕ) → ℝ :=
    fun y => repeatCost (fun z : Option (List α) × ℕ => z.1) (fun z => (z.2 : ℝ)) y with hF
  have hFm : Measurable F := Measurable.of_discrete
  have hpim : Measurable (fun (x : Fin r → LitState α Q × Fin M) (i : Fin r) => g (x i)) :=
    Measurable.of_eval fun k => hgm.comp (measurable_pi_apply k)
  have hpim' : Measurable (fun (x : Fin r → A.Tape n × Fin M) (i : Fin r) => g' (x i)) :=
    Measurable.of_eval fun k => hg'm.comp (measurable_pi_apply k)
  have h1 : ∫ x, litRepeatQueries qF M x ∂(litRepeatSpace I W qF M pairs r)
      = ∫ y, F y ∂((litRepeatSpace I W qF M pairs r).map fun x i => g (x i)) := by
    rw [integral_map hpim.aemeasurable hFm.aestronglyMeasurable]
    rfl
  have h2 : ∫ y, F y ∂((sampleSpace n W M r).map fun x i => g' (x i))
      = ∫ x, repeatCost
          (fun p : A.Tape n × Fin M => Option.map CanWord.word
            (attemptOut (A.algTermSet I qF) (A.algOk I n qF M) p.1 p.2 :
              Option (CanWord A I qF)))
          (fun p => (A.attemptCost I n M p.1 : ℝ)) x ∂(sampleSpace n W M r) := by
    rw [integral_map hpim'.aemeasurable hFm.aestronglyMeasurable]
    rfl
  have hmaps : (litRepeatSpace I W qF M pairs r).map (fun x i => g (x i))
      = (sampleSpace n W M r).map fun x i => g' (x i) := by
    unfold litRepeatSpace sampleSpace
    rw [Measure.pi_map_pi (μ := fun _ : Fin r =>
        (litLaw I W (Fintype.card A.Trans * M) qF pairs).prod (uniformFin M))
        (f := fun _ => g) (fun _ => hgm.aemeasurable),
      Measure.pi_map_pi (μ := fun _ : Fin r =>
        (A.tapeMeasure W.h W.pos W.mono n).prod (uniformFin M))
        (f := fun _ => g') (fun _ => hg'm.aemeasurable), hjoint]
  rw [litAttemptLaw_real_compl_none hn W qF hM0 hp,
    algSuccessProb_eq_compl I n W qF hM0] at hσ ⊢
  rw [h1, hmaps, h2]
  refine le_trans (integral_mono Integrable.of_finite Integrable.of_finite fun x => ?_)
    (alg_expected_queries_le hn W hε1 hW qF hM0 hσ r)
  exact repeatCost_le_of_le (fun p => Option.map_eq_none_iff)
    (fun p => by exact_mod_cast attemptCost_le_genQueries I n M p.1) x

/-- **Paper, Lemma A.18 (repetition)**, and the closing paragraph of Section 6, for Algorithm 2
as written.  Under the hypotheses of Theorem 6.2 with `ε`-accurate weights, run independent
attempts until one succeeds, at most `r` times, and return `⊥` if none does.  With `σ` the
success probability of one attempt and `N = C(qF)`, the output law `Π` satisfies
`(1/2) (Π(⊥) + ∑_t |Π(t) - 1/N|) ≤ η + (1 - σ)^r ≤ η + e^{-rσ}`, and the expected total number
of membership queries is at most `|T| / ((1 - ε) σ)`. -/
theorem paper_lemma_A18 (hn : ∀ q, A.level q ≤ n) (W : ValidW A) (qF : Q) {Bbar : ℝ}
    (hp : A.LevelOrdered pairs)
    (hadm : ∀ q, (q = qF ∨ ∃ a q', A.δ q a q') → ∃ Λ L : ℝ,
      (A.canonTree I W.h W.pos W.mono).Spread (A.nodesAt I q) (W.h q) Λ L ∧
        (A.canonTree I W.h W.pos W.mono).bound (A.nodesAt I q) (W.h q) Λ L ≤ Bbar)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) {M : ℕ} (hM : 2 * Bbar * Real.log (4 / η) ≤ M)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hacc : Accurate I ε W) (r : ℕ) :
    (1 / 2) * (((litRepeatSpace I W qF M pairs r).map (litRepeatOut qF M)).real {none}
        + ∑ u : CanWord A I qF,
            |((litRepeatSpace I W qF M pairs r).map (litRepeatOut qF M)).real {some u.word}
              - 1 / (A.C I qF : ℝ)|)
        ≤ η + (1 - (litAttemptLaw I W qF M pairs).real {none}ᶜ) ^ r ∧
      η + (1 - (litAttemptLaw I W qF M pairs).real {none}ᶜ) ^ r
        ≤ η + Real.exp (-(r * (litAttemptLaw I W qF M pairs).real {none}ᶜ)) ∧
      ∫ x, litRepeatQueries qF M x ∂(litRepeatSpace I W qF M pairs r)
        ≤ (Fintype.card A.Trans : ℝ)
          / ((1 - ε) * (litAttemptLaw I W qF M pairs).real {none}ᶜ) := by
  have hM0 : 0 < M := cap_pos_of_adm W qF hadm hη0 hη1 hM hacc
  have ha : ∀ u : CanWord A I qF, algAbortProb I n W qF M u ≤ η :=
    alg_abortProb_le hn W qF hadm hη0 hM
  have hσ : 0 < (litAttemptLaw I W qF M pairs).real {none}ᶜ := by
    rw [litAttemptLaw_real_compl_none hn W qF hM0 hp]
    have hpos : 0 < (1 - η) / ((1 + ε) * M) := by
      have h1 : 0 < 1 - η := by linarith
      have h2 : (0 : ℝ) < M := by exact_mod_cast hM0
      positivity
    exact hpos.trans_le (alg_success_ge hn W hε0.le qF (hacc qF).2 hM0 hη1 ha)
  obtain ⟨h1, h2⟩ := alg_repeat_tv_le hn W qF hM0 hη0.le hη1 ha r
  refine ⟨?_, ?_, litRepeat_expected_queries_le hn W hε1 (fun q => (hacc q).1) qF hM0 hp hσ r⟩
  · rw [litRepeat_map_out hn W qF hM0 hp r, optWord_real_none,
      litAttemptLaw_real_compl_none hn W qF hM0 hp]
    simp_rw [optWord_real_some]
    exact h1
  · rw [litAttemptLaw_real_compl_none hn W qF hM0 hp]
    exact h2

end Repetition

end LNFA

/-! ## Appendix A.17: Corollary A.17 in conditional form -/

namespace WTree

variable {N : Type*} [Fintype N] (T : WTree N)

/-- A conditional expectation under the coin measure is the integral over the event divided by
the probability of the event. -/
private lemma condInt_eq_div (G : Set (N → Bool)) (f : (N → Bool) → ℝ) :
    ∫ ω, f ω ∂(T.coins[|G]) = (∫ ω in G, f ω ∂T.coins) / T.coins.real G := by
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def,
    smul_eq_mul, inv_mul_eq_div]

/-- A conditional probability under the coin measure is the probability of the intersection
divided by the probability of the event. -/
private lemma condReal_eq_div (G A : Set (N → Bool)) :
    (T.coins[|G]).real A = T.coins.real (G ∩ A) / T.coins.real G := by
  rw [measureReal_def, cond_apply MeasurableSet.of_discrete, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, inv_mul_eq_div]

/-- A lower bound in product form gives a lower bound for the conditional expectation. -/
private lemma le_condInt {G : Set (N → Bool)} (hG : 0 < T.coins.real G) {f : (N → Bool) → ℝ}
    {c : ℝ} (h : c * T.coins.real G ≤ ∫ ω in G, f ω ∂T.coins) :
    c ≤ ∫ ω, f ω ∂(T.coins[|G]) := by
  rw [condInt_eq_div, le_div_iff₀ hG]
  exact h

/-- **Paper, Corollary A.17, Appendix A.18** (`E = E[X | τ ∈ R]`): the number `meanGiven S τ`
of the tightness files is the conditional expectation of `X = |S ∩ R|` given `τ ∈ R`, for
Mathlib's conditional measure. -/
theorem meanGiven_eq_integral_cond (S : Finset N) (τ : N) :
    T.meanGiven S τ = ∫ ω, (T.count S ω : ℝ) ∂(T.coins[|{ω | T.Retained ω τ}]) := by
  rw [condInt_eq_div, meanGiven]

/-- **Paper, Corollary A.17 (conditional truncation at small caps)**, and the Paley–Zygmund
sentence of Section 5.1.  For every weighted tree, every target set `S` with admissible `Λ`,
`L`, and every node `τ`: with `E = E[X | τ ∈ R]` and `B = μ + Λ L`,
`Pr[X > E/2 | τ ∈ R] ≥ E² / (8 B²)`.  The setting of Proposition A.15 is the instance
`T = Tight.tree ω n` with `Tight.Remark.tree_spread_exact`. -/
theorem paper_cor_A17 {S : Finset N} {hq Λ L : ℝ} (h : T.Spread S hq Λ L) (τ : N) :
    (∫ ω, (T.count S ω : ℝ) ∂(T.coins[|{ω | T.Retained ω τ}])) ^ 2
        / (8 * T.bound S hq Λ L ^ 2)
      ≤ (T.coins[|{ω | T.Retained ω τ}]).real
          {ω | (∫ ω, (T.count S ω : ℝ) ∂(T.coins[|{ω | T.Retained ω τ}])) / 2
            < (T.count S ω : ℝ)} := by
  rw [← T.meanGiven_eq_integral_cond S τ, condReal_eq_div,
    le_div_iff₀ (T.coins_real_retained_pos τ)]
  exact T.cap_lower_bound h τ

/-- **Paper, proof of Proposition A.16** (`X = Z_n`): on a complete binary tree with retention
probability `1/2`, the moments of the size of generation `n` are the coefficients of the
moment series `Binary.A n`: `E[X^k] = k! [s^k] A_n`. -/
theorem binary_moment_uncond {n : ℕ} (hT : T.IsBinary n) (k : ℕ) :
    ∫ ω, (T.count (T.level n) ω : ℝ) ^ k ∂T.coins
      = (k.factorial : ℝ) * PowerSeries.coeff k (Binary.A n) := by
  have hΦ : T.Φ (T.level n) T.root = Binary.A n :=
    Φ_level hT n T.root (by rw [hT.depth_root, zero_add])
  rw [← hΦ, Φ, coeff_ms, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k))]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  show (T.count (T.level n) ω : ℝ) ^ k = 1 * (T.sub (T.level n) T.root ω : ℝ) ^ k
  rw [one_mul, T.count_eq_sub_root]

/-- **Paper, proof of Proposition A.16** ("the leaves are symmetric, so
`E[X^k 1[τ ∈ R]] = E[X^{k+1}] / 2^n`"), for every complete binary tree with retention
probability `1/2` and every node `τ` of depth `n`. -/
theorem binary_moment_symm {n : ℕ} (hT : T.IsBinary n) {τ : N} (hτ : T.depth τ = n) (k : ℕ) :
    ∫ ω in {ω | T.Retained ω τ}, (T.count (T.level n) ω : ℝ) ^ k ∂T.coins
      = (∫ ω, (T.count (T.level n) ω : ℝ) ^ (k + 1) ∂T.coins) / 2 ^ n := by
  rw [binary_moment_eq hT hτ, binary_moment_uncond T hT (k + 1), coins_retained_level hT hτ,
    one_div, inv_pow, div_eq_mul_inv]

end WTree

/-! ## Section 5.1 and Appendices A.15, A.16, A.18: the tightness family -/

namespace Tight

/-- **Paper, proof of Proposition A.15, last sentence**: the ratio of the two binomial
coefficients is `(ω-1)! / (2ω-1)! · (n+ω)(n+ω+1) ⋯ (n+2ω-1)`. -/
theorem choose_ratio_eq_prod (ω n : ℕ) (hω : 0 < ω) :
    ((n + 2 * ω - 1).choose (2 * ω - 1) : ℝ) / ((n + ω - 1).choose (ω - 1) : ℝ)
      = ((ω - 1).factorial : ℝ) / ((2 * ω - 1).factorial : ℝ)
        * ∏ i ∈ Finset.range ω, ((n : ℝ) + ω + i) := by
  obtain ⟨d, rfl⟩ : ∃ d, ω = d + 1 := ⟨ω - 1, by omega⟩
  rw [show n + 2 * (d + 1) - 1 = n + (2 * d + 1) by omega,
    show 2 * (d + 1) - 1 = 2 * d + 1 by omega, show n + (d + 1) - 1 = n + d by omega,
    Nat.add_sub_cancel]
  have h1 : (n + (2 * d + 1)).choose (2 * d + 1) * n.factorial * (2 * d + 1).factorial
      = (n + (2 * d + 1)).factorial := Nat.add_choose_mul_factorial_mul_factorial n (2 * d + 1)
  have h2 : (n + d).choose d * n.factorial * d.factorial = (n + d).factorial :=
    Nat.add_choose_mul_factorial_mul_factorial n d
  have h3 : (n + d).factorial * (n + d + 1).ascFactorial (d + 1)
      = (n + (2 * d + 1)).factorial := by
    rw [Nat.factorial_mul_ascFactorial]
    congr 1
    omega
  have hP : ∏ i ∈ Finset.range (d + 1), ((n : ℝ) + ((d + 1 : ℕ) : ℝ) + (i : ℝ))
      = ((n + d + 1).ascFactorial (d + 1) : ℝ) := by
    rw [Nat.ascFactorial_eq_prod_range, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    push_cast
    ring
  have keyN : (n + (2 * d + 1)).choose (2 * d + 1) * n.factorial * (2 * d + 1).factorial
      = (n + d).choose d * n.factorial * d.factorial * (n + d + 1).ascFactorial (d + 1) := by
    rw [h1, ← h3, ← h2]
  have key : ((n + (2 * d + 1)).choose (2 * d + 1) : ℝ) * (n.factorial : ℝ)
        * ((2 * d + 1).factorial : ℝ)
      = ((n + d).choose d : ℝ) * (n.factorial : ℝ) * (d.factorial : ℝ)
        * ((n + d + 1).ascFactorial (d + 1) : ℝ) := by
    exact_mod_cast keyN
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have hd : ((2 * d + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hC2 : ((n + d).choose d : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_left d n)).ne'
  have key' : ((n + (2 * d + 1)).choose (2 * d + 1) : ℝ) * ((2 * d + 1).factorial : ℝ)
      = (d.factorial : ℝ) * ((n + d + 1).ascFactorial (d + 1) : ℝ) * ((n + d).choose d : ℝ) :=
    mul_right_cancel₀ hn (by linear_combination key)
  rw [hP, div_eq_iff hC2, div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hd]
  exact key'

/-- **Paper, proof of Proposition A.15** (`D_j = D(τ_j) = 2^{n-j} C(n-j+ω-1, ω-1)`): the node
at level `j = |v|` whose trace is the word `v` written with letters of the last index has
exactly `C(q_{n-j}) = 2^{n-j} C(n-j+ω-1, ω-1)` descendants at the last state. -/
theorem desc_pnode_eq (ω n : ℕ) [NeZero ω] (v : List Bool) (hv : v.length ≤ n) :
    (tree ω n).desc ((aut ω n).nodesAt (ind ω) (Fin.last n)) (pnode v hv)
      = 2 ^ (n - v.length) * (n - v.length + ω - 1).choose (ω - 1) := by
  have h1 := Remark.desc_le_cnt (pnode (ω := ω) v hv)
  rw [pnode_state_val] at h1
  exact le_antisymm h1 (cnt_le_desc_pnode v hv)

/-- **Paper, Proposition A.15**, with the conditional expectation.  Let `ω ≥ 1`, let
`tree ω n` be the canonical tree of the automaton `aut ω n` (alphabet `{a_g, b_g : g < ω}`,
letters independent exactly when their indices differ, one state per level, all transitions,
letters of smaller index first) with the exact weights `h = C`, and let `τ` be a node of
`N_{q_n}` whose trace uses only letters of the last index.  Then
`E[|S(q_n)| | τ ∈ R] ≥ (1/2) C(n+2ω-1, 2ω-1) / C(n+ω-1, ω-1) ≥ (ω-1)! / (2 (2ω-1)!) · n^ω`. -/
theorem paper_prop_A15 (ω n : ℕ) [NeZero ω] (τ : (aut ω n).Node (ind ω))
    (hτs : τ.state = Fin.last n) (u : List Bool)
    (hτ : τ.trace = Trace.mk (ind ω) (u.map fun b => (top ω, b))) :
    (1 / 2 : ℝ) * (((n + 2 * ω - 1).choose (2 * ω - 1) : ℝ) / ((n + ω - 1).choose (ω - 1) : ℝ))
        ≤ ∫ c, ((tree ω n).count ((aut ω n).nodesAt (ind ω) (Fin.last n)) c : ℝ)
            ∂((tree ω n).coins[|{c | (tree ω n).Retained c τ}]) ∧
      ((ω - 1).factorial : ℝ) / (2 * ((2 * ω - 1).factorial : ℝ)) * (n : ℝ) ^ ω
        ≤ (1 / 2 : ℝ)
          * (((n + 2 * ω - 1).choose (2 * ω - 1) : ℝ) / ((n + ω - 1).choose (ω - 1) : ℝ)) := by
  constructor
  · exact WTree.le_condInt (tree ω n) ((tree ω n).coins_real_retained_pos τ)
      (prop_tight ω n (hC_pos ω n) (fun h => hC_mono h) τ hτs u hτ)
  · have h := choose_ratio_ge ω n (NeZero.pos ω)
    have hb : ((2 * ω - 1).factorial : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.factorial_pos _).ne'
    have e : ((ω - 1).factorial : ℝ) / (2 * ((2 * ω - 1).factorial : ℝ)) * (n : ℝ) ^ ω
        = ((ω - 1).factorial : ℝ) / ((2 * ω - 1).factorial : ℝ) * (n : ℝ) ^ ω / 2 := by
      field_simp
    rw [e]
    linarith

/-- **Paper, Proposition A.16 (binary tree)**, with the conditional expectation.  For the
two-letter automaton `aut 1 n` (two dependent letters, one state per level, all transitions)
with exact weights, a node `τ` at the last state and every `k` (the paper states
`1 ≤ k ≤ n`), with `X = |S(q_n)|`:
`(k+1)! n(n-1)⋯(n-k+1) / 4^k ≤ E[X^k | τ ∈ R] ≤ (k+1)! ((n+2)/4)^k`, and
`Pr[S(q_n) ≠ ∅] ≤ 4/(n+4)`.  Here `n.descFactorial k = n(n-1)⋯(n-k+1)`. -/
theorem paper_prop_A16 (n : ℕ) (τ : (aut 1 n).Node (ind 1))
    (hτ : τ ∈ (aut 1 n).nodesAt (ind 1) (Fin.last n)) (k : ℕ) :
    ((k + 1).factorial : ℝ) * ((n.descFactorial k : ℝ) / 4 ^ k)
        ≤ ∫ c, ((tree 1 n).count ((aut 1 n).nodesAt (ind 1) (Fin.last n)) c : ℝ) ^ k
            ∂((tree 1 n).coins[|{c | (tree 1 n).Retained c τ}]) ∧
      ∫ c, ((tree 1 n).count ((aut 1 n).nodesAt (ind 1) (Fin.last n)) c : ℝ) ^ k
            ∂((tree 1 n).coins[|{c | (tree 1 n).Retained c τ}])
        ≤ ((k + 1).factorial : ℝ) * (((n : ℝ) + 2) / 4) ^ k ∧
      (tree 1 n).coins.real
          {c | (tree 1 n).count ((aut 1 n).nodesAt (ind 1) (Fin.last n)) c ≠ 0}
        ≤ 4 / ((n : ℝ) + 4) :=
  ⟨WTree.le_condInt (tree 1 n) ((tree 1 n).coins_real_retained_pos τ)
      (prop_binary_lower τ hτ k),
    WTree.cond_integral_le (tree 1 n) ((tree 1 n).coins_real_retained_pos τ)
      (prop_binary_upper τ k),
    prop_binary_survival⟩

/-- **Paper, proof of Proposition A.16** ("`E[X^k | τ ∈ R] = E Z_n^{k+1}`"): on the binary
tree, for a node `τ` at the last state, the conditional `k`-th moment of `X = |S(q_n)|` given
`τ ∈ R` is the unconditional `(k+1)`-st moment of `X`. -/
theorem paper_prop_A16_symm (n : ℕ) (τ : (aut 1 n).Node (ind 1))
    (hτ : τ ∈ (aut 1 n).nodesAt (ind 1) (Fin.last n)) (k : ℕ) :
    ∫ c, ((tree 1 n).count ((aut 1 n).nodesAt (ind 1) (Fin.last n)) c : ℝ) ^ k
        ∂((tree 1 n).coins[|{c | (tree 1 n).Retained c τ}])
      = ∫ c, ((tree 1 n).count ((aut 1 n).nodesAt (ind 1) (Fin.last n)) c : ℝ) ^ (k + 1)
          ∂(tree 1 n).coins := by
  have hd : (tree 1 n).depth τ = n := (mem_nodesAt_last_iff τ).1 hτ
  have h2 : ((2 : ℝ) ^ n) ≠ 0 := pow_ne_zero n two_ne_zero
  rw [WTree.condInt_eq_div, ← level_eq,
    WTree.binary_moment_symm (tree 1 n) (tree_isBinary n) hd k,
    WTree.coins_retained_level (tree_isBinary n) hd, one_div, inv_pow, div_div,
    mul_inv_cancel₀ h2, div_one]

/-- **Paper, Section 5.1** ("the conditional mean is `1 + n/2`"): on the binary tree, for a
node `τ` at the last state, `E[|S(q_n)| | τ ∈ R] = 1 + n/2`.  That this number is `B*` and the
constant `B` with `Λ = 1`, `L = n/2` is `prop_binary_bstar`, `prop_binary_bstar_eq_bound`. -/
theorem paper_binary_cond_mean (n : ℕ) (τ : (aut 1 n).Node (ind 1))
    (hτ : τ ∈ (aut 1 n).nodesAt (ind 1) (Fin.last n)) :
    ∫ c, ((tree 1 n).count ((aut 1 n).nodesAt (ind 1) (Fin.last n)) c : ℝ)
        ∂((tree 1 n).coins[|{c | (tree 1 n).Retained c τ}]) = 1 + (n : ℝ) / 2 := by
  rw [WTree.condInt_eq_div, prop_binary_cond_mean τ hτ, mul_div_assoc,
    div_self ((tree 1 n).coins_real_retained_pos τ).ne', mul_one]

/-- **Paper, Section 5.1** ("Proposition A.16 matches the upper and lower conditional moments
up to a `1 + O(k²/n)` factor for `k² ≤ n`"), with the conditional expectation and the explicit
factor `1 + 9k²/n`, for `1 ≤ k` and `k² ≤ n`: the upper bound of Proposition A.16 is at most
`1 + 9k²/n` times the lower bound, the conditional moment is at most `1 + 9k²/n` times the
lower bound, and the upper bound is at most `1 + 9k²/n` times the conditional moment. -/
theorem paper_binary_moment_factor (n : ℕ) (τ : (aut 1 n).Node (ind 1))
    (hτ : τ ∈ (aut 1 n).nodesAt (ind 1) (Fin.last n)) {k : ℕ} (hk : 1 ≤ k) (hkn : k ^ 2 ≤ n) :
    ((k + 1).factorial : ℝ) * (((n : ℝ) + 2) / 4) ^ k
        ≤ (1 + 9 * (k : ℝ) ^ 2 / n)
          * (((k + 1).factorial : ℝ) * ((n.descFactorial k : ℝ) / 4 ^ k)) ∧
      ∫ c, ((tree 1 n).count ((aut 1 n).nodesAt (ind 1) (Fin.last n)) c : ℝ) ^ k
            ∂((tree 1 n).coins[|{c | (tree 1 n).Retained c τ}])
        ≤ (1 + 9 * (k : ℝ) ^ 2 / n)
          * (((k + 1).factorial : ℝ) * ((n.descFactorial k : ℝ) / 4 ^ k)) ∧
      ((k + 1).factorial : ℝ) * (((n : ℝ) + 2) / 4) ^ k
        ≤ (1 + 9 * (k : ℝ) ^ 2 / n)
          * ∫ c, ((tree 1 n).count ((aut 1 n).nodesAt (ind 1) (Fin.last n)) c : ℝ) ^ k
            ∂((tree 1 n).coins[|{c | (tree 1 n).Retained c τ}]) := by
  have hP := (tree 1 n).coins_real_retained_pos τ
  refine ⟨BinaryAsymptotic.sides_le hk hkn, ?_, ?_⟩
  · exact WTree.cond_integral_le (tree 1 n) hP
      ((BinaryAsymptotic.moment_le_lower τ hk hkn).trans (le_of_eq (by ring)))
  · rw [WTree.condInt_eq_div, ← mul_div_assoc, le_div_iff₀ hP]
    exact BinaryAsymptotic.upper_le_moment τ hτ hk hkn

/-- **Paper, Section 5.1** ("any rule that outputs an element of `S(q_n)` succeeds with
probability at most `4/(n+4)`"), for Algorithm 2 as written: on the binary tree with exact
weights, the literal attempt succeeds with probability at most `4/(n+4)`, for every cap
`M ≥ 1`.  The statement for every rule is `binary_alg_rule_success_le`. -/
theorem paper_binary_lit_success_le (n : ℕ) {M : ℕ} (hM0 : 0 < M)
    {pairs : List ((aut 1 n).Trans × WordsLE (Sig 1) n)}
    (hp : (aut 1 n).LevelOrdered pairs) :
    (LNFA.litAttemptLaw (ind 1) (exactW 1 n) (Fin.last n) M pairs).real {none}ᶜ
      ≤ 4 / ((n : ℝ) + 4) := by
  rw [LNFA.litAttemptLaw_real_compl_none (level_le_n 1 n) (exactW 1 n) (Fin.last n) hM0 hp]
  exact binary_algSuccessProb_le n hM0

/-! ### Appendix A.18 -/

/-- **Paper, Appendix A.18** ("`B ≤ 1 + nΛ` with `Λ = max_j …`"): with the exact spread
constant `Λ = Remark.Lam ω n` and any path loss `L ≤ n`, the constant `B = μ + Λ L` of
Definition 4.1 for the last state is at most `1 + n Λ` (`Remark.tree_spread_exact`: the pair
`(Λ, n)` is admissible; `Remark.tree_bound_eq`: then `B = 1 + Λ n`). -/
theorem paper_A18_bound_le (ω n : ℕ) [NeZero ω] {L : ℝ} (hL : L ≤ n) :
    (tree ω n).bound ((aut ω n).nodesAt (ind ω) (Fin.last n)) (cnt ω n : ℝ) (Remark.Lam ω n) L
      ≤ 1 + n * Remark.Lam ω n := by
  have h := Remark.tree_bound_eq ω n (Remark.Lam ω n)
  unfold WTree.bound at h ⊢
  nlinarith [Remark.Lam_nonneg ω n]

/-- `c_ω · B ≤ E` with `B = 1 + Λ n`, for every `n`. -/
private lemma cω_mul_exact_bound_le_all (ω n : ℕ) [NeZero ω] (u : List Bool)
    (hu : u.length = n) :
    cω ω * (1 + Remark.Lam ω n * n)
      ≤ (tree ω n).meanGiven ((aut ω n).nodesAt (ind ω) (Fin.last n)) (pnode u hu.le) := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    exact Remark.cω_mul_exact_bound_le_zero ω u hu
  · exact Remark.cω_mul_exact_bound_le ω n h0 u hu

/-- **Paper, Appendix A.18** ("`E/B` is bounded below by a positive constant `c_ω` depending
only on `ω`"), for every `n` (also `n = 0`) and with the conditional expectation:
`c_ω · (1 + n Λ) ≤ E[X | τ ∈ R]`, with `c_ω = (ω-1)! / ((2ω-1)! 2^(ω+1))` (`cω_pos`). -/
theorem paper_A18_mean_ge (ω n : ℕ) [NeZero ω] (u : List Bool) (hu : u.length = n) :
    cω ω * (1 + n * Remark.Lam ω n)
      ≤ ∫ c, ((tree ω n).count ((aut ω n).nodesAt (ind ω) (Fin.last n)) c : ℝ)
          ∂((tree ω n).coins[|{c | (tree ω n).Retained c (pnode u hu.le)}]) := by
  rw [← (tree ω n).meanGiven_eq_integral_cond, mul_comm (n : ℝ)]
  exact cω_mul_exact_bound_le_all ω n u hu

/-- A cap below `E/2` makes the coin model abort with conditional probability at least
`c_ω² / 8`, for every `n`. -/
private lemma coinAbortProb_ge_all (ω n : ℕ) [NeZero ω] (u : List Bool) (hu : u.length = n)
    (M : ℕ)
    (hM : (M : ℝ)
      < (tree ω n).meanGiven ((aut ω n).nodesAt (ind ω) (Fin.last n)) (pnode u hu.le) / 2) :
    cω ω ^ 2 / 8
      ≤ (aut ω n).coinAbortProb (ind ω) (hC ω n) (hC_pos ω n) (fun h => hC_mono h) (Fin.last n)
          M (ptgt u hu) := by
  have hB : (0 : ℝ) < 1 + Remark.Lam ω n * n := Remark.exact_bound_pos ω n
  have hcB := cω_mul_exact_bound_le_all ω n u hu
  have hsq := pow_le_pow_left₀ (mul_nonneg (cω_pos ω).le hB.le) hcB 2
  rw [mul_pow] at hsq
  have h8 : (0 : ℝ) < 8 * (1 + Remark.Lam ω n * n) ^ 2 := mul_pos (by norm_num) (pow_pos hB 2)
  have hc : cω ω ^ 2 / 8
      ≤ (tree ω n).meanGiven ((aut ω n).nodesAt (ind ω) (Fin.last n)) (pnode u hu.le) ^ 2
        / (8 * (1 + Remark.Lam ω n * n) ^ 2) := by
    rw [div_le_div_iff₀ (by norm_num) h8]
    linarith
  have hab : cω ω ^ 2 / 8 * (tree ω n).coins.real {c | (tree ω n).Retained c (pnode u hu.le)}
      ≤ (tree ω n).coins.real ({c | (tree ω n).Retained c (pnode u hu.le)} \
          (aut ω n).okSet (ind ω) (hC ω n) (hC_pos ω n) (fun h => hC_mono h) (Fin.last n) M) := by
    refine le_trans (mul_le_mul_of_nonneg_right hc measureReal_nonneg) ?_
    refine le_trans (Remark.cap_tight_exact ω n u hu) (measureReal_mono ?_)
    intro c hc'
    have hc2 : (tree ω n).meanGiven ((aut ω n).nodesAt (ind ω) (Fin.last n)) (pnode u hu.le) / 2
        < ((tree ω n).count ((aut ω n).nodesAt (ind ω) (Fin.last n)) c : ℝ) := hc'.2
    refine ⟨hc'.1, fun hok => ?_⟩
    have h1 : (tree ω n).count ((aut ω n).nodesAt (ind ω) (Fin.last n)) c ≤ M := hok.1
    have h2 : ((tree ω n).count ((aut ω n).nodesAt (ind ω) (Fin.last n)) c : ℝ) ≤ M := by
      exact_mod_cast h1
    linarith
  have hset : {c | ptgt u hu ∈ (aut ω n).termSet (ind ω) (hC ω n) (hC_pos ω n)
        (fun h => hC_mono h) (Fin.last n) c}
      = {c | (tree ω n).Retained c (pnode u hu.le)} := by
    ext c
    exact LNFA.mem_termSet
  rw [LNFA.coinAbortProb, hset]
  exact (le_div_iff₀ ((tree ω n).coins_real_retained_pos _)).2 hab

/-- **Paper, Section 5.1 and Appendix A.18** ("any cap `M < E/2` rejects `τ` with conditional
probability at least `c_ω²/8`"), for every `n` (`algAbortProb_ge_of_cap_lt` assumes `1 ≤ n`):
for the procedure with the exact weights, `a_τ ≥ c_ω² / 8` for every cap `M < E/2`. -/
theorem algAbortProb_ge_of_cap_lt_all (ω n : ℕ) [NeZero ω] (u : List Bool) (hu : u.length = n)
    (M : ℕ)
    (hM : (M : ℝ)
      < (tree ω n).meanGiven ((aut ω n).nodesAt (ind ω) (Fin.last n)) (pnode u hu.le) / 2) :
    cω ω ^ 2 / 8
      ≤ LNFA.algAbortProb (ind ω) n (exactW ω n) (Fin.last n) M
          (LNFA.canWordOf (ptgt u hu)) := by
  rw [LNFA.algAbortProb_canWordOf (level_le_n ω n)]
  exact coinAbortProb_ge_all ω n u hu M hM

/-- **Paper, Section 5.1 and Appendix A.18** ("a cap `M < E/2 = Ω_ω(n^ω)` makes the sampler of
Section 6 abort with probability at least `c_ω²/8` given `τ ∈ S(qF)`"), for Algorithm 2 as
written, every `n` and every cap `M < E/2` (`E = meanGiven … = E[X | τ ∈ R]`,
`WTree.meanGiven_eq_integral_cond`): given that the canonical word of `τ` is in the terminal
set of the complete run, a truncation test of the literal run returns `⊥` with probability at
least `c_ω² / 8`. -/
theorem paper_A18_abort_ge (ω n : ℕ) [NeZero ω] (u : List Bool) (hu : u.length = n) (M : ℕ)
    {pairs : List ((aut ω n).Trans × WordsLE (Sig ω) n)} (hp : (aut ω n).LevelOrdered pairs)
    (hM : (M : ℝ)
      < (tree ω n).meanGiven ((aut ω n).nodesAt (ind ω) (Fin.last n)) (pnode u hu.le) / 2) :
    cω ω ^ 2 / 8
      ≤ (((aut ω n).tapeMeasure (exactW ω n).h (exactW ω n).pos (exactW ω n).mono n)[|
            {t | LNFA.canWordOf (ptgt u hu) ∈ (aut ω n).algTermSet (ind ω) (Fin.last n) t}]).real
          {t | LNFA.litTruncated (ind ω) (Fin.last n) M pairs t} := by
  rw [← LNFA.algAbortProb_eq_cond_litTruncated (level_le_n ω n) (exactW ω n) (Fin.last n) M hp]
  exact algAbortProb_ge_of_cap_lt_all ω n u hu M hM

/-- **Paper, Appendix A.18** ("each non-root ancestor `a` of `τ'` at depth `j ≥ 1` has
`μ_a ≤ C(j+ω-1, ω-1) / C(n+ω-1, ω-1)`"), where `μ_a = h(st a) D(a) / h(q_n)` and the trace of
`τ'` uses only letters of the first index. -/
theorem paper_A18_mu_le (ω n : ℕ) [NeZero ω] {a τ' : (aut ω n).Node (ind ω)}
    (hτ : ∀ g, g ≠ Remark.bot ω → tproj τ'.trace g = []) (ha : (tree ω n).Anc a τ')
    (hroot : a ≠ (aut ω n).root (ind ω)) :
    (tree ω n).w a * ((tree ω n).desc ((aut ω n).nodesAt (ind ω) (Fin.last n)) a : ℝ)
        / (cnt ω n : ℝ)
      ≤ ((a.state.val + ω - 1).choose (ω - 1) : ℝ) / ((n + ω - 1).choose (ω - 1) : ℝ) :=
  Remark.m_le_of_bot a (Remark.bot_ne_nil_of_anc hτ ha hroot)

/-- **Paper, Appendix A.18** ("`E[X | τ' ∈ R] ≤ 2 + n/ω`"), with the conditional expectation:
if the trace of `τ'` uses only letters of the first index, then
`E[|S(q_n)| | τ' ∈ R] ≤ 2 + n/ω`. -/
theorem paper_A18_mean_bot_le (ω n : ℕ) [NeZero ω] (τ' : (aut ω n).Node (ind ω))
    (hτ : ∀ g, g ≠ Remark.bot ω → tproj τ'.trace g = []) :
    ∫ c, ((tree ω n).count ((aut ω n).nodesAt (ind ω) (Fin.last n)) c : ℝ)
        ∂((tree ω n).coins[|{c | (tree ω n).Retained c τ'}]) ≤ 2 + (n : ℝ) / ω :=
  WTree.cond_integral_le (tree ω n) ((tree ω n).coins_real_retained_pos τ')
    (Remark.setIntegral_count_le_of_bot τ' hτ)

/-- **Paper, Appendix A.18** ("the full-attempt truncation probability of `τ'` is at most
`2(2 + n/ω)/M`"), for Algorithm 2 as written and every cap `M ≥ 1`: given that the canonical
word of `τ'` is in the terminal set of the complete run, a truncation test of the literal run
returns `⊥` with probability at most `2 (2 + n/ω) / M`. -/
theorem paper_A18_abort_bot_le (ω n : ℕ) [NeZero ω] (u' : List Bool) (hu' : u'.length = n)
    {M : ℕ} (hM0 : 0 < M) {pairs : List ((aut ω n).Trans × WordsLE (Sig ω) n)}
    (hp : (aut ω n).LevelOrdered pairs) :
    (((aut ω n).tapeMeasure (exactW ω n).h (exactW ω n).pos (exactW ω n).mono n)[|
          {t | LNFA.canWordOf (btgt u' hu') ∈ (aut ω n).algTermSet (ind ω) (Fin.last n) t}]).real
        {t | LNFA.litTruncated (ind ω) (Fin.last n) M pairs t}
      ≤ 2 * (2 + (n : ℝ) / ω) / M := by
  rw [← LNFA.algAbortProb_eq_cond_litTruncated (level_le_n ω n) (exactW ω n) (Fin.last n) M hp]
  exact algAbortProb_bot_le ω n u' hu' hM0

/-- **Paper, Appendix A.18** ("for `n ≪ M < E/2`, truncation makes the sampler return `τ` less
often than `τ'` by a constant factor"), for Algorithm 2 as written.  If `M < E/2` and
`2 (2 + n/ω)/M ≤ c_ω²/16` (`n ≥ 1`), the literal attempt returns `τ` with probability at most
`κ_ω` times the probability that it returns `τ'`, `κ_ω = (1 - c_ω²/8)/(1 - c_ω²/16) < 1`
(`biasFactor_lt_one`). -/
theorem paper_A18_lit_factor (ω n : ℕ) [NeZero ω] (hn : 1 ≤ n) (u u' : List Bool)
    (hu : u.length = n) (hu' : u'.length = n) (M : ℕ)
    {pairs : List ((aut ω n).Trans × WordsLE (Sig ω) n)} (hp : (aut ω n).LevelOrdered pairs)
    (hM : (M : ℝ)
      < (tree ω n).meanGiven ((aut ω n).nodesAt (ind ω) (Fin.last n)) (pnode u hu.le) / 2)
    (hreg : 2 * (2 + (n : ℝ) / ω) / M ≤ cω ω ^ 2 / 16) :
    (LNFA.litAttemptLaw (ind ω) (exactW ω n) (Fin.last n) M pairs).real
        {some (LNFA.canWordOf (ptgt u hu)).word}
      ≤ biasFactor ω
        * (LNFA.litAttemptLaw (ind ω) (exactW ω n) (Fin.last n) M pairs).real
            {some (LNFA.canWordOf (btgt u' hu')).word} := by
  rw [LNFA.litAttemptLaw_real_some (level_le_n ω n) (exactW ω n) (Fin.last n) M hp,
    LNFA.litAttemptLaw_real_some (level_le_n ω n) (exactW ω n) (Fin.last n) M hp]
  exact alg_attempt_top_le_factor ω n hn u u' hu hu' M hM hreg

/-- **Paper, Appendix A.18** ("for `ω ≥ 2` and `n > 41/c_ω³`, rejection is asymmetric"), for
Algorithm 2 as written: there is a cap `M ≥ 1` with `M < E/2` for which the literal attempt
returns `τ` less often than `τ'` by the constant factor `κ_ω < 1`. -/
theorem paper_A18_lit_asymmetric (ω n : ℕ) [NeZero ω] (hω : 2 ≤ ω) (hn : 41 / cω ω ^ 3 < n)
    (u u' : List Bool) (hu : u.length = n) (hu' : u'.length = n)
    {pairs : List ((aut ω n).Trans × WordsLE (Sig ω) n)} (hp : (aut ω n).LevelOrdered pairs) :
    ∃ M : ℕ, 0 < M ∧
      (M : ℝ)
        < (tree ω n).meanGiven ((aut ω n).nodesAt (ind ω) (Fin.last n)) (pnode u hu.le) / 2 ∧
      (LNFA.litAttemptLaw (ind ω) (exactW ω n) (Fin.last n) M pairs).real
          {some (LNFA.canWordOf (ptgt u hu)).word}
        ≤ biasFactor ω
          * (LNFA.litAttemptLaw (ind ω) (exactW ω n) (Fin.last n) M pairs).real
              {some (LNFA.canWordOf (btgt u' hu')).word} ∧
      biasFactor ω < 1 := by
  obtain ⟨M, hM0, hM, -, h2, h3⟩ := rejection_biased ω n hω hn u u' hu hu'
  refine ⟨M, hM0, hM, ?_, h3⟩
  rw [LNFA.litAttemptLaw_real_some (level_le_n ω n) (exactW ω n) (Fin.last n) M hp,
    LNFA.litAttemptLaw_real_some (level_le_n ω n) (exactW ω n) (Fin.last n) M hp]
  exact h2

end Tight

end CountingToSampling

#print axioms CountingToSampling.WTree.meanGiven_eq_integral_cond
#print axioms CountingToSampling.WTree.paper_cor_A17
#print axioms CountingToSampling.Tight.choose_ratio_eq_prod
#print axioms CountingToSampling.Tight.desc_pnode_eq
#print axioms CountingToSampling.Tight.paper_prop_A15
#print axioms CountingToSampling.Tight.paper_prop_A16
#print axioms CountingToSampling.WTree.binary_moment_uncond
#print axioms CountingToSampling.WTree.binary_moment_symm
#print axioms CountingToSampling.Tight.paper_prop_A16_symm
#print axioms CountingToSampling.Tight.paper_binary_cond_mean
#print axioms CountingToSampling.Tight.paper_binary_moment_factor
#print axioms CountingToSampling.Tight.paper_binary_lit_success_le
#print axioms CountingToSampling.Tight.paper_A18_bound_le
#print axioms CountingToSampling.Tight.paper_A18_mean_ge
#print axioms CountingToSampling.Tight.algAbortProb_ge_of_cap_lt_all
#print axioms CountingToSampling.Tight.paper_A18_abort_ge
#print axioms CountingToSampling.Tight.paper_A18_mu_le
#print axioms CountingToSampling.Tight.paper_A18_mean_bot_le
#print axioms CountingToSampling.Tight.paper_A18_abort_bot_le
#print axioms CountingToSampling.Tight.paper_A18_lit_factor
#print axioms CountingToSampling.Tight.paper_A18_lit_asymmetric
#print axioms CountingToSampling.LNFA.litRepeat_map_out
#print axioms CountingToSampling.LNFA.litRepeat_real_none
#print axioms CountingToSampling.LNFA.litRepeat_real_some
#print axioms CountingToSampling.LNFA.litRepeat_real_some_eq_zero
#print axioms CountingToSampling.LNFA.litRepeat_expected_queries_le
#print axioms CountingToSampling.LNFA.paper_lemma_A18
#print axioms CountingToSampling.LNFA.lit_index_accept
#print axioms CountingToSampling.LNFA.lit_index_some
#print axioms CountingToSampling.LNFA.litAttemptLaw_real_compl_none
#print axioms CountingToSampling.LNFA.litAttemptLaw_cond_real_some
#print axioms CountingToSampling.LNFA.litAttemptLaw_real_some_eq_zero
#print axioms CountingToSampling.LNFA.lit_expected_queries_le
#print axioms CountingToSampling.LNFA.lit_queries_le_ae
#print axioms CountingToSampling.LNFA.integral_genQueries_eq
#print axioms CountingToSampling.LNFA.paper_thm_6_2
#print axioms CountingToSampling.LNFA.algCondOut_eq_ratio
#print axioms CountingToSampling.LNFA.algCondOut_ge
#print axioms CountingToSampling.LNFA.litTruncated_iff_not_mem_algOk
#print axioms CountingToSampling.LNFA.algAbortProb_eq_cond
#print axioms CountingToSampling.LNFA.algAbortProb_eq_cond_litTruncated
#print axioms CountingToSampling.LNFA.paper_lemma_6_1
#print axioms CountingToSampling.LNFA.lit_existsUnique_index
#print axioms CountingToSampling.LNFA.lit_out_none_of_truncated
