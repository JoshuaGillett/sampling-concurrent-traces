import CountingToSampling.EndToEnd

/-!
# The expected total cost of repeated attempts (Lemma `lem:rep`, second claim)

Abstract setting: `μ` is a probability measure on a space `Ω` of single-attempt randomness,
`out : Ω → Option T` the output of an attempt (`none` is failure) and `cost : Ω → ℝ` its cost.
`R` attempts are run in order on independent randomness `x : Fin R → Ω`, until the first success.
Attempt `k` is run exactly when all earlier attempts failed, so the total cost is

`repeatCost out cost x = ∑ k, if ∀ j < k, out (x j) = none then cost (x k) else 0`.

* `integral_repeatCost`: the exact expectation under the product measure,
  `E[total cost] = E[cost] · ∑_{i<R} f^i`, where `f = μ {out = none}`.  The cost of attempt `k` is
  independent of the outcomes of the earlier attempts, which is Fubini's theorem for a product of
  functions of the coordinates.
* `integral_repeatCost_le_geom`, `integral_repeatCost_le_div`: with `σ = μ {out ≠ none} > 0` and
  `E[cost] ≤ c`, `E[total cost] ≤ c · ∑_{i<R} (1 - σ)^i ≤ c / σ`.
* `repeatCost_of_first`, `repeatCost_of_all_fail`: the definition is the intended one.  If
  attempt `k` is the first success, the total cost is `∑_{j ≤ k} cost (x j)`; if all attempts
  fail, it is `∑_j cost (x j)`.

Instance for the algorithmic sampler of `EndToEnd.lean` (`Ω = Tape × Fin M`, `out = attemptOut`,
the product space of `algSampleLaw_eq_map_pi`):

* `LNFA.alg_repeat_cost_eq`, `LNFA.alg_repeat_cost`, `LNFA.alg_repeat_cost_le_div`: for a cost
  function of the tape with `E[cost] ≤ c`, the expected total cost of `R` attempts is
  `E[cost] · ∑_{i<R} f^i ≤ c · ∑_{i<R} f^i ≤ c / (1 - f)`, where
  `f = (algAttemptLaw …) {none}` is the failure probability of one attempt, so `1 - f = σ`.
* `LNFA.alg_repeat_queries`: the same for `cost = genQueries`, the number of membership queries
  of a run of the generation procedure.  The bound `c` on the expected number of queries of one
  run (`|δ| / (1 - ε)` in the paper, Theorem `thm:bias`(iii)) is the hypothesis `hc`; it is not
  proved in this file.

The cost charged to an attempt here is the number of queries of the whole run of the generation
procedure.  An attempt that aborts at the query budget asks fewer queries, so this is an upper
bound for the cost of the budgeted procedure.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

namespace CountingToSampling

section Abstract

variable {Ω T : Type*}

open Classical in
/-- The total cost of `R` attempts run in order until the first success: attempt `k` is run, and
its cost is paid, exactly when all earlier attempts failed. -/
def repeatCost {R : ℕ} (out : Ω → Option T) (cost : Ω → ℝ) (x : Fin R → Ω) : ℝ :=
  ∑ k : Fin R, if ∀ j, j < k → out (x j) = none then cost (x k) else 0

/-- The factor of coordinate `j` in the cost of attempt `k`: the indicator of failure for
`j < k`, the cost for `j = k`, and `1` for `j > k`. -/
def repeatFactor {R : ℕ} (out : Ω → Option T) (cost : Ω → ℝ) (k j : Fin R) (ω : Ω) : ℝ :=
  (if j < k then Set.indicator {ω | out ω = none} (fun _ => (1 : ℝ)) ω else 1)
    * (if j = k then cost ω else 1)

open Classical in
/-- The cost paid for attempt `k` is a product of functions of the coordinates. -/
lemma repeat_term_eq_prod {R : ℕ} (out : Ω → Option T) (cost : Ω → ℝ) (k : Fin R)
    (x : Fin R → Ω) :
    (if ∀ j, j < k → out (x j) = none then cost (x k) else 0)
      = ∏ j, repeatFactor out cost k j (x j) := by
  unfold repeatFactor
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ k (fun j => cost (x j)),
    ite_eq_left (Finset.mem_univ k), ← Finset.prod_filter]
  by_cases h : ∀ j, j < k → out (x j) = none
  · rw [ite_eq_left h, Finset.prod_eq_one, one_mul]
    intro j hj
    exact Set.indicator_of_mem (h j (Finset.mem_filter.1 hj).2) _
  · rw [ite_eq_right h]
    obtain ⟨j, hj, hne⟩ : ∃ j, j < k ∧ out (x j) ≠ none := by
      by_contra hcon
      exact h fun j hj => by
        by_contra hne
        exact hcon ⟨j, hj, hne⟩
    have hz : Set.indicator {ω | out ω = none} (fun _ => (1 : ℝ)) (x j) = 0 :=
      Set.indicator_of_notMem hne _
    rw [Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩) hz, zero_mul]

variable [MeasurableSpace Ω]

lemma integrable_repeatFactor {R : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    {out : Ω → Option T} {cost : Ω → ℝ} (hout : MeasurableSet {ω | out ω = none})
    (hcost : Integrable cost μ) (k j : Fin R) : Integrable (repeatFactor out cost k j) μ := by
  unfold repeatFactor
  by_cases h1 : j < k
  · have h2 : j ≠ k := h1.ne
    simp only [h1, h2, ↓reduceIte, mul_one]
    exact (integrable_const (1 : ℝ)).indicator hout
  · by_cases h2 : j = k
    · subst h2
      simp only [lt_irrefl, ↓reduceIte, one_mul]
      exact hcost
    · simp only [h1, h2, ↓reduceIte, mul_one]
      exact integrable_const _

lemma integral_repeatFactor {R : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    {out : Ω → Option T} (cost : Ω → ℝ) (hout : MeasurableSet {ω | out ω = none})
    (k j : Fin R) :
    ∫ ω, repeatFactor out cost k j ω ∂μ
      = (if j < k then μ.real {ω | out ω = none} else 1)
        * (if j = k then ∫ ω, cost ω ∂μ else 1) := by
  unfold repeatFactor
  by_cases h1 : j < k
  · have h2 : j ≠ k := h1.ne
    simp only [h1, h2, ↓reduceIte, mul_one]
    rw [integral_indicator_const _ hout, smul_eq_mul, mul_one]
  · by_cases h2 : j = k
    · subst h2
      simp only [lt_irrefl, ↓reduceIte, one_mul]
    · simp only [h1, h2, ↓reduceIte, mul_one]
      rw [integral_const, probReal_univ, one_smul]

/-- **Expected total cost of repeated attempts**, exact form:
`E[total cost] = E[cost] · ∑_{i<R} f^i` with `f = μ {out = none}`. -/
theorem integral_repeatCost (μ : Measure Ω) [IsProbabilityMeasure μ] {out : Ω → Option T}
    {cost : Ω → ℝ} (hout : MeasurableSet {ω | out ω = none}) (hcost : Integrable cost μ)
    (R : ℕ) :
    ∫ x, repeatCost out cost x ∂(Measure.pi fun _ : Fin R => μ)
      = (∫ ω, cost ω ∂μ) * ∑ i ∈ Finset.range R, μ.real {ω | out ω = none} ^ i := by
  classical
  have hterm : ∀ k : Fin R,
      ∫ x : Fin R → Ω, (if ∀ j, j < k → out (x j) = none then cost (x k) else 0)
          ∂(Measure.pi fun _ : Fin R => μ)
        = μ.real {ω | out ω = none} ^ (k : ℕ) * ∫ ω, cost ω ∂μ := by
    intro k
    simp_rw [repeat_term_eq_prod out cost k]
    rw [integral_fintype_prod_eq_prod (fun j => repeatFactor out cost k j)]
    simp_rw [integral_repeatFactor μ cost hout k]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite, Finset.prod_const,
      Finset.prod_const_one, mul_one, Finset.filter_gt_eq_Iio, Fin.card_Iio]
    simp
  have hint : ∀ k : Fin R, Integrable
      (fun x : Fin R → Ω => if ∀ j, j < k → out (x j) = none then cost (x k) else 0)
      (Measure.pi fun _ : Fin R => μ) := by
    intro k
    simp_rw [repeat_term_eq_prod out cost k]
    exact Integrable.fintype_prod (fun j => integrable_repeatFactor μ hout hcost k j)
  unfold repeatCost
  rw [integral_finsetSum _ (fun k _ => hint k), Finset.sum_congr rfl (fun k _ => hterm k),
    ← Finset.sum_mul, mul_comm,
    Fin.sum_univ_eq_sum_range (fun k => μ.real {ω | out ω = none} ^ k) R]

/-- The failure probability is `1 - σ`, where `σ = μ {out ≠ none}`. -/
lemma fail_eq_one_sub (μ : Measure Ω) [IsProbabilityMeasure μ] {out : Ω → Option T}
    (hout : MeasurableSet {ω | out ω = none}) :
    μ.real {ω | out ω = none} = 1 - μ.real {ω | out ω ≠ none} := by
  have h : {ω | out ω ≠ none} = {ω | out ω = none}ᶜ := rfl
  rw [h, probReal_compl_eq_one_sub hout, sub_sub_cancel]

/-- A truncated geometric series is at most `1 / (1 - f)`. -/
lemma geom_sum_le_inv {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f < 1) (R : ℕ) :
    ∑ i ∈ Finset.range R, f ^ i ≤ 1 / (1 - f) := by
  rw [le_div_iff₀ (by linarith), geom_sum_mul_neg]
  linarith [pow_nonneg hf0 R]

/-- **Expected total cost of repeated attempts** (Lemma `lem:rep`).  If one attempt costs at
most `c` in expectation, then `R` attempts, run until the first success, cost at most
`c · ∑_{i<R} (1 - σ)^i` in expectation, where `σ = μ {out ≠ none}` is the success probability. -/
theorem integral_repeatCost_le_geom (μ : Measure Ω) [IsProbabilityMeasure μ]
    {out : Ω → Option T} {cost : Ω → ℝ} (hout : MeasurableSet {ω | out ω = none})
    (hcost : Integrable cost μ) {c : ℝ} (hc : ∫ ω, cost ω ∂μ ≤ c) (R : ℕ) :
    ∫ x, repeatCost out cost x ∂(Measure.pi fun _ : Fin R => μ)
      ≤ c * ∑ i ∈ Finset.range R, (1 - μ.real {ω | out ω ≠ none}) ^ i := by
  rw [integral_repeatCost μ hout hcost R, ← fail_eq_one_sub μ hout]
  exact mul_le_mul_of_nonneg_right hc
    (Finset.sum_nonneg fun i _ => pow_nonneg measureReal_nonneg i)

/-- The geometric sum is at most `1 / σ`: `c · ∑_{i<R} (1 - σ)^i ≤ c / σ` for `c ≥ 0` and
`0 < σ ≤ 1`. -/
theorem mul_geom_sum_le_div {c σ : ℝ} (hc : 0 ≤ c) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (R : ℕ) :
    c * ∑ i ∈ Finset.range R, (1 - σ) ^ i ≤ c / σ := by
  have h := geom_sum_le_inv (f := 1 - σ) (by linarith) (by linarith) R
  rw [sub_sub_cancel] at h
  calc c * ∑ i ∈ Finset.range R, (1 - σ) ^ i ≤ c * (1 / σ) := mul_le_mul_of_nonneg_left h hc
    _ = c / σ := by rw [mul_one_div]

/-- **Expected total cost of repeated attempts** (Lemma `lem:rep`), closed form.  If the cost is
nonnegative, one attempt costs at most `c` in expectation and succeeds with probability
`σ = μ {out ≠ none} > 0`, then the expected total cost of any number `R` of attempts, run until
the first success, is at most `c / σ`. -/
theorem integral_repeatCost_le_div (μ : Measure Ω) [IsProbabilityMeasure μ]
    {out : Ω → Option T} {cost : Ω → ℝ} (hout : MeasurableSet {ω | out ω = none})
    (hcost : Integrable cost μ) (hcost0 : ∀ ω, 0 ≤ cost ω) {c : ℝ}
    (hc : ∫ ω, cost ω ∂μ ≤ c) (hσ : 0 < μ.real {ω | out ω ≠ none}) (R : ℕ) :
    ∫ x, repeatCost out cost x ∂(Measure.pi fun _ : Fin R => μ)
      ≤ c / μ.real {ω | out ω ≠ none} :=
  (integral_repeatCost_le_geom μ hout hcost hc R).trans
    (mul_geom_sum_le_div ((integral_nonneg hcost0).trans hc) hσ measureReal_le_one R)

/-! ### The total cost in terms of the first success -/

omit [MeasurableSpace Ω] in
/-- If attempt `k` is the first success, the total cost is the cost of the attempts
`0, …, k`. -/
theorem repeatCost_of_first {R : ℕ} (out : Ω → Option T) (cost : Ω → ℝ) (x : Fin R → Ω)
    {k : Fin R} (hk : out (x k) ≠ none) (hfail : ∀ j, j < k → out (x j) = none) :
    repeatCost out cost x = ∑ j ∈ Finset.Iic k, cost (x j) := by
  classical
  have hiff : ∀ j : Fin R, (∀ i, i < j → out (x i) = none) ↔ j ≤ k := by
    intro j
    constructor
    · intro h
      by_contra hjk
      exact hk (h k (not_le.1 hjk))
    · intro hjk i hi
      exact hfail i (lt_of_lt_of_le hi hjk)
  unfold repeatCost
  rw [← Finset.filter_ge_eq_Iic, Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _ => by simp only [hiff j]

omit [MeasurableSpace Ω] in
/-- If all attempts fail, the total cost is the cost of all attempts. -/
theorem repeatCost_of_all_fail {R : ℕ} (out : Ω → Option T) (cost : Ω → ℝ) (x : Fin R → Ω)
    (hfail : ∀ j, out (x j) = none) : repeatCost out cost x = ∑ j, cost (x j) := by
  classical
  unfold repeatCost
  exact Finset.sum_congr rfl fun k _ => ite_eq_left fun j _ => hfail j

end Abstract

/-! ## The algorithmic sampler -/

namespace LNFA

variable {α Q : Type*} [Finite α] [Finite Q] {A : LNFA α Q} {I : Indep α}

/-- The failure probability of one attempt of the algorithmic sampler, as the probability of an
event of the pair (tape, index). -/
lemma algAttemptLaw_none (n : ℕ) (W : ValidW A) (qF : Q) (M : ℕ) :
    (algAttemptLaw I n W qF M).real {none}
      = ((A.tapeMeasure W.h W.pos W.mono n).prod (uniformFin M)).real
          {p | attemptOut (A.algTermSet I qF) (A.algOk I n qF M) p.1 p.2 = none} := by
  unfold algAttemptLaw attemptLaw
  rw [map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete]
  rfl

/-- **Expected total cost of `R` attempts of the algorithmic sampler**, exact form.  The attempts
are run on `R` independent pairs (tape, index), as in `algSampleLaw_eq_map_pi`, until the first
success; `cost` is any function of the tape.  Then
`E[total cost] = E[cost] · ∑_{i<R} f^i`, where `f` is the failure probability of one attempt. -/
theorem alg_repeat_cost_eq (n : ℕ) (W : ValidW A) (qF : Q) {M : ℕ} (hM0 : 0 < M)
    (cost : A.Tape n → ℝ) (R : ℕ) :
    ∫ x, repeatCost
          (fun p : A.Tape n × Fin M =>
            attemptOut (A.algTermSet I qF) (A.algOk I n qF M) p.1 p.2)
          (fun p => cost p.1) x
        ∂(Measure.pi fun _ : Fin R => (A.tapeMeasure W.h W.pos W.mono n).prod (uniformFin M))
      = (∫ ω, cost ω ∂(A.tapeMeasure W.h W.pos W.mono n))
        * ∑ i ∈ Finset.range R, (algAttemptLaw I n W qF M).real {none} ^ i := by
  have hne : Nonempty (Fin M) := ⟨⟨0, hM0⟩⟩
  have hfst : ∫ p : A.Tape n × Fin M, cost p.1
        ∂((A.tapeMeasure W.h W.pos W.mono n).prod (uniformFin M))
      = ∫ ω, cost ω ∂(A.tapeMeasure W.h W.pos W.mono n) := by
    rw [integral_fun_fst, probReal_univ, one_smul]
  rw [integral_repeatCost _ MeasurableSet.of_discrete Integrable.of_finite R, hfst,
    algAttemptLaw_none]

/-- **Expected total cost of `R` attempts of the algorithmic sampler** (Lemma `lem:rep`).  If the
expected cost of one run is at most `c`, the expected total cost of `R` attempts, run until the
first success, is at most `c · ∑_{i<R} f^i`, where `f` is the failure probability of one
attempt. -/
theorem alg_repeat_cost (n : ℕ) (W : ValidW A) (qF : Q) {M : ℕ} (hM0 : 0 < M)
    (cost : A.Tape n → ℝ) {c : ℝ}
    (hc : ∫ ω, cost ω ∂(A.tapeMeasure W.h W.pos W.mono n) ≤ c) (R : ℕ) :
    ∫ x, repeatCost
          (fun p : A.Tape n × Fin M =>
            attemptOut (A.algTermSet I qF) (A.algOk I n qF M) p.1 p.2)
          (fun p => cost p.1) x
        ∂(Measure.pi fun _ : Fin R => (A.tapeMeasure W.h W.pos W.mono n).prod (uniformFin M))
      ≤ c * ∑ i ∈ Finset.range R, (algAttemptLaw I n W qF M).real {none} ^ i := by
  rw [alg_repeat_cost_eq n W qF hM0 cost R]
  exact mul_le_mul_of_nonneg_right hc
    (Finset.sum_nonneg fun i _ => pow_nonneg measureReal_nonneg i)

/-- The closed form: if moreover `c ≥ 0` and one attempt fails with probability `f < 1`, the
expected total cost is at most `c / (1 - f) = c / σ`, for every number `R` of attempts. -/
theorem alg_repeat_cost_le_div (n : ℕ) (W : ValidW A) (qF : Q) {M : ℕ} (hM0 : 0 < M)
    (cost : A.Tape n → ℝ) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∫ ω, cost ω ∂(A.tapeMeasure W.h W.pos W.mono n) ≤ c)
    (hf : (algAttemptLaw I n W qF M).real {none} < 1) (R : ℕ) :
    ∫ x, repeatCost
          (fun p : A.Tape n × Fin M =>
            attemptOut (A.algTermSet I qF) (A.algOk I n qF M) p.1 p.2)
          (fun p => cost p.1) x
        ∂(Measure.pi fun _ : Fin R => (A.tapeMeasure W.h W.pos W.mono n).prod (uniformFin M))
      ≤ c / (1 - (algAttemptLaw I n W qF M).real {none}) := by
  refine (alg_repeat_cost n W qF hM0 cost hc R).trans ?_
  have h := geom_sum_le_inv (f := (algAttemptLaw I n W qF M).real {none}) measureReal_nonneg hf R
  calc c * ∑ i ∈ Finset.range R, (algAttemptLaw I n W qF M).real {none} ^ i
      ≤ c * (1 / (1 - (algAttemptLaw I n W qF M).real {none})) :=
        mul_le_mul_of_nonneg_left h hc0
    _ = c / (1 - (algAttemptLaw I n W qF M).real {none}) := by rw [mul_one_div]

/-- **Expected total number of membership queries of `R` attempts** (Lemma `lem:rep`).  If one
run of the generation procedure asks at most `c` membership queries in expectation (`c = |δ| /
(1 - ε)` by Theorem `thm:bias`(iii)), then `R` attempts, run until the first success, ask at most
`c · ∑_{i<R} f^i ≤ c / (1 - f)` queries in expectation, where `f < 1` is the failure probability
of one attempt and `σ = 1 - f` its success probability. -/
theorem alg_repeat_queries (n : ℕ) (W : ValidW A) (qF : Q) {M : ℕ} (hM0 : 0 < M) {c : ℝ}
    (hc : ∫ ω, (A.genQueries I ω n : ℝ) ∂(A.tapeMeasure W.h W.pos W.mono n) ≤ c)
    (hf : (algAttemptLaw I n W qF M).real {none} < 1) (R : ℕ) :
    ∫ x, repeatCost
          (fun p : A.Tape n × Fin M =>
            attemptOut (A.algTermSet I qF) (A.algOk I n qF M) p.1 p.2)
          (fun p => (A.genQueries I p.1 n : ℝ)) x
        ∂(Measure.pi fun _ : Fin R => (A.tapeMeasure W.h W.pos W.mono n).prod (uniformFin M))
      ≤ c * ∑ i ∈ Finset.range R, (algAttemptLaw I n W qF M).real {none} ^ i
    ∧ c * ∑ i ∈ Finset.range R, (algAttemptLaw I n W qF M).real {none} ^ i
      ≤ c / (1 - (algAttemptLaw I n W qF M).real {none}) := by
  have hc0 : 0 ≤ c := (integral_nonneg fun ω => Nat.cast_nonneg _).trans hc
  refine ⟨alg_repeat_cost n W qF hM0 (fun ω => (A.genQueries I ω n : ℝ)) hc R, ?_⟩
  have h := geom_sum_le_inv (f := (algAttemptLaw I n W qF M).real {none}) measureReal_nonneg hf R
  calc c * ∑ i ∈ Finset.range R, (algAttemptLaw I n W qF M).real {none} ^ i
      ≤ c * (1 / (1 - (algAttemptLaw I n W qF M).real {none})) :=
        mul_le_mul_of_nonneg_left h hc0
    _ = c / (1 - (algAttemptLaw I n W qF M).real {none}) := by rw [mul_one_div]

end LNFA

end CountingToSampling

#print axioms CountingToSampling.integral_repeatCost
#print axioms CountingToSampling.integral_repeatCost_le_geom
#print axioms CountingToSampling.integral_repeatCost_le_div
#print axioms CountingToSampling.repeatCost_of_first
#print axioms CountingToSampling.repeatCost_of_all_fail
#print axioms CountingToSampling.LNFA.alg_repeat_cost_eq
#print axioms CountingToSampling.LNFA.alg_repeat_cost
#print axioms CountingToSampling.LNFA.alg_repeat_cost_le_div
#print axioms CountingToSampling.LNFA.alg_repeat_queries
