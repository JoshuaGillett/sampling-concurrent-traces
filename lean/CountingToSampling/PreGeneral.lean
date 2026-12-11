import CountingToSampling.BudgetCounter

/-!
# Proposition `prop:pre` (preprocessing) in the generality of the paper

`BudgetCounter.medW_fail_le` proves Proposition `prop:pre` for a procedure whose outputs are
already valid weights (`Option (ValidW A)`), for one fixed choice `med` of a median, and with
the conversion from the number of runs to `δ₁` only for `p = 1/4`.  This file proves it as it
is stated in the paper:

* the procedure returns **a vector of real numbers `(N(q))_q` or `⊥`** (`Option (Q → ℝ)`); the
  numbers need not be valid weights, and they may be negative;
* `h₀(q)` is **any** median (`IsMedian`) of the `κ` values of `N(q)`, a run that returned `⊥`
  contributing `0` (`outVal`); the choice may depend on the outcome of the runs;
* `h = monoW h₀` (Lemma `lem:monoh`); it is valid by construction (`monoW h₀ : ValidW A`);
* `h` is `ε`-accurate except with probability `(√(4p(1-p)))^κ = (4p(1-p))^(κ/2)`, and except
  with probability `δ₁` as soon as `κ ≥ 2 ln(1/δ₁) / ln(1/(4p(1-p)))`.

## Definitions

* `outVal o q`: the value contributed by a run with output `o : Option (Q → ℝ)` at the state
  `q`: `N q` if `o = some N`, and `0` if `o = none`.
* `A.AccVec I ε N`: the vector `N : Q → ℝ` is `ε`-accurate, `(1-ε) C(q) ≤ N q ≤ (1+ε) C(q)` at
  every state.

## Results

A randomized procedure is a probability space `(Ω₀, P₀)` with an output map
`N : Ω₀ → Option (Q → ℝ)`; `κ` independent runs are the product measure on `Fin κ → Ω₀`.

* `accurate_monoW_of_majority` (deterministic): if a strict majority of `κ` outputs are
  `ε`-accurate vectors, then for **every** vector `h₀` of coordinatewise medians the weights
  `monoW h₀` are `ε`-accurate.
* `pre_general_event`: there is a measurable event of probability at least
  `1 - (√(4p(1-p)))^κ` on which every vector of coordinatewise medians gives `ε`-accurate
  weights.
* **Proposition `prop:pre`** `pre_general_fail_le`: the event that *some* vector of
  coordinatewise medians gives weights that are not `ε`-accurate has (outer) probability at
  most `(√(4p(1-p)))^κ`.  `pre_general_choice_fail_le`: hence, for every function `choose` that
  picks medians (possibly depending on the whole outcome), `monoW (choose ω)` fails to be
  `ε`-accurate with probability at most `(√(4p(1-p)))^κ`.
* `sqrt_pow_le_of_log_inv_le`: `(√x)^κ ≤ δ₁` as soon as `κ ≥ 2 ln(1/δ₁) / ln(1/x)`, `0 < x < 1`.
  **`pre_general_fail_le_delta`, `pre_general_choice_fail_le_delta`**: for `0 < p < 1/2` and
  `κ ≥ 2 ln(1/δ₁) / ln(1/(4p(1-p)))` the failure probability is at most `δ₁`.
  `pre_general_fail_zero`: for `p = 0` one run suffices (`κ ≥ 1`, failure probability `0`).
* `pre_general_law_fail_le`, `pre_general_law_fail_le_delta`, `pre_general_law_choice_fail_le`:
  the same for a procedure given by its output law `μ` on `Option (Q → ℝ)`.
* `medW_fail_le_of_general`: the statement of `BudgetCounter.medW_fail_le` (outputs in
  `Option (ValidW A)`, the fixed median `med`) is a special case.

## Modelling choices and deviations from the paper

* **The procedure** is a probability space `(Ω₀, P₀)` and a map `N : Ω₀ → Option (Q → ℝ)`.
  The only measurability hypothesis is `hN : ∀ q, Measurable fun ω₀ => outVal (N ω₀) q` (each
  coordinate of the output, with `⊥` read as `0`, is a random variable).  The hypothesis on the
  success probability is stated for the outer measure of the failure event
  `{ω₀ | ¬ ∃ N', N ω₀ = some N' ∧ AccVec ε N'}`; no measurability of that event is assumed.
* **The law form** uses the σ-algebra that `Option _` carries in this project (the discrete
  one, `instMeasurableSpaceOption`), for which every map is measurable.  The form with
  `(Ω₀, P₀, N)` is the general one.
* **"A median"**: the conclusion is quantified over all vectors `h₀` with
  `∀ q, IsMedian (fun i => outVal (N (ω i)) q) (h₀ q)`.  The event "some vector of medians
  fails" need not be measurable; the statement bounds its outer measure, and
  `pre_general_event` exhibits a measurable event that contains its complement.
* `p ≤ 1/2` is allowed in the bound `(√(4p(1-p)))^κ` (for `p = 1/2` it is `1`).  The
  logarithmic choice of `κ` is stated for `0 < p < 1/2`, where `ln(1/(4p(1-p))) > 0`; the case
  `p = 0` is `pre_general_fail_zero`.
* `h₀` is not required to be nonnegative: `monoW h₀` is valid for every `h₀ : Q → ℝ`.
* Every state is assumed reachable (`hreach`), as in `monoW_accurate`; this is the setting of
  the paper after step 1 of Algorithm 4.

There is no `sorry` and no axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

noncomputable section

namespace CountingToSampling

/-- **The choice of `κ` in Proposition `prop:pre`.**  For `0 < x < 1`,
`(√x)^κ = x^(κ/2) ≤ δ₁` as soon as `κ ≥ 2 ln(1/δ₁) / ln(1/x)`. -/
lemma sqrt_pow_le_of_log_inv_le {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {δ₁ : ℝ} (hδ : 0 < δ₁)
    {κ : ℕ} (hκ : 2 * Real.log (1 / δ₁) / Real.log (1 / x) ≤ κ) : Real.sqrt x ^ κ ≤ δ₁ := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hlx : Real.log (1 / x) = -Real.log x := by rw [one_div, Real.log_inv]
  have hlδ : Real.log (1 / δ₁) = -Real.log δ₁ := by rw [one_div, Real.log_inv]
  have hpos : 0 < -Real.log x := by
    have := Real.log_neg hx0 hx1
    linarith
  rw [hlx, hlδ, div_le_iff₀ hpos] at hκ
  rw [← Real.log_le_log_iff (pow_pos hs κ) hδ, Real.log_pow, Real.log_sqrt hx0.le]
  linarith

/-- For `0 < p < 1/2`: `0 < 4 p (1 - p) < 1`. -/
lemma four_mul_mem_Ioo {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) :
    0 < 4 * p * (1 - p) ∧ 4 * p * (1 - p) < 1 := by
  constructor
  · have : 0 < 1 - p := by linarith
    positivity
  · nlinarith [sq_pos_of_pos (show (0 : ℝ) < 1 - 2 * p by linarith)]

namespace LNFA

variable {α Q : Type*} [Finite α] [Finite Q] {A : LNFA α Q} {I : Indep α}

/-- The value contributed by a run at the state `q`: the number `N q` if the run returned the
vector `N`, and `0` if it returned `⊥`. -/
def outVal (o : Option (Q → ℝ)) (q : Q) : ℝ :=
  match o with
  | some N => N q
  | none => 0

omit [Finite Q] in
@[simp] lemma outVal_some (N : Q → ℝ) (q : Q) : outVal (some N) q = N q := rfl

omit [Finite Q] in
@[simp] lemma outVal_none (q : Q) : outVal (none : Option (Q → ℝ)) q = 0 := rfl

/-- The vector `N : Q → ℝ` is `ε`-accurate: `(1 - ε) C(q) ≤ N q ≤ (1 + ε) C(q)` at every
state. -/
def AccVec (A : LNFA α Q) (I : Indep α) (ε : ℝ) (N : Q → ℝ) : Prop :=
  ∀ q, (1 - ε) * (A.C I q : ℝ) ≤ N q ∧ N q ≤ (1 + ε) * (A.C I q : ℝ)

omit [Finite α] [Finite Q] in
/-- Valid weights are accurate iff their vector is. -/
lemma accVec_h_iff {ε : ℝ} (W : ValidW A) : A.AccVec I ε W.h ↔ Accurate I ε W := Iff.rfl

/-! ## The deterministic step -/

open Classical in
/-- **A strict majority of accurate runs certifies all coordinates at once.**  If more than
half of the `κ` outputs are `ε`-accurate vectors, then for every vector `h₀` of coordinatewise
medians (a `⊥` counting as `0`) the monotone weights `monoW h₀` are `ε`-accurate. -/
theorem accurate_monoW_of_majority (hreach : ∀ q, (A.traces I q).Nonempty) {ε : ℝ}
    (hε0 : 0 ≤ ε) {κ : ℕ} (out : Fin κ → Option (Q → ℝ))
    (hmaj : κ < 2 * #{i | ∃ N', out i = some N' ∧ A.AccVec I ε N'}) (h₀ : Q → ℝ)
    (hmed : ∀ q, IsMedian (fun i => outVal (out i) q) (h₀ q)) :
    Accurate I ε (monoW h₀ : ValidW A) := by
  refine monoW_accurate hreach hε0 fun q => median_mem_of_majority ?_ (hmed q)
  rw [Fintype.card_fin]
  refine lt_of_lt_of_le hmaj (Nat.mul_le_mul_left 2 (card_le_card ?_))
  intro i hi
  rw [mem_filter] at hi ⊢
  obtain ⟨N', hN', hacc⟩ := hi.2
  refine ⟨hi.1, ?_⟩
  rw [hN']
  exact hacc q

/-! ## Proposition `prop:pre` for a procedure on a probability space -/

section Procedure

variable {Ω₀ : Type*} [MeasurableSpace Ω₀]

/-- **Proposition `prop:pre`, event form.**  Consider a randomized procedure
`N : Ω₀ → Option (Q → ℝ)` on a probability space `P₀` that returns an `ε`-accurate vector
except with probability `p ≤ 1/2`.  For `κ` independent runs there is a measurable event of
probability at least `1 - (√(4p(1-p)))^κ` on which **every** vector `h₀` of coordinatewise
medians gives `ε`-accurate (and valid) weights `monoW h₀`. -/
theorem pre_general_event (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    (N : Ω₀ → Option (Q → ℝ)) (hN : ∀ q, Measurable fun ω₀ => outVal (N ω₀) q)
    (hreach : ∀ q, (A.traces I q).Nonempty) {ε : ℝ} (hε0 : 0 ≤ ε) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ 1 / 2)
    (hfail : P₀.real {ω₀ | ¬ ∃ N', N ω₀ = some N' ∧ A.AccVec I ε N'} ≤ p) (κ : ℕ) :
    ∃ E : Set (Fin κ → Ω₀), MeasurableSet E ∧
      1 - Real.sqrt (4 * p * (1 - p)) ^ κ ≤ (Measure.pi fun _ : Fin κ => P₀).real E ∧
      ∀ ω ∈ E, ∀ h₀ : Q → ℝ, (∀ q, IsMedian (fun i => outVal (N (ω i)) q) (h₀ q)) →
        Accurate I ε (monoW h₀ : ValidW A) := by
  have hQ : Countable Q := Finite.to_countable
  have hfail' : P₀.real {ω₀ | ∀ q, (1 - ε) * (A.C I q : ℝ) ≤ outVal (N ω₀) q
      ∧ outVal (N ω₀) q ≤ (1 + ε) * (A.C I q : ℝ)}ᶜ ≤ p := by
    refine (measureReal_mono ?_).trans hfail
    rintro ω₀ hω₀ ⟨N', hN', hacc⟩
    refine hω₀ fun q => ?_
    rw [hN']
    exact hacc q
  obtain ⟨E, hE, hprob, hmed⟩ := coordinatewise_median_event P₀
    (fun ω₀ q => outVal (N ω₀) q) hN (fun q => (1 - ε) * (A.C I q : ℝ))
    (fun q => (1 + ε) * (A.C I q : ℝ)) hp0 hp hfail' κ
  exact ⟨E, hE, hprob, fun ω hω h₀ hh₀ =>
    monoW_accurate hreach hε0 fun q => hmed ω hω q _ (hh₀ q)⟩

/-- **Proposition `prop:pre` (preprocessing), failure form.**  Under the hypotheses of
`pre_general_event`, the event that some vector of coordinatewise medians of the `κ`
independent runs gives weights `monoW h₀` that are not `ε`-accurate has (outer) probability at
most `(√(4p(1-p)))^κ = (4p(1-p))^(κ/2)`. -/
theorem pre_general_fail_le (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    (N : Ω₀ → Option (Q → ℝ)) (hN : ∀ q, Measurable fun ω₀ => outVal (N ω₀) q)
    (hreach : ∀ q, (A.traces I q).Nonempty) {ε : ℝ} (hε0 : 0 ≤ ε) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ 1 / 2)
    (hfail : P₀.real {ω₀ | ¬ ∃ N', N ω₀ = some N' ∧ A.AccVec I ε N'} ≤ p) (κ : ℕ) :
    (Measure.pi fun _ : Fin κ => P₀).real
        {ω | ¬ ∀ h₀ : Q → ℝ, (∀ q, IsMedian (fun i => outVal (N (ω i)) q) (h₀ q)) →
          Accurate I ε (monoW h₀ : ValidW A)}
      ≤ Real.sqrt (4 * p * (1 - p)) ^ κ := by
  obtain ⟨E, hE, hprob, hmed⟩ := pre_general_event (A := A) P₀ N hN hreach hε0 hp0 hp hfail κ
  have hsub : {ω : Fin κ → Ω₀ | ¬ ∀ h₀ : Q → ℝ,
      (∀ q, IsMedian (fun i => outVal (N (ω i)) q) (h₀ q)) →
        Accurate I ε (monoW h₀ : ValidW A)} ⊆ Eᶜ := fun ω hω hωE => hω (hmed ω hωE)
  have h1 := measureReal_mono (μ := Measure.pi fun _ : Fin κ => P₀) hsub
  rw [probReal_compl_eq_one_sub hE] at h1
  linarith

/-- **Proposition `prop:pre` for an arbitrary choice of medians.**  Let `choose` pick, for
every outcome `ω` of the `κ` runs and every state `q`, a median of the `κ` values at `q` (the
choice may depend on the whole outcome).  Then the weights `monoW (choose ω)` are valid, and
they are `ε`-accurate except with probability `(√(4p(1-p)))^κ`. -/
theorem pre_general_choice_fail_le (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    (N : Ω₀ → Option (Q → ℝ)) (hN : ∀ q, Measurable fun ω₀ => outVal (N ω₀) q)
    (hreach : ∀ q, (A.traces I q).Nonempty) {ε : ℝ} (hε0 : 0 ≤ ε) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ 1 / 2)
    (hfail : P₀.real {ω₀ | ¬ ∃ N', N ω₀ = some N' ∧ A.AccVec I ε N'} ≤ p) {κ : ℕ}
    (choose : (Fin κ → Ω₀) → Q → ℝ)
    (hchoose : ∀ ω q, IsMedian (fun i => outVal (N (ω i)) q) (choose ω q)) :
    (Measure.pi fun _ : Fin κ => P₀).real
        {ω | ¬ Accurate I ε (monoW (choose ω) : ValidW A)}
      ≤ Real.sqrt (4 * p * (1 - p)) ^ κ := by
  refine (measureReal_mono ?_).trans (pre_general_fail_le P₀ N hN hreach hε0 hp0 hp hfail κ)
  intro ω hω hall
  exact hω (hall (choose ω) (hchoose ω))

/-- **Proposition `prop:pre` with the number of runs of the paper.**  If the procedure returns
an `ε`-accurate vector except with probability `p`, `0 < p < 1/2`, and
`κ ≥ 2 ln(1/δ₁) / ln(1/(4p(1-p)))`, then except with probability `δ₁` every vector of
coordinatewise medians of `κ` independent runs gives `ε`-accurate weights. -/
theorem pre_general_fail_le_delta (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    (N : Ω₀ → Option (Q → ℝ)) (hN : ∀ q, Measurable fun ω₀ => outVal (N ω₀) q)
    (hreach : ∀ q, (A.traces I q).Nonempty) {ε : ℝ} (hε0 : 0 ≤ ε) {p : ℝ} (hp0 : 0 < p)
    (hp : p < 1 / 2)
    (hfail : P₀.real {ω₀ | ¬ ∃ N', N ω₀ = some N' ∧ A.AccVec I ε N'} ≤ p) {δ₁ : ℝ}
    (hδ : 0 < δ₁) {κ : ℕ}
    (hκ : 2 * Real.log (1 / δ₁) / Real.log (1 / (4 * p * (1 - p))) ≤ κ) :
    (Measure.pi fun _ : Fin κ => P₀).real
        {ω | ¬ ∀ h₀ : Q → ℝ, (∀ q, IsMedian (fun i => outVal (N (ω i)) q) (h₀ q)) →
          Accurate I ε (monoW h₀ : ValidW A)}
      ≤ δ₁ :=
  (pre_general_fail_le P₀ N hN hreach hε0 hp0.le hp.le hfail κ).trans
    (sqrt_pow_le_of_log_inv_le (four_mul_mem_Ioo hp0 hp).1 (four_mul_mem_Ioo hp0 hp).2 hδ hκ)

/-- **Proposition `prop:pre` with the number of runs of the paper, for an arbitrary choice of
medians**: `monoW (choose ω)` is `ε`-accurate with probability at least `1 - δ₁`. -/
theorem pre_general_choice_fail_le_delta (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    (N : Ω₀ → Option (Q → ℝ)) (hN : ∀ q, Measurable fun ω₀ => outVal (N ω₀) q)
    (hreach : ∀ q, (A.traces I q).Nonempty) {ε : ℝ} (hε0 : 0 ≤ ε) {p : ℝ} (hp0 : 0 < p)
    (hp : p < 1 / 2)
    (hfail : P₀.real {ω₀ | ¬ ∃ N', N ω₀ = some N' ∧ A.AccVec I ε N'} ≤ p) {δ₁ : ℝ}
    (hδ : 0 < δ₁) {κ : ℕ}
    (hκ : 2 * Real.log (1 / δ₁) / Real.log (1 / (4 * p * (1 - p))) ≤ κ)
    (choose : (Fin κ → Ω₀) → Q → ℝ)
    (hchoose : ∀ ω q, IsMedian (fun i => outVal (N (ω i)) q) (choose ω q)) :
    (Measure.pi fun _ : Fin κ => P₀).real
        {ω | ¬ Accurate I ε (monoW (choose ω) : ValidW A)}
      ≤ δ₁ :=
  (pre_general_choice_fail_le P₀ N hN hreach hε0 hp0.le hp.le hfail choose hchoose).trans
    (sqrt_pow_le_of_log_inv_le (four_mul_mem_Ioo hp0 hp).1 (four_mul_mem_Ioo hp0 hp).2 hδ hκ)

/-- **The case `p = 0`**: if the procedure returns an `ε`-accurate vector almost surely, one
run suffices: for `κ ≥ 1` the failure event has probability `0`. -/
theorem pre_general_fail_zero (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    (N : Ω₀ → Option (Q → ℝ)) (hN : ∀ q, Measurable fun ω₀ => outVal (N ω₀) q)
    (hreach : ∀ q, (A.traces I q).Nonempty) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hfail : P₀.real {ω₀ | ¬ ∃ N', N ω₀ = some N' ∧ A.AccVec I ε N'} ≤ 0) {κ : ℕ}
    (hκ : 1 ≤ κ) :
    (Measure.pi fun _ : Fin κ => P₀).real
        {ω | ¬ ∀ h₀ : Q → ℝ, (∀ q, IsMedian (fun i => outVal (N (ω i)) q) (h₀ q)) →
          Accurate I ε (monoW h₀ : ValidW A)}
      = 0 := by
  have h := pre_general_fail_le (A := A) P₀ N hN hreach hε0 le_rfl (by norm_num) hfail κ
  have h0 : Real.sqrt (4 * 0 * (1 - 0)) = 0 := by simp
  rw [h0, zero_pow (by omega)] at h
  exact le_antisymm h measureReal_nonneg

end Procedure

/-! ## Proposition `prop:pre` for a procedure given by its output law -/

/-- **Proposition `prop:pre` for an output law.**  Let `μ` be the output law, on
`Option (Q → ℝ)`, of a procedure that returns an `ε`-accurate vector except with probability
`p ≤ 1/2`.  For `κ` independent runs, the event that some vector of coordinatewise medians
gives weights that are not `ε`-accurate has probability at most `(√(4p(1-p)))^κ`. -/
theorem pre_general_law_fail_le (μ : Measure (Option (Q → ℝ))) [IsProbabilityMeasure μ]
    (hreach : ∀ q, (A.traces I q).Nonempty) {ε : ℝ} (hε0 : 0 ≤ ε) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ 1 / 2) (hμ : μ.real {o | ¬ ∃ N', o = some N' ∧ A.AccVec I ε N'} ≤ p) (κ : ℕ) :
    (Measure.pi fun _ : Fin κ => μ).real
        {out | ¬ ∀ h₀ : Q → ℝ, (∀ q, IsMedian (fun i => outVal (out i) q) (h₀ q)) →
          Accurate I ε (monoW h₀ : ValidW A)}
      ≤ Real.sqrt (4 * p * (1 - p)) ^ κ :=
  pre_general_fail_le μ (fun o => o) (fun _ => measurable_from_top) hreach hε0 hp0 hp hμ κ

/-- **Proposition `prop:pre` for an output law, with the number of runs of the paper**:
`0 < p < 1/2` and `κ ≥ 2 ln(1/δ₁) / ln(1/(4p(1-p)))` give failure probability at most `δ₁`. -/
theorem pre_general_law_fail_le_delta (μ : Measure (Option (Q → ℝ))) [IsProbabilityMeasure μ]
    (hreach : ∀ q, (A.traces I q).Nonempty) {ε : ℝ} (hε0 : 0 ≤ ε) {p : ℝ} (hp0 : 0 < p)
    (hp : p < 1 / 2) (hμ : μ.real {o | ¬ ∃ N', o = some N' ∧ A.AccVec I ε N'} ≤ p) {δ₁ : ℝ}
    (hδ : 0 < δ₁) {κ : ℕ}
    (hκ : 2 * Real.log (1 / δ₁) / Real.log (1 / (4 * p * (1 - p))) ≤ κ) :
    (Measure.pi fun _ : Fin κ => μ).real
        {out | ¬ ∀ h₀ : Q → ℝ, (∀ q, IsMedian (fun i => outVal (out i) q) (h₀ q)) →
          Accurate I ε (monoW h₀ : ValidW A)}
      ≤ δ₁ :=
  pre_general_fail_le_delta μ (fun o => o) (fun _ => measurable_from_top) hreach hε0 hp0 hp hμ
    hδ hκ

/-- **Proposition `prop:pre` for an output law and an arbitrary choice of medians.** -/
theorem pre_general_law_choice_fail_le (μ : Measure (Option (Q → ℝ)))
    [IsProbabilityMeasure μ] (hreach : ∀ q, (A.traces I q).Nonempty) {ε : ℝ} (hε0 : 0 ≤ ε)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2)
    (hμ : μ.real {o | ¬ ∃ N', o = some N' ∧ A.AccVec I ε N'} ≤ p) {κ : ℕ}
    (choose : (Fin κ → Option (Q → ℝ)) → Q → ℝ)
    (hchoose : ∀ out q, IsMedian (fun i => outVal (out i) q) (choose out q)) :
    (Measure.pi fun _ : Fin κ => μ).real
        {out | ¬ Accurate I ε (monoW (choose out) : ValidW A)}
      ≤ Real.sqrt (4 * p * (1 - p)) ^ κ :=
  pre_general_choice_fail_le μ (fun o => o) (fun _ => measurable_from_top) hreach hε0 hp0 hp hμ
    choose hchoose

/-! ## The statement for valid weights and the fixed median is a special case -/

omit [Finite α] [Finite Q] in
/-- The value of a run that returns valid weights, as a value of a run that returns a
vector. -/
lemma runVal_eq_outVal (o : Option (ValidW A)) (q : Q) :
    runVal o q = outVal (o.map ValidW.h) q := by
  cases o <;> rfl

/-- **`BudgetCounter.medW_fail_le` from the general proposition**: for a procedure whose
outputs are valid weights or `⊥`, and the fixed choice `med` of medians, the weights `medW` of
`κ` independent runs are `ε`-accurate except with probability `(√(4p(1-p)))^κ`. -/
theorem medW_fail_le_of_general (μ : Measure (Option (ValidW A))) [IsProbabilityMeasure μ]
    (hreach : ∀ q, (A.traces I q).Nonempty) {ε : ℝ} (hε0 : 0 ≤ ε) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ 1 / 2) (hμ : μ.real {o | ¬ ∃ W, o = some W ∧ Accurate I ε W} ≤ p) (κ : ℕ) :
    (Measure.pi fun _ : Fin κ => μ).real {out | ¬ Accurate I ε (medW out)}
      ≤ Real.sqrt (4 * p * (1 - p)) ^ κ := by
  have hfail : μ.real {o | ¬ ∃ N', o.map ValidW.h = some N' ∧ A.AccVec I ε N'} ≤ p := by
    refine (measureReal_mono ?_).trans hμ
    rintro o ho ⟨W, rfl, hacc⟩
    exact ho ⟨W.h, rfl, hacc⟩
  have h := pre_general_choice_fail_le (A := A) (I := I) μ (fun o => o.map ValidW.h)
    (fun _ => Measurable.of_discrete) hreach hε0 hp0 hp hfail (κ := κ)
    (fun out q => med fun i => outVal ((out i).map ValidW.h) q) (fun _ _ => isMedian_med _)
  refine le_trans (le_of_eq ?_) h
  congr 1
  ext out
  have hfun : medH out = fun q => med fun i => outVal ((out i).map ValidW.h) q := by
    funext q
    unfold medH
    simp_rw [runVal_eq_outVal]
  show ¬ Accurate I ε (monoW (medH out)) ↔ _
  rw [hfun]
  exact Iff.rfl

end LNFA

end CountingToSampling

#print axioms CountingToSampling.sqrt_pow_le_of_log_inv_le
#print axioms CountingToSampling.LNFA.accurate_monoW_of_majority
#print axioms CountingToSampling.LNFA.pre_general_event
#print axioms CountingToSampling.LNFA.pre_general_fail_le
#print axioms CountingToSampling.LNFA.pre_general_choice_fail_le
#print axioms CountingToSampling.LNFA.pre_general_fail_le_delta
#print axioms CountingToSampling.LNFA.pre_general_choice_fail_le_delta
#print axioms CountingToSampling.LNFA.pre_general_fail_zero
#print axioms CountingToSampling.LNFA.pre_general_law_fail_le
#print axioms CountingToSampling.LNFA.pre_general_law_fail_le_delta
#print axioms CountingToSampling.LNFA.pre_general_law_choice_fail_le
#print axioms CountingToSampling.LNFA.medW_fail_le_of_general
