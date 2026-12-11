import CountingToSampling.Median

/-!
# Majority amplification for independent, not necessarily identically distributed trials

Lemma `lem:maj` of the paper is stated for `κ` *independent* trials, each successful with
probability at least `1 - p`.  `Median.majority_fail` proves it for the product of `κ` copies of
one probability space with one event.  This file proves it in the generality of the paper: the
trials live on probability spaces `P i` (`i : Fin κ`) that may all be different, with events
`Good i`, and the joint law is the product measure `Measure.pi P`.

## Results

* `majority_fail_indep_aux`: the Chernoff bound with a free parameter `s ≥ 1`,
  `Pr[at most half of the trials are good] ≤ ((1 - p)/s + p s)^κ`.
* **Lemma `lem:maj`** `majority_fail_indep`: if `(P i) (Good i)ᶜ ≤ p` for every `i` and
  `p ≤ 1/2`, then
  `(Measure.pi P) {ω | 2 · #{i | ω i ∈ Good i} ≤ κ} ≤ (√(4 p (1 - p)))^κ`
  (the form of `majority_fail`).  `majority_fail_indep_failures`: the same event written as
  "at least half of the trials fail", `κ ≤ 2 · #{i | ω i ∉ Good i}`.
  `majority_fail_indep_rpow`: the bound written as `(4 p (1 - p))^(κ/2)` with a real exponent
  (`sqrt_pow_eq_rpow_half`).
* The two rates quoted in the remark on the published analysis (Appendix, "Median of means"):
  `sqrt_four_mul_pow_le_exp`: `(4 p (1 - p))^(κ/2) ≤ exp(-κ (1 - 2p)² / 2)` for every real `p`
  (this is the rate that Hoeffding's inequality with deviation `κ (1/2 - p)` gives), and
  `sqrt_four_mul_pow_le_exp_eighth`: `≤ exp(-κ/8)` for `p ≤ 1/4`.
* **The median of `κ` independent batch results.**  `median_fail_indep`: let `X i` be a real
  random variable on `P i` (the result of batch `i`) that falls outside `[lo, hi]` with
  probability at most `p ≤ 1/2`.  Then, under `Measure.pi P`, the event that *some* median of
  the `κ` values falls outside `[lo, hi]` has probability at most `(√(4 p (1 - p)))^κ`;
  `median_fail_indep_hoeffding`: at most `exp(-κ (1 - 2p)² / 2)`;
  `median_fail_indep_eighth`: at most `exp(-κ/8)` if `p ≤ 1/4`.
  `median_fail_indep_of_good` is the same with an arbitrary measurable family of "good" events
  that force the value into `[lo, hi]`.

## Modelling choices and deviations from the paper

* Independence of the trials is the product measure `Measure.pi P` on `∀ i, Ω i`; trial `i`
  is a function of coordinate `i`.  The spaces `Ω i` lie in one universe.
* "At least half fail" is the event `2 · #{i | ω i ∈ Good i} ≤ κ` (at most half succeed), which
  is the same event as `κ ≤ 2 · #{i | ω i ∉ Good i}` (`majority_fail_indep_failures`).
* The hypothesis is `p ≤ 1/2` (the paper has `p < 1/2`; for `p = 1/2` the bound is `1`), and
  `0 ≤ p`, which follows from the hypothesis on the trials as soon as `κ ≥ 1`.
* `(4 p (1 - p))^(κ/2)` is written `(√(4 p (1 - p)))^κ` with a natural exponent, as in
  `majority_fail`; `sqrt_pow_eq_rpow_half` identifies the two.
* The bounds `exp(-κ (1 - 2p)² / 2)` and `exp(-κ/8)` are derived from the Chernoff bound of
  `lem:maj`, which is at least as strong as Hoeffding's inequality here; Hoeffding's inequality
  itself is not used.
* In `median_fail_indep` the event "some median is outside `[lo, hi]`" need not be measurable;
  the statement is about its outer measure (as in `coordinatewise_median_fail`).  It is
  contained in the measurable event "at most half of the batches are in `[lo, hi]`".

There is no `sorry` and no axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

noncomputable section

namespace CountingToSampling

/-! ## Arithmetic -/

private lemma one_le_inv_pow_mul_pow_indep {s : ℝ} (hs : 1 ≤ s) {G W : ℕ} (h : G ≤ W) :
    1 ≤ s⁻¹ ^ G * s ^ W := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have hs0 : s ≠ 0 := by linarith
  rw [pow_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hs0, one_pow, one_mul]
  exact one_le_pow₀ hs

private lemma sqrt_param_identity_indep {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    b ^ 2 * (b / a)⁻¹ + a ^ 2 * (b / a) = 2 * a * b := by
  field_simp
  ring

/-- The optimal parameter of the Chernoff bound: for `0 < p < 1` and `s = √((1 - p) / p)`,
`(1 - p) / s + p s = √(4 p (1 - p))`. -/
lemma chernoff_param_value {p : ℝ} (hppos : 0 < p) (hp1 : p < 1) :
    (1 - p) * (Real.sqrt ((1 - p) / p))⁻¹ + p * Real.sqrt ((1 - p) / p)
      = Real.sqrt (4 * p * (1 - p)) := by
  have h1p : 0 < 1 - p := by linarith
  have ha : 0 < Real.sqrt p := Real.sqrt_pos.2 hppos
  have hb : 0 < Real.sqrt (1 - p) := Real.sqrt_pos.2 h1p
  have key := sqrt_param_identity_indep ha hb
  rw [Real.sq_sqrt h1p.le, Real.sq_sqrt hppos.le] at key
  have hsq : 4 * p * (1 - p) = (2 * Real.sqrt p * Real.sqrt (1 - p)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hppos.le, Real.sq_sqrt h1p.le]
    ring
  rw [Real.sqrt_div h1p.le, key, hsq, Real.sqrt_sq (by positivity)]

/-- `(√x)^κ = x^(κ/2)`: the bound of Lemma `lem:maj` in the form of the paper. -/
lemma sqrt_pow_eq_rpow_half {x : ℝ} (hx : 0 ≤ x) (κ : ℕ) :
    Real.sqrt x ^ κ = x ^ ((κ : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1
  ring

/-- `√(4 p (1 - p)) ≤ exp(-(1 - 2p)² / 2)`, since `4 p (1 - p) = 1 - (1 - 2p)²`. -/
lemma sqrt_four_mul_le_exp (p : ℝ) :
    Real.sqrt (4 * p * (1 - p)) ≤ Real.exp (-((1 - 2 * p) ^ 2 / 2)) := by
  rw [Real.sqrt_le_iff]
  refine ⟨(Real.exp_pos _).le, ?_⟩
  have h2 : Real.exp (-((1 - 2 * p) ^ 2 / 2)) ^ 2 = Real.exp (-(1 - 2 * p) ^ 2) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [h2]
  have h := Real.add_one_le_exp (-(1 - 2 * p) ^ 2)
  nlinarith

/-- **The Hoeffding rate.**  `(4 p (1 - p))^(κ/2) ≤ exp(-κ (1 - 2p)² / 2)`: the bound of
Lemma `lem:maj` is at most the bound that Hoeffding's inequality gives for the number of
failures exceeding its mean by `κ (1/2 - p)`. -/
theorem sqrt_four_mul_pow_le_exp (p : ℝ) (κ : ℕ) :
    Real.sqrt (4 * p * (1 - p)) ^ κ ≤ Real.exp (-((κ : ℝ) * (1 - 2 * p) ^ 2 / 2)) := by
  have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (sqrt_four_mul_le_exp p) κ
  rw [← Real.exp_natCast_mul] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  ring

/-- **The rate for `p ≤ 1/4`.**  `(4 p (1 - p))^(κ/2) ≤ exp(-κ/8)`. -/
theorem sqrt_four_mul_pow_le_exp_eighth {p : ℝ} (hp : p ≤ 1 / 4) (κ : ℕ) :
    Real.sqrt (4 * p * (1 - p)) ^ κ ≤ Real.exp (-(κ : ℝ) / 8) := by
  refine (sqrt_four_mul_pow_le_exp p κ).trans (Real.exp_le_exp.2 ?_)
  have hκ : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have h1 : (1 : ℝ) / 4 ≤ (1 - 2 * p) ^ 2 := by nlinarith
  nlinarith [mul_nonneg hκ (sub_nonneg.2 h1)]

/-! ## Lemma `lem:maj` for independent trials -/

section MajorityIndep

variable {κ : ℕ} {Ω : Fin κ → Type*} [∀ i, MeasurableSpace (Ω i)]

open Classical in
/-- Chernoff-type bound with a free parameter `s ≥ 1` for independent trials on different
probability spaces: if trial `i` fails with probability at most `p`, the probability that at
most half of the `κ` trials are good is at most `((1 - p) / s + p s) ^ κ`. -/
theorem majority_fail_indep_aux (P : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
    {Good : ∀ i, Set (Ω i)} (hGood : ∀ i, MeasurableSet (Good i)) {p : ℝ}
    (hfail : ∀ i, (P i).real (Good i)ᶜ ≤ p) {s : ℝ} (hs : 1 ≤ s) :
    (Measure.pi P).real {ω | 2 * #{i | ω i ∈ Good i} ≤ κ}
      ≤ ((1 - p) * s⁻¹ + p * s) ^ κ := by
  have hs0 : 0 < s := by linarith
  have hinv : s⁻¹ ≤ s := (inv_le_one_of_one_le₀ hs).trans hs
  -- the weight of trial `i`: `1 / s` if good, `s` if bad
  set g : ∀ i, Ω i → ℝ := fun i x => if x ∈ Good i then s⁻¹ else s with hg
  have hgpos : ∀ i x, 0 < g i x := by
    intro i x
    simp only [hg]
    split_ifs <;> positivity
  have hgmeas : ∀ i, Measurable (g i) := fun i =>
    Measurable.ite (hGood i) measurable_const measurable_const
  have hgint : ∀ i, Integrable (g i) (P i) := by
    intro i
    refine Integrable.of_bound (hgmeas i).aestronglyMeasurable s
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (hgpos i x)]
    simp only [hg]
    split_ifs
    · exact hinv
    · exact le_rfl
  have hint : ∀ i, ∫ x, g i x ∂(P i)
      = (1 - (P i).real (Good i)ᶜ) * s⁻¹ + (P i).real (Good i)ᶜ * s := by
    intro i
    rw [← integral_add_compl (hGood i) (hgint i)]
    have h1 : ∫ x in Good i, g i x ∂(P i) = ∫ _x in Good i, s⁻¹ ∂(P i) :=
      setIntegral_congr_fun (hGood i) fun x hx => by simp only [hg, ite_eq_left hx]
    have h2 : ∫ x in (Good i)ᶜ, g i x ∂(P i) = ∫ _x in (Good i)ᶜ, s ∂(P i) :=
      setIntegral_congr_fun (hGood i).compl fun x hx => by
        simp only [hg, ite_eq_right (show x ∉ Good i from hx)]
    have h3 : (P i).real (Good i) = 1 - (P i).real (Good i)ᶜ := by
      rw [probReal_compl_eq_one_sub (hGood i)]
      ring
    rw [h1, h2, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, h3]
  -- every factor is at most the factor of a trial that fails with probability exactly `p`
  have hle : ∀ i, ∫ x, g i x ∂(P i) ≤ (1 - p) * s⁻¹ + p * s := by
    intro i
    rw [hint i]
    have := mul_nonneg (sub_nonneg.2 (hfail i)) (sub_nonneg.2 hinv)
    linarith
  have hnn : ∀ i, 0 ≤ ∫ x, g i x ∂(P i) := fun i => integral_nonneg fun x => (hgpos i x).le
  -- the weight of the `κ` trials is the product of the weights
  set F : (∀ i, Ω i) → ℝ := fun ω => ∏ i, g i (ω i) with hF
  have hFint : Integrable F (Measure.pi P) := Integrable.fintype_prod_dep hgint
  have hFnonneg : ∀ ω, 0 ≤ F ω := fun ω => prod_nonneg fun i _ => (hgpos _ _).le
  have hintF : ∫ ω, F ω ∂(Measure.pi P) ≤ ((1 - p) * s⁻¹ + p * s) ^ κ := by
    rw [hF, integral_fintype_prod_eq_prod]
    calc ∏ i, ∫ x, g i x ∂(P i) ≤ ∏ _i : Fin κ, ((1 - p) * s⁻¹ + p * s) :=
          prod_le_prod₀ (fun i _ => hnn i) (fun i _ => hle i)
      _ = ((1 - p) * s⁻¹ + p * s) ^ κ := by rw [prod_const, card_univ, Fintype.card_fin]
  -- on the bad event the weight is at least one
  have hsub : {ω : ∀ i, Ω i | 2 * #{i | ω i ∈ Good i} ≤ κ} ⊆ {ω | 1 ≤ F ω} := by
    intro ω hω
    change 2 * #{i | ω i ∈ Good i} ≤ κ at hω
    change 1 ≤ F ω
    have hprod : F ω = s⁻¹ ^ #{i | ω i ∈ Good i} * s ^ #{i | ¬ ω i ∈ Good i} := by
      simp only [hF, hg]
      rw [prod_ite, prod_const, prod_const]
    have hcard := card_filter_add_card_filter_not (s := (univ : Finset (Fin κ)))
      (fun i => ω i ∈ Good i)
    rw [card_univ, Fintype.card_fin] at hcard
    rw [hprod]
    exact one_le_inv_pow_mul_pow_indep hs (by omega)
  calc (Measure.pi P).real {ω | 2 * #{i | ω i ∈ Good i} ≤ κ}
      ≤ (Measure.pi P).real {ω | 1 ≤ F ω} := measureReal_mono hsub
    _ = 1 * (Measure.pi P).real {ω | 1 ≤ F ω} := (one_mul _).symm
    _ ≤ ∫ ω, F ω ∂(Measure.pi P) :=
        mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hFnonneg) hFint 1
    _ ≤ _ := hintF

open Classical in
/-- **Lemma `lem:maj` (majority) for independent trials.**  Let trial `i` live on the
probability space `P i` and be good on the event `Good i`, with `(P i) (Good i)ᶜ ≤ p ≤ 1/2`.
Under the product measure, the probability that at most half of the `κ` trials are good (that
is, at least half fail) is at most `(√(4 p (1 - p)))^κ = (4 p (1 - p))^(κ/2)`. -/
theorem majority_fail_indep (P : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
    {Good : ∀ i, Set (Ω i)} (hGood : ∀ i, MeasurableSet (Good i)) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ 1 / 2) (hfail : ∀ i, (P i).real (Good i)ᶜ ≤ p) :
    (Measure.pi P).real {ω | 2 * #{i | ω i ∈ Good i} ≤ κ}
      ≤ Real.sqrt (4 * p * (1 - p)) ^ κ := by
  rcases hp0.eq_or_lt with hp00 | hppos
  · -- `p = 0`: the bound is `0 ^ κ`
    rcases Nat.eq_zero_or_pos κ with hκ | hκ
    · have h1 : Real.sqrt (4 * p * (1 - p)) ^ κ = 1 := by rw [hκ, pow_zero]
      rw [h1]
      exact measureReal_le_one
    · have h0 : Real.sqrt (4 * p * (1 - p)) = 0 := by
        rw [← hp00]
        simp
      rw [h0, zero_pow hκ.ne']
      by_contra hpos
      rw [not_le] at hpos
      have hx1 : (Measure.pi P).real {ω | 2 * #{i | ω i ∈ Good i} ≤ κ} ≤ 1 :=
        measureReal_le_one
      have hs : (1 : ℝ) ≤ 2 / (Measure.pi P).real {ω | 2 * #{i | ω i ∈ Good i} ≤ κ} := by
        rw [le_div_iff₀ hpos]
        linarith
      have h := majority_fail_indep_aux P hGood hfail hs
      rw [← hp00, sub_zero, one_mul, zero_mul, add_zero, inv_div] at h
      have h3 : ((Measure.pi P).real {ω | 2 * #{i | ω i ∈ Good i} ≤ κ} / 2) ^ κ
          ≤ (Measure.pi P).real {ω | 2 * #{i | ω i ∈ Good i} ≤ κ} / 2 :=
        pow_le_of_le_one (by positivity) (by linarith) hκ.ne'
      linarith
  · -- `p > 0`: take `s = √((1 - p) / p)`
    have hs1 : 1 ≤ Real.sqrt ((1 - p) / p) := by
      rw [Real.one_le_sqrt, le_div_iff₀ hppos]
      linarith
    refine (majority_fail_indep_aux P hGood hfail hs1).trans (le_of_eq ?_)
    rw [chernoff_param_value hppos (by linarith)]

open Classical in
/-- **Lemma `lem:maj`, in the words of the paper**: at least half of the `κ` independent trials
fail with probability at most `(√(4 p (1 - p)))^κ`. -/
theorem majority_fail_indep_failures (P : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (P i)] {Good : ∀ i, Set (Ω i)}
    (hGood : ∀ i, MeasurableSet (Good i)) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2)
    (hfail : ∀ i, (P i).real (Good i)ᶜ ≤ p) :
    (Measure.pi P).real {ω | κ ≤ 2 * #{i | ω i ∉ Good i}}
      ≤ Real.sqrt (4 * p * (1 - p)) ^ κ := by
  refine (measureReal_mono ?_).trans (majority_fail_indep P hGood hp0 hp hfail)
  intro ω hω
  change κ ≤ 2 * #{i | ω i ∉ Good i} at hω
  change 2 * #{i | ω i ∈ Good i} ≤ κ
  have hcard := card_filter_add_card_filter_not (s := (univ : Finset (Fin κ)))
    (fun i => ω i ∈ Good i)
  rw [card_univ, Fintype.card_fin] at hcard
  omega

open Classical in
/-- **Lemma `lem:maj` with the bound written as in the paper**, `(4 p (1 - p))^(κ/2)`. -/
theorem majority_fail_indep_rpow (P : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
    {Good : ∀ i, Set (Ω i)} (hGood : ∀ i, MeasurableSet (Good i)) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ 1 / 2) (hfail : ∀ i, (P i).real (Good i)ᶜ ≤ p) :
    (Measure.pi P).real {ω | κ ≤ 2 * #{i | ω i ∉ Good i}}
      ≤ (4 * p * (1 - p)) ^ ((κ : ℝ) / 2) := by
  have h := majority_fail_indep_failures P hGood hp0 hp hfail
  rwa [sqrt_pow_eq_rpow_half (by nlinarith)] at h

/-! ## The median of `κ` independent batch results -/

omit [∀ i, MeasurableSpace (Ω i)] in
open Classical in
/-- If a strict majority of the trials is good, and a good trial has its value in `[lo, hi]`,
then every median of the `κ` values lies in `[lo, hi]`. -/
theorem median_mem_of_majority_good (X : ∀ i, Ω i → ℝ) (lo hi : ℝ) (Good : ∀ i, Set (Ω i))
    (hG : ∀ i x, x ∈ Good i → lo ≤ X i x ∧ X i x ≤ hi) (ω : ∀ i, Ω i)
    (hmaj : κ < 2 * #{i | ω i ∈ Good i}) (m : ℝ) (hm : IsMedian (fun i => X i (ω i)) m) :
    lo ≤ m ∧ m ≤ hi := by
  refine median_mem_of_majority ?_ hm
  rw [Fintype.card_fin]
  refine lt_of_lt_of_le hmaj (Nat.mul_le_mul_left 2 (card_le_card ?_))
  intro i hi
  rw [mem_filter] at hi ⊢
  exact ⟨hi.1, hG i _ hi.2⟩

open Classical in
/-- **A median of `κ` independent results, with arbitrary good events.**  If trial `i` is good
except with probability `p ≤ 1/2` and a good trial has its value `X i` in `[lo, hi]`, then the
event that some median of the `κ` values is outside `[lo, hi]` has (outer) probability at most
`(√(4 p (1 - p)))^κ`. -/
theorem median_fail_indep_of_good (P : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
    (X : ∀ i, Ω i → ℝ) (lo hi : ℝ) {Good : ∀ i, Set (Ω i)}
    (hGood : ∀ i, MeasurableSet (Good i)) (hG : ∀ i x, x ∈ Good i → lo ≤ X i x ∧ X i x ≤ hi)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) (hfail : ∀ i, (P i).real (Good i)ᶜ ≤ p) :
    (Measure.pi P).real {ω | ¬ ∀ m, IsMedian (fun i => X i (ω i)) m → lo ≤ m ∧ m ≤ hi}
      ≤ Real.sqrt (4 * p * (1 - p)) ^ κ := by
  refine (measureReal_mono ?_).trans (majority_fail_indep P hGood hp0 hp hfail)
  intro ω hω
  by_contra hmaj
  have hmaj' : κ < 2 * #{i | ω i ∈ Good i} := not_le.1 hmaj
  exact hω fun m hm => median_mem_of_majority_good X lo hi Good hG ω hmaj' m hm

/-- **The median of `κ` independent batch results fails with probability at most
`(4 p (1 - p))^(κ/2)`.**  Batch `i` has the result `X i` on the probability space `P i`, and
`X i` is outside `[lo, hi]` with probability at most `p ≤ 1/2`.  Under the product measure, the
event that some median of the `κ` results is outside `[lo, hi]` has (outer) probability at most
`(√(4 p (1 - p)))^κ`. -/
theorem median_fail_indep (P : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
    (X : ∀ i, Ω i → ℝ) (hX : ∀ i, Measurable (X i)) (lo hi : ℝ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ 1 / 2) (hfail : ∀ i, (P i).real {x | ¬ (lo ≤ X i x ∧ X i x ≤ hi)} ≤ p) :
    (Measure.pi P).real {ω | ¬ ∀ m, IsMedian (fun i => X i (ω i)) m → lo ≤ m ∧ m ≤ hi}
      ≤ Real.sqrt (4 * p * (1 - p)) ^ κ :=
  median_fail_indep_of_good P X lo hi (Good := fun i => X i ⁻¹' Set.Icc lo hi)
    (fun i => hX i measurableSet_Icc) (fun _ _ hx => hx) hp0 hp hfail

/-- **The Hoeffding rate for the median of `κ` independent batch results**: under the
hypotheses of `median_fail_indep`, the median fails with probability at most
`exp(-κ (1 - 2p)² / 2)`. -/
theorem median_fail_indep_hoeffding (P : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
    (X : ∀ i, Ω i → ℝ) (hX : ∀ i, Measurable (X i)) (lo hi : ℝ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ 1 / 2) (hfail : ∀ i, (P i).real {x | ¬ (lo ≤ X i x ∧ X i x ≤ hi)} ≤ p) :
    (Measure.pi P).real {ω | ¬ ∀ m, IsMedian (fun i => X i (ω i)) m → lo ≤ m ∧ m ≤ hi}
      ≤ Real.exp (-((κ : ℝ) * (1 - 2 * p) ^ 2 / 2)) :=
  (median_fail_indep P X hX lo hi hp0 hp hfail).trans (sqrt_four_mul_pow_le_exp p κ)

/-- **The correct rate for `p ≤ 1/4`**: if every batch result is outside `[lo, hi]` with
probability at most `p ≤ 1/4`, the median of `κ` independent batch results fails with
probability at most `exp(-κ/8)`. -/
theorem median_fail_indep_eighth (P : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
    (X : ∀ i, Ω i → ℝ) (hX : ∀ i, Measurable (X i)) (lo hi : ℝ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ 1 / 4) (hfail : ∀ i, (P i).real {x | ¬ (lo ≤ X i x ∧ X i x ≤ hi)} ≤ p) :
    (Measure.pi P).real {ω | ¬ ∀ m, IsMedian (fun i => X i (ω i)) m → lo ≤ m ∧ m ≤ hi}
      ≤ Real.exp (-(κ : ℝ) / 8) :=
  (median_fail_indep P X hX lo hi hp0 (by linarith) hfail).trans
    (sqrt_four_mul_pow_le_exp_eighth hp κ)

end MajorityIndep

end CountingToSampling

#print axioms CountingToSampling.majority_fail_indep_aux
#print axioms CountingToSampling.majority_fail_indep
#print axioms CountingToSampling.majority_fail_indep_failures
#print axioms CountingToSampling.majority_fail_indep_rpow
#print axioms CountingToSampling.sqrt_four_mul_pow_le_exp
#print axioms CountingToSampling.sqrt_four_mul_pow_le_exp_eighth
#print axioms CountingToSampling.median_fail_indep_of_good
#print axioms CountingToSampling.median_fail_indep
#print axioms CountingToSampling.median_fail_indep_hoeffding
#print axioms CountingToSampling.median_fail_indep_eighth
