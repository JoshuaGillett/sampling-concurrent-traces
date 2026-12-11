import Mathlib

/-!
# Amplification by coordinatewise medians

* `IsMedian f m`: at most half of the values of `f` lie strictly below `m` and at most half
  strictly above.
* `median_mem_of_majority`: if a strict majority of the values lies in `[lo, hi]`, so does every
  median.  `exists_isMedian`: medians exist.
* `majority_fail`: if one run is bad with probability at most `p ≤ 1/2`, then among `ξ`
  independent runs at most half are good with probability at most `(√(4p(1-p)))^ξ`.
* `coordinatewise_median_fail` / `coordinatewise_median`: with probability at least
  `1 - (√(4p(1-p)))^ξ`, simultaneously for every coordinate `q`, every median of the `ξ` values
  of coordinate `q` lies in `[lo q, hi q]` (no union bound over the coordinates).
* `coordinatewise_median_event`: the same, witnessed by an explicit *measurable* event
  (`measurableSet_majority_bad`), so that no measurability of the set of "all medians are in
  range" is needed.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

noncomputable section

namespace CountingToSampling

/-! ## Medians -/

section Median

variable {ι : Type*} [Fintype ι]

/-- `m` is a median of the finite family `f`: at most half of the values lie strictly below `m`
and at most half lie strictly above `m`. -/
def IsMedian (f : ι → ℝ) (m : ℝ) : Prop :=
  2 * #{i | f i < m} ≤ Fintype.card ι ∧ 2 * #{i | m < f i} ≤ Fintype.card ι

/-- If a strict majority of the values lies in `[lo, hi]`, then so does every median. -/
theorem median_mem_of_majority {f : ι → ℝ} {lo hi m : ℝ}
    (hmaj : Fintype.card ι < 2 * #{i | lo ≤ f i ∧ f i ≤ hi}) (hm : IsMedian f m) :
    lo ≤ m ∧ m ≤ hi := by
  constructor
  · by_contra h
    rw [not_le] at h
    have hsub : ({i | lo ≤ f i ∧ f i ≤ hi} : Finset ι) ⊆ ({i | m < f i} : Finset ι) := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      exact lt_of_lt_of_le h hi.1
    have h1 := card_le_card hsub
    have h2 := hm.2
    omega
  · by_contra h
    rw [not_le] at h
    have hsub : ({i | lo ≤ f i ∧ f i ≤ hi} : Finset ι) ⊆ ({i | f i < m} : Finset ι) := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      exact lt_of_le_of_lt hi.2 h
    have h1 := card_le_card hsub
    have h2 := hm.1
    omega

/-- Every nonempty finite family of reals has a median (a suitable order statistic: the least
value `v` of `f` such that at least half of the values are `≤ v`). -/
theorem exists_isMedian [Nonempty ι] (f : ι → ℝ) : ∃ m, IsMedian f m := by
  classical
  -- candidates: indices `j` such that at least half of the values are `≤ f j`
  let C : Finset ι := {j | Fintype.card ι ≤ 2 * #{i | f i ≤ f j}}
  have hC : C.Nonempty := by
    obtain ⟨j, -, hj⟩ := exists_max_image (univ : Finset ι) f univ_nonempty
    refine ⟨j, ?_⟩
    simp only [C, mem_filter, mem_univ, true_and]
    have hall : ({i | f i ≤ f j} : Finset ι) = univ :=
      filter_true_of_mem fun i _ => hj i (mem_univ i)
    rw [hall, card_univ]
    omega
  obtain ⟨j, hjC, hjmin⟩ := exists_min_image C f hC
  have hj : Fintype.card ι ≤ 2 * #{i | f i ≤ f j} := by
    simpa only [C, mem_filter, mem_univ, true_and] using hjC
  refine ⟨f j, ?_, ?_⟩
  · -- at most half of the values are `< f j`, by minimality of `f j`
    by_cases hB : ({i | f i < f j} : Finset ι).Nonempty
    · obtain ⟨k, hkB, hkmax⟩ := exists_max_image _ f hB
      have hkj : f k < f j := (mem_filter.1 hkB).2
      have hsub : ({i | f i < f j} : Finset ι) ⊆ ({i | f i ≤ f k} : Finset ι) := by
        intro i hi
        simp only [mem_filter, mem_univ, true_and]
        exact hkmax i hi
      have h1 := card_le_card hsub
      have hkC : k ∉ C := fun hk => absurd (hjmin k hk) (not_le.2 hkj)
      have h2 : ¬ Fintype.card ι ≤ 2 * #{i | f i ≤ f k} := by
        simpa only [C, mem_filter, mem_univ, true_and] using hkC
      omega
    · rw [not_nonempty_iff_eq_empty] at hB
      rw [hB, card_empty]
      omega
  · -- at most half of the values are `> f j`
    have hsplit := card_filter_add_card_filter_not (s := (univ : Finset ι)) (fun i => f i ≤ f j)
    simp only [not_le, card_univ] at hsplit
    omega

end Median

/-! ## The lower median -/

section LowerMedian

variable {ι : Type*} [Fintype ι]

open Classical in
/-- The indices `j` such that at least half of the values of `f` are `≤ f j`. -/
def medCand (f : ι → ℝ) : Finset ι := {j | Fintype.card ι ≤ 2 * #{i | f i ≤ f j}}

open Classical in
/-- **The lower median** of a finite family: the least value `v` of `f` such that at least half
of the values are `≤ v`.  It is `0` for an empty family. -/
def lowerMedian (f : ι → ℝ) : ℝ :=
  if h : (medCand f).Nonempty then ((medCand f).image f).min' (h.image f) else 0

lemma medCand_nonempty [Nonempty ι] (f : ι → ℝ) : (medCand f).Nonempty := by
  classical
  obtain ⟨j, -, hj⟩ := exists_max_image (univ : Finset ι) f univ_nonempty
  refine ⟨j, ?_⟩
  simp only [medCand, mem_filter, mem_univ, true_and]
  have hall : ({i | f i ≤ f j} : Finset ι) = univ :=
    filter_true_of_mem fun i _ => hj i (mem_univ i)
  rw [hall, card_univ]
  omega

/-- The lower median is attained at a candidate index and is the least candidate value. -/
lemma exists_lowerMedian_eq [Nonempty ι] (f : ι → ℝ) :
    ∃ j ∈ medCand f, lowerMedian f = f j ∧ ∀ k ∈ medCand f, f j ≤ f k := by
  classical
  have hC := medCand_nonempty f
  have hmem := ((medCand f).image f).min'_mem (hC.image f)
  obtain ⟨j, hjC, hj⟩ := mem_image.1 hmem
  refine ⟨j, hjC, ?_, fun k hk => ?_⟩
  · unfold lowerMedian
    rw [dite_eq_left hC]
    exact hj.symm
  · rw [hj]
    exact ((medCand f).image f).min'_le _ (mem_image_of_mem f hk)

/-- The lower median is a median. -/
theorem isMedian_lowerMedian [Nonempty ι] (f : ι → ℝ) : IsMedian f (lowerMedian f) := by
  classical
  obtain ⟨j, hjC, hjeq, hjmin⟩ := exists_lowerMedian_eq f
  rw [hjeq]
  have hj : Fintype.card ι ≤ 2 * #{i | f i ≤ f j} := by
    simpa only [medCand, mem_filter, mem_univ, true_and] using hjC
  refine ⟨?_, ?_⟩
  · -- at most half of the values are `< f j`, by minimality of `f j`
    by_cases hB : ({i | f i < f j} : Finset ι).Nonempty
    · obtain ⟨k, hkB, hkmax⟩ := exists_max_image _ f hB
      have hkj : f k < f j := (mem_filter.1 hkB).2
      have hsub : ({i | f i < f j} : Finset ι) ⊆ ({i | f i ≤ f k} : Finset ι) := by
        intro i hi
        simp only [mem_filter, mem_univ, true_and]
        exact hkmax i hi
      have h1 := card_le_card hsub
      have hkC : k ∉ medCand f := fun hk => absurd (hjmin k hk) (not_le.2 hkj)
      have h2 : ¬ Fintype.card ι ≤ 2 * #{i | f i ≤ f k} := by
        simpa only [medCand, mem_filter, mem_univ, true_and] using hkC
      omega
    · rw [not_nonempty_iff_eq_empty] at hB
      rw [hB, card_empty]
      omega
  · -- at most half of the values are `> f j`
    have hsplit := card_filter_add_card_filter_not (s := (univ : Finset ι)) (fun i => f i ≤ f j)
    simp only [not_le, card_univ] at hsplit
    omega

/-- The lower median is one of the values. -/
theorem lowerMedian_mem_range [Nonempty ι] (f : ι → ℝ) : ∃ j, lowerMedian f = f j := by
  obtain ⟨j, -, hj, -⟩ := exists_lowerMedian_eq f
  exact ⟨j, hj⟩

/-- The lower median is the smallest median. -/
theorem lowerMedian_le_of_isMedian [Nonempty ι] {f : ι → ℝ} {m : ℝ} (hm : IsMedian f m) :
    lowerMedian f ≤ m := by
  classical
  obtain ⟨j, -, hjeq, hjmin⟩ := exists_lowerMedian_eq f
  rw [hjeq]
  by_contra hlt
  rw [not_le] at hlt
  -- at least half of the values are `≤ m`
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset ι)) (fun i => f i ≤ m)
  simp only [not_le, card_univ] at hsplit
  have hhalf : Fintype.card ι ≤ 2 * #{i | f i ≤ m} := by
    have := hm.2
    omega
  have hcard : 0 < Fintype.card ι := Fintype.card_pos
  have hB : ({i | f i ≤ m} : Finset ι).Nonempty := by
    rw [← card_pos]
    omega
  obtain ⟨k, hkB, hkmax⟩ := exists_max_image _ f hB
  have hkm : f k ≤ m := (mem_filter.1 hkB).2
  have hsub : ({i | f i ≤ m} : Finset ι) ⊆ ({i | f i ≤ f k} : Finset ι) := by
    intro i hi
    simp only [mem_filter, mem_univ, true_and]
    exact hkmax i hi
  have h1 := card_le_card hsub
  have hkC : k ∈ medCand f := by
    simp only [medCand, mem_filter, mem_univ, true_and]
    omega
  have := hjmin k hkC
  linarith

end LowerMedian

/-! ## Majority amplification -/

section Majority

variable {Ω₀ : Type*} [MeasurableSpace Ω₀]

private lemma one_le_inv_pow_mul_pow {s : ℝ} (hs : 1 ≤ s) {G W : ℕ} (h : G ≤ W) :
    1 ≤ s⁻¹ ^ G * s ^ W := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have hs0 : s ≠ 0 := by linarith
  rw [pow_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hs0, one_pow, one_mul]
  exact one_le_pow₀ hs

private lemma sqrt_param_identity {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    b ^ 2 * (b / a)⁻¹ + a ^ 2 * (b / a) = 2 * a * b := by
  field_simp
  ring

open Classical in
/-- Chernoff-type bound with a free parameter `s ≥ 1`: the probability that at most half of `ξ`
independent runs are good is at most `((1 - q) / s + q * s) ^ ξ`, where `q` is the failure
probability of one run. -/
theorem majority_fail_aux (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] {Good : Set Ω₀}
    (hGood : MeasurableSet Good) {s : ℝ} (hs : 1 ≤ s) (ξ : ℕ) :
    (Measure.pi fun _ : Fin ξ => P₀).real {ω | 2 * #{i | ω i ∈ Good} ≤ ξ}
      ≤ ((1 - P₀.real Goodᶜ) * s⁻¹ + P₀.real Goodᶜ * s) ^ ξ := by
  have hs0 : 0 < s := by linarith
  -- the weight of one run: `1 / s` if good, `s` if bad
  set g : Ω₀ → ℝ := fun x => if x ∈ Good then s⁻¹ else s with hg
  have hgpos : ∀ x, 0 < g x := by
    intro x
    simp only [hg]
    split_ifs <;> positivity
  have hgmeas : Measurable g := Measurable.ite hGood measurable_const measurable_const
  have hgint : Integrable g P₀ := by
    refine Integrable.of_bound hgmeas.aestronglyMeasurable s (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (hgpos x)]
    simp only [hg]
    split_ifs
    · exact (inv_le_one_of_one_le₀ hs).trans hs
    · exact le_rfl
  have hint : ∫ x, g x ∂P₀ = (1 - P₀.real Goodᶜ) * s⁻¹ + P₀.real Goodᶜ * s := by
    rw [← integral_add_compl hGood hgint]
    have h1 : ∫ x in Good, g x ∂P₀ = ∫ _x in Good, s⁻¹ ∂P₀ :=
      setIntegral_congr_fun hGood fun x hx => by simp only [hg, ite_eq_left hx]
    have h2 : ∫ x in Goodᶜ, g x ∂P₀ = ∫ _x in Goodᶜ, s ∂P₀ :=
      setIntegral_congr_fun hGood.compl fun x hx => by
        simp only [hg, ite_eq_right (show x ∉ Good from hx)]
    have h3 : P₀.real Good = 1 - P₀.real Goodᶜ := by
      rw [probReal_compl_eq_one_sub hGood]
      ring
    rw [h1, h2, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, h3]
  -- the weight of `ξ` runs is the product of the weights
  set F : (Fin ξ → Ω₀) → ℝ := fun ω => ∏ i, g (ω i) with hF
  have hFint : Integrable F (Measure.pi fun _ : Fin ξ => P₀) :=
    Integrable.fintype_prod (f := fun _ : Fin ξ => g) fun _ => hgint
  have hFnonneg : ∀ ω, 0 ≤ F ω := fun ω => prod_nonneg fun i _ => (hgpos _).le
  have hintF : ∫ ω, F ω ∂(Measure.pi fun _ : Fin ξ => P₀)
      = ((1 - P₀.real Goodᶜ) * s⁻¹ + P₀.real Goodᶜ * s) ^ ξ := by
    rw [hF, integral_fintype_prod_eq_pow, hint, Fintype.card_fin]
  -- on the bad event the weight is at least one
  have hsub : {ω : Fin ξ → Ω₀ | 2 * #{i | ω i ∈ Good} ≤ ξ} ⊆ {ω | 1 ≤ F ω} := by
    intro ω hω
    change 2 * #{i | ω i ∈ Good} ≤ ξ at hω
    change 1 ≤ F ω
    have hprod : F ω = s⁻¹ ^ #{i | ω i ∈ Good} * s ^ #{i | ¬ ω i ∈ Good} := by
      simp only [hF, hg]
      rw [prod_ite, prod_const, prod_const]
    have hcard := card_filter_add_card_filter_not (s := (univ : Finset (Fin ξ)))
      (fun i => ω i ∈ Good)
    rw [card_univ, Fintype.card_fin] at hcard
    rw [hprod]
    exact one_le_inv_pow_mul_pow hs (by omega)
  calc (Measure.pi fun _ : Fin ξ => P₀).real {ω | 2 * #{i | ω i ∈ Good} ≤ ξ}
      ≤ (Measure.pi fun _ : Fin ξ => P₀).real {ω | 1 ≤ F ω} := measureReal_mono hsub
    _ = 1 * (Measure.pi fun _ : Fin ξ => P₀).real {ω | 1 ≤ F ω} := (one_mul _).symm
    _ ≤ ∫ ω, F ω ∂(Measure.pi fun _ : Fin ξ => P₀) :=
        mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hFnonneg) hFint 1
    _ = _ := hintF

open Classical in
/-- **Majority amplification.** If a single run fails to be good with probability at most
`p ≤ 1/2`, then the probability that at most half of `ξ` independent runs are good is at most
`(√(4 p (1 - p))) ^ ξ`. -/
theorem majority_fail (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] {Good : Set Ω₀}
    (hGood : MeasurableSet Good) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2)
    (hfail : P₀.real Goodᶜ ≤ p) (ξ : ℕ) :
    (Measure.pi fun _ : Fin ξ => P₀).real {ω | 2 * #{i | ω i ∈ Good} ≤ ξ}
      ≤ Real.sqrt (4 * p * (1 - p)) ^ ξ := by
  have hq0 : 0 ≤ P₀.real Goodᶜ := measureReal_nonneg
  rcases hp0.eq_or_lt with hp00 | hppos
  · -- `p = 0`: the bound is `0 ^ ξ`
    subst hp00
    have hq00 : P₀.real Goodᶜ = 0 := le_antisymm hfail hq0
    rcases Nat.eq_zero_or_pos ξ with rfl | hξ
    · rw [pow_zero]
      exact measureReal_le_one
    · have h0 : Real.sqrt (4 * 0 * (1 - 0)) = 0 := by simp
      rw [h0, zero_pow hξ.ne']
      by_contra hpos
      rw [not_le] at hpos
      set x := (Measure.pi fun _ : Fin ξ => P₀).real {ω | 2 * #{i | ω i ∈ Good} ≤ ξ} with hx
      have hx1 : x ≤ 1 := measureReal_le_one
      have hs : (1 : ℝ) ≤ 2 / x := by
        rw [le_div_iff₀ hpos]
        linarith
      have h := majority_fail_aux P₀ hGood hs ξ
      rw [← hx, hq00] at h
      have h2 : (1 - 0) * (2 / x)⁻¹ + 0 * (2 / x) = x / 2 := by
        rw [sub_zero, one_mul, zero_mul, add_zero, inv_div]
      rw [h2] at h
      have h3 : (x / 2) ^ ξ ≤ x / 2 := pow_le_of_le_one (by positivity) (by linarith) hξ.ne'
      linarith
  · -- `p > 0`: take `s = √((1 - p) / p)`
    have h1p : 0 < 1 - p := by linarith
    have ha : 0 < Real.sqrt p := Real.sqrt_pos.2 hppos
    have hb : 0 < Real.sqrt (1 - p) := Real.sqrt_pos.2 h1p
    have hs1 : 1 ≤ Real.sqrt ((1 - p) / p) := by
      rw [Real.one_le_sqrt, le_div_iff₀ hppos]
      linarith
    have hinv : (Real.sqrt ((1 - p) / p))⁻¹ ≤ Real.sqrt ((1 - p) / p) :=
      (inv_le_one_of_one_le₀ hs1).trans hs1
    have hsinv0 : 0 < (Real.sqrt ((1 - p) / p))⁻¹ := inv_pos.2 (by linarith)
    refine (majority_fail_aux P₀ hGood hs1 ξ).trans ?_
    have hval : (1 - p) * (Real.sqrt ((1 - p) / p))⁻¹ + p * Real.sqrt ((1 - p) / p)
        = Real.sqrt (4 * p * (1 - p)) := by
      have key := sqrt_param_identity ha hb
      rw [Real.sq_sqrt h1p.le, Real.sq_sqrt hppos.le] at key
      have hsq : 4 * p * (1 - p) = (2 * Real.sqrt p * Real.sqrt (1 - p)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hppos.le, Real.sq_sqrt h1p.le]
        ring
      rw [Real.sqrt_div h1p.le, key, hsq, Real.sqrt_sq (by positivity)]
    have hstep : (1 - P₀.real Goodᶜ) * (Real.sqrt ((1 - p) / p))⁻¹
        + P₀.real Goodᶜ * Real.sqrt ((1 - p) / p)
        ≤ (1 - p) * (Real.sqrt ((1 - p) / p))⁻¹ + p * Real.sqrt ((1 - p) / p) := by
      have := mul_nonneg (sub_nonneg.2 hfail) (sub_nonneg.2 hinv)
      linarith
    have hnonneg : 0 ≤ (1 - P₀.real Goodᶜ) * (Real.sqrt ((1 - p) / p))⁻¹
        + P₀.real Goodᶜ * Real.sqrt ((1 - p) / p) := by
      have h1 : 0 ≤ 1 - P₀.real Goodᶜ := by linarith
      have h2 : 0 ≤ Real.sqrt ((1 - p) / p) := by linarith
      positivity
    exact pow_le_pow_left₀ hnonneg (hstep.trans hval.le) ξ

open Classical in
/-- The event "at most half of the `ξ` runs are good" is measurable. -/
theorem measurableSet_majority_bad {Good : Set Ω₀} (hGood : MeasurableSet Good) (ξ : ℕ) :
    MeasurableSet {ω : Fin ξ → Ω₀ | 2 * #{i | ω i ∈ Good} ≤ ξ} := by
  have hcount : Measurable fun ω : Fin ξ → Ω₀ => #{i | ω i ∈ Good} := by
    simp_rw [card_filter]
    refine Finset.measurable_sum _ fun i _ => ?_
    exact Measurable.ite (measurableSet_preimage (measurable_pi_apply i) hGood)
      measurable_const measurable_const
  exact hcount (MeasurableSet.of_discrete (s := {n : ℕ | 2 * n ≤ ξ}))

end Majority

/-! ## Coordinatewise medians -/

section Coordinatewise

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {Q : Type*} [Countable Q]

/-- The event that one run is good in all coordinates at once is measurable. -/
theorem measurableSet_allGood (v : Ω₀ → Q → ℝ) (hv : ∀ q, Measurable fun ω₀ => v ω₀ q)
    (lo hi : Q → ℝ) : MeasurableSet {ω₀ | ∀ q, lo q ≤ v ω₀ q ∧ v ω₀ q ≤ hi q} := by
  have : {ω₀ | ∀ q, lo q ≤ v ω₀ q ∧ v ω₀ q ≤ hi q}
      = ⋂ q, (fun ω₀ => v ω₀ q) ⁻¹' Set.Icc (lo q) (hi q) := by
    ext ω₀
    simp [Set.mem_Icc]
  rw [this]
  exact MeasurableSet.iInter fun q => hv q measurableSet_Icc

omit [MeasurableSpace Ω₀] [Countable Q] in
open Classical in
/-- If a strict majority of the runs is good in all coordinates at once, then for every
coordinate every median of the runs lies in the target interval. -/
theorem median_mem_of_majority_allGood (v : Ω₀ → Q → ℝ) (lo hi : Q → ℝ) {ξ : ℕ}
    (ω : Fin ξ → Ω₀)
    (hmaj : ξ < 2 * #{i | ω i ∈ {ω₀ | ∀ q, lo q ≤ v ω₀ q ∧ v ω₀ q ≤ hi q}}) (q : Q) (m : ℝ)
    (hm : IsMedian (fun i => v (ω i) q) m) : lo q ≤ m ∧ m ≤ hi q := by
  refine median_mem_of_majority ?_ hm
  have hsub : ({i | ω i ∈ {ω₀ | ∀ q, lo q ≤ v ω₀ q ∧ v ω₀ q ≤ hi q}} : Finset (Fin ξ))
      ⊆ ({i | lo q ≤ v (ω i) q ∧ v (ω i) q ≤ hi q} : Finset (Fin ξ)) := by
    intro i hi
    rw [mem_filter] at hi ⊢
    exact ⟨hi.1, hi.2 q⟩
  have h1 := card_le_card hsub
  rw [Fintype.card_fin]
  omega

/-- **Coordinatewise medians, failure form.** One run produces a vector `v ω₀ : Q → ℝ` which
lies in the box `∏ q, [lo q, hi q]` except with probability at most `p ≤ 1/2`.  Then, for `ξ`
independent runs, the event that for *some* coordinate `q` *some* median of the `ξ` values of
coordinate `q` falls outside `[lo q, hi q]` has (outer) probability at most
`(√(4 p (1 - p))) ^ ξ`. -/
theorem coordinatewise_median_fail (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    (v : Ω₀ → Q → ℝ) (hv : ∀ q, Measurable fun ω₀ => v ω₀ q) (lo hi : Q → ℝ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2)
    (hfail : P₀.real {ω₀ | ∀ q, lo q ≤ v ω₀ q ∧ v ω₀ q ≤ hi q}ᶜ ≤ p) (ξ : ℕ) :
    (Measure.pi fun _ : Fin ξ => P₀).real
        {ω | ¬ ∀ q m, IsMedian (fun i => v (ω i) q) m → lo q ≤ m ∧ m ≤ hi q}
      ≤ Real.sqrt (4 * p * (1 - p)) ^ ξ := by
  classical
  refine le_trans (measureReal_mono ?_)
    (majority_fail P₀ (measurableSet_allGood v hv lo hi) hp0 hp hfail ξ)
  intro ω hω
  by_contra hmaj
  change ¬ (2 * #{i | ω i ∈ {ω₀ | ∀ q, lo q ≤ v ω₀ q ∧ v ω₀ q ≤ hi q}} ≤ ξ) at hmaj
  exact hω fun q m hm => median_mem_of_majority_allGood v lo hi ω (by omega) q m hm

/-- **Coordinatewise medians.** With probability at least `1 - (√(4 p (1 - p))) ^ ξ`,
simultaneously for every coordinate `q`, every median of the `ξ` values of coordinate `q` lies
in `[lo q, hi q]`. -/
theorem coordinatewise_median (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    (v : Ω₀ → Q → ℝ) (hv : ∀ q, Measurable fun ω₀ => v ω₀ q) (lo hi : Q → ℝ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2)
    (hfail : P₀.real {ω₀ | ∀ q, lo q ≤ v ω₀ q ∧ v ω₀ q ≤ hi q}ᶜ ≤ p) (ξ : ℕ) :
    1 - Real.sqrt (4 * p * (1 - p)) ^ ξ ≤
      (Measure.pi fun _ : Fin ξ => P₀).real
        {ω | ∀ q m, IsMedian (fun i => v (ω i) q) m → lo q ≤ m ∧ m ≤ hi q} := by
  have hbad := coordinatewise_median_fail P₀ v hv lo hi hp0 hp hfail ξ
  have hcover : (Measure.pi fun _ : Fin ξ => P₀).real Set.univ
      ≤ (Measure.pi fun _ : Fin ξ => P₀).real
          {ω | ∀ q m, IsMedian (fun i => v (ω i) q) m → lo q ≤ m ∧ m ≤ hi q}
        + (Measure.pi fun _ : Fin ξ => P₀).real
          {ω | ¬ ∀ q m, IsMedian (fun i => v (ω i) q) m → lo q ≤ m ∧ m ≤ hi q} := by
    refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
    intro ω _
    exact Classical.em _
  rw [probReal_univ] at hcover
  linarith

/-- **Coordinatewise medians, event form.** There is a *measurable* event of probability at
least `1 - (√(4 p (1 - p))) ^ ξ` (namely: a strict majority of the runs is good in all
coordinates at once) on which, for every coordinate `q`, every median of the `ξ` values of
coordinate `q` lies in `[lo q, hi q]`. -/
theorem coordinatewise_median_event (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    (v : Ω₀ → Q → ℝ) (hv : ∀ q, Measurable fun ω₀ => v ω₀ q) (lo hi : Q → ℝ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2)
    (hfail : P₀.real {ω₀ | ∀ q, lo q ≤ v ω₀ q ∧ v ω₀ q ≤ hi q}ᶜ ≤ p) (ξ : ℕ) :
    ∃ A : Set (Fin ξ → Ω₀), MeasurableSet A ∧
      1 - Real.sqrt (4 * p * (1 - p)) ^ ξ ≤ (Measure.pi fun _ : Fin ξ => P₀).real A ∧
      ∀ ω ∈ A, ∀ q m, IsMedian (fun i => v (ω i) q) m → lo q ≤ m ∧ m ≤ hi q := by
  classical
  have hGood := measurableSet_allGood v hv lo hi
  have hE := measurableSet_majority_bad hGood ξ
  refine ⟨{ω | 2 * #{i | ω i ∈ {ω₀ | ∀ q, lo q ≤ v ω₀ q ∧ v ω₀ q ≤ hi q}} ≤ ξ}ᶜ, hE.compl,
    ?_, ?_⟩
  · rw [probReal_compl_eq_one_sub hE]
    have := majority_fail P₀ hGood hp0 hp hfail ξ
    linarith
  · intro ω hω q m hm
    change ¬ (2 * #{i | ω i ∈ {ω₀ | ∀ q, lo q ≤ v ω₀ q ∧ v ω₀ q ≤ hi q}} ≤ ξ) at hω
    exact median_mem_of_majority_allGood v lo hi ω (by omega) q m hm

end Coordinatewise

end CountingToSampling

#print axioms CountingToSampling.median_mem_of_majority
#print axioms CountingToSampling.exists_isMedian
#print axioms CountingToSampling.majority_fail
#print axioms CountingToSampling.coordinatewise_median_fail
#print axioms CountingToSampling.coordinatewise_median
#print axioms CountingToSampling.coordinatewise_median_event
#print axioms CountingToSampling.isMedian_lowerMedian
#print axioms CountingToSampling.lowerMedian_mem_range
#print axioms CountingToSampling.lowerMedian_le_of_isMedian
