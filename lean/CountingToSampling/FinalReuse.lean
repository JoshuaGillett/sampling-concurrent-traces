import CountingToSampling.AdaptivePipeline

/-!
# Reuse of the weights for `k` samples ("Cost" paragraph of Section 10)

The paper: "For `k` samples from one preprocessing the preprocessing failure `δ/4` is shared, so
the joint distance from `k` independent uniform samples is at most `δ/4 + 3kδ/4`."

## Definitions

* `tvDist P Q = (1/2) ∑ y, |P {y} - Q {y}|`: the total variation distance of two measures on a
  finite type.  `abs_measureReal_sub_le_tvDist`: it bounds `|P E - Q E|` for every event `E`.
  This is `CountingToSampling.tvDist`, the distance of the paper; it is not Mathlib's
  `MeasureTheory.tvDist`, which has no factor `1/2` (inside `namespace CountingToSampling` the
  name `tvDist` means the one defined here).  `Basics.half_sum_abs_eq_tvDist` relates the two.
* `uniformSome T`: the uniform law on the `some`-values of `Option T`
  (`uniformOn (Set.range some)`); `uniformSome_real_some`, `uniformSome_real_none`: it gives
  mass `1 / |T|` to every `some u` and mass `0` to `none`.
* `A.reuseLaw I n γ β b κ qF M R k`: the joint law of `k` outputs of the sampling phase of
  Algorithm 4 run with the weights of one preprocessing phase:
  `preWeightLaw.bind fun W => Measure.pi fun _ : Fin k => budgetSampleLaw … W …`, a measure on
  `Fin k → Option (CanWord A I qF)`.

## Results

* `tvDist_uniformSome`: the single-sample quantity
  `(1/2) (Π {none} + ∑ u, |Π {some u} - 1 / |T||)` used in the project is exactly
  `tvDist Π (uniformSome T)`; `tvQuantity_eq_tvDist`: the same for the canonical words, where
  `|T| = C(qF)`.
* `tvDist_pi_le`: **subadditivity**, the total variation distance of two product measures on
  `Fin k → Y` is at most the sum of the distances of the factors
  (`sum_abs_prod_sub_prod_le` is the inequality on real numbers, by a hybrid argument).
* `tvDist_bind_le`: the mixture lemma (`mixture_tv_le`) for `tvDist`, an arbitrary finite
  target and an arbitrary reference law; `tvDist_bind_pi_le`: its consequence for `k`
  conditionally independent draws.
* `reuse_tv_le`: the assembly step for `reuseLaw` (the hypotheses of `budget_pipeline_tv_le`).
* **Reuse, adaptive parameters** `adaptive_reuse_of_abort`, `adaptive_reuse_uniform`,
  `adaptive_reuse_uniform_sharp`, `adaptive_reuse_uniform_explicit`,
  `adaptive_reuse_uniform_sharp_explicit`: under the hypotheses of the corresponding theorems
  of `AdaptivePipeline.lean`,
  `tvDist (reuseLaw … k) (Measure.pi fun _ : Fin k => uniformSome _) ≤ δ/4 + k · (3δ/4)`.
* **Reuse, fixed cap** `budget_reuse_uniform`, `budget_reuse_uniform_explicit`: the same for
  the non-adaptive parameters of `BudgetPipeline.lean`.
* `reuseLaw_map_eval`: every one of the `k` outputs has the law `budgetPipelineLaw` of
  Algorithm 4; `reuse_tv_le_one_sample`: for `k = 1` the bound is `δ`.

There is no `sorry` and no axiom beyond `propext`, `Classical.choice`, `Quot.sound`.

## Deviations from the paper

* None in the statement.  The paper gives no proof; the proof here is: for accurate weights
  the `k` outputs are independent and each is within `δ/2 + δ/4` of uniform, so their joint law
  is within `k · 3δ/4` of the product of uniform laws by subadditivity; inaccurate weights have
  probability at most `δ/4`, and total variation is at most `1` and convex.
* The hypotheses are those of the single-sample theorems (in particular `0 < δ < 1`, and for
  the adaptive parameters `hco`: every state has a path to `qF`).
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable section

namespace CountingToSampling

/-! ## Total variation distance on a finite type -/

section TV

variable {Y : Type*} [Fintype Y] [MeasurableSpace Y]

/-- **Total variation distance** of two measures on a finite type:
`(1/2) ∑ y, |P {y} - Q {y}|`. -/
def tvDist (P Q : Measure Y) : ℝ := (1 / 2) * ∑ y, |P.real {y} - Q.real {y}|

lemma tvDist_nonneg (P Q : Measure Y) : 0 ≤ tvDist P Q := by
  unfold tvDist
  have h : 0 ≤ ∑ y, |P.real {y} - Q.real {y}| := Finset.sum_nonneg fun y _ => abs_nonneg _
  linarith

lemma tvDist_self (P : Measure Y) : tvDist P P = 0 := by
  simp [tvDist]

lemma tvDist_comm (P Q : Measure Y) : tvDist P Q = tvDist Q P := by
  unfold tvDist
  congr 1
  exact Finset.sum_congr rfl fun y _ => abs_sub_comm _ _

lemma tvDist_triangle (P Q R : Measure Y) : tvDist P R ≤ tvDist P Q + tvDist Q R := by
  unfold tvDist
  rw [← mul_add, ← Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => abs_sub_le _ _ _) (by norm_num)

variable [MeasurableSingletonClass Y]

/-- The point masses of a probability measure on a finite type sum to `1`. -/
lemma sum_real_singleton_eq_one (P : Measure Y) [IsProbabilityMeasure P] :
    ∑ y, P.real {y} = 1 := by
  rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]

/-- The total variation distance of two probability measures is at most `1`. -/
lemma tvDist_le_one (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    tvDist P Q ≤ 1 := by
  have h : ∑ y, |P.real {y} - Q.real {y}| ≤ ∑ y, (P.real {y} + Q.real {y}) :=
    Finset.sum_le_sum fun y _ => abs_le.2
      ⟨by linarith [measureReal_nonneg (μ := P) (s := {y}),
          measureReal_nonneg (μ := Q) (s := {y})],
        by linarith [measureReal_nonneg (μ := P) (s := {y}),
          measureReal_nonneg (μ := Q) (s := {y})]⟩
  rw [Finset.sum_add_distrib, sum_real_singleton_eq_one, sum_real_singleton_eq_one] at h
  unfold tvDist
  linarith

/-- **The total variation distance bounds the difference of the probabilities of every
event.**  (So `tvDist` is the usual total variation distance `sup_E |P E - Q E|`; the supremum
is attained at `E = {y | Q {y} < P {y}}`.) -/
theorem abs_measureReal_sub_le_tvDist (P Q : Measure Y) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (E : Set Y) : |P.real E - Q.real E| ≤ tvDist P Q := by
  classical
  have hE : ∀ (μ : Measure Y) [IsProbabilityMeasure μ],
      ∑ y ∈ Finset.univ.filter (· ∈ E), μ.real {y} = μ.real E := by
    intro μ _
    rw [sum_measureReal_singleton]
    congr 1
    ext y
    simp
  have hsplit : ∀ f : Y → ℝ, ∑ y ∈ Finset.univ.filter (· ∈ E), f y
      + ∑ y ∈ (Finset.univ.filter (· ∈ E))ᶜ, f y = ∑ y, f y := fun f =>
    Finset.sum_add_sum_compl _ f
  have hin : ∑ y ∈ Finset.univ.filter (· ∈ E), (P.real {y} - Q.real {y})
      = P.real E - Q.real E := by
    rw [Finset.sum_sub_distrib, hE P, hE Q]
  have htot : ∑ y, (P.real {y} - Q.real {y}) = 0 := by
    rw [Finset.sum_sub_distrib, sum_real_singleton_eq_one, sum_real_singleton_eq_one, sub_self]
  have hout : ∑ y ∈ (Finset.univ.filter (· ∈ E))ᶜ, (P.real {y} - Q.real {y})
      = -(P.real E - Q.real E) := by
    have h := hsplit fun y => P.real {y} - Q.real {y}
    rw [hin, htot] at h
    linarith
  have h1 : |P.real E - Q.real E|
      ≤ ∑ y ∈ Finset.univ.filter (· ∈ E), |P.real {y} - Q.real {y}| := by
    rw [← hin]
    exact Finset.abs_sum_le_sum_abs _ _
  have h2 : |P.real E - Q.real E|
      ≤ ∑ y ∈ (Finset.univ.filter (· ∈ E))ᶜ, |P.real {y} - Q.real {y}| := by
    rw [← abs_neg, ← hout]
    exact Finset.abs_sum_le_sum_abs _ _
  have h3 := hsplit fun y => |P.real {y} - Q.real {y}|
  unfold tvDist
  linarith

end TV

/-! ## The uniform law on the `some`-values -/

section UniformSome

/-- **The uniform law on the `some`-values of `Option T`**: mass `1 / |T|` at every `some u`
and mass `0` at `none`. -/
def uniformSome (T : Type*) : Measure (Option T) :=
  uniformOn (Set.range (some : T → Option T))

variable {T : Type*} [Fintype T]

lemma uniformSome_eq_finset [DecidableEq T] :
    uniformSome T = uniformOn
      ((Finset.univ.map ⟨(some : T → Option T), Option.some_injective T⟩ : Finset (Option T))
        : Set (Option T)) := by
  unfold uniformSome
  congr 1
  ext y
  simp

instance uniformSome_prob [Nonempty T] : IsProbabilityMeasure (uniformSome T) :=
  isProbabilityMeasure_uniformOn (Set.finite_range _) (Set.range_nonempty _)

/-- The uniform law on the `some`-values gives mass `1 / |T|` to every `some u`. -/
theorem uniformSome_real_some (u : T) :
    (uniformSome T).real {some u} = 1 / (Fintype.card T : ℝ) := by
  classical
  have hinter : (Finset.univ.map ⟨(some : T → Option T), Option.some_injective T⟩)
      ∩ {some u} = {some u} := by
    ext y
    simp
  have h : uniformSome T {some u} = 1 / (Fintype.card T : ℝ≥0∞) := by
    rw [uniformSome_eq_finset, ← Finset.coe_singleton, uniformOn_apply_finset, hinter,
      Finset.card_singleton, Finset.card_map, Finset.card_univ, Nat.cast_one]
  rw [measureReal_def, h, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast]

/-- The uniform law on the `some`-values gives mass `0` to `none`. -/
theorem uniformSome_real_none : (uniformSome T).real {none} = 0 := by
  classical
  have hinter : (Finset.univ.map ⟨(some : T → Option T), Option.some_injective T⟩)
      ∩ {none} = ∅ := by
    ext y
    simp
  have h : uniformSome T {none} = 0 := by
    rw [uniformSome_eq_finset, ← Finset.coe_singleton, uniformOn_apply_finset, hinter,
      Finset.card_empty, Nat.cast_zero, ENNReal.zero_div]
  rw [measureReal_def, h, ENNReal.toReal_zero]

/-- **The single-sample quantity is the total variation distance to the uniform law on the
`some`-values**: `(1/2) (Π {none} + ∑ u, |Π {some u} - 1 / |T||) = tvDist Π (uniformSome T)`. -/
theorem tvDist_uniformSome (P : Measure (Option T)) :
    tvDist P (uniformSome T)
      = (1 / 2) * (P.real {none} + ∑ u, |P.real {some u} - 1 / (Fintype.card T : ℝ)|) := by
  unfold tvDist
  rw [Fintype.sum_option, uniformSome_real_none, sub_zero, abs_of_nonneg measureReal_nonneg]
  simp_rw [uniformSome_real_some]

end UniformSome

/-! ## Subadditivity of the total variation distance on products -/

section Product

/-- **Hybrid inequality.**  For two families of probability vectors `p i`, `q i` on a finite
type, `∑ x, |∏ i, p i (x i) - ∏ i, q i (x i)| ≤ ∑ i, ∑ y, |p i y - q i y|`. -/
lemma sum_abs_prod_sub_prod_le {Y : Type*} [Fintype Y] :
    ∀ (k : ℕ) (p q : Fin k → Y → ℝ), (∀ i y, 0 ≤ p i y) → (∀ i y, 0 ≤ q i y) →
      (∀ i, ∑ y, p i y = 1) → (∀ i, ∑ y, q i y = 1) →
      ∑ x : Fin k → Y, |∏ i, p i (x i) - ∏ i, q i (x i)| ≤ ∑ i, ∑ y, |p i y - q i y|
  | 0, p, q, _, _, _, _ => by simp
  | k + 1, p, q, hp, hq, hp1, hq1 => by
    have ih := sum_abs_prod_sub_prod_le k (fun i => p i.succ) (fun i => q i.succ)
      (fun i => hp i.succ) (fun i => hq i.succ) (fun i => hp1 i.succ) (fun i => hq1 i.succ)
    have hP1 : ∑ z : Fin k → Y, ∏ i, p i.succ (z i) = 1 := by
      rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun i _ => hp1 i.succ
    have hterm : ∀ (y : Y) (z : Fin k → Y),
        |∏ i, p i ((Fin.consEquiv fun _ : Fin (k + 1) => Y) (y, z) i)
            - ∏ i, q i ((Fin.consEquiv fun _ : Fin (k + 1) => Y) (y, z) i)|
          ≤ |p 0 y - q 0 y| * ∏ i, p i.succ (z i)
            + q 0 y * |∏ i, p i.succ (z i) - ∏ i, q i.succ (z i)| := by
      intro y z
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
      have hP : 0 ≤ ∏ i, p i.succ (z i) := Finset.prod_nonneg fun i _ => hp i.succ (z i)
      have hsplit : p 0 y * ∏ i, p i.succ (z i) - q 0 y * ∏ i, q i.succ (z i)
          = (p 0 y - q 0 y) * ∏ i, p i.succ (z i)
            + q 0 y * (∏ i, p i.succ (z i) - ∏ i, q i.succ (z i)) := by ring
      rw [hsplit]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hP, abs_of_nonneg (hq 0 y)]
    rw [← (Fin.consEquiv fun _ : Fin (k + 1) => Y).sum_comp, Fintype.sum_prod_type,
      Fin.sum_univ_succ]
    calc ∑ y, ∑ z : Fin k → Y,
          |∏ i, p i ((Fin.consEquiv fun _ : Fin (k + 1) => Y) (y, z) i)
            - ∏ i, q i ((Fin.consEquiv fun _ : Fin (k + 1) => Y) (y, z) i)|
        ≤ ∑ y, ∑ z : Fin k → Y, (|p 0 y - q 0 y| * ∏ i, p i.succ (z i)
            + q 0 y * |∏ i, p i.succ (z i) - ∏ i, q i.succ (z i)|) :=
          Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => hterm y z
      _ = ∑ y, |p 0 y - q 0 y|
            + ∑ z : Fin k → Y, |∏ i, p i.succ (z i) - ∏ i, q i.succ (z i)| := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hP1, mul_one]
          rw [← Finset.sum_mul, hq1 0, one_mul]
      _ ≤ ∑ y, |p 0 y - q 0 y| + ∑ i : Fin k, ∑ y, |p i.succ y - q i.succ y| := by
          linarith

variable {Y : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]

omit [Fintype Y] [MeasurableSingletonClass Y] in
/-- The point masses of a product of probability measures. -/
lemma pi_real_singleton {k : ℕ} (μ : Fin k → Measure Y) [∀ i, IsProbabilityMeasure (μ i)]
    (x : Fin k → Y) : (Measure.pi μ).real {x} = ∏ i, (μ i).real {x i} := by
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  rfl

/-- **Subadditivity of the total variation distance.**  The distance of two product measures
on `Fin k → Y` is at most the sum of the distances of the factors. -/
theorem tvDist_pi_le {k : ℕ} (P Q : Fin k → Measure Y) [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)] :
    tvDist (Measure.pi P) (Measure.pi Q) ≤ ∑ i, tvDist (P i) (Q i) := by
  unfold tvDist
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  simp_rw [pi_real_singleton]
  exact sum_abs_prod_sub_prod_le k (fun i y => (P i).real {y}) (fun i y => (Q i).real {y})
    (fun _ _ => measureReal_nonneg) (fun _ _ => measureReal_nonneg)
    (fun i => sum_real_singleton_eq_one (P i)) (fun i => sum_real_singleton_eq_one (Q i))

/-- The distance of two `k`-fold powers is at most `k` times the distance of the factors. -/
theorem tvDist_pi_const_le (k : ℕ) (P Q : Measure Y) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    tvDist (Measure.pi fun _ : Fin k => P) (Measure.pi fun _ : Fin k => Q)
      ≤ k * tvDist P Q := by
  refine (tvDist_pi_le (fun _ : Fin k => P) (fun _ : Fin k => Q)).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end Product

/-! ## Mixtures -/

section MixtureTV

variable {S : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S]
variable {Z : Type*} [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]

omit [Fintype Z] in
/-- The probability of a point under a mixture is the average of the probabilities (the
statement of `bind_real_singleton` for an arbitrary target). -/
theorem bind_real_singleton_gen (ν : Measure S) (κ : S → Measure Z)
    [∀ s, IsFiniteMeasure (κ s)] (z : Z) :
    (ν.bind κ).real {z} = ∫ s, (κ s).real {z} ∂ν := by
  rw [measureReal_def,
    Measure.bind_apply (measurableSet_singleton z) Measurable.of_discrete.aemeasurable]
  exact (integral_toReal Measurable.of_discrete.aemeasurable
    (ae_of_all _ fun s => measure_lt_top _ _)).symm

/-- **Mixture lemma for the total variation distance.**  Let `ν` be a probability measure on a
discrete space `S`, `κ s` a probability measure on a finite type `Z` for every `s`, and `V` a
probability measure on `Z`.  If `tvDist (κ s) V ≤ a` for `s` in a set `G` and `ν Gᶜ ≤ b`, then
`tvDist (ν.bind κ) V ≤ a + b`: total variation is convex and at most `1`. -/
theorem tvDist_bind_le (ν : Measure S) [IsProbabilityMeasure ν] (κ : S → Measure Z)
    [∀ s, IsProbabilityMeasure (κ s)] (V : Measure Z) [IsProbabilityMeasure V] {a b : ℝ}
    (ha : 0 ≤ a) (G : Set S) (hG : ∀ s ∈ G, tvDist (κ s) V ≤ a) (hb : ν.real Gᶜ ≤ b) :
    tvDist (ν.bind κ) V ≤ a + b := by
  classical
  have hint : ∀ (f : S → ℝ) (C : ℝ), (∀ s, |f s| ≤ C) → Integrable f ν := fun f C hf =>
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable C
      (ae_of_all _ fun s => by rw [Real.norm_eq_abs]; exact hf s)
  have h0 : ∀ (z : Z) (s : S), 0 ≤ (κ s).real {z} := fun _ _ => measureReal_nonneg
  have h1 : ∀ (z : Z) (s : S), (κ s).real {z} ≤ 1 := fun _ _ => measureReal_le_one
  have hV0 : ∀ z : Z, 0 ≤ V.real {z} := fun _ => measureReal_nonneg
  have hV1 : ∀ z : Z, V.real {z} ≤ 1 := fun _ => measureReal_le_one
  have hi_z : ∀ z : Z, Integrable (fun s => (κ s).real {z}) ν := fun z =>
    hint _ 1 fun s => by rw [abs_of_nonneg (h0 z s)]; exact h1 z s
  have hi_abs : ∀ z : Z, Integrable (fun s => |(κ s).real {z} - V.real {z}|) ν := fun z =>
    hint _ 1 fun s => by
      rw [abs_abs]
      exact abs_le.2 ⟨by linarith [h0 z s, hV1 z], by linarith [h1 z s, hV0 z]⟩
  have hi_tv : Integrable (fun s => tvDist (κ s) V) ν :=
    (integrable_finsetSum _ fun z _ => hi_abs z).const_mul (1 / 2)
  -- step 1: convexity
  have hstep1 : tvDist (ν.bind κ) V ≤ ∫ s, tvDist (κ s) V ∂ν := by
    have hpt : ∀ z : Z, |(ν.bind κ).real {z} - V.real {z}|
        ≤ ∫ s, |(κ s).real {z} - V.real {z}| ∂ν := by
      intro z
      have hsub : (ν.bind κ).real {z} - V.real {z}
          = ∫ s, ((κ s).real {z} - V.real {z}) ∂ν := by
        rw [integral_sub (hi_z z) (integrable_const _), integral_const, probReal_univ,
          one_smul, bind_real_singleton_gen]
      rw [hsub]
      exact abs_integral_le_integral_abs
    have hsum : ∫ s, tvDist (κ s) V ∂ν
        = (1 / 2) * ∑ z, ∫ s, |(κ s).real {z} - V.real {z}| ∂ν := by
      unfold tvDist
      rw [integral_const_mul, integral_finsetSum _ fun z _ => hi_abs z]
    rw [hsum]
    unfold tvDist
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => hpt z) (by norm_num)
  -- step 2: the average is at most `a + ν Gᶜ`
  have hle : ∀ s, tvDist (κ s) V ≤ a + Gᶜ.indicator (fun _ => (1 : ℝ)) s := by
    intro s
    by_cases hs : s ∈ G
    · rw [Set.indicator_of_notMem (show s ∉ Gᶜ from fun h => h hs), add_zero]
      exact hG s hs
    · rw [Set.indicator_of_mem (show s ∈ Gᶜ from hs)]
      linarith [tvDist_le_one (κ s) V]
  have hi_ind : Integrable (fun s => Gᶜ.indicator (fun _ => (1 : ℝ)) s) ν :=
    (integrable_const (1 : ℝ)).indicator MeasurableSet.of_discrete
  calc tvDist (ν.bind κ) V ≤ ∫ s, tvDist (κ s) V ∂ν := hstep1
    _ ≤ ∫ s, (a + Gᶜ.indicator (fun _ => (1 : ℝ)) s) ∂ν :=
        integral_mono hi_tv ((integrable_const a).add hi_ind) hle
    _ = a + ν.real Gᶜ := by
        rw [integral_add (integrable_const a) hi_ind, integral_const, probReal_univ, one_smul,
          integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, mul_one]
    _ ≤ a + b := by linarith

/-- **`k` conditionally independent draws.**  Let `ν` be a probability measure on a discrete
space `S`, `κ s` and `U` probability measures on a finite type `Y`.  If `tvDist (κ s) U ≤ a`
for `s` in a set `G` and `ν Gᶜ ≤ b`, then the law of `k` draws that are independent with law
`κ s` given `s ~ ν` is within `k a + b` of the law of `k` independent draws from `U`. -/
theorem tvDist_bind_pi_le {Y : Type*} [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (ν : Measure S) [IsProbabilityMeasure ν] (κ : S → Measure Y)
    [∀ s, IsProbabilityMeasure (κ s)] (U : Measure Y) [IsProbabilityMeasure U] {a b : ℝ}
    (ha : 0 ≤ a) (G : Set S) (hG : ∀ s ∈ G, tvDist (κ s) U ≤ a) (hb : ν.real Gᶜ ≤ b)
    (k : ℕ) :
    tvDist (ν.bind fun s => Measure.pi fun _ : Fin k => κ s) (Measure.pi fun _ : Fin k => U)
      ≤ k * a + b :=
  tvDist_bind_le ν (fun s => Measure.pi fun _ : Fin k => κ s) (Measure.pi fun _ : Fin k => U)
    (mul_nonneg (Nat.cast_nonneg k) ha) G
    (fun s hs => (tvDist_pi_const_le k (κ s) U).trans
      (mul_le_mul_of_nonneg_left (hG s hs) (Nat.cast_nonneg k))) hb

end MixtureTV

namespace LNFA

variable {α Q : Type*} [Finite α] [Finite Q] {A : LNFA α Q} {I : Indep α}

/-! ## The single-sample quantity as a total variation distance -/

/-- **The quantity of Theorem 10.1 is a total variation distance**: for a law `P` on the
canonical words of `𝒯(qF)` and `none`,
`(1/2) (P {none} + ∑ u, |P {some u} - 1 / C(qF)|)` is the total variation distance between
`P` and the uniform law on the `some`-values. -/
theorem tvQuantity_eq_tvDist (qF : Q) (P : Measure (Option (CanWord A I qF))) :
    (1 / 2) * (P.real {none} + ∑ u : CanWord A I qF, |P.real {some u} - 1 / (A.C I qF : ℝ)|)
      = tvDist P (uniformSome (CanWord A I qF)) := by
  rw [tvDist_uniformSome, card_CanWord]

/-! ## `k` samples from one preprocessing -/

/-- **The joint law of `k` outputs from one preprocessing** ("Further samples" in the Cost
paragraph): the preprocessing phase computes the weights `W` once; then the budgeted sampling
phase of Algorithm 4 is run `k` times, independently, with the weights `W`, the cap `M W`,
`R W` attempts and a budget of `4 · R W · |δ|` queries each. -/
def reuseLaw (A : LNFA α Q) (I : Indep α) (n γ β : ℕ) (b : ℝ) (κ : ℕ) (qF : Q)
    (M R : ValidW A → ℕ) (k : ℕ) : Measure (Fin k → Option (CanWord A I qF)) :=
  (A.preWeightLaw I n γ β b κ).bind fun W =>
    Measure.pi fun _ : Fin k =>
      budgetSampleLaw I n W qF (M W) (R W) (4 * R W * Fintype.card A.Trans)

/-- The `k` outputs have a probability law, when the caps are positive. -/
lemma reuseLaw_prob (I : Indep α) (n γ β : ℕ) (b : ℝ) (κ : ℕ) (qF : Q)
    {M : ValidW A → ℕ} (hM0 : ∀ W, 0 < M W) (R : ValidW A → ℕ) (k : ℕ) :
    IsProbabilityMeasure (A.reuseLaw I n γ β b κ qF M R k) := by
  have hprob : ∀ W : ValidW A, IsProbabilityMeasure
      (budgetSampleLaw I n W qF (M W) (R W) (4 * R W * Fintype.card A.Trans)) :=
    fun W => budgetSampleLaw_prob I n W qF (hM0 W) _ _
  exact isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
    (ae_of_all _ fun W => inferInstance)

/-- **Every one of the `k` outputs has the output law of Algorithm 4.** -/
theorem reuseLaw_map_eval (I : Indep α) (n γ β : ℕ) (b : ℝ) (κ : ℕ) (qF : Q)
    {M : ValidW A → ℕ} (hM0 : ∀ W, 0 < M W) (R : ValidW A → ℕ) {k : ℕ} (i : Fin k) :
    (A.reuseLaw I n γ β b κ qF M R k).map (fun x => x i)
      = A.budgetPipelineLaw I n γ β b κ qF M R := by
  have hprob : ∀ W : ValidW A, IsProbabilityMeasure
      (budgetSampleLaw I n W qF (M W) (R W) (4 * R W * Fintype.card A.Trans)) :=
    fun W => budgetSampleLaw_prob I n W qF (hM0 W) _ _
  refine Measure.ext_of_singleton fun y => ?_
  rw [Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton y)]
  unfold reuseLaw budgetPipelineLaw
  rw [Measure.bind_apply (measurable_pi_apply i (measurableSet_singleton y))
      Measurable.of_discrete.aemeasurable,
    Measure.bind_apply (measurableSet_singleton y) Measurable.of_discrete.aemeasurable]
  refine lintegral_congr fun W => ?_
  exact (measurePreserving_eval
    (μ := fun _ : Fin k =>
      budgetSampleLaw I n W qF (M W) (R W) (4 * R W * Fintype.card A.Trans)) i).measure_preimage
    (measurableSet_singleton y).nullMeasurableSet

/-- **The assembly step for `k` samples**, under the hypotheses of `budget_pipeline_tv_le`.
If the weights of the preprocessing phase are `1/2`-accurate except with probability `δ/4`,
and for `1/2`-accurate weights `W` the unbudgeted sampling phase is within `δ/2` of uniform
and `exp(-2 R W / (3 M W)) ≤ δ/4`, then the joint law of `k` outputs from one preprocessing is
within `δ/4 + k · 3δ/4` of the law of `k` independent uniform samples. -/
theorem reuse_tv_le {n : ℕ} (hn : ∀ q, A.level q ≤ n) (γ β : ℕ) (b : ℝ) (κ : ℕ)
    {qF : Q} (hCF : 0 < A.C I qF) (M R : ValidW A → ℕ) (hM0 : ∀ W, 0 < M W) {δ : ℝ}
    (hδ0 : 0 ≤ δ)
    (hpre : (A.preWeightLaw I n γ β b κ).real {W | ¬ Accurate I (1 / 2) W} ≤ δ / 4)
    (hsamp : ∀ W, Accurate I (1 / 2) W →
      (1 / 2) * ((algSampleLaw I n W qF (M W) (R W)).real {none}
        + ∑ u : CanWord A I qF,
            |(algSampleLaw I n W qF (M W) (R W)).real {some u} - 1 / (A.C I qF : ℝ)|)
        ≤ δ / 2)
    (hbud : ∀ W, Accurate I (1 / 2) W → Real.exp (-(2 * R W : ℝ) / (3 * M W)) ≤ δ / 4)
    (k : ℕ) :
    tvDist (A.reuseLaw I n γ β b κ qF M R k)
        (Measure.pi fun _ : Fin k => uniformSome (CanWord A I qF))
      ≤ δ / 4 + k * (3 * δ / 4) := by
  have hprob : ∀ W : ValidW A, IsProbabilityMeasure
      (budgetSampleLaw I n W qF (M W) (R W) (4 * R W * Fintype.card A.Trans)) :=
    fun W => budgetSampleLaw_prob I n W qF (hM0 W) _ _
  have hne : Nonempty (CanWord A I qF) := by
    rw [← Fintype.card_pos_iff, card_CanWord]
    exact hCF
  have key := tvDist_bind_pi_le (A.preWeightLaw I n γ β b κ)
    (fun W => budgetSampleLaw I n W qF (M W) (R W) (4 * R W * Fintype.card A.Trans))
    (uniformSome (CanWord A I qF)) (a := 3 * δ / 4) (by linarith) {W | Accurate I (1 / 2) W}
    (fun W hW => by
      rw [← tvQuantity_eq_tvDist]
      have h1 := budget_sample_tv_le_half (I := I) hn W (fun q => (hW q).1) qF (hM0 W) (R W)
        (1 / (A.C I qF : ℝ))
      have h2 := hsamp W hW
      have h3 := hbud W hW
      linarith)
    hpre k
  unfold reuseLaw
  linarith

/-- For one sample the bound of `reuse_tv_le` is `δ`, the bound of Theorem 10.1. -/
theorem reuse_tv_le_one_sample {n : ℕ} (hn : ∀ q, A.level q ≤ n) (γ β : ℕ) (b : ℝ) (κ : ℕ)
    {qF : Q} (hCF : 0 < A.C I qF) (M R : ValidW A → ℕ) (hM0 : ∀ W, 0 < M W) {δ : ℝ}
    (hδ0 : 0 ≤ δ)
    (hpre : (A.preWeightLaw I n γ β b κ).real {W | ¬ Accurate I (1 / 2) W} ≤ δ / 4)
    (hsamp : ∀ W, Accurate I (1 / 2) W →
      (1 / 2) * ((algSampleLaw I n W qF (M W) (R W)).real {none}
        + ∑ u : CanWord A I qF,
            |(algSampleLaw I n W qF (M W) (R W)).real {some u} - 1 / (A.C I qF : ℝ)|)
        ≤ δ / 2)
    (hbud : ∀ W, Accurate I (1 / 2) W → Real.exp (-(2 * R W : ℝ) / (3 * M W)) ≤ δ / 4) :
    tvDist (A.reuseLaw I n γ β b κ qF M R 1)
        (Measure.pi fun _ : Fin 1 => uniformSome (CanWord A I qF)) ≤ δ := by
  have h := reuse_tv_le hn γ β b κ hCF M R hM0 hδ0 hpre hsamp hbud 1
  rw [Nat.cast_one] at h
  linarith

/-! ## Reuse with the adaptive parameters of Algorithm 4 -/

/-- **`k` samples from one preprocessing, from a per-weights abort bound** (the hypotheses of
`adaptive_pipeline_of_abort`): the joint law of the `k` outputs is within `δ/4 + k · 3δ/4` of
the law of `k` independent uniform samples. -/
theorem adaptive_reuse_of_abort {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {K : ℕ}
    (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) {β : ℕ} (hβ : 48 * (K : ℝ) * n ≤ β) {γ : ℕ}
    (hγ : 2 * Real.log (8 * Nat.card Q) / Real.log (16 / 7) ≤ γ) {b : ℝ}
    (hb : 16 * (β : ℝ) * γ * n * Fintype.card A.Trans ≤ b) {κ : ℕ}
    (hκ : 7 * Real.log (4 / δ) ≤ κ) (qF : Q) (M R : ValidW A → ℕ) (hM0 : ∀ W, 0 < M W)
    (habort : ∀ W, Accurate I (1 / 2) W → ∀ u : CanWord A I qF,
      (A.tapeMeasure W.h W.pos W.mono n).real
        ({ω | u ∈ A.algTermSet I qF ω} \ A.algOk I n qF (M W)) ≤ δ / 4 * (1 / W.h qF))
    (hR : ∀ W, Accurate I (1 / 2) W →
      3 * (M W : ℝ) / (2 * (1 - δ / 4)) * Real.log (4 / δ) ≤ R W) (k : ℕ) :
    tvDist (A.reuseLaw I n γ β b κ qF M R k)
        (Measure.pi fun _ : Fin k => uniformSome (CanWord A I qF))
      ≤ δ / 4 + k * (3 * δ / 4) := by
  refine reuse_tv_le hn γ β b κ (C_pos_of_nonempty (hreach qF)) M R hM0 hδ0.le
    (preWeightLaw_fail_le hn hreach hK hδ0 hβ hγ hb hκ) (fun W hW => ?_) (fun W hW => ?_) k
  · exact alg_sampler_half_of_abort hn W hW qF hδ0 hδ1 (hM0 W) (habort W hW) (hR W hW)
  · exact budget_exp_le (hM0 W) (by positivity) (by linarith) hδ0 (by linarith) (hR W hW)

/-- **`k` samples from one preprocessing, adaptive parameters** (Cost paragraph, "Further
samples").  Under the hypotheses of `adaptive_pipeline_uniform` (Theorem 10.1 with
`B̂(W) = 2 + 3 K min(n, ln h(qF))`), the joint law of `k` outputs of the sampling phase run with
the weights of one preprocessing phase is within total variation distance `δ/4 + k · 3δ/4` of
the law of `k` independent uniform samples. -/
theorem adaptive_reuse_uniform {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {K : ℕ}
    (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) {β : ℕ} (hβ : 48 * (K : ℝ) * n ≤ β) {γ : ℕ}
    (hγ : 2 * Real.log (8 * Nat.card Q) / Real.log (16 / 7) ≤ γ) {b : ℝ}
    (hb : 16 * (β : ℝ) * γ * n * Fintype.card A.Trans ≤ b) {κ : ℕ}
    (hκ : 7 * Real.log (4 / δ) ≤ κ) {qF : Q} (hco : ∀ q, ∃ v, A.Path q v qF)
    {M R : ValidW A → ℕ}
    (hM : ∀ W, 4 * Real.exp (-(M W : ℝ) / (2 * Bhat (1 / 2) K n (W.h qF))) ≤ δ / 4)
    (hR : ∀ W, 3 * (M W : ℝ) / (2 * (1 - δ / 4)) * Real.log (4 / δ) ≤ R W) (k : ℕ) :
    tvDist (A.reuseLaw I n γ β b κ qF M R k)
        (Measure.pi fun _ : Fin k => uniformSome (CanWord A I qF))
      ≤ δ / 4 + k * (3 * δ / 4) :=
  adaptive_reuse_of_abort hn hreach hK hδ0 hδ1 hβ hγ hb hκ qF M R
    (fun W => cap_pos_of_exp_le (hM W) (by linarith))
    (fun W hW u => (alg_abort_hat hn W (ε := 1 / 2) (by norm_num) (by norm_num) hW hK hco
      (M W) u).trans (mul_le_mul_of_nonneg_right (hM W) (one_div_pos.2 (W.pos qF)).le))
    (fun W _ => hR W) k

/-- **`k` samples from one preprocessing, halved cap**: the statement of
`adaptive_reuse_uniform` under the hypothesis `8 exp(-M W / B̂(W)) ≤ η` on the cap. -/
theorem adaptive_reuse_uniform_sharp {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {K : ℕ}
    (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) {β : ℕ} (hβ : 48 * (K : ℝ) * n ≤ β) {γ : ℕ}
    (hγ : 2 * Real.log (8 * Nat.card Q) / Real.log (16 / 7) ≤ γ) {b : ℝ}
    (hb : 16 * (β : ℝ) * γ * n * Fintype.card A.Trans ≤ b) {κ : ℕ}
    (hκ : 7 * Real.log (4 / δ) ≤ κ) {qF : Q} (hco : ∀ q, ∃ v, A.Path q v qF)
    {M R : ValidW A → ℕ}
    (hM : ∀ W, 8 * Real.exp (-(M W : ℝ) / Bhat (1 / 2) K n (W.h qF)) ≤ δ / 4)
    (hR : ∀ W, 3 * (M W : ℝ) / (2 * (1 - δ / 4)) * Real.log (4 / δ) ≤ R W) (k : ℕ) :
    tvDist (A.reuseLaw I n γ β b κ qF M R k)
        (Measure.pi fun _ : Fin k => uniformSome (CanWord A I qF))
      ≤ δ / 4 + k * (3 * δ / 4) :=
  adaptive_reuse_of_abort hn hreach hK hδ0 hδ1 hβ hγ hb hκ qF M R
    (fun W => cap_pos_of_exp_le_sharp (hM W) (by linarith))
    (fun W hW u => (alg_abort_sharp hn W (ε := 1 / 2) (by norm_num) (by norm_num) hW hK hco
      (M W) u).trans (mul_le_mul_of_nonneg_right (hM W) (one_div_pos.2 (W.pos qF)).le))
    (fun W _ => hR W) k

/-- **`k` samples from one preprocessing, with the explicit adaptive parameters of
Algorithm 4** (`β = 48 K n`, `γ₀ = ⌈2 ln(8|Q|) / ln(16/7)⌉`, `b = 16 β γ₀ n |δ|`,
`κ = ⌈7 ln(4/δ)⌉`, `M = ⌈2 B̂ ln(4/η)⌉`, `r = ⌈3M / (2 (1 - η)) · ln(4/δ)⌉`, `η = δ/4`): the
joint law of the `k` outputs is within `δ/4 + k · 3δ/4` of the law of `k` independent uniform
samples. -/
theorem adaptive_reuse_uniform_explicit {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {K : ℕ}
    (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) {qF : Q} (hco : ∀ q, ∃ v, A.Path q v qF) (k : ℕ) :
    tvDist (A.reuseLaw I n (Alg4.γ Q) (Alg4.β K n) (Alg4.b A K n) (Alg4.κ δ) qF
          (Alg4.Mhat K n δ qF) (Alg4.Rhat K n δ qF) k)
        (Measure.pi fun _ : Fin k => uniformSome (CanWord A I qF))
      ≤ δ / 4 + k * (3 * δ / 4) := by
  have hβ : 48 * (K : ℝ) * n ≤ (Alg4.β K n : ℕ) := by
    unfold Alg4.β
    push_cast
    exact le_rfl
  obtain ⟨v, hv⟩ := hco A.init
  have hM : ∀ W : ValidW A, 4 * Real.exp (-(Alg4.Mhat K n δ qF W : ℝ)
      / (2 * Bhat (1 / 2) K n (W.h qF))) ≤ δ / 4 := fun W =>
    cap_exp_le (Bhat_pos (by norm_num) (by norm_num) K n (W.one_le_of_path hv)) (by positivity)
      (Nat.le_ceil _)
  exact adaptive_reuse_uniform hn hreach hK hδ0 hδ1 hβ (Nat.le_ceil _) le_rfl
    (Nat.le_ceil _) hco hM (fun W => Nat.le_ceil _) k

/-- **`k` samples from one preprocessing, with the explicit halved cap**
(`M = ⌈B̂ ln(8/η)⌉`, `Alg4.Msharp`, `Alg4.Rsharp`). -/
theorem adaptive_reuse_uniform_sharp_explicit {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {K : ℕ}
    (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) {qF : Q} (hco : ∀ q, ∃ v, A.Path q v qF) (k : ℕ) :
    tvDist (A.reuseLaw I n (Alg4.γ Q) (Alg4.β K n) (Alg4.b A K n) (Alg4.κ δ) qF
          (Alg4.Msharp K n δ qF) (Alg4.Rsharp K n δ qF) k)
        (Measure.pi fun _ : Fin k => uniformSome (CanWord A I qF))
      ≤ δ / 4 + k * (3 * δ / 4) := by
  have hβ : 48 * (K : ℝ) * n ≤ (Alg4.β K n : ℕ) := by
    unfold Alg4.β
    push_cast
    exact le_rfl
  obtain ⟨v, hv⟩ := hco A.init
  have hM : ∀ W : ValidW A, 8 * Real.exp (-(Alg4.Msharp K n δ qF W : ℝ)
      / Bhat (1 / 2) K n (W.h qF)) ≤ δ / 4 := fun W =>
    cap_exp_le_sharp (Bhat_pos (by norm_num) (by norm_num) K n (W.one_le_of_path hv))
      (by positivity) (Nat.le_ceil _)
  exact adaptive_reuse_uniform_sharp hn hreach hK hδ0 hδ1 hβ (Nat.le_ceil _) le_rfl
    (Nat.le_ceil _) hco hM (fun W => Nat.le_ceil _) k

/-! ## Reuse with the fixed cap of `BudgetPipeline.lean` -/

/-- **`k` samples from one preprocessing, fixed cap** (`B̄ = 2 + 3 K n`): under the hypotheses
of `budget_pipeline_uniform`, the joint law of the `k` outputs is within `δ/4 + k · 3δ/4` of
the law of `k` independent uniform samples. -/
theorem budget_reuse_uniform {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {K : ℕ}
    (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) {β : ℕ} (hβ : 48 * (K : ℝ) * n ≤ β) {γ : ℕ}
    (hγ : 2 * Real.log (8 * Nat.card Q) / Real.log (16 / 7) ≤ γ) {b : ℝ}
    (hb : 16 * (β : ℝ) * γ * n * Fintype.card A.Trans ≤ b) {κ : ℕ}
    (hκ : 7 * Real.log (4 / δ) ≤ κ) (qF : Q) {M : ℕ}
    (hM : 4 * Real.exp (-(M : ℝ) / (2 * Bbar (1 / 2) K n)) ≤ δ / 4) {R : ℕ}
    (hR : 3 * (M : ℝ) / (2 * (1 - δ / 4)) * Real.log (4 / δ) ≤ R) (k : ℕ) :
    tvDist (A.reuseLaw I n γ β b κ qF (fun _ => M) (fun _ => R) k)
        (Measure.pi fun _ : Fin k => uniformSome (CanWord A I qF))
      ≤ δ / 4 + k * (3 * δ / 4) := by
  have hM0 : 0 < M := cap_pos_of_exp_le hM (by linarith)
  refine reuse_tv_le hn γ β b κ (C_pos_of_nonempty (hreach qF)) (fun _ => M) (fun _ => R)
    (fun _ => hM0) hδ0.le (preWeightLaw_fail_le hn hreach hK hδ0 hβ hγ hb hκ)
    (fun W hW => ?_) (fun W _ => ?_) k
  · exact alg_sampler_half hn W hW hK qF hδ0 hδ1 hM hR
  · exact budget_exp_le hM0 (by positivity) (by linarith) hδ0 (by linarith) hR

/-- **`k` samples from one preprocessing, fixed cap, explicit parameters** (`Alg4.M`,
`Alg4.R`). -/
theorem budget_reuse_uniform_explicit {n : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hreach : ∀ q, (A.traces I q).Nonempty) {K : ℕ}
    (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (qF : Q) (k : ℕ) :
    tvDist (A.reuseLaw I n (Alg4.γ Q) (Alg4.β K n) (Alg4.b A K n) (Alg4.κ δ) qF
          (fun _ => Alg4.M K n δ) (fun _ => Alg4.R K n δ) k)
        (Measure.pi fun _ : Fin k => uniformSome (CanWord A I qF))
      ≤ δ / 4 + k * (3 * δ / 4) := by
  have hβ : 48 * (K : ℝ) * n ≤ (Alg4.β K n : ℕ) := by
    unfold Alg4.β
    push_cast
    exact le_rfl
  have hM : 4 * Real.exp (-(Alg4.M K n δ : ℝ) / (2 * Bbar (1 / 2) K n)) ≤ δ / 4 :=
    cap_exp_le (Bbar_pos (by norm_num) (by norm_num) K n) (by positivity) (Nat.le_ceil _)
  exact budget_reuse_uniform hn hreach hK hδ0 hδ1 hβ (Nat.le_ceil _) le_rfl (Nat.le_ceil _)
    qF hM (Nat.le_ceil _) k

end LNFA

end CountingToSampling

/-! ## Axiom audit -/

#print axioms CountingToSampling.abs_measureReal_sub_le_tvDist
#print axioms CountingToSampling.tvDist_le_one
#print axioms CountingToSampling.uniformSome_real_some
#print axioms CountingToSampling.uniformSome_real_none
#print axioms CountingToSampling.tvDist_uniformSome
#print axioms CountingToSampling.sum_abs_prod_sub_prod_le
#print axioms CountingToSampling.tvDist_pi_le
#print axioms CountingToSampling.tvDist_bind_le
#print axioms CountingToSampling.tvDist_bind_pi_le
#print axioms CountingToSampling.LNFA.tvQuantity_eq_tvDist
#print axioms CountingToSampling.LNFA.reuseLaw_prob
#print axioms CountingToSampling.LNFA.reuseLaw_map_eval
#print axioms CountingToSampling.LNFA.reuse_tv_le
#print axioms CountingToSampling.LNFA.reuse_tv_le_one_sample
#print axioms CountingToSampling.LNFA.adaptive_reuse_of_abort
#print axioms CountingToSampling.LNFA.adaptive_reuse_uniform
#print axioms CountingToSampling.LNFA.adaptive_reuse_uniform_sharp
#print axioms CountingToSampling.LNFA.adaptive_reuse_uniform_explicit
#print axioms CountingToSampling.LNFA.adaptive_reuse_uniform_sharp_explicit
#print axioms CountingToSampling.LNFA.budget_reuse_uniform
#print axioms CountingToSampling.LNFA.budget_reuse_uniform_explicit
