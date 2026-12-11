import CountingToSampling.Counter

/-!
# Abstract lemmas for the tightness section (§7)

Everything here is for an arbitrary finite weighted tree `T : WTree N`.

## What is proved

* `WTree.attMass_path_eq_sum`: the summation-by-parts identity of Lemma 5.3 (one path),
  `A(path p) = |S| · w(root) + ∑_{y ∈ path p} (w y - w (par y)) · D(y)`
  (the term of the root vanishes because `par root = root`).
* `WTree.le_attMass_path`: the lower bound obtained by keeping only some nodes of the path.
* `WTree.meanGiven`: the conditional mean `E[X | τ ∈ R]`, and `WTree.meanGiven_eq`:
  `E[X | τ ∈ R] = A(path τ) / hq`.
* `WTree.cap_lower_bound` (**Corollary 7.3**, abstract form): under the hypothesis
  `T.Spread S hq Λ L` of the moment bound, with `E = E[X | τ ∈ R]` and `B = T.bound S hq Λ L`,
  `Pr[τ ∈ R, X > E/2] ≥ E² / (8 B²) · Pr[τ ∈ R]`.
  The proof is the Paley–Zygmund argument, done by hand: pointwise on the event,
  `X ≤ E/2 + (λ/2) X² + 1/(2λ) · 1[X > E/2]`, with `λ = E / (4 B²)`, and the second moment is
  at most `2 B² Pr[τ ∈ R]` by `WTree.moment_bound`.
  No positivity hypothesis is needed: `Pr[τ ∈ R] > 0` always holds, and for `B = 0` or `E = 0`
  the left side is `0` (in Lean `x / 0 = 0`).
* `WTree.cap_lower_bound'`: the same statement with `E` and `P` as variables, in the form
  requested for the application.

## Relation to `CondMean.lean`

This file imports only `Counter.lean`.  `CondMean.lean` (written in parallel) defines
`WTree.condMean` by the same expression as `WTree.meanGiven`, so `T.meanGiven S τ = T.condMean S τ`
holds by `rfl` in a file importing both, and proves `WTree.attMass_path_eq`, the same identity as
`WTree.attMass_path_eq_sum` with the sum over `(T.path p).erase T.root`.  The names here are
different on purpose, so that both files can be imported together.

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

namespace CountingToSampling

namespace WTree

variable {N : Type*} [Fintype N] (T : WTree N)

/-! ## The attachment mass of a path, exactly -/

/-- **Summation by parts on a path** (the identity in the proof of Lemma 5.3):
`A(path p) = |S| · w(root) + ∑_{y ∈ path p} (w y - w (par y)) · D(y)`. -/
theorem attMass_path_eq_sum (S : Finset N) (p : N) :
    T.attMass S (T.path p) = (S.card : ℝ) * T.w T.root
      + ∑ y ∈ T.path p, (T.w y - T.w (T.par y)) * (T.desc S y : ℝ) := by
  classical
  refine T.tree_induction (P := fun p => T.attMass S (T.path p) = (S.card : ℝ) * T.w T.root
      + ∑ y ∈ T.path p, (T.w y - T.w (T.par y)) * (T.desc S y : ℝ)) ?_ ?_ p
  · rw [T.attMass_path_root, T.path_root, Finset.sum_singleton, T.par_root, sub_self, zero_mul,
      add_zero]
  · intro p hp ih
    have hp' := T.not_mem_path_par hp
    rw [T.path_eq_insert p,
      (T.ancClosed_path (T.par p)).attMass_insert S hp' (T.mem_path.2 (T.anc_refl _)),
      Finset.sum_insert hp', ih]
    ring

/-- A lower bound for the attachment mass of a path: keep only the terms of a family `a j`,
`j ∈ J`, of distinct ancestors of `p`. -/
theorem le_attMass_path {ι : Type*} (S : Finset N) (p : N) (J : Finset ι) (a : ι → N)
    (ha : Set.InjOn a J) (hp : ∀ j ∈ J, T.Anc (a j) p) :
    (S.card : ℝ) * T.w T.root
        + ∑ j ∈ J, (T.w (a j) - T.w (T.par (a j))) * (T.desc S (a j) : ℝ)
      ≤ T.attMass S (T.path p) := by
  classical
  rw [T.attMass_path_eq_sum S p,
    ← Finset.sum_image (f := fun y => (T.w y - T.w (T.par y)) * (T.desc S y : ℝ)) ha]
  refine add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
  · intro y hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
    exact T.mem_path.2 (hp j hj)
  · intro y _ _
    exact mul_nonneg (sub_nonneg.2 (T.w_mono y)) (Nat.cast_nonneg _)

/-! ## The conditional mean -/

/-- The conditional mean `E[|S ∩ R| | τ ∈ R]` of the number of retained nodes of `S`, given that
`τ` is retained. -/
def meanGiven (S : Finset N) (τ : N) : ℝ :=
  (∫ ω in {ω | T.Retained ω τ}, (T.count S ω : ℝ) ∂T.coins) / T.coins.real {ω | T.Retained ω τ}

lemma coins_real_retained_pos (τ : N) : 0 < T.coins.real {ω | T.Retained ω τ} := by
  rw [T.coins_retained]
  exact div_pos (T.w_pos _) (T.w_pos _)

/-- The conditional mean is the attachment mass of the path, divided by the common weight. -/
theorem meanGiven_eq {S : Finset N} {hq : ℝ} (hw : ∀ x ∈ S, T.w x = hq) (τ : N) :
    T.meanGiven S τ = T.attMass S (T.path τ) / hq := by
  rw [meanGiven, T.setIntegral_count_retained hw τ, mul_div_cancel_left₀]
  exact (T.coins_real_retained_pos τ).ne'

lemma meanGiven_mul (S : Finset N) (τ : N) :
    T.meanGiven S τ * T.coins.real {ω | T.Retained ω τ}
      = ∫ ω in {ω | T.Retained ω τ}, (T.count S ω : ℝ) ∂T.coins := by
  rw [meanGiven, div_mul_cancel₀ _ (T.coins_real_retained_pos τ).ne']

lemma meanGiven_nonneg (S : Finset N) (τ : N) : 0 ≤ T.meanGiven S τ :=
  div_nonneg (integral_nonneg fun _ => Nat.cast_nonneg _) measureReal_nonneg

/-! ## Paley–Zygmund on the conditional law -/

/-- The integrated form of the pointwise inequality
`X ≤ E/2 + (λ/2) X² + 1/(2λ) · 1[X > E/2]` on an event `G`. -/
private lemma integral_le_of_split (G : Set (N → Bool)) (X : (N → Bool) → ℝ)
    {E lam : ℝ} (hE : 0 ≤ E) (hlam : 0 < lam) :
    ∫ ω in G, X ω ∂T.coins ≤ E / 2 * T.coins.real G
      + lam / 2 * ∫ ω in G, X ω ^ 2 ∂T.coins
      + 1 / (2 * lam) * T.coins.real (G ∩ {ω | E / 2 < X ω}) := by
  have hpt : ∀ ω, G.indicator X ω ≤ G.indicator (fun _ => E / 2) ω
      + G.indicator (fun ω => lam / 2 * X ω ^ 2) ω
      + (G ∩ {ω | E / 2 < X ω}).indicator (fun _ => 1 / (2 * lam)) ω := by
    intro ω
    by_cases hG : ω ∈ G
    · rw [Set.indicator_of_mem hG, Set.indicator_of_mem hG, Set.indicator_of_mem hG]
      have hsq : 0 ≤ lam / 2 * X ω ^ 2 := by positivity
      by_cases hA : E / 2 < X ω
      · rw [Set.indicator_of_mem (show ω ∈ G ∩ {ω | E / 2 < X ω} from ⟨hG, hA⟩)]
        have h1 : 0 ≤ (lam * X ω - 1) ^ 2 := sq_nonneg _
        have h2 : X ω = lam / 2 * X ω ^ 2 + 1 / (2 * lam) - (lam * X ω - 1) ^ 2 / (2 * lam) := by
          field_simp
          ring
        have h3 : 0 ≤ (lam * X ω - 1) ^ 2 / (2 * lam) := by positivity
        linarith
      · rw [Set.indicator_of_notMem (fun h : ω ∈ G ∩ {ω | E / 2 < X ω} => hA h.2)]
        have := not_lt.1 hA
        linarith
    · rw [Set.indicator_of_notMem hG, Set.indicator_of_notMem hG, Set.indicator_of_notMem hG,
        Set.indicator_of_notMem (fun h : ω ∈ G ∩ {ω | E / 2 < X ω} => hG h.1)]
      simp
  have hint := integral_mono (μ := T.coins) Integrable.of_finite Integrable.of_finite hpt
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite,
    integral_indicator (s := G) MeasurableSet.of_discrete,
    integral_indicator (s := G) MeasurableSet.of_discrete,
    integral_indicator (s := G) MeasurableSet.of_discrete,
    integral_indicator (s := G ∩ {ω | E / 2 < X ω}) MeasurableSet.of_discrete,
    setIntegral_const, setIntegral_const, integral_const_mul, smul_eq_mul, smul_eq_mul] at hint
  linarith

/-- The final computation of the Paley–Zygmund argument. -/
private lemma pz_arith {E P B I2 m lam : ℝ} (hE : 0 < E) (hB : 0 < B) (hlam : lam = E / (4 * B ^ 2))
    (hI2 : I2 ≤ 2 * B ^ 2 * P)
    (h : E * P ≤ E / 2 * P + lam / 2 * I2 + 1 / (2 * lam) * m) :
    E ^ 2 / (8 * B ^ 2) * P ≤ m := by
  have hlam0 : 0 < lam := by rw [hlam]; positivity
  have h1 : lam / 2 * I2 ≤ E * P / 4 := by
    calc lam / 2 * I2 ≤ lam / 2 * (2 * B ^ 2 * P) :=
          mul_le_mul_of_nonneg_left hI2 (by positivity)
      _ = E * P / 4 := by
          rw [hlam]
          field_simp
  have h2 : 1 / (2 * lam) * m = 2 * B ^ 2 * m / E := by
    rw [hlam]
    field_simp
    ring
  rw [h2] at h
  have h3 : E * P / 4 ≤ 2 * B ^ 2 * m / E := by linarith
  rw [le_div_iff₀ hE] at h3
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- **Corollary 7.3 (the cap cannot be smaller), abstract form.**  Under the hypothesis of the
moment bound, with `E = E[X | τ ∈ R]` and `B` the constant of the moment bound,
`Pr[τ ∈ R, X > E/2] ≥ E² / (8 B²) · Pr[τ ∈ R]`. -/
theorem cap_lower_bound {S : Finset N} {hq Λ L : ℝ} (h : T.Spread S hq Λ L) (τ : N) :
    T.meanGiven S τ ^ 2 / (8 * T.bound S hq Λ L ^ 2) * T.coins.real {ω | T.Retained ω τ}
      ≤ T.coins.real ({ω | T.Retained ω τ} ∩ {ω | T.meanGiven S τ / 2 < (T.count S ω : ℝ)}) := by
  rcases h.bound_nonneg.eq_or_lt with hB0 | hB
  · rw [← hB0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, div_zero,
      zero_mul]
    exact measureReal_nonneg
  rcases (T.meanGiven_nonneg S τ).eq_or_lt with hE0 | hE
  · rw [← hE0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_mul]
    exact measureReal_nonneg
  have hlam : 0 < T.meanGiven S τ / (4 * T.bound S hq Λ L ^ 2) := by positivity
  have hsplit := T.integral_le_of_split {ω | T.Retained ω τ} (fun ω => (T.count S ω : ℝ))
    hE.le hlam
  rw [← T.meanGiven_mul S τ] at hsplit
  have hmom := T.moment_bound h τ 2
  have hmom' : ∫ ω in {ω | T.Retained ω τ}, (T.count S ω : ℝ) ^ 2 ∂T.coins
      ≤ 2 * T.bound S hq Λ L ^ 2 * T.coins.real {ω | T.Retained ω τ} := by
    simpa using hmom
  exact pz_arith hE hB rfl hmom' hsplit

/-- Corollary 7.3 in the form with `P = Pr[τ ∈ R]`, `E = E[X | τ ∈ R]` and `B` as variables. -/
theorem cap_lower_bound' {S : Finset N} {hq Λ L : ℝ} (h : T.Spread S hq Λ L) (τ : N)
    {P E B : ℝ} (hP : P = T.coins.real {ω | T.Retained ω τ})
    (hE : E = (∫ ω in {ω | T.Retained ω τ}, (T.count S ω : ℝ) ∂T.coins) / P)
    (hB : B = T.bound S hq Λ L) :
    E ^ 2 / (8 * B ^ 2) * P
      ≤ T.coins.real ({ω | T.Retained ω τ} ∩ {ω | E / 2 < (T.count S ω : ℝ)}) := by
  have hE' : E = T.meanGiven S τ := by rw [hE, hP]; rfl
  rw [hE', hB, hP]
  exact T.cap_lower_bound h τ

end WTree

end CountingToSampling

/-! ## Axiom audit -/

#print axioms CountingToSampling.WTree.attMass_path_eq_sum
#print axioms CountingToSampling.WTree.le_attMass_path
#print axioms CountingToSampling.WTree.meanGiven_eq
#print axioms CountingToSampling.WTree.cap_lower_bound
#print axioms CountingToSampling.WTree.cap_lower_bound'
