import CountingToSampling.ComparisonMore
import CountingToSampling.CostExponents
import CountingToSampling.FprasCost

/-!
# The comparison, stated for the queries of Algorithm 4 and of the counter

`ComparisonMore.lean` compares expressions: `sampleFirst`, `sampleFurther` restate the
right-hand sides of the cost theorems of the pipeline, and `countBound` is the entry of the
table for `Count`.  This file links them to the algorithms.

* `pipeline_le_sampleFirst`, `sampling_le_sampleFurther`: the queries of the pipeline, and of
  its sampling phase, are at most `sampleFirst`, resp. `sampleFurther`.
* `Kw_le_Kc`: the `K` of Algorithm 4 is at most `(n/ω + 1)^(ω-1)`.
* **`pipeline_vs_improved_baseline`**: on every sample point, `n^(ω+2)` times the number of
  queries of the pipeline with the `K` of Algorithm 4 is at most
  `813 · (2ω)^(ω-1) · samplerImp`, the bound expression of the improved baseline
  ("still a factor `n^(ω+2)` above `Sample`").
* **`fpras_queries_le_countBound`**: for `ε ≤ 1/2`, the budgeted counter with medians asks at
  most `κ b ≤ 34680 · |Σ| · countBound K n m ε δ` queries (the table row for `Count`,
  "includes budgets and medians").

`samplerImp` is an expression defined by three substitutions into the published bound of the
baseline; that the baseline algorithm admits these substitutions is not a theorem.

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open CountingToSampling.LNFA

noncomputable section

namespace CountingToSampling.Comparison

variable {α Q : Type*} [Finite α] [Finite Q] {A : LNFA α Q}

/-- The pipeline theorem, with the right-hand side replaced by `sampleFirst`. -/
theorem pipeline_le_sampleFirst {K n m : ℕ} (hK : 1 ≤ K) (hn1 : 1 ≤ n)
    (hn : ∀ q, A.level q ≤ n) (hm : ∀ i, A.levelCard i ≤ m) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (hQ : 2 ≤ Nat.card Q)
    (s : Fin (Alg4.κ δ) → CState A) (I : Indep α) (qF : Q)
    (x : Fin (Alg4.Rhat K n δ qF (medW fun i => budgetOut (Alg4.b A K n) (s i)))
      → A.Tape n × Fin (Alg4.Mhat K n δ qF (medW fun i => budgetOut (Alg4.b A K n) (s i)))) :
    preQueries (Alg4.b A K n) s
        + (A.budgetSampleQueries I n qF
            (Alg4.Mhat K n δ qF (medW fun i => budgetOut (Alg4.b A K n) (s i)))
            (4 * Alg4.Rhat K n δ qF (medW fun i => budgetOut (Alg4.b A K n) (s i))
              * Fintype.card A.Trans) x : ℝ)
      ≤ sampleFirst K n m (Nat.card α) δ :=
  adaptive_pipeline_queries_le_sizes hK hn1 hn hm hδ0 hδ hQ s I qF x

theorem sampling_le_sampleFurther {K n m : ℕ} (hK : 1 ≤ K) (hn1 : 1 ≤ n)
    (hn : ∀ q, A.level q ≤ n) (hm : ∀ i, A.levelCard i ≤ m) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 / 2) :
    4 * (Alg4.R K n δ : ℝ) * Fintype.card A.Trans ≤ sampleFurther K n m (Nat.card α) δ :=
  sampling_queries_le_sizes hK hn1 hn hm hδ0 hδ

/-- The `K` of Algorithm 4 satisfies the hypothesis `K ≤ Kc ω n` of `sampleFirst_le`. -/
theorem Kw_le_Kc (ω n : ℕ) : ((Alg4.Kw ω n : ℕ) : ℝ) ≤ Kc ω n := by
  unfold Alg4.Kw Kc
  have h1 : ((min (ω * n ^ ω) ⌊((n : ℝ) / ω + 1) ^ (ω - 1)⌋₊ : ℕ) : ℝ)
      ≤ ((⌊((n : ℝ) / ω + 1) ^ (ω - 1)⌋₊ : ℕ) : ℝ) := by
    exact_mod_cast Nat.min_le_right _ _
  exact h1.trans (Nat.floor_le (by positivity))

/-- The composition that the comparison needs and that `ComparisonMore.lean` does not state:
the queries of Algorithm 4 (with its own `K`) against the improved baseline. -/
theorem pipeline_vs_improved_baseline {ω n m : ℕ} (hω : 1 ≤ ω) (hωσ : ω ≤ Nat.card α)
    (hn1 : 1 ≤ n) (hm2 : 2 ≤ m)
    (hn : ∀ q, A.level q ≤ n) (hm : ∀ i, A.levelCard i ≤ m) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (hQ : 2 ≤ Nat.card Q)
    (s : Fin (Alg4.κ δ) → CState A) (I : Indep α) (qF : Q)
    (x : Fin (Alg4.Rhat (Alg4.Kw ω n) n δ qF
          (medW fun i => budgetOut (Alg4.b A (Alg4.Kw ω n) n) (s i)))
      → A.Tape n × Fin (Alg4.Mhat (Alg4.Kw ω n) n δ qF
          (medW fun i => budgetOut (Alg4.b A (Alg4.Kw ω n) n) (s i)))) :
    (n : ℝ) ^ (ω + 2) * (preQueries (Alg4.b A (Alg4.Kw ω n) n) s
        + (A.budgetSampleQueries I n qF
            (Alg4.Mhat (Alg4.Kw ω n) n δ qF
              (medW fun i => budgetOut (Alg4.b A (Alg4.Kw ω n) n) (s i)))
            (4 * Alg4.Rhat (Alg4.Kw ω n) n δ qF
              (medW fun i => budgetOut (Alg4.b A (Alg4.Kw ω n) n) (s i))
              * Fintype.card A.Trans) x : ℝ))
      ≤ 813 * ((2 : ℝ) ^ (ω - 1) * (ω : ℝ) ^ (ω - 1)) * samplerImp ω n (Nat.card α) m δ := by
  have h1 := pipeline_le_sampleFirst (Alg4.one_le_Kw hω hn1) hn1 hn hm hδ0 hδ hQ s I qF x
  have h2 := improved_baseline_vs_sample (σ := Nat.card α) (m := m) (K := (Alg4.Kw ω n : ℝ))
    hω hωσ hn1 hm2 hδ0 hδ (Kw_le_Kc ω n)
  exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2

theorem fpras_queries_le_countBound {n m : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hm : ∀ i, A.levelCard i ≤ m) (hn1 : 1 ≤ n) (hm2 : 2 ≤ m) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε ≤ 1 / 2) {K : ℕ} (hK : 1 ≤ K) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    (Fpras.κ δ : ℝ) * Fpras.b A ε K n
      ≤ 34680 * Nat.card α * countBound K n m ε δ := by
  have h := Fpras.queries_le_sizes (A := A) hn hm hn1 hm2 hε0 (by linarith) hK hδ0 hδ
  refine h.trans ?_
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hmr : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hH : 0 ≤ Real.log ((n : ℝ) * m) := Real.log_nonneg (by nlinarith)
  have hD : 0 ≤ Real.log (1 / δ) := (D_pos hδ0 hδ).le
  have hX : (0 : ℝ) ≤ 17340 * K * n ^ 3 * m ^ 2 * Nat.card α * Real.log ((n : ℝ) * m)
      * Real.log (1 / δ) := mul_nonneg (mul_nonneg (by positivity) hH) hD
  have hden : (0 : ℝ) < ε ^ 2 * (1 - ε) := mul_pos (by positivity) (by linarith)
  have e : ε⁻¹ ^ 2 * ε ^ 2 = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hε0.ne', one_pow]
  rw [div_le_iff₀ hden]
  unfold countBound
  have hkey : 34680 * (Nat.card α : ℝ)
        * (K * (n : ℝ) ^ 3 * (m : ℝ) ^ 2 * ε⁻¹ ^ 2 * Real.log ((n : ℝ) * m) * Real.log (1 / δ))
        * (ε ^ 2 * (1 - ε))
      = 17340 * K * n ^ 3 * m ^ 2 * Nat.card α * Real.log ((n : ℝ) * m) * Real.log (1 / δ)
        * (2 * (1 - ε)) * (ε⁻¹ ^ 2 * ε ^ 2) := by ring
  rw [hkey, e, mul_one]
  nlinarith [mul_nonneg hX (by linarith : (0 : ℝ) ≤ 1 - 2 * ε)]

end CountingToSampling.Comparison

#print axioms CountingToSampling.Comparison.pipeline_le_sampleFirst
#print axioms CountingToSampling.Comparison.sampling_le_sampleFurther
#print axioms CountingToSampling.Comparison.pipeline_vs_improved_baseline
#print axioms CountingToSampling.Comparison.fpras_queries_le_countBound
