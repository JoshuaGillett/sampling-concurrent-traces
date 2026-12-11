import CountingToSampling.CostSizes
import CountingToSampling.FinalTheorem

/-!
# The cost of the first sample and of further samples, with explicit exponents

The abstract and the "Cost" paragraph state the query cost for a fixed width `ω`:
`Õ(n^(ω+2) m²)` for the first sample and `Õ(n^(ω+1) m²)` for each further sample.  With the
constant `K = Alg4.Kw ω n = min(ω n^ω, ⌊(n/ω+1)^(ω-1)⌋)` of Algorithm 4:

* `Alg4.Kw_le_pow`: `K ≤ (n/ω + 1)^(ω-1) ≤ 2^(ω-1) n^(ω-1)` for `n ≥ 1`, `ω ≥ 1`.
* **`adaptive_pipeline_queries_le_exponents`** (first sample): on every sample point Algorithm 4
  makes at most
  `207360 · 2^(ω-1) n^(ω+2) m² |Σ| ln((n+1) m) ln(1/δ) + 1072 · 2^(ω-1) n^(ω+1) m² |Σ| ln²(1/δ)`
  membership queries.
* **`sampling_queries_le_exponents`** (each further sample): the sampling phase makes at most
  `1072 · 2^(ω-1) n^(ω+1) m² |Σ| ln²(1/δ)` queries.
* `expected_sampling_queries_le_exponents`: the bound `4 M |T|` for the expected cost of the
  sampling phase with accurate weights is at most `206 · 2^(ω-1) n^(ω+1) m² |Σ| ln(1/δ)`.

Here `n` is the maximum depth, `m` bounds the number of states per level, `0 < δ ≤ 1/2`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

namespace CountingToSampling

namespace LNFA

/-- `K = min(ω n^ω, ⌊(n/ω+1)^(ω-1)⌋) ≤ 2^(ω-1) n^(ω-1)` for `n ≥ 1`, `ω ≥ 1`. -/
theorem Alg4.Kw_le_pow {ω n : ℕ} (hω : 1 ≤ ω) (hn : 1 ≤ n) :
    (Alg4.Kw ω n : ℝ) ≤ 2 ^ (ω - 1) * (n : ℝ) ^ (ω - 1) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hω' : (1 : ℝ) ≤ ω := by exact_mod_cast hω
  have hbase0 : (0 : ℝ) ≤ (n : ℝ) / ω + 1 := by positivity
  have hbase : (n : ℝ) / ω + 1 ≤ 2 * n := by
    have : (n : ℝ) / ω ≤ n := div_le_self (by linarith) hω'
    linarith
  have h1 : (Alg4.Kw ω n : ℝ) ≤ ((⌊((n : ℝ) / ω + 1) ^ (ω - 1)⌋₊ : ℕ) : ℝ) := by
    exact_mod_cast min_le_right _ _
  have h2 : ((⌊((n : ℝ) / ω + 1) ^ (ω - 1)⌋₊ : ℕ) : ℝ) ≤ (2 * (n : ℝ)) ^ (ω - 1) :=
    (Nat.floor_le (by positivity)).trans (pow_le_pow_left₀ hbase0 hbase _)
  rw [mul_pow] at h2
  exact h1.trans h2

variable {α Q : Type*} [Finite α] [Finite Q] {A : LNFA α Q}

lemma pow_pred_mul_pow {n ω : ℕ} (hω : 1 ≤ ω) (j : ℕ) :
    (n : ℝ) ^ (ω - 1) * (n : ℝ) ^ (j + 1) = (n : ℝ) ^ (ω + j) := by
  rw [← pow_add]
  congr 1
  omega

/-- **The first sample**: with `K = Alg4.Kw ω n`, Algorithm 4 makes on every sample point at
most `207360 · 2^(ω-1) n^(ω+2) m² |Σ| ln((n+1) m) ln(1/δ)
  + 1072 · 2^(ω-1) n^(ω+1) m² |Σ| ln²(1/δ)` membership queries. -/
theorem adaptive_pipeline_queries_le_exponents {n m ω : ℕ} (hω : 1 ≤ ω) (hn1 : 1 ≤ n)
    (hn : ∀ q, A.level q ≤ n) (hm : ∀ i, A.levelCard i ≤ m) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (hQ : 2 ≤ Nat.card Q)
    (s : Fin (Alg4.κ δ) → CState A) (I : Indep α) (qF : Q)
    (x : Fin (Alg4.Rhat (Alg4.Kw ω n) n δ qF
          (medW fun i => budgetOut (Alg4.b A (Alg4.Kw ω n) n) (s i)))
      → A.Tape n × Fin (Alg4.Mhat (Alg4.Kw ω n) n δ qF
          (medW fun i => budgetOut (Alg4.b A (Alg4.Kw ω n) n) (s i)))) :
    preQueries (Alg4.b A (Alg4.Kw ω n) n) s
        + (A.budgetSampleQueries I n qF
            (Alg4.Mhat (Alg4.Kw ω n) n δ qF
              (medW fun i => budgetOut (Alg4.b A (Alg4.Kw ω n) n) (s i)))
            (4 * Alg4.Rhat (Alg4.Kw ω n) n δ qF
                (medW fun i => budgetOut (Alg4.b A (Alg4.Kw ω n) n) (s i))
              * Fintype.card A.Trans) x : ℝ)
      ≤ 207360 * 2 ^ (ω - 1) * (n : ℝ) ^ (ω + 2) * m ^ 2 * Nat.card α
            * Real.log ((n + 1) * m) * Real.log (1 / δ)
        + 1072 * 2 ^ (ω - 1) * (n : ℝ) ^ (ω + 1) * m ^ 2 * Nat.card α
            * Real.log (1 / δ) ^ 2 := by
  have h := adaptive_pipeline_queries_le_sizes (Alg4.one_le_Kw hω hn1) hn1 hn hm hδ0 hδ hQ s I
    qF x
  refine h.trans ?_
  have hK := Alg4.Kw_le_pow hω hn1
  have hD0 : 0 ≤ Real.log (1 / δ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  have hQle : (Nat.card Q : ℝ) ≤ (n + 1) * m := by exact_mod_cast card_states_le hn hm
  have hQ2 : (2 : ℝ) ≤ Nat.card Q := by exact_mod_cast hQ
  have hlog0 : 0 ≤ Real.log (((n : ℝ) + 1) * m) := Real.log_nonneg (by linarith)
  have e3 := pow_pred_mul_pow (n := n) hω 2
  have e2 := pow_pred_mul_pow (n := n) hω 1
  have h1 : 207360 * (Alg4.Kw ω n : ℝ) * (n : ℝ) ^ 3 * m ^ 2 * Nat.card α
        * Real.log (((n : ℝ) + 1) * m) * Real.log (1 / δ)
      ≤ 207360 * (2 ^ (ω - 1) * (n : ℝ) ^ (ω - 1)) * (n : ℝ) ^ 3 * m ^ 2 * Nat.card α
        * Real.log (((n : ℝ) + 1) * m) * Real.log (1 / δ) := by
    have hc : (0 : ℝ) ≤ (n : ℝ) ^ 3 * m ^ 2 * Nat.card α
        * Real.log (((n : ℝ) + 1) * m) * Real.log (1 / δ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hK hc]
  have h2 : 1072 * (Alg4.Kw ω n : ℝ) * (n : ℝ) ^ 2 * m ^ 2 * Nat.card α * Real.log (1 / δ) ^ 2
      ≤ 1072 * (2 ^ (ω - 1) * (n : ℝ) ^ (ω - 1)) * (n : ℝ) ^ 2 * m ^ 2 * Nat.card α
        * Real.log (1 / δ) ^ 2 := by
    have hc : (0 : ℝ) ≤ (n : ℝ) ^ 2 * m ^ 2 * Nat.card α * Real.log (1 / δ) ^ 2 := by
      positivity
    nlinarith [mul_le_mul_of_nonneg_right hK hc]
  have e1 : 207360 * (2 ^ (ω - 1) * (n : ℝ) ^ (ω - 1)) * (n : ℝ) ^ 3 * m ^ 2 * Nat.card α
        * Real.log (((n : ℝ) + 1) * m) * Real.log (1 / δ)
      = 207360 * 2 ^ (ω - 1) * ((n : ℝ) ^ (ω - 1) * (n : ℝ) ^ (2 + 1)) * m ^ 2 * Nat.card α
        * Real.log (((n : ℝ) + 1) * m) * Real.log (1 / δ) := by ring
  have e1' : 1072 * (2 ^ (ω - 1) * (n : ℝ) ^ (ω - 1)) * (n : ℝ) ^ 2 * m ^ 2 * Nat.card α
        * Real.log (1 / δ) ^ 2
      = 1072 * 2 ^ (ω - 1) * ((n : ℝ) ^ (ω - 1) * (n : ℝ) ^ (1 + 1)) * m ^ 2 * Nat.card α
        * Real.log (1 / δ) ^ 2 := by ring
  rw [e1, e3] at h1
  rw [e1', e2] at h2
  linarith

/-- **Each further sample**: the sampling phase makes at most
`1072 · 2^(ω-1) n^(ω+1) m² |Σ| ln²(1/δ)` membership queries. -/
theorem sampling_queries_le_exponents {n m ω : ℕ} (hω : 1 ≤ ω) (hn1 : 1 ≤ n)
    (hn : ∀ q, A.level q ≤ n) (hm : ∀ i, A.levelCard i ≤ m) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 / 2) :
    4 * (Alg4.R (Alg4.Kw ω n) n δ : ℝ) * Fintype.card A.Trans
      ≤ 1072 * 2 ^ (ω - 1) * (n : ℝ) ^ (ω + 1) * m ^ 2 * Nat.card α * Real.log (1 / δ) ^ 2 := by
  have h := sampling_queries_le_sizes (Alg4.one_le_Kw hω hn1) hn1 hn hm hδ0 hδ
  refine h.trans ?_
  have hK := Alg4.Kw_le_pow hω hn1
  have e2 := pow_pred_mul_pow (n := n) hω 1
  have hc : (0 : ℝ) ≤ (n : ℝ) ^ 2 * m ^ 2 * Nat.card α * Real.log (1 / δ) ^ 2 := by positivity
  have h2 := mul_le_mul_of_nonneg_right hK hc
  have e1' : 2 ^ (ω - 1) * (n : ℝ) ^ (ω - 1) * ((n : ℝ) ^ 2 * m ^ 2 * Nat.card α
        * Real.log (1 / δ) ^ 2)
      = 2 ^ (ω - 1) * ((n : ℝ) ^ (ω - 1) * (n : ℝ) ^ (1 + 1)) * m ^ 2 * Nat.card α
        * Real.log (1 / δ) ^ 2 := by ring
  rw [e1', e2] at h2
  nlinarith

/-- The bound `4 M |T|` for the expected cost of the sampling phase with accurate weights is
at most `206 · 2^(ω-1) n^(ω+1) m² |Σ| ln(1/δ)`. -/
theorem expected_sampling_queries_le_exponents {n m ω : ℕ} (hω : 1 ≤ ω) (hn1 : 1 ≤ n)
    (hn : ∀ q, A.level q ≤ n) (hm : ∀ i, A.levelCard i ≤ m) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 / 2) :
    4 * (Alg4.M (Alg4.Kw ω n) n δ : ℝ) * Fintype.card A.Trans
      ≤ 206 * 2 ^ (ω - 1) * (n : ℝ) ^ (ω + 1) * m ^ 2 * Nat.card α * Real.log (1 / δ) := by
  have h := expected_sampling_queries_le_sizes (Alg4.one_le_Kw hω hn1) hn1 hn hm hδ0 hδ
  refine h.trans ?_
  have hK := Alg4.Kw_le_pow hω hn1
  have e2 := pow_pred_mul_pow (n := n) hω 1
  have hD0 : 0 ≤ Real.log (1 / δ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  have hc : (0 : ℝ) ≤ (n : ℝ) ^ 2 * m ^ 2 * Nat.card α * Real.log (1 / δ) := by positivity
  have h2 := mul_le_mul_of_nonneg_right hK hc
  have e1' : 2 ^ (ω - 1) * (n : ℝ) ^ (ω - 1) * ((n : ℝ) ^ 2 * m ^ 2 * Nat.card α
        * Real.log (1 / δ))
      = 2 ^ (ω - 1) * ((n : ℝ) ^ (ω - 1) * (n : ℝ) ^ (1 + 1)) * m ^ 2 * Nat.card α
        * Real.log (1 / δ) := by ring
  rw [e1', e2] at h2
  nlinarith

end LNFA

end CountingToSampling

#print axioms CountingToSampling.LNFA.Alg4.Kw_le_pow
#print axioms CountingToSampling.LNFA.adaptive_pipeline_queries_le_exponents
#print axioms CountingToSampling.LNFA.sampling_queries_le_exponents
#print axioms CountingToSampling.LNFA.expected_sampling_queries_le_exponents
