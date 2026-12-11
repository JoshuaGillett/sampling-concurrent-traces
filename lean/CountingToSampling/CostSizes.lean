import CountingToSampling.AdaptiveCost

/-!
# Sizes of a layered automaton and the cost in terms of `n`, `m` and `|Σ|`

The "Cost" paragraph of Section 10 expresses the query bounds through the maximum depth `n`,
the maximum number `m` of states per level and the alphabet size.

* `LNFA.levelCard A i`: the number of states at level `i`.
* `LNFA.card_states_le`: `|Q| ≤ (n + 1) m`.
* `LNFA.card_trans_le`: `|T| ≤ n m² |Σ|`.
* `LNFA.counter_cost_explicit` (Corollary 9.6): with `β = ⌈8 (1+ε) K n / ε²⌉` and
  `γ = ⌈2 ln(|Q|/δ) / ln(16/7)⌉`, the expected number of queries of the counter on the event
  that the weights are accurate is at most `85 · K n² |T| ln(|Q|/δ) / (ε² (1 - ε))`.
* `LNFA.queries_bound_sizes`, `LNFA.adaptive_pipeline_queries_le_sizes`: Algorithm 4 makes at
  most `207360 · K n³ m² |Σ| ln((n+1) m) ln(1/δ) + 1072 · K n² m² |Σ| ln²(1/δ)` membership
  queries on every sample point (first sample), of which the second term is the cost of each
  further sample.
* `LNFA.expected_sampling_queries_le_sizes`: `4 M |T| ≤ 206 · K n² m² |Σ| ln(1/δ)`, the bound
  for the expected cost of the sampling phase with accurate weights.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

namespace CountingToSampling

namespace LNFA

variable {α Q : Type*} [Finite α] [Finite Q] {A : LNFA α Q} {I : Indep α}

/-- The number of states at level `i`. -/
def levelCard (A : LNFA α Q) (i : ℕ) : ℕ := Nat.card {q : Q // A.level q = i}

omit [Finite α] in
/-- **`|Q| ≤ (n + 1) m`** for a layered automaton with levels `0, …, n` and at most `m` states
per level. -/
theorem card_states_le {n m : ℕ} (hn : ∀ q, A.level q ≤ n) (hm : ∀ i, A.levelCard i ≤ m) :
    Nat.card Q ≤ (n + 1) * m := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  have hfib : ∀ i, (Finset.univ.filter fun q : Q => A.level q = i).card = A.levelCard i := by
    intro i
    unfold levelCard
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h1 : (Finset.univ : Finset Q).card
      = ∑ i ∈ Finset.range (n + 1), (Finset.univ.filter fun q : Q => A.level q = i).card :=
    Finset.card_eq_sum_card_fiberwise fun q _ =>
      Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (hn q)))
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, h1]
  calc ∑ i ∈ Finset.range (n + 1), (Finset.univ.filter fun q : Q => A.level q = i).card
      ≤ ∑ _i ∈ Finset.range (n + 1), m :=
        Finset.sum_le_sum fun i _ => by rw [hfib]; exact hm i
    _ = (n + 1) * m := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- **`|T| ≤ n m² |Σ|`** for a layered automaton with levels `0, …, n` and at most `m` states
per level. -/
theorem card_trans_le {n m : ℕ} (hn : ∀ q, A.level q ≤ n) (hm : ∀ i, A.levelCard i ≤ m) :
    Fintype.card A.Trans ≤ n * m ^ 2 * Nat.card α := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  have : Fintype α := Fintype.ofFinite α
  have hfib : ∀ i, (Finset.univ.filter fun q : Q => A.level q = i).card = A.levelCard i := by
    intro i
    unfold levelCard
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  -- the transitions, grouped by the level of the source
  let B : Finset (Q × α × Q) := (Finset.range n).biUnion fun i =>
    (Finset.univ.filter fun q : Q => A.level q = i) ×ˢ
      ((Finset.univ : Finset α) ×ˢ (Finset.univ.filter fun q : Q => A.level q = i + 1))
  have hmem : ∀ τ : A.Trans, τ.1 ∈ B := by
    intro τ
    have hδ := τ.2
    have hl := A.level_δ hδ
    have hq := hn τ.1.2.2
    simp only [B, Finset.mem_biUnion, Finset.mem_range, Finset.mem_product, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨A.level τ.1.1, by omega, rfl, hl⟩
  have hcard : Nat.card A.Trans ≤ B.card := by
    have hinj : Function.Injective (fun τ : A.Trans => (⟨τ.1, hmem τ⟩ : {x // x ∈ B})) := by
      intro τ τ' h
      have h' : (τ.1 : Q × α × Q) = τ'.1 :=
        congrArg (fun y : {x // x ∈ B} => (y : Q × α × Q)) h
      exact Subtype.ext h'
    have h := Nat.card_le_card_of_injective _ hinj
    rwa [Nat.card_eq_fintype_card (α := {x // x ∈ B}), Fintype.card_coe] at h
  have hB : B.card ≤ n * m ^ 2 * Nat.card α := by
    calc B.card
        ≤ ∑ i ∈ Finset.range n, ((Finset.univ.filter fun q : Q => A.level q = i) ×ˢ
            ((Finset.univ : Finset α) ×ˢ
              (Finset.univ.filter fun q : Q => A.level q = i + 1))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ Finset.range n, m * (Nat.card α * m) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Finset.card_product, Finset.card_product, hfib, hfib, Finset.card_univ,
            Nat.card_eq_fintype_card]
          exact Nat.mul_le_mul (hm i) (Nat.mul_le_mul_left _ (hm (i + 1)))
      _ = n * m ^ 2 * Nat.card α := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
          ring
  rw [← Nat.card_eq_fintype_card]
  exact hcard.trans hB

/-! ## Corollary 9.6 in closed form -/

lemma log_sixteen_sevenths_ge : Real.log 2 ≤ Real.log (16 / 7) :=
  Real.log_le_log (by norm_num) (by norm_num)

open Classical in
/-- **Corollary 9.6 (expected cost of the counter), closed form.**  With
`β = ⌈8 (1+ε) K n / ε²⌉` and `γ = ⌈2 ln(|Q|/δ) / ln(16/7)⌉`, for `0 < ε < 1`, `K, n ≥ 1` and
`|Q| / δ ≥ 2`: the expected number of membership queries of the counter, on the event that the
returned weights are `ε`-accurate, is at most `85 · K n² |T| ln(|Q|/δ) / (ε² (1 - ε))`. -/
theorem counter_cost_explicit {n : ℕ} (hn : ∀ q, A.level q ≤ n) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) {K : ℕ} (hK : 1 ≤ K) (hn1 : 1 ≤ n) {δ : ℝ}
    (hQδ : 2 ≤ (Nat.card Q : ℝ) / δ) :
    ∫ s, (s.cost : ℝ) * (if (∀ q, (1 - ε) * (A.C I q : ℝ) ≤ s.weights.h q
        ∧ s.weights.h q ≤ (1 + ε) * (A.C I q : ℝ)) then 1 else 0)
        ∂(A.algCounterLaw I n ⌈2 * Real.log (Nat.card Q / δ) / Real.log (16 / 7)⌉₊
            ⌈8 * (1 + ε) * K * n / ε ^ 2⌉₊)
      ≤ 85 * K * n ^ 2 * Fintype.card A.Trans * Real.log (Nat.card Q / δ)
          / (ε ^ 2 * (1 - ε)) := by
  have h := alg_counter_cost (I := I) hn hε1
    ⌈2 * Real.log (Nat.card Q / δ) / Real.log (16 / 7)⌉₊ ⌈8 * (1 + ε) * K * n / ε ^ 2⌉₊
  refine h.trans ?_
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hKn : (1 : ℝ) ≤ K * n := by nlinarith
  have hε2 : 0 < ε ^ 2 := by positivity
  have hε2' : ε ^ 2 ≤ 1 := by nlinarith
  have h1ε : 0 < 1 - ε := by linarith
  have hT : (0 : ℝ) ≤ Fintype.card A.Trans := Nat.cast_nonneg _
  -- `β ≤ 17 K n / ε²`
  have hβ0 : 0 ≤ 8 * (1 + ε) * K * n / ε ^ 2 := by positivity
  have hβ : ((⌈8 * (1 + ε) * K * n / ε ^ 2⌉₊ : ℕ) : ℝ) ≤ 17 * (K * n) / ε ^ 2 := by
    have hc := (Nat.ceil_lt_add_one hβ0).le
    have h8 : 8 * (1 + ε) * K * n / ε ^ 2 ≤ 16 * (K * n) / ε ^ 2 := by
      rw [div_le_div_iff_of_pos_right hε2]
      nlinarith
    have h1 : (1 : ℝ) ≤ (K * n) / ε ^ 2 := by
      rw [le_div_iff₀ hε2]
      linarith
    have e : 17 * ((K : ℝ) * n) / ε ^ 2 = 16 * (K * n) / ε ^ 2 + (K * n) / ε ^ 2 := by ring
    linarith
  -- `γ ≤ 5 ln(|Q|/δ)`
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hL : Real.log 2 ≤ Real.log ((Nat.card Q : ℝ) / δ) :=
    Real.log_le_log (by norm_num) hQδ
  have hL0 : 0 ≤ Real.log ((Nat.card Q : ℝ) / δ) := by linarith
  have h167 := log_sixteen_sevenths_ge
  have hγ0 : 0 ≤ 2 * Real.log ((Nat.card Q : ℝ) / δ) / Real.log (16 / 7) :=
    div_nonneg (by linarith) (by linarith)
  have hγ : ((⌈2 * Real.log ((Nat.card Q : ℝ) / δ) / Real.log (16 / 7)⌉₊ : ℕ) : ℝ)
      ≤ 5 * Real.log ((Nat.card Q : ℝ) / δ) := by
    have hc := (Nat.ceil_lt_add_one hγ0).le
    have h2 : 2 * Real.log ((Nat.card Q : ℝ) / δ) / Real.log (16 / 7)
        ≤ 3 * Real.log ((Nat.card Q : ℝ) / δ) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    nlinarith
  -- assemble
  have hprod : ((⌈2 * Real.log ((Nat.card Q : ℝ) / δ) / Real.log (16 / 7)⌉₊ : ℕ) : ℝ)
        * ((⌈8 * (1 + ε) * K * n / ε ^ 2⌉₊ : ℕ) : ℝ)
      ≤ 5 * Real.log ((Nat.card Q : ℝ) / δ) * (17 * (K * n) / ε ^ 2) :=
    mul_le_mul hγ hβ (Nat.cast_nonneg _) (by linarith)
  rw [div_le_div_iff₀ h1ε (mul_pos hε2 h1ε)]
  have hnT : (0 : ℝ) ≤ n * Fintype.card A.Trans := by positivity
  have h3 := mul_le_mul_of_nonneg_right hprod hnT
  have e1 : 5 * Real.log ((Nat.card Q : ℝ) / δ) * (17 * (K * n) / ε ^ 2)
        * (n * Fintype.card A.Trans)
      = 85 * K * n ^ 2 * Fintype.card A.Trans * Real.log ((Nat.card Q : ℝ) / δ) / ε ^ 2 := by
    ring
  rw [e1] at h3
  have e2 : 85 * (K : ℝ) * n ^ 2 * Fintype.card A.Trans * Real.log ((Nat.card Q : ℝ) / δ)
        * (1 - ε)
      = 85 * K * n ^ 2 * Fintype.card A.Trans * Real.log ((Nat.card Q : ℝ) / δ) / ε ^ 2
          * (ε ^ 2 * (1 - ε)) := by
    field_simp
  have e3 : ((⌈2 * Real.log ((Nat.card Q : ℝ) / δ) / Real.log (16 / 7)⌉₊ : ℕ) : ℝ)
        * ((⌈8 * (1 + ε) * K * n / ε ^ 2⌉₊ : ℕ) : ℝ) * n * Fintype.card A.Trans
          * (ε ^ 2 * (1 - ε))
      = ((⌈2 * Real.log ((Nat.card Q : ℝ) / δ) / Real.log (16 / 7)⌉₊ : ℕ) : ℝ)
        * ((⌈8 * (1 + ε) * K * n / ε ^ 2⌉₊ : ℕ) : ℝ) * (n * Fintype.card A.Trans)
          * (ε ^ 2 * (1 - ε)) := by ring
  rw [e2, e3]
  exact mul_le_mul_of_nonneg_right h3 (mul_pos hε2 h1ε).le

/-! ## The cost of Algorithm 4 in terms of `n`, `m`, `|Σ|` -/

/-- The closed-form query bound of Theorem 10.1 in terms of the depth `n`, the number `m` of
states per level and the alphabet size. -/
theorem queries_bound_sizes {n m K : ℕ} (hn : ∀ q, A.level q ≤ n)
    (hm : ∀ i, A.levelCard i ≤ m) (hQ : 2 ≤ Nat.card Q) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 / 2) :
    207360 * (K : ℝ) * n ^ 2 * Fintype.card A.Trans * Real.log (Nat.card Q) * Real.log (1 / δ)
        + 1072 * K * n * Fintype.card A.Trans * Real.log (1 / δ) ^ 2
      ≤ 207360 * K * n ^ 3 * m ^ 2 * Nat.card α * Real.log ((n + 1) * m) * Real.log (1 / δ)
        + 1072 * K * n ^ 2 * m ^ 2 * Nat.card α * Real.log (1 / δ) ^ 2 := by
  have hT : (Fintype.card A.Trans : ℝ) ≤ n * m ^ 2 * Nat.card α := by
    exact_mod_cast card_trans_le hn hm
  have hT0 : (0 : ℝ) ≤ Fintype.card A.Trans := Nat.cast_nonneg _
  have hQle : (Nat.card Q : ℝ) ≤ (n + 1) * m := by exact_mod_cast card_states_le hn hm
  have hQ2 : (2 : ℝ) ≤ Nat.card Q := by exact_mod_cast hQ
  have hlogQ : Real.log (Nat.card Q) ≤ Real.log (((n : ℝ) + 1) * m) :=
    Real.log_le_log (by linarith) hQle
  have hlogQ0 : 0 ≤ Real.log (Nat.card Q : ℝ) := Real.log_nonneg (by linarith)
  have hD0 : 0 ≤ Real.log (1 / δ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have h1 : 207360 * (K : ℝ) * n ^ 2 * Fintype.card A.Trans * Real.log (Nat.card Q)
        * Real.log (1 / δ)
      ≤ 207360 * K * n ^ 2 * (n * m ^ 2 * Nat.card α) * Real.log (((n : ℝ) + 1) * m)
        * Real.log (1 / δ) := by
    refine mul_le_mul_of_nonneg_right ?_ hD0
    exact mul_le_mul (mul_le_mul_of_nonneg_left hT (by positivity)) hlogQ hlogQ0
      (by positivity)
  have h2 : 1072 * (K : ℝ) * n * Fintype.card A.Trans * Real.log (1 / δ) ^ 2
      ≤ 1072 * K * n * (n * m ^ 2 * Nat.card α) * Real.log (1 / δ) ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT (by positivity)) (by positivity)
  have e1 : 207360 * (K : ℝ) * n ^ 2 * (n * m ^ 2 * Nat.card α)
        * Real.log (((n : ℝ) + 1) * m) * Real.log (1 / δ)
      = 207360 * K * n ^ 3 * m ^ 2 * Nat.card α * Real.log (((n : ℝ) + 1) * m)
        * Real.log (1 / δ) := by ring
  have e2 : 1072 * (K : ℝ) * n * (n * m ^ 2 * Nat.card α) * Real.log (1 / δ) ^ 2
      = 1072 * K * n ^ 2 * m ^ 2 * Nat.card α * Real.log (1 / δ) ^ 2 := by ring
  linarith

/-- **The number of queries of Algorithm 4 in terms of `n`, `m`, `|Σ|`** ("Cost" paragraph,
first sample): on every sample point at most
`207360 · K n³ m² |Σ| ln((n+1) m) ln(1/δ) + 1072 · K n² m² |Σ| ln²(1/δ)`. -/
theorem adaptive_pipeline_queries_le_sizes {K n m : ℕ} (hK : 1 ≤ K) (hn1 : 1 ≤ n)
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
      ≤ 207360 * K * n ^ 3 * m ^ 2 * Nat.card α * Real.log ((n + 1) * m) * Real.log (1 / δ)
        + 1072 * K * n ^ 2 * m ^ 2 * Nat.card α * Real.log (1 / δ) ^ 2 :=
  (adaptive_pipeline_queries_le_bigO hK hn1 hδ0 hδ hQ s I qF x).trans
    (queries_bound_sizes hn hm hQ hδ0 hδ)

/-- The cost of each further sample (the sampling phase only):
`4 r |T| ≤ 1072 · K n² m² |Σ| ln²(1/δ)`. -/
theorem sampling_queries_le_sizes {K n m : ℕ} (hK : 1 ≤ K) (hn1 : 1 ≤ n)
    (hn : ∀ q, A.level q ≤ n) (hm : ∀ i, A.levelCard i ≤ m) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 / 2) :
    4 * (Alg4.R K n δ : ℝ) * Fintype.card A.Trans
      ≤ 1072 * K * n ^ 2 * m ^ 2 * Nat.card α * Real.log (1 / δ) ^ 2 := by
  have h := Alg4.sampling_queries_le A hK hn1 hδ0 hδ
  have hT : (Fintype.card A.Trans : ℝ) ≤ n * m ^ 2 * Nat.card α := by
    exact_mod_cast card_trans_le hn hm
  have h2 : 1072 * (K : ℝ) * n * Fintype.card A.Trans * Real.log (1 / δ) ^ 2
      ≤ 1072 * K * n * (n * m ^ 2 * Nat.card α) * Real.log (1 / δ) ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT (by positivity)) (by positivity)
  have e2 : 1072 * (K : ℝ) * n * (n * m ^ 2 * Nat.card α) * Real.log (1 / δ) ^ 2
      = 1072 * K * n ^ 2 * m ^ 2 * Nat.card α * Real.log (1 / δ) ^ 2 := by ring
  linarith

/-- The expected cost of the sampling phase with accurate weights:
`4 M |T| ≤ 206 · K n² m² |Σ| ln(1/δ)`. -/
theorem expected_sampling_queries_le_sizes {K n m : ℕ} (hK : 1 ≤ K) (hn1 : 1 ≤ n)
    (hn : ∀ q, A.level q ≤ n) (hm : ∀ i, A.levelCard i ≤ m) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 / 2) :
    4 * (Alg4.M K n δ : ℝ) * Fintype.card A.Trans
      ≤ 206 * K * n ^ 2 * m ^ 2 * Nat.card α * Real.log (1 / δ) := by
  have h := Alg4.expected_sampling_queries_le A hK hn1 hδ0 hδ
  have hT : (Fintype.card A.Trans : ℝ) ≤ n * m ^ 2 * Nat.card α := by
    exact_mod_cast card_trans_le hn hm
  have hD0 : 0 ≤ Real.log (1 / δ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  have h2 : 206 * (K : ℝ) * n * Fintype.card A.Trans * Real.log (1 / δ)
      ≤ 206 * K * n * (n * m ^ 2 * Nat.card α) * Real.log (1 / δ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT (by positivity)) hD0
  have e2 : 206 * (K : ℝ) * n * (n * m ^ 2 * Nat.card α) * Real.log (1 / δ)
      = 206 * K * n ^ 2 * m ^ 2 * Nat.card α * Real.log (1 / δ) := by ring
  linarith

end LNFA

/-! ## The order of the constant `B` (Corollary 6.4, last sentence) -/

/-- With the factorization bound (c), `K = ⌊(n/ω + 1)^(ω-1)⌋`, the constant
`B̄ = 2 + 3 K n` for `ε = 1/2` is `O(n^ω)` for fixed `ω`: `B̄ ≤ 5 · 2^(ω-1) n^ω`. -/
theorem Bbar_half_le_width {n ω : ℕ} (hn : 1 ≤ n) (hω : 1 ≤ ω) :
    Bbar (1 / 2) ⌊((n : ℝ) / ω + 1) ^ (ω - 1)⌋₊ n ≤ 5 * 2 ^ (ω - 1) * (n : ℝ) ^ ω := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hω' : (1 : ℝ) ≤ ω := by exact_mod_cast hω
  have hbase0 : (0 : ℝ) ≤ (n : ℝ) / ω + 1 := by positivity
  have hbase : (n : ℝ) / ω + 1 ≤ 2 * n := by
    have : (n : ℝ) / ω ≤ n := div_le_self (by linarith) hω'
    linarith
  have hK : ((⌊((n : ℝ) / ω + 1) ^ (ω - 1)⌋₊ : ℕ) : ℝ) ≤ (2 * (n : ℝ)) ^ (ω - 1) :=
    (Nat.floor_le (by positivity)).trans (pow_le_pow_left₀ hbase0 hbase _)
  have hpow : (n : ℝ) ^ ω = n ^ (ω - 1) * n := by
    rw [← pow_succ, Nat.sub_add_cancel hω]
  have h1 : (1 : ℝ) ≤ 2 ^ (ω - 1) * (n : ℝ) ^ (ω - 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hn')
  have h2 := mul_le_mul_of_nonneg_right hK (by linarith : (0 : ℝ) ≤ n)
  rw [mul_pow] at h2
  have hXn : (1 : ℝ) ≤ 2 ^ (ω - 1) * (n : ℝ) ^ (ω - 1) * n :=
    one_le_mul_of_one_le_of_one_le h1 hn'
  rw [Bbar_half, hpow]
  linarith

/-- With the factorization bound (b), `K = ω n^ω`, the constant `B̄ = 2 + 3 K n` for
`ε = 1/2` is `O(ω n^(ω+1))`: `B̄ ≤ 5 ω n^(ω+1)`. -/
theorem Bbar_half_le_antichain {n ω : ℕ} (hn : 1 ≤ n) (hω : 1 ≤ ω) :
    Bbar (1 / 2) (ω * n ^ ω) n ≤ 5 * ω * (n : ℝ) ^ (ω + 1) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hω' : (1 : ℝ) ≤ ω := by exact_mod_cast hω
  have h1 : (1 : ℝ) ≤ ω * (n : ℝ) ^ (ω + 1) :=
    one_le_mul_of_one_le_of_one_le hω' (one_le_pow₀ hn')
  rw [Bbar_half]
  push_cast
  rw [pow_succ] at h1 ⊢
  linarith

end CountingToSampling

#print axioms CountingToSampling.Bbar_half_le_width
#print axioms CountingToSampling.Bbar_half_le_antichain
#print axioms CountingToSampling.LNFA.card_states_le
#print axioms CountingToSampling.LNFA.card_trans_le
#print axioms CountingToSampling.LNFA.counter_cost_explicit
#print axioms CountingToSampling.LNFA.queries_bound_sizes
#print axioms CountingToSampling.LNFA.adaptive_pipeline_queries_le_sizes
#print axioms CountingToSampling.LNFA.sampling_queries_le_sizes
#print axioms CountingToSampling.LNFA.expected_sampling_queries_le_sizes
