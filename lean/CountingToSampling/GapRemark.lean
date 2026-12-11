import CountingToSampling.Median

/-!
# The arithmetic of Remark `rem:gap`

The remark says that the median-of-means bound `exp(-γ (1 - 2p))` printed in Lemma 2.2 of
de Colnet–Meel–Mathur is not valid in general, that the bound given by its proof is
`exp(-γ (1 - 2p)² / 2)`, which is `exp(-γ / 8)` for `p ≤ 1/4`, and that with the union over the
histories the argument then needs `γ ≥ 8 (ln(16 |Q|) + (n + 2) |Q| ln 2)`.

## The counterexample (`β = 1`, `γ = 21`)

The variable is `μ + a` with probability `0.2` and `μ - a/4` otherwise (`gapVal μ a`, on the
sample space `Bool` with the law `gapLaw = Ber(0.2)`), and `ε = 0.9 a`.

* `integral_gapVal`, `variance_gapVal`, `gap_p_eq`: its mean is `μ`, its variance `a² / 4`, so
  `p = σ² / (ε² β) = 0.25 / 0.81`.
* `pi_bernoulli_heads_ge`: under the product of `n` Bernoulli laws, at least `k` of the
  coordinates are `true` with probability `binTail n k p = ∑_{j=k}^{n} C(n,j) p^j (1-p)^(n-j)`.
* `median_dev_iff`: for an odd number `2m + 1` of samples, a median deviates from `μ` by at
  least `ε` (for any `a/4 < ε ≤ a`) exactly when at least `m + 1` samples equal `μ + a`.
* `median_fail_prob`: hence the median of `21` samples fails with probability
  `binTail 21 11 0.2 = Pr[Bin(21, 0.2) ≥ 11]`.
* `binTail_21_11`, `binTail_21_11_bounds`: this is `462387293941 / 5^21`, between `9.6e-4` and
  `9.8e-4`.
* `printed_bound_bounds`: the printed bound `exp(-γ (1 - 2p))` is between `3.2e-4` and `3.3e-4`.
* `printed_bound_lt_binTail`, `printed_median_bound_fails`: the printed bound is smaller than the
  failure probability of the median.
* `binTail_le_hoeffding`: the bound `exp(-γ (1 - 2p)² / 2)` is not violated by this example.

## The corrected rate and parameter

* `hoeffding_rate_le`: `p ≤ 1/4 → exp(-γ (1 - 2p)² / 2) ≤ exp(-γ / 8)`.
* `printed_gamma`: `γ ≥ 2 ln(16 q) → exp(-γ / 2) ≤ 1 / (16 q)` (what Lemma 2.2 gives per
  history with the published `γ`).
* `history_factor`: this is larger than the required `1 / (16 q · 2^((n+2) q))` by the factor
  `2^((n+2) q)`.
* `corrected_gamma`: `γ ≥ 8 (ln(16 q) + (n + 2) q ln 2) → exp(-γ / 8) ≤ 1 / (16 q · 2^((n+2) q))`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

noncomputable section

namespace CountingToSampling

namespace GapRemark

/-! ## The binomial tail -/

/-- The binomial tail `Pr[Bin(n, p) ≥ k] = ∑_{j=k}^{n} C(n, j) p^j (1 - p)^(n - j)`. -/
def binTail (n k : ℕ) (p : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc k n, (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)

/-- The number of coordinates that are `true`. -/
def heads {n : ℕ} (ω : Fin n → Bool) : ℕ := #{i | ω i = true}

lemma heads_add_tails {n : ℕ} (ω : Fin n → Bool) : heads ω + #{i | ω i = false} = n := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i => ω i = true)
  simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] at h
  exact h

lemma heads_le {n : ℕ} (ω : Fin n → Bool) : heads ω ≤ n := by
  have := heads_add_tails ω
  omega

/-- There are `C(n, j)` assignments with exactly `j` coordinates `true`. -/
lemma card_heads_eq (n j : ℕ) : #{ω : Fin n → Bool | heads ω = j} = n.choose j := by
  have h := Finset.card_powersetCard j (Finset.univ : Finset (Fin n))
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [← h]
  refine Finset.card_nbij' (fun ω => ({i | ω i = true} : Finset (Fin n)))
    (fun s i => decide (i ∈ s)) ?_ ?_ ?_ ?_
  · intro ω hω
    rw [Finset.mem_coe, Finset.mem_filter] at hω
    exact Finset.mem_coe.2 (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hω.2⟩)
  · intro s hs
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hs
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    unfold heads
    rw [← hs.2]
    congr 1
    ext i
    simp
  · intro ω _
    funext i
    simp
  · intro s _
    ext i
    simp

/-- The probability of one assignment under the product of Bernoulli laws. -/
lemma pi_bernoulli_singleton (p : unitInterval) {n : ℕ} (ω : Fin n → Bool) :
    (Measure.pi fun _ : Fin n => bernoulliMeasure true false p).real {ω}
      = (p : ℝ) ^ heads ω * (1 - (p : ℝ)) ^ (n - heads ω) := by
  have hset : ({ω} : Set (Fin n → Bool)) = Set.univ.pi fun i => {ω i} :=
    (Set.univ_pi_singleton ω).symm
  have hfac : ∀ i, ((bernoulliMeasure true false p) {ω i}).toReal
      = if ω i = true then (p : ℝ) else 1 - (p : ℝ) := by
    intro i
    rw [← measureReal_def]
    cases h : ω i
    · rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ (MeasurableSet.singleton _) (by simp)
        rfl]
      simp
    · rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ (MeasurableSet.singleton _) rfl
        (by simp)]
      simp
  rw [hset, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  simp_rw [hfac]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have h1 := heads_add_tails ω
  have h2 : #{i | ¬ ω i = true} = n - heads ω := by
    simp only [Bool.not_eq_true]
    omega
  rw [h2]
  rfl

/-- **Binomial tail.** Under the product of `n` Bernoulli laws with parameter `p`, at least `k`
coordinates are `true` with probability `∑_{j=k}^{n} C(n, j) p^j (1 - p)^(n - j)`. -/
theorem pi_bernoulli_heads_ge (p : unitInterval) (n k : ℕ) :
    (Measure.pi fun _ : Fin n => bernoulliMeasure true false p).real {ω | k ≤ heads ω}
      = binTail n k p := by
  have hS : {ω : Fin n → Bool | k ≤ heads ω}
      = ↑({ω | k ≤ heads ω} : Finset (Fin n → Bool)) := by
    ext ω
    simp
  rw [hS, ← sum_measureReal_singleton]
  simp_rw [pi_bernoulli_singleton]
  rw [← Finset.sum_fiberwise_of_maps_to (g := heads) (t := Finset.Icc k n)
    (fun ω hω => Finset.mem_Icc.2 ⟨(Finset.mem_filter.1 hω).2, heads_le ω⟩)]
  unfold binTail
  refine Finset.sum_congr rfl fun j hj => ?_
  have hkj : k ≤ j := (Finset.mem_Icc.1 hj).1
  have hfil : (({ω | k ≤ heads ω} : Finset (Fin n → Bool)).filter fun ω => heads ω = j)
      = ({ω | heads ω = j} : Finset (Fin n → Bool)) := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨h ▸ hkj, h⟩
  rw [hfil, Finset.sum_congr rfl (g := fun _ => (p : ℝ) ^ j * (1 - (p : ℝ)) ^ (n - j))
    (fun ω hω => by rw [(Finset.mem_filter.1 hω).2]), Finset.sum_const, card_heads_eq,
    nsmul_eq_mul]
  ring

/-! ## The numbers of the counterexample -/

lemma Icc_11_21 : Finset.Icc 11 21 = Finset.Ico 11 22 := by
  ext k
  simp only [Finset.mem_Icc, Finset.mem_Ico]
  omega

/-- `Pr[Bin(21, 0.2) ≥ 11] = 462387293941 / 5^21`. -/
theorem binTail_21_11 : binTail 21 11 0.2 = 462387293941 / 476837158203125 := by
  unfold binTail
  rw [Icc_11_21, Finset.sum_Ico_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.choose]

/-- `Pr[Bin(21, 0.2) ≥ 11] ≈ 9.7 · 10⁻⁴`. -/
theorem binTail_21_11_bounds : 9.6e-4 < binTail 21 11 0.2 ∧ binTail 21 11 0.2 < 9.8e-4 := by
  rw [binTail_21_11]
  constructor <;> norm_num

lemma exp_eight : Real.exp 8 = Real.exp 1 ^ 8 := by
  rw [← Real.exp_natCast_mul]
  norm_num

/-- The printed bound `exp(-γ (1 - 2p))` for `γ = 21` and `p = 0.25 / 0.81` is about
`3.2 · 10⁻⁴`. -/
theorem printed_bound_bounds :
    3.2e-4 < Real.exp (-(21 : ℝ) * (1 - 2 * (0.25 / 0.81)))
      ∧ Real.exp (-(21 : ℝ) * (1 - 2 * (0.25 / 0.81))) < 3.3e-4 := by
  have h1 : -(21 : ℝ) * (1 - 2 * (0.25 / 0.81)) = -(8 + 1 / 27) := by norm_num
  have helo : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hehi : Real.exp 1 < (2.7183 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h27lo : (1 : ℝ) + 1 / 27 ≤ Real.exp (1 / 27) := by
    have := Real.add_one_le_exp (1 / 27 : ℝ)
    linarith
  have h27hi : Real.exp (1 / 27) ≤ (27 : ℝ) / 26 := by
    have h := Real.add_one_le_exp (-(1 / 27) : ℝ)
    rw [Real.exp_neg] at h
    have hpos := Real.exp_pos (1 / 27 : ℝ)
    have h' : (26 : ℝ) / 27 ≤ (Real.exp (1 / 27))⁻¹ := by linarith
    rw [le_inv_comm₀ (by norm_num) hpos] at h'
    refine h'.trans (le_of_eq ?_)
    norm_num
  have hpowlo : (2.718 : ℝ) ^ 8 < Real.exp 1 ^ 8 :=
    pow_lt_pow_left₀ helo (by norm_num) (by norm_num)
  have hpowhi : Real.exp 1 ^ 8 < (2.7183 : ℝ) ^ 8 :=
    pow_lt_pow_left₀ hehi (Real.exp_pos 1).le (by norm_num)
  have hlo : (3031 : ℝ) < Real.exp (8 + 1 / 27) := by
    rw [Real.exp_add, exp_eight]
    have h3 : (3031 : ℝ) < 2.718 ^ 8 * (1 + 1 / 27) := by norm_num
    have h4 : (2.718 : ℝ) ^ 8 * (1 + 1 / 27) ≤ Real.exp 1 ^ 8 * Real.exp (1 / 27) :=
      mul_le_mul hpowlo.le h27lo (by norm_num) (by positivity)
    linarith
  have hhi : Real.exp (8 + 1 / 27) < (3100 : ℝ) := by
    rw [Real.exp_add, exp_eight]
    have h3 : (2.7183 : ℝ) ^ 8 * (27 / 26) < 3100 := by norm_num
    have h4 : Real.exp 1 ^ 8 * Real.exp (1 / 27) ≤ (2.7183 : ℝ) ^ 8 * (27 / 26) :=
      mul_le_mul hpowhi.le h27hi (Real.exp_pos _).le (by norm_num)
    linarith
  rw [h1, Real.exp_neg]
  constructor
  · rw [lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    refine lt_trans hhi ?_
    norm_num
  · rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    refine lt_trans ?_ hlo
    norm_num

/-- **The printed bound is violated**: `exp(-γ (1 - 2p)) < Pr[Bin(21, 0.2) ≥ 11]` for `γ = 21`
and `p = 0.25 / 0.81`. -/
theorem printed_bound_lt_binTail :
    Real.exp (-(21 : ℝ) * (1 - 2 * (0.25 / 0.81))) < binTail 21 11 0.2 := by
  have h1 := printed_bound_bounds.2
  have h2 := binTail_21_11_bounds.1
  have h3 : (3.3e-4 : ℝ) < 9.6e-4 := by norm_num
  linarith

/-- The bound `exp(-γ (1 - 2p)² / 2)` given by Hoeffding's inequality is not violated by the
example. -/
theorem binTail_le_hoeffding :
    binTail 21 11 0.2 ≤ Real.exp (-(21 : ℝ) * (1 - 2 * (0.25 / 0.81)) ^ 2 / 2) := by
  have h1 := binTail_21_11_bounds.2
  have h2 : Real.exp (-2) ≤ Real.exp (-(21 : ℝ) * (1 - 2 * (0.25 / 0.81)) ^ 2 / 2) :=
    Real.exp_le_exp.2 (by norm_num)
  have h3 : (1 : ℝ) / 9 ≤ Real.exp (-2) := by
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h2' : Real.exp 2 = Real.exp 1 ^ 2 := by
      rw [← Real.exp_natCast_mul]
      norm_num
    have h4 : Real.exp 2 ≤ 9 := by
      rw [h2']
      nlinarith [Real.exp_pos 1]
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos 2) h4
  have h5 : (9.8e-4 : ℝ) < 1 / 9 := by norm_num
  linarith

/-! ## The two-point variable and its median -/

/-- The parameter `0.2` as an element of the unit interval. -/
def p02 : unitInterval := ⟨0.2, by norm_num, by norm_num⟩

/-- The law of one sample: `true` with probability `0.2`. -/
def gapLaw : Measure Bool := bernoulliMeasure true false p02

instance : IsProbabilityMeasure gapLaw := by
  unfold gapLaw
  infer_instance

/-- The two-point variable: `μ + a` on `true` (probability `0.2`), `μ - a/4` on `false`. -/
def gapVal (μ a : ℝ) (b : Bool) : ℝ := if b = true then μ + a else μ - a / 4

/-- The mean of the variable is `μ`. -/
theorem integral_gapVal (μ a : ℝ) : ∫ b, gapVal μ a b ∂gapLaw = μ := by
  unfold gapLaw
  rw [integral_bernoulliMeasure]
  simp only [gapVal, p02, smul_eq_mul]
  norm_num
  ring

/-- The variance of the variable is `a² / 4`. -/
theorem variance_gapVal (μ a : ℝ) : variance (gapVal μ a) gapLaw = a ^ 2 / 4 := by
  rw [variance_eq_sub MemLp.of_discrete, integral_gapVal]
  simp only [Pi.pow_apply]
  unfold gapLaw
  rw [integral_bernoulliMeasure]
  simp only [gapVal, p02, smul_eq_mul]
  norm_num
  ring

/-- With `β = 1` and `ε = 0.9 a`, the parameter `p = σ² / (ε² β)` of the lemma is
`0.25 / 0.81`. -/
theorem gap_p_eq (μ : ℝ) {a : ℝ} (ha : a ≠ 0) :
    variance (gapVal μ a) gapLaw / ((0.9 * a) ^ 2 * 1) = 0.25 / 0.81 := by
  rw [variance_gapVal]
  field_simp
  norm_num

/-- **The median of an odd number of samples.**  For `2m + 1` samples of the two-point variable
and any `ε` with `a/4 < ε ≤ a`, a median deviates from `μ` by at least `ε` exactly when at least
`m + 1` of the samples are equal to `μ + a`. -/
theorem median_dev_iff {μ a ε : ℝ} (ha : 0 < a) (hε1 : a / 4 < ε) (hε2 : ε ≤ a) {m : ℕ}
    (ω : Fin (2 * m + 1) → Bool) {M : ℝ} (hM : IsMedian (fun i => gapVal μ a (ω i)) M) :
    ε ≤ |M - μ| ↔ m + 1 ≤ heads ω := by
  have hcard : Fintype.card (Fin (2 * m + 1)) = 2 * m + 1 := Fintype.card_fin _
  have hsum := heads_add_tails ω
  obtain ⟨hM1, hM2⟩ := hM
  rw [hcard] at hM1 hM2
  beta_reduce at hM1 hM2
  have hval_ge : ∀ i, μ - a / 4 ≤ gapVal μ a (ω i) := by
    intro i
    unfold gapVal
    split_ifs <;> linarith
  have hval_le : ∀ i, gapVal μ a (ω i) ≤ μ + a := by
    intro i
    unfold gapVal
    split_ifs <;> linarith
  -- every median lies between the two values
  have hlow : μ - a / 4 ≤ M := by
    by_contra h
    rw [not_le] at h
    have hall : ({i | M < gapVal μ a (ω i)} : Finset (Fin (2 * m + 1))) = Finset.univ :=
      Finset.filter_true_of_mem fun i _ => lt_of_lt_of_le h (hval_ge i)
    rw [hall, Finset.card_univ, hcard] at hM2
    omega
  have hhigh : M ≤ μ + a := by
    by_contra h
    rw [not_le] at h
    have hall : ({i | gapVal μ a (ω i) < M} : Finset (Fin (2 * m + 1))) = Finset.univ :=
      Finset.filter_true_of_mem fun i _ => lt_of_le_of_lt (hval_le i) h
    rw [hall, Finset.card_univ, hcard] at hM1
    omega
  constructor
  · intro hdev
    by_contra hlt
    -- at least `m + 1` samples equal `μ - a/4`, so the median is `μ - a/4`
    have hMle : M ≤ μ - a / 4 := by
      by_contra h
      rw [not_le] at h
      have hsub : ({i | ω i = false} : Finset (Fin (2 * m + 1)))
          ⊆ ({i | gapVal μ a (ω i) < M} : Finset (Fin (2 * m + 1))) := by
        intro i hi
        rw [Finset.mem_filter] at hi ⊢
        refine ⟨hi.1, ?_⟩
        unfold gapVal
        rw [hi.2]
        simpa using h
      have := Finset.card_le_card hsub
      omega
    have hMeq : M = μ - a / 4 := le_antisymm hMle hlow
    rw [hMeq] at hdev
    have habs : |μ - a / 4 - μ| = a / 4 := by
      rw [show μ - a / 4 - μ = -(a / 4) by ring, abs_neg, abs_of_pos (by linarith)]
    rw [habs] at hdev
    linarith
  · intro hheads
    -- at least `m + 1` samples equal `μ + a`, so the median is `μ + a`
    have hMge : μ + a ≤ M := by
      by_contra h
      rw [not_le] at h
      have hsub : ({i | ω i = true} : Finset (Fin (2 * m + 1)))
          ⊆ ({i | M < gapVal μ a (ω i)} : Finset (Fin (2 * m + 1))) := by
        intro i hi
        rw [Finset.mem_filter] at hi ⊢
        refine ⟨hi.1, ?_⟩
        unfold gapVal
        rw [hi.2]
        simpa using h
      have := Finset.card_le_card hsub
      unfold heads at hheads
      omega
    have hMeq : M = μ + a := le_antisymm hhigh hMge
    rw [hMeq, show μ + a - μ = a by ring, abs_of_pos ha]
    exact hε2

/-- The event that some median of the samples deviates from `μ` by at least `ε` is the event
that at least `m + 1` samples equal `μ + a`; every median deviates on this event. -/
theorem median_fail_set {μ a ε : ℝ} (ha : 0 < a) (hε1 : a / 4 < ε) (hε2 : ε ≤ a) (m : ℕ) :
    {ω : Fin (2 * m + 1) → Bool |
        ∃ M, IsMedian (fun i => gapVal μ a (ω i)) M ∧ ε ≤ |M - μ|}
      = {ω | m + 1 ≤ heads ω}
    ∧ {ω : Fin (2 * m + 1) → Bool |
        ∀ M, IsMedian (fun i => gapVal μ a (ω i)) M → ε ≤ |M - μ|}
      = {ω | m + 1 ≤ heads ω} := by
  constructor
  · ext ω
    constructor
    · rintro ⟨M, hM, hdev⟩
      exact (median_dev_iff ha hε1 hε2 ω hM).1 hdev
    · intro h
      obtain ⟨M, hM⟩ := exists_isMedian fun i => gapVal μ a (ω i)
      exact ⟨M, hM, (median_dev_iff ha hε1 hε2 ω hM).2 h⟩
  · ext ω
    constructor
    · intro h
      obtain ⟨M, hM⟩ := exists_isMedian fun i => gapVal μ a (ω i)
      exact (median_dev_iff ha hε1 hε2 ω hM).1 (h M hM)
    · intro h M hM
      exact (median_dev_iff ha hε1 hε2 ω hM).2 h

/-- **The failure probability of the median** of `21` independent samples, with `ε = 0.9 a`, is
`Pr[Bin(21, 0.2) ≥ 11]`. -/
theorem median_fail_prob (μ : ℝ) {a : ℝ} (ha : 0 < a) :
    (Measure.pi fun _ : Fin 21 => gapLaw).real
        {ω | ∃ M, IsMedian (fun i => gapVal μ a (ω i)) M ∧ 0.9 * a ≤ |M - μ|}
      = binTail 21 11 0.2 := by
  have hset := (median_fail_set (μ := μ) ha (ε := 0.9 * a) (by linarith) (by linarith) 10).1
  have h := pi_bernoulli_heads_ge p02 21 11
  rw [show ((p02 : unitInterval) : ℝ) = 0.2 from rfl] at h
  rw [← h]
  exact congrArg _ hset

/-- **Counterexample to the printed median-of-means bound** (Remark `rem:gap`).  With batches of
`β = 1` sample, `γ = 21` batches and `ε = 0.9 a`, the printed bound `exp(-γ (1 - 2p))`,
`p = σ² / (ε² β)`, is smaller than the probability that the median of the batch means deviates
from the mean `μ` by at least `ε`. -/
theorem printed_median_bound_fails (μ : ℝ) {a : ℝ} (ha : 0 < a) :
    Real.exp (-(21 : ℝ) * (1 - 2 * (variance (gapVal μ a) gapLaw / ((0.9 * a) ^ 2 * 1))))
      < (Measure.pi fun _ : Fin 21 => gapLaw).real
          {ω | ∃ M, IsMedian (fun i => gapVal μ a (ω i)) M ∧ 0.9 * a ≤ |M - μ|} := by
  rw [gap_p_eq μ ha.ne', median_fail_prob μ ha]
  exact printed_bound_lt_binTail

/-! ## The corrected rate and parameter -/

/-- For `p ≤ 1/4` the rate given by Hoeffding's inequality is `exp(-γ / 8)`. -/
theorem hoeffding_rate_le {γ p : ℝ} (hγ : 0 ≤ γ) (hp : p ≤ 1 / 4) :
    Real.exp (-γ * (1 - 2 * p) ^ 2 / 2) ≤ Real.exp (-γ / 8) := by
  refine Real.exp_le_exp.2 ?_
  have h1 : (1 : ℝ) / 4 ≤ (1 - 2 * p) ^ 2 := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left h1 hγ
  linarith

/-- What the printed lemma gives with the published `γ ≥ 2 ln(16 |Q|)`:
`exp(-γ / 2) ≤ 1 / (16 |Q|)`. -/
theorem printed_gamma {γ : ℝ} {q : ℕ} (hq : 1 ≤ q) (hγ : 2 * Real.log (16 * q) ≤ γ) :
    Real.exp (-γ / 2) ≤ 1 / (16 * q) := by
  have hq0 : (0 : ℝ) < 16 * q := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  rw [one_div, ← Real.exp_log hq0, ← Real.exp_neg]
  exact Real.exp_le_exp.2 (by linarith)

/-- The bound per history is larger than the required one by the number `2^((n+2) |Q|)` of
histories. -/
theorem history_factor {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    (1 : ℝ) / (16 * q) = 2 ^ ((n + 2) * q) * (1 / (16 * q * 2 ^ ((n + 2) * q))) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have h2 : (0 : ℝ) < 2 ^ ((n + 2) * q) := by positivity
  field_simp

/-- **The corrected parameter** (Remark `rem:gap`).  If
`γ ≥ 8 (ln(16 |Q|) + (n + 2) |Q| ln 2)` then `exp(-γ / 8) ≤ 1 / (16 |Q| · 2^((n+2) |Q|))`. -/
theorem corrected_gamma {γ : ℝ} {q : ℕ} (hq : 1 ≤ q) (n : ℕ)
    (hγ : 8 * (Real.log (16 * q) + ((n : ℝ) + 2) * q * Real.log 2) ≤ γ) :
    Real.exp (-γ / 8) ≤ 1 / (16 * q * 2 ^ ((n + 2) * q)) := by
  have hq0 : (0 : ℝ) < 16 * q := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have key : Real.exp (Real.log (16 * q) + ((n : ℝ) + 2) * q * Real.log 2)
      = 16 * q * 2 ^ ((n + 2) * q) := by
    have hcast : ((n : ℝ) + 2) * q * Real.log 2 = (((n + 2) * q : ℕ) : ℝ) * Real.log 2 := by
      push_cast
      ring
    rw [Real.exp_add, Real.exp_log hq0, hcast, Real.exp_natCast_mul,
      Real.exp_log (by norm_num)]
  rw [one_div, ← key, ← Real.exp_neg]
  exact Real.exp_le_exp.2 (by linarith)

/-- The corrected analysis: with `p ≤ 1/4` and the corrected `γ`, the Hoeffding bound for one
history is at most `1 / (16 |Q| · 2^((n+2) |Q|))`. -/
theorem corrected_bound {γ p : ℝ} {q : ℕ} (hq : 1 ≤ q) (n : ℕ) (hp : p ≤ 1 / 4)
    (hγ : 8 * (Real.log (16 * q) + ((n : ℝ) + 2) * q * Real.log 2) ≤ γ) :
    Real.exp (-γ * (1 - 2 * p) ^ 2 / 2) ≤ 1 / (16 * q * 2 ^ ((n + 2) * q)) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hlog1 : 0 ≤ Real.log (16 * q) := Real.log_nonneg (by linarith)
  have hlog2 : 0 ≤ ((n : ℝ) + 2) * q * Real.log 2 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    positivity
  exact (hoeffding_rate_le (by linarith) hp).trans (corrected_gamma hq n hγ)

end GapRemark

end CountingToSampling

#print axioms CountingToSampling.GapRemark.pi_bernoulli_heads_ge
#print axioms CountingToSampling.GapRemark.binTail_21_11_bounds
#print axioms CountingToSampling.GapRemark.printed_bound_bounds
#print axioms CountingToSampling.GapRemark.printed_bound_lt_binTail
#print axioms CountingToSampling.GapRemark.binTail_le_hoeffding
#print axioms CountingToSampling.GapRemark.integral_gapVal
#print axioms CountingToSampling.GapRemark.variance_gapVal
#print axioms CountingToSampling.GapRemark.median_dev_iff
#print axioms CountingToSampling.GapRemark.median_fail_set
#print axioms CountingToSampling.GapRemark.median_fail_prob
#print axioms CountingToSampling.GapRemark.printed_median_bound_fails
#print axioms CountingToSampling.GapRemark.hoeffding_rate_le
#print axioms CountingToSampling.GapRemark.printed_gamma
#print axioms CountingToSampling.GapRemark.history_factor
#print axioms CountingToSampling.GapRemark.corrected_gamma
#print axioms CountingToSampling.GapRemark.corrected_bound
