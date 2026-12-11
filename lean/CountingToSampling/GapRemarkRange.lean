import CountingToSampling.GapRemarkMore

/-!
# The remark on the gap: counterexamples inside the range `p ≤ 1/4`, and the printed rate

`GapRemark.printed_median_bound_fails` refutes the printed median-of-means bound
`exp(-γ (1 - 2p))` with the example of the paper, for which `p = σ² / (ε² β) = 0.25 / 0.81`
is larger than `1/4`.  The remark then works with `p ≤ 1/4`.  This file gives two
counterexamples with `p ≤ 1/4`, and three further statements about the rates.

* `printed_bound_fails_at_quarter`: the variable of the paper (`μ + a` with probability `0.2`,
  `μ - a/4` otherwise) with `ε = a`, `β = 1`, `γ = 21`: `p = 1/4` exactly, and
  `exp(-γ (1 - 2p))` is smaller than the probability that some median `M` of the `21` values
  has `|M - μ| ≥ ε`.
* **`printed_bound_fails_small_p`**: `μ + a` with probability `0.15`, `μ - 3a/17` otherwise,
  `ε = 0.9 a`, `β = 1`, `γ = 21`: `p = (3/17) / 0.81 < 1/4`, and `exp(-γ (1 - 2p)) < 2 · 10⁻⁵`
  is smaller than the probability, larger than `6.9 · 10⁻⁵`, that some median `M` has
  `|M - μ| > ε`.
* `published_gamma_insufficient_printed`: the item "Histories" at the printed rate: with the
  published `γ = ⌈2 ln(16 |Q|)⌉`, already `exp(-γ / 2)` exceeds the required bound
  `1 / (16 |Q| · 2^((n+2) |Q|))` per history.
* `smaller_gamma_suffices_at_eighth`, `four_ninths_lt`: the equivalence
  `corrected_gamma_iff` ("the argument needs `γ ≥ 8 (ln(16 |Q|) + (n+2) |Q| ln 2)`") is for the
  rate `exp(-γ/8)`, the Hoeffding rate at `p = 1/4`.  If the batches fail with probability
  `p ≤ 1/8`, the rate `exp(-γ (1-2p)² / 2)` reaches the required bound at `4/9` of that `γ`.
  The order `Θ(n |Q|)` is the same.

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open MeasureTheory ProbabilityTheory Finset

noncomputable section

namespace CountingToSampling.GapRemark


/-! ## (a) -/

example : (1 : ℝ) / 4 < 0.25 / 0.81 := by norm_num

/-! ## (b) -/

/-- With the published `γ = ⌈2 ln(16 |Q|)⌉` and the *printed* rate `exp(-γ / 2)`, the bound per
history is larger than the required `1 / (16 |Q| · 2^((n+2) |Q|))`. -/
theorem published_gamma_insufficient_printed {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    1 / (16 * (q : ℝ) * 2 ^ ((n + 2) * q)) < Real.exp (-Comparison.gammaPub q / 2) := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 := GapRemark.gammaPub_lt (q : ℝ)
  have hl2 := Comparison.two_thirds_le_log_two
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h2 : (4 : ℝ) / 3 ≤ ((n : ℝ) + 2) * q * Real.log 2 := by
    have h3 : (2 : ℝ) ≤ ((n : ℝ) + 2) * q := by nlinarith
    nlinarith
  rw [one_div, ← GapRemark.exp_corrected hq n, ← Real.exp_neg, Real.exp_lt_exp]
  linarith

/-! ## (c) -/

lemma exp_neg_21_half_lt : Real.exp (-(21 : ℝ) * (1 - 2 * (1 / 4))) < 3.3e-4 := by
  have h := printed_bound_bounds.2
  have hle : Real.exp (-(21 : ℝ) * (1 - 2 * (1 / 4)))
      ≤ Real.exp (-(21 : ℝ) * (1 - 2 * (0.25 / 0.81))) := Real.exp_le_exp.2 (by norm_num)
  linarith

/-- The paper's variable with `ε = a`: then `p = σ² / ε² = 1/4` exactly, and the printed bound
`exp(-γ (1 - 2p)) = exp(-10.5)` is smaller than the probability that the median deviates by at
least `ε`. -/
theorem printed_bound_fails_at_quarter (μ : ℝ) {a : ℝ} (ha : 0 < a) :
    variance (gapVal μ a) gapLaw / (a ^ 2 * 1) = 1 / 4
      ∧ Real.exp (-(21 : ℝ) * (1 - 2 * (variance (gapVal μ a) gapLaw / (a ^ 2 * 1))))
        < (Measure.pi fun _ : Fin 21 => gapLaw).real
            {ω | ∃ M, IsMedian (fun i => gapVal μ a (ω i)) M ∧ a ≤ |M - μ|} := by
  have hp : variance (gapVal μ a) gapLaw / (a ^ 2 * 1) = 1 / 4 := by
    rw [variance_gapVal]
    field_simp
  refine ⟨hp, ?_⟩
  have hset := (median_fail_set (μ := μ) ha (ε := a) (by linarith) le_rfl 10).1
  have h := pi_bernoulli_heads_ge p02 21 11
  rw [show ((p02 : unitInterval) : ℝ) = 0.2 from rfl] at h
  have hprob : (Measure.pi fun _ : Fin 21 => gapLaw).real
      {ω | ∃ M, IsMedian (fun i => gapVal μ a (ω i)) M ∧ a ≤ |M - μ|} = binTail 21 11 0.2 := by
    rw [← h]
    exact congrArg _ hset
  rw [hp, hprob]
  have h1 := exp_neg_21_half_lt
  have h2 := binTail_21_11_bounds.1
  have h3 : (3.3e-4 : ℝ) < 9.6e-4 := by norm_num
  linarith

/-! ## (d) -/

/-- The parameter `0.15`. -/
def p015 : unitInterval := ⟨0.15, by norm_num, by norm_num⟩

/-- `true` with probability `0.15`. -/
def law15 : Measure Bool := bernoulliMeasure true false p015

instance : IsProbabilityMeasure law15 := by
  unfold law15
  infer_instance

/-- `μ + a` on `true` (probability `0.15`), `μ - 3a/17` on `false`. -/
def val15 (μ a : ℝ) (b : Bool) : ℝ := if b = true then μ + a else μ - 3 * a / 17

theorem integral_val15 (μ a : ℝ) : ∫ b, val15 μ a b ∂law15 = μ := by
  unfold law15
  rw [integral_bernoulliMeasure]
  simp only [val15, p015, smul_eq_mul]
  norm_num
  ring

theorem variance_val15 (μ a : ℝ) : variance (val15 μ a) law15 = 3 * a ^ 2 / 17 := by
  rw [variance_eq_sub MemLp.of_discrete, integral_val15]
  simp only [Pi.pow_apply]
  unfold law15
  rw [integral_bernoulliMeasure]
  simp only [val15, p015, smul_eq_mul]
  norm_num
  ring

/-- `p = σ² / (ε² β) = (3/17) / 0.81 < 1/4` for `β = 1`, `ε = 0.9 a`. -/
theorem p15_eq (μ : ℝ) {a : ℝ} (ha : a ≠ 0) :
    variance (val15 μ a) law15 / ((0.9 * a) ^ 2 * 1) = 3 / 17 / 0.81 := by
  rw [variance_val15]
  field_simp
  norm_num

example : (3 : ℝ) / 17 / 0.81 < 1 / 4 := by norm_num

/-- The median of `2m + 1` samples deviates from `μ` by more than `ε` (strictly), for
`3a/17 ≤ ε < a`, exactly when at least `m + 1` samples equal `μ + a`. -/
theorem median15_dev_iff {μ a ε : ℝ} (ha : 0 < a) (hε1 : 3 * a / 17 ≤ ε) (hε2 : ε < a) {m : ℕ}
    (ω : Fin (2 * m + 1) → Bool) {M : ℝ} (hM : IsMedian (fun i => val15 μ a (ω i)) M) :
    ε < |M - μ| ↔ m + 1 ≤ heads ω := by
  have hcard : Fintype.card (Fin (2 * m + 1)) = 2 * m + 1 := Fintype.card_fin _
  have hsum := heads_add_tails ω
  obtain ⟨hM1, hM2⟩ := hM
  rw [hcard] at hM1 hM2
  beta_reduce at hM1 hM2
  have hval_ge : ∀ i, μ - 3 * a / 17 ≤ val15 μ a (ω i) := by
    intro i
    unfold val15
    split_ifs <;> linarith
  have hval_le : ∀ i, val15 μ a (ω i) ≤ μ + a := by
    intro i
    unfold val15
    split_ifs <;> linarith
  have hlow : μ - 3 * a / 17 ≤ M := by
    by_contra h
    rw [not_le] at h
    have hall : ({i | M < val15 μ a (ω i)} : Finset (Fin (2 * m + 1))) = Finset.univ :=
      Finset.filter_true_of_mem fun i _ => lt_of_lt_of_le h (hval_ge i)
    rw [hall, Finset.card_univ, hcard] at hM2
    omega
  have hhigh : M ≤ μ + a := by
    by_contra h
    rw [not_le] at h
    have hall : ({i | val15 μ a (ω i) < M} : Finset (Fin (2 * m + 1))) = Finset.univ :=
      Finset.filter_true_of_mem fun i _ => lt_of_le_of_lt (hval_le i) h
    rw [hall, Finset.card_univ, hcard] at hM1
    omega
  constructor
  · intro hdev
    by_contra hlt
    have hMle : M ≤ μ - 3 * a / 17 := by
      by_contra h
      rw [not_le] at h
      have hsub : ({i | ω i = false} : Finset (Fin (2 * m + 1)))
          ⊆ ({i | val15 μ a (ω i) < M} : Finset (Fin (2 * m + 1))) := by
        intro i hi
        rw [Finset.mem_filter] at hi ⊢
        refine ⟨hi.1, ?_⟩
        unfold val15
        rw [hi.2]
        simpa using h
      have := Finset.card_le_card hsub
      omega
    have hMeq : M = μ - 3 * a / 17 := le_antisymm hMle hlow
    rw [hMeq] at hdev
    have habs : |μ - 3 * a / 17 - μ| = 3 * a / 17 := by
      rw [show μ - 3 * a / 17 - μ = -(3 * a / 17) by ring, abs_neg, abs_of_pos (by linarith)]
    rw [habs] at hdev
    linarith
  · intro hheads
    have hMge : μ + a ≤ M := by
      by_contra h
      rw [not_le] at h
      have hsub : ({i | ω i = true} : Finset (Fin (2 * m + 1)))
          ⊆ ({i | M < val15 μ a (ω i)} : Finset (Fin (2 * m + 1))) := by
        intro i hi
        rw [Finset.mem_filter] at hi ⊢
        refine ⟨hi.1, ?_⟩
        unfold val15
        rw [hi.2]
        simpa using h
      have := Finset.card_le_card hsub
      unfold heads at hheads
      omega
    have hMeq : M = μ + a := le_antisymm hhigh hMge
    rw [hMeq, show μ + a - μ = a by ring, abs_of_pos ha]
    exact hε2

lemma Icc_11_21' : Finset.Icc 11 21 = Finset.Ico 11 22 := by
  ext k
  simp only [Finset.mem_Icc, Finset.mem_Ico]
  omega

/-- `Pr[Bin(21, 0.15) ≥ 11] > 6.9 · 10⁻⁵`. -/
theorem binTail_21_11_015 : 6.9e-5 < binTail 21 11 0.15 := by
  unfold binTail
  rw [Icc_11_21', Finset.sum_Ico_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.choose]

lemma exp_eleven : Real.exp 11 = Real.exp 1 ^ 11 := by
  rw [← Real.exp_natCast_mul]
  norm_num

/-- The printed bound `exp(-γ (1 - 2p))` for `γ = 21`, `p = (3/17)/0.81` is below `2 · 10⁻⁵`. -/
theorem printed15_lt : Real.exp (-(21 : ℝ) * (1 - 2 * (3 / 17 / 0.81))) < 2e-5 := by
  have hle : Real.exp (-(21 : ℝ) * (1 - 2 * (3 / 17 / 0.81))) ≤ Real.exp (-11) :=
    Real.exp_le_exp.2 (by norm_num)
  have helo : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hpow : (2.718 : ℝ) ^ 11 < Real.exp 1 ^ 11 :=
    pow_lt_pow_left₀ helo (by norm_num) (by norm_num)
  have h50 : (59000 : ℝ) < Real.exp 11 := by
    rw [exp_eleven]
    have : (59000 : ℝ) < 2.718 ^ 11 := by norm_num
    linarith
  have h2 : Real.exp (-11) < 2e-5 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    refine lt_trans ?_ h50
    norm_num
  linarith

/-- **A counterexample to the printed median-of-means bound with `p < 1/4` and a strict
deviation.**  Batches of `β = 1` sample, `γ = 21`, `ε = 0.9 a`: `p = σ² / (ε² β) < 1/4`, and
`exp(-γ (1 - 2p))` is smaller than the probability that the median deviates from `μ` by more
than `ε`. -/
theorem printed_bound_fails_small_p (μ : ℝ) {a : ℝ} (ha : 0 < a) :
    variance (val15 μ a) law15 / ((0.9 * a) ^ 2 * 1) < 1 / 4
      ∧ Real.exp (-(21 : ℝ) * (1 - 2 * (variance (val15 μ a) law15 / ((0.9 * a) ^ 2 * 1))))
        < (Measure.pi fun _ : Fin 21 => law15).real
            {ω | ∃ M, IsMedian (fun i => val15 μ a (ω i)) M ∧ 0.9 * a < |M - μ|} := by
  rw [p15_eq μ ha.ne']
  refine ⟨by norm_num, ?_⟩
  have hset : {ω : Fin (2 * 10 + 1) → Bool |
        ∃ M, IsMedian (fun i => val15 μ a (ω i)) M ∧ 0.9 * a < |M - μ|}
      = {ω | 10 + 1 ≤ heads ω} := by
    ext ω
    constructor
    · rintro ⟨M, hM, hdev⟩
      exact (median15_dev_iff ha (by linarith) (by linarith) ω hM).1 hdev
    · intro h
      obtain ⟨M, hM⟩ := exists_isMedian fun i => val15 μ a (ω i)
      exact ⟨M, hM, (median15_dev_iff ha (by linarith) (by linarith) ω hM).2 h⟩
  have h := pi_bernoulli_heads_ge p015 21 11
  rw [show ((p015 : unitInterval) : ℝ) = 0.15 from rfl] at h
  have hprob : (Measure.pi fun _ : Fin 21 => law15).real
      {ω | ∃ M, IsMedian (fun i => val15 μ a (ω i)) M ∧ 0.9 * a < |M - μ|}
        = binTail 21 11 0.15 := by
    rw [← h]
    exact congrArg _ hset
  rw [hprob]
  have h1 := printed15_lt
  have h2 := binTail_21_11_015
  have h3 : (2e-5 : ℝ) < 6.9e-5 := by norm_num
  linarith


theorem smaller_gamma_suffices_at_eighth {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    Real.exp (-(4 / 9 * (8 * (Real.log (16 * q) + ((n : ℝ) + 2) * q * Real.log 2)))
        * (1 - 2 * (1 / 8 : ℝ)) ^ 2 / 2)
      ≤ 1 / (16 * q * 2 ^ ((n + 2) * q)) := by
  have e : -(4 / 9 * (8 * (Real.log (16 * q) + ((n : ℝ) + 2) * q * Real.log 2)))
        * (1 - 2 * (1 / 8 : ℝ)) ^ 2 / 2
      = -(8 * (Real.log (16 * q) + ((n : ℝ) + 2) * q * Real.log 2)) / 8 := by ring
  rw [e]
  exact corrected_gamma hq n le_rfl

/-- and `4/9` of the "needed" value is strictly smaller than it. -/
theorem four_ninths_lt {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    4 / 9 * (8 * (Real.log (16 * q) + ((n : ℝ) + 2) * q * Real.log 2))
      < 8 * (Real.log (16 * q) + ((n : ℝ) + 2) * q * Real.log 2) := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h := corrected_gamma_ge (n := (n : ℝ)) (Qc := (q : ℝ)) (Nat.cast_nonneg n) hq'
  have h1 : 0 ≤ Real.log (16 * (q : ℝ)) := Real.log_nonneg (by linarith)
  have hl2 := Comparison.two_thirds_le_log_two
  have h2 : (4 : ℝ) / 3 ≤ ((n : ℝ) + 2) * q * Real.log 2 := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h3 : (2 : ℝ) ≤ ((n : ℝ) + 2) * q := by nlinarith
    nlinarith
  linarith

end CountingToSampling.GapRemark

#print axioms CountingToSampling.GapRemark.published_gamma_insufficient_printed
#print axioms CountingToSampling.GapRemark.printed_bound_fails_at_quarter
#print axioms CountingToSampling.GapRemark.printed_bound_fails_small_p
#print axioms CountingToSampling.GapRemark.smaller_gamma_suffices_at_eighth
#print axioms CountingToSampling.GapRemark.four_ninths_lt
