import CountingToSampling.Main
import CountingToSampling.Width
import CountingToSampling.TailExtra
import CountingToSampling.CondMean
import CountingToSampling.Sharp
import CountingToSampling.SeriesExplicit

/-!
# The moment and tail bounds in the paper's conditional form

`Percolation.lean`, `TailExtra.lean` and `Sharp.lean` state every conditional bound in product
form, `E[f ; τ ∈ R] ≤ c · Pr[τ ∈ R]` and `Pr[A, τ ∈ R] ≤ c · Pr[τ ∈ R]`.  The paper writes
`E[f | τ ∈ R] ≤ c` and `Pr[A | τ ∈ R] ≤ c`.  Since `Pr[τ ∈ R] = w(root) / w(τ) > 0`
(`coins_retained_pos`), the two forms are equivalent.  This file states the paper's forms with
Mathlib's conditional measure `ProbabilityTheory.cond` (notation `μ[|A]`), and three statements
that the paper makes in words.

## What is proved

* `WTree.cond_integral_le`, `WTree.cond_real_le`: from the product form to the conditional
  form, for any event of positive probability.
* **`WTree.cond_moment_bound`** (Theorem `thm:moments`): `E[X^k | τ ∈ R] ≤ k! B^k`.
* **`WTree.cond_mgf_bound`**, **`WTree.cond_tail_bound`**, **`WTree.cond_tail_bound_second`**
  (Corollary `cor:tail`): `E[e^{sX} | τ ∈ R] ≤ 1 / (1 - sB)`,
  `Pr[X ≥ M | τ ∈ R] ≤ 2 e^{-M/(2B)}`, and `Pr[X ≥ M | τ ∈ R] ≤ (eM/B) e^{-M/B}` for `M ≥ B`.
* `WTree.bound_pos_of_nonempty`: `B > 0` when the target set is not empty, so the hypothesis
  `0 < B` of the second tail holds in the paper's setting.
* **`WTree.cond_sharp_moment_bound`** (Theorem `thm:sharp`): with the paper's
  `B* = μ + L_m`, `L_m` the maximum over the target set of the weighted loss of the root path,
  `E[X^k | τ ∈ R] ≤ (k+1)! (B*/2)^k`.
* **`WTree.cond_sharp_moment_tight`**: for `k = 1` the bound is attained at some target `τ`,
  so the constant `B*` cannot be lowered.
* **`WTree.setIntegral_E_of_depOn`**, **`WTree.setIntegral_retained_of_depOn`**: "conditioning
  on a closed set of retained nodes forces precisely the coins on that set; the other coins
  remain independent with their original biases" (the sentence after Lemma `lem:prod`, used
  again in the proof of Theorem `thm:sharp`).  For a function `G` of coins outside the forced
  ones, `E[G ; forced coins are true] = Pr[forced coins are true] · E[G]`.
* **`PS.tel_paper`** (Lemma `lem:tel` in the paper's parametrization `z = y - v d`).
* **`LNFA.canonTree_moment_bound`**: Theorem `thm:moments` on the canonical tree of a layered
  automaton, `E[|S(q)|^k ; τ ∈ R] ≤ k! B^k Pr[τ ∈ R]` with
  `B = C(q) h(init) / h(q) + K (1+ε)/(1-ε) · level q`, under the hypotheses of
  `canonTree_spread` (accurate weights at the reachable states, a factorization bound `K`).

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

namespace CountingToSampling

namespace WTree

variable {N : Type*} [Fintype N] (T : WTree N)

/-- Conditional expectation from a set integral. -/
lemma cond_integral_le {G : Set (N → Bool)} (hG : 0 < T.coins.real G) {f : (N → Bool) → ℝ}
    {c : ℝ} (h : ∫ ω in G, f ω ∂T.coins ≤ c * T.coins.real G) :
    ∫ ω, f ω ∂(T.coins[|G]) ≤ c := by
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def,
    smul_eq_mul, inv_mul_le_iff₀ hG]
  linarith

/-- Conditional probability from the probability of an intersection. -/
lemma cond_real_le {G A : Set (N → Bool)} (hG : 0 < T.coins.real G) {c : ℝ}
    (h : T.coins.real (G ∩ A) ≤ c * T.coins.real G) : (T.coins[|G]).real A ≤ c := by
  rw [measureReal_def, cond_apply MeasurableSet.of_discrete, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, inv_mul_le_iff₀ hG]
  linarith

/-- **Theorem `thm:moments`, conditional form**: `E[X^k | τ ∈ R] ≤ k! B^k`. -/
theorem cond_moment_bound {S : Finset N} {hq Λ L : ℝ} (h : T.Spread S hq Λ L) (τ : N) (k : ℕ) :
    ∫ ω, (T.count S ω : ℝ) ^ k ∂(T.coins[|{ω | T.Retained ω τ}])
      ≤ (k.factorial : ℝ) * T.bound S hq Λ L ^ k :=
  cond_integral_le T (T.coins_retained_pos τ) (T.moment_bound h τ k)

/-- **Corollary `cor:tail`**, the generating function: `E[e^{sX} | τ ∈ R] ≤ 1 / (1 - sB)`. -/
theorem cond_mgf_bound {S : Finset N} {hq Λ L : ℝ} (h : T.Spread S hq Λ L) (τ : N) {s : ℝ}
    (hs : 0 ≤ s) (hsB : s * T.bound S hq Λ L < 1) :
    ∫ ω, Real.exp (s * (T.count S ω : ℝ)) ∂(T.coins[|{ω | T.Retained ω τ}])
      ≤ (1 - s * T.bound S hq Λ L)⁻¹ :=
  cond_integral_le T (T.coins_retained_pos τ) (T.mgf_bound h τ hs hsB)

/-- **Corollary `cor:tail`**, first tail: `Pr[X ≥ M | τ ∈ R] ≤ 2 e^{-M/(2B)}`. -/
theorem cond_tail_bound {S : Finset N} {hq Λ L : ℝ} (h : T.Spread S hq Λ L) (τ : N) (M : ℝ) :
    (T.coins[|{ω | T.Retained ω τ}]).real {ω | M ≤ (T.count S ω : ℝ)}
      ≤ 2 * Real.exp (-M / (2 * T.bound S hq Λ L)) :=
  cond_real_le T (T.coins_retained_pos τ) (T.tail_bound h τ M)

/-- **Corollary `cor:tail`**, second tail: `Pr[X ≥ M | τ ∈ R] ≤ (eM/B) e^{-M/B}` for
`M ≥ B > 0`. -/
theorem cond_tail_bound_second {S : Finset N} {hq Λ L : ℝ} (h : T.Spread S hq Λ L) (τ : N)
    (hB : 0 < T.bound S hq Λ L) {M : ℝ} (hM : T.bound S hq Λ L ≤ M) :
    (T.coins[|{ω | T.Retained ω τ}]).real {ω | M ≤ (T.count S ω : ℝ)}
      ≤ Real.exp 1 * M / T.bound S hq Λ L * Real.exp (-M / T.bound S hq Λ L) :=
  cond_real_le T (T.coins_retained_pos τ) (T.tail_bound_sharp h τ hB hM)

/-- If the target set is not empty, `B > 0`. -/
theorem bound_pos_of_nonempty {S : Finset N} {hq Λ L : ℝ} (h : T.Spread S hq Λ L)
    (hS : S.Nonempty) : 0 < T.bound S hq Λ L := by
  have h1 : 0 < (S.card : ℝ) * T.w T.root / hq :=
    div_pos (mul_pos (Nat.cast_pos.2 (Finset.card_pos.2 hS)) (T.w_pos _)) h.hq_pos
  have h2 : 0 ≤ Λ * L := mul_nonneg h.Λ_nonneg h.L_nonneg
  unfold WTree.bound
  linarith

/-- **Theorem `thm:sharp`** with the paper's `B* = μ + L_m`, `L_m` the maximum over the target
set of the weighted loss of the root path, in conditional form:
`E[X^k | τ ∈ R] ≤ (k+1)! (B*/2)^k`. -/
theorem cond_sharp_moment_bound {S : Finset N} {hq : ℝ} (hw : ∀ x ∈ S, T.w x = hq)
    (hS : S.Nonempty) (τ : N) (k : ℕ) :
    ∫ ω, (T.count S ω : ℝ) ^ k ∂(T.coins[|{ω | T.Retained ω τ}])
      ≤ ((k + 1).factorial : ℝ)
        * (((S.card : ℝ) * T.w T.root / hq + S.sup' hS (T.condMeanLoss S hq)) / 2) ^ k := by
  obtain ⟨x₀, hx₀⟩ := hS
  have hq0 : 0 < hq := hw x₀ hx₀ ▸ T.w_pos x₀
  have hL0 : 0 ≤ S.sup' ⟨x₀, hx₀⟩ (T.condMeanLoss S hq) :=
    (T.condMeanLoss_nonneg hw x₀).trans (Finset.le_sup' (T.condMeanLoss S hq) hx₀)
  exact cond_integral_le T (T.coins_retained_pos τ)
    (T.sharp_moment_bound hq0 hw hL0
      (fun x hx => Finset.le_sup' (T.condMeanLoss S hq) hx) τ k)

/-- For `k = 1` the bound of Theorem `thm:sharp` is attained at some target `τ`: the constant
`B*` cannot be lowered. -/
theorem cond_sharp_moment_tight {S : Finset N} {hq : ℝ} (hw : ∀ x ∈ S, T.w x = hq)
    (hS : S.Nonempty) :
    ∃ τ ∈ S, ∫ ω, (T.count S ω : ℝ) ^ 1 ∂(T.coins[|{ω | T.Retained ω τ}])
      = ((1 + 1).factorial : ℝ)
        * (((S.card : ℝ) * T.w T.root / hq + S.sup' hS (T.condMeanLoss S hq)) / 2) ^ 1 := by
  obtain ⟨x, hxS, hx⟩ := T.exists_mem_condMean_eq_max hw hS
  refine ⟨x, hxS, ?_⟩
  have hpos := T.coins_retained_pos x
  unfold WTree.condMean at hx
  simp only [pow_one]
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def,
    smul_eq_mul, inv_mul_eq_div, hx]
  norm_num
  ring

open Classical in
/-- **Conditioning on forced coins.**  Let `U` be a set of nodes and `G` a function of the coins
of a set `B` that contains no non-root node of `U`.  Then
`E[G ; all non-root coins of U are true] = Pr[all non-root coins of U are true] · E[G]`:
given the forced coins, the other coins keep their joint law. -/
theorem setIntegral_E_of_depOn (U : Finset N) {G : (N → Bool) → ℝ} {B : Finset N}
    (hG : DepOn G B) (hdisj : Disjoint (U.erase T.root) B) :
    ∫ ω in T.E U, G ω ∂T.coins = T.coins.real (T.E U) * ∫ ω, G ω ∂T.coins := by
  classical
  have hF : DepOn (fun ω : N → Bool => if ω ∈ T.E U then (1 : ℝ) else 0) (U.erase T.root) := by
    intro ω ω' h
    have hiff : ω ∈ T.E U ↔ ω' ∈ T.E U := by
      show (∀ y ∈ U, y ≠ T.root → ω y = true) ↔ (∀ y ∈ U, y ≠ T.root → ω' y = true)
      refine forall_congr' fun y => imp_congr_right fun hy => imp_congr_right fun hne => ?_
      rw [h y (Finset.mem_erase.2 ⟨hne, hy⟩)]
    show (if ω ∈ T.E U then (1 : ℝ) else 0) = if ω' ∈ T.E U then (1 : ℝ) else 0
    by_cases hω : ω ∈ T.E U
    · have hω' := hiff.1 hω
      simp [hω, hω']
    · have hω' : ω' ∉ T.E U := fun h' => hω (hiff.2 h')
      simp [hω, hω']
  have h1 := T.integral_mul_of_depOn hdisj hF hG
  have hP : ∫ ω, (if ω ∈ T.E U then (1 : ℝ) else 0) ∂T.coins = T.coins.real (T.E U) := by
    rw [← integral_indicator_one MeasurableSet.of_discrete]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases hω : ω ∈ T.E U
    · simp [Set.indicator, hω]
    · simp [Set.indicator, hω]
  rw [← integral_indicator MeasurableSet.of_discrete, ← hP, ← h1]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  by_cases hω : ω ∈ T.E U
  · simp [Set.indicator, hω]
  · simp [Set.indicator, hω]

open Classical in
/-- The same for the event `τ ∈ R` and a function of coins off the root path of `τ`. -/
theorem setIntegral_retained_of_depOn (τ : N) {G : (N → Bool) → ℝ} {B : Finset N}
    (hG : DepOn G B) (hdisj : Disjoint ((T.path τ).erase T.root) B) :
    ∫ ω in {ω | T.Retained ω τ}, G ω ∂T.coins
      = T.coins.real {ω | T.Retained ω τ} * ∫ ω, G ω ∂T.coins := by
  rw [T.retained_eq]
  exact setIntegral_E_of_depOn T (T.path τ) hG hdisj

end WTree

namespace PS

/-- **Lemma `lem:tel`** in the paper's parametrization (`z = y - v d`). -/
theorem tel_paper {k : ℕ} {v d y : ℝ} (hv : 0 < v) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hy : v * d ≤ y) :
    ((k : ℝ) + 1) * v * ((y - v * d) ^ k - (1 - d) * y ^ k)
      ≤ y ^ (k + 1) - (y - v * d) ^ (k + 1) := by
  have h := PS.tel hv.le hd0 hd1 (sub_nonneg.2 hy) k
  rwa [sub_add_cancel] at h

end PS

namespace LNFA

variable {α Q : Type*} [Finite α] [Finite Q] {A : LNFA α Q} {I : Indep α}

/-- **Theorem `thm:moments` on the canonical tree.**
`E[|S(q)|^k ; τ ∈ R] ≤ k! · B^k · Pr[τ ∈ R]` with
`B = C(q) h(init) / h(q) + K (1+ε)/(1-ε) · level q`. -/
theorem canonTree_moment_bound (h : Q → ℝ) (hpos : ∀ q, 0 < h q)
    (hmono : ∀ {p a q}, A.δ p a q → h p ≤ h q) (K : ℕ) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (q : Q)
    (hh : ∀ q', (A.traces I q').Nonempty →
      (1 - ε) * (A.C I q' : ℝ) ≤ h q' ∧ h q' ≤ (1 + ε) * (A.C I q' : ℝ))
    (hK : ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t) (τ : A.Node I) (k : ℕ) :
    ∫ ω in {ω | (A.canonTree I h hpos hmono).Retained ω τ},
        ((A.canonTree I h hpos hmono).count (A.nodesAt I q) ω : ℝ) ^ k
          ∂(A.canonTree I h hpos hmono).coins
      ≤ (k.factorial : ℝ)
          * ((A.C I q : ℝ) * h A.init / h q + K * (1 + ε) / (1 - ε) * (A.level q : ℝ)) ^ k
          * (A.canonTree I h hpos hmono).coins.real
              {ω | (A.canonTree I h hpos hmono).Retained ω τ} := by
  have hs := LNFA.canonTree_spread h hpos hmono K ε hε0 hε1 q hh hK
  have hm := (A.canonTree I h hpos hmono).moment_bound hs τ k
  rwa [LNFA.canonTree_bound] at hm

end LNFA

end CountingToSampling

#print axioms CountingToSampling.WTree.cond_moment_bound
#print axioms CountingToSampling.WTree.cond_mgf_bound
#print axioms CountingToSampling.WTree.cond_tail_bound
#print axioms CountingToSampling.WTree.cond_tail_bound_second
#print axioms CountingToSampling.WTree.bound_pos_of_nonempty
#print axioms CountingToSampling.WTree.cond_sharp_moment_bound
#print axioms CountingToSampling.WTree.cond_sharp_moment_tight
#print axioms CountingToSampling.WTree.setIntegral_E_of_depOn
#print axioms CountingToSampling.WTree.setIntegral_retained_of_depOn
#print axioms CountingToSampling.PS.tel_paper
#print axioms CountingToSampling.LNFA.canonTree_moment_bound
