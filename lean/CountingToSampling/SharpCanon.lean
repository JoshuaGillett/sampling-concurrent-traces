import CountingToSampling.Sharp
import CountingToSampling.CondMean
import CountingToSampling.Main

/-!
# The sharp bounds in terms of the constant `B`, and on the canonical tree

`Sharp.lean` proves Theorem 5.11 with `B* = μ + Lm`, where `Lm` bounds the weighted path loss.
Under the hypotheses of the moment bound (`T.Spread S hq Λ L`, with `B = μ + Λ L`) the weighted
path loss is at most `Λ L` (`Spread.condMeanLoss_le`), so `B* ≤ B`.

* `WTree.Spread.sharp_moment_bound`: `E[X^k ; τ retained] ≤ (k+1)! (B/2)^k Pr[τ retained]`.
  Since `(k+1) ≤ 2^k`, this improves `WTree.moment_bound` (`k! B^k`).
* `WTree.Spread.sharp_tail_bound`: `Pr[X ≥ M, τ retained] ≤ 4 e^{-M/B} Pr[τ retained]`.
* `LNFA.canonTree_sharp_moment_bound`, `LNFA.canonTree_sharp_tail_bound`: the same on the
  canonical tree of a layered automaton with valid `ε`-accurate weights, with the constant
  `Bbar ε K n` of the sampler theorems.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

namespace CountingToSampling

namespace WTree

variable {N : Type*} [Fintype N] (T : WTree N)

variable {T} in
/-- **The sharp moment bound with the constant `B`** of Definition 5.1:
`E[X^k ; τ retained] ≤ (k+1)! (B/2)^k Pr[τ retained]`. -/
theorem Spread.sharp_moment_bound {S : Finset N} {hq Λ L : ℝ} (h : T.Spread S hq Λ L) (τ : N)
    (k : ℕ) :
    ∫ ω in {ω | T.Retained ω τ}, (T.count S ω : ℝ) ^ k ∂T.coins
      ≤ ((k + 1).factorial : ℝ) * (T.bound S hq Λ L / 2) ^ k
        * T.coins.real {ω | T.Retained ω τ} :=
  T.sharp_moment_bound h.hq_pos h.weight (mul_nonneg h.Λ_nonneg h.L_nonneg)
    (fun x _ => h.condMeanLoss_le x) τ k

variable {T} in
/-- **The sharp tail with the constant `B`**:
`Pr[X ≥ M, τ retained] ≤ 4 e^{-M/B} Pr[τ retained]`. -/
theorem Spread.sharp_tail_bound {S : Finset N} {hq Λ L : ℝ} (h : T.Spread S hq Λ L) (τ : N)
    (M : ℝ) :
    T.coins.real ({ω | T.Retained ω τ} ∩ {ω | M ≤ (T.count S ω : ℝ)})
      ≤ 4 * Real.exp (-M / T.bound S hq Λ L) * T.coins.real {ω | T.Retained ω τ} :=
  T.sharp_tail_bound h.hq_pos h.weight (mul_nonneg h.Λ_nonneg h.L_nonneg)
    (fun x _ => h.condMeanLoss_le x) τ M

open PowerSeries Classical in
/-- **Theorem 5.11, the intermediate bound**: coefficient by coefficient,
`E[e^{sX} ; τ retained] ≼ exp (μ s / (1 - s ζ)) / (1 - s ζ)² · Pr[τ retained]` with
`ζ = Lm / 2` (see `PS.G_eq_subst` for the series `PS.G`), that is,
`E[X^k ; τ retained] ≤ k! [s^k] G μ Lm · Pr[τ retained]`. -/
theorem sharp_moment_bound_mid {S : Finset N} {hq Lm : ℝ} (hq0 : 0 < hq)
    (hw : ∀ x ∈ S, T.w x = hq) (hLm0 : 0 ≤ Lm)
    (hLm : ∀ x ∈ S, ∑ v ∈ (T.path x).erase T.root,
      (1 - T.ρ v) * (T.w v * (T.desc S v : ℝ) / hq) ≤ Lm) (τ : N) (k : ℕ) :
    ∫ ω in {ω | T.Retained ω τ}, (T.count S ω : ℝ) ^ k ∂T.coins
      ≤ (k.factorial : ℝ) * coeff k (PS.G ((S.card : ℝ) * T.w T.root / hq) Lm)
        * T.coins.real {ω | T.Retained ω τ} := by
  classical
  obtain ⟨i, hi⟩ := T.anc_root τ
  have hΨ := T.Ψ_le hq0 hw τ i Lm hLm0 (by
    intro x hx _
    rw [hi, T.wloss_root]
    exact hLm x hx)
  rw [hi, T.pp_root, T.subMean_root] at hΨ
  have hk := hΨ k
  rw [coeff_C_mul] at hk
  have hfact : (0 : ℝ) ≤ k.factorial := Nat.cast_nonneg _
  rw [T.integral_retained_count_pow]
  calc (k.factorial : ℝ) * coeff k (T.Ψ S T.root τ)
      ≤ (k.factorial : ℝ) * (T.coins.real {ω | T.Retained ω τ}
          * coeff k (PS.G ((S.card : ℝ) * T.w T.root / hq) Lm)) :=
        mul_le_mul_of_nonneg_left hk hfact
    _ = (k.factorial : ℝ) * coeff k (PS.G ((S.card : ℝ) * T.w T.root / hq) Lm)
          * T.coins.real {ω | T.Retained ω τ} := by ring

end WTree

namespace LNFA

variable {α Q : Type*} [Finite α] [Finite Q] {A : LNFA α Q} {I : Indep α} {h : Q → ℝ}
  {hpos : ∀ q, 0 < h q} {hmono : ∀ {p a q}, A.δ p a q → h p ≤ h q}

/-- **Theorem 5.11 on the canonical tree.**  For valid weights that are `(1 ± ε)`-accurate, a
factorization bound `K` and levels at most `n`: for every state `q`, every node `τ` and every
`k`, `E[|S(q)|^k ; τ ∈ R] ≤ (k+1)! (B̄/2)^k Pr[τ ∈ R]` with `B̄ = Bbar ε K n`. -/
theorem canonTree_sharp_moment_bound (h_init : h A.init = 1) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε < 1)
    (hh : ∀ q', (A.traces I q').Nonempty →
      (1 - ε) * (A.C I q' : ℝ) ≤ h q' ∧ h q' ≤ (1 + ε) * (A.C I q' : ℝ))
    {K : ℕ} (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t)
    {n : ℕ} (hn : ∀ q, A.level q ≤ n) (q : Q) (τ : A.Node I) (k : ℕ) :
    ∫ ω in {ω | (A.canonTree I h hpos hmono).Retained ω τ},
        ((A.canonTree I h hpos hmono).count (A.nodesAt I q) ω : ℝ) ^ k
          ∂(A.canonTree I h hpos hmono).coins
      ≤ ((k + 1).factorial : ℝ) * (Bbar ε K n / 2) ^ k
        * (A.canonTree I h hpos hmono).coins.real
            {ω | (A.canonTree I h hpos hmono).Retained ω τ} := by
  have hs := canonTree_spread h hpos hmono K ε hε0 hε1 q hh (hK q)
  have hb := canonTree_bound_le (hpos := hpos) (hmono := hmono) h_init hε0 hε1 hh K hn q
  refine (hs.sharp_moment_bound τ k).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    measureReal_nonneg
  exact pow_le_pow_left₀ (div_nonneg hs.bound_nonneg (by norm_num))
    (div_le_div_of_nonneg_right hb (by norm_num)) k

/-- **Corollary 5.12 on the canonical tree**:
`Pr[|S(q)| ≥ M, τ ∈ R] ≤ 4 e^{-M/B̄} Pr[τ ∈ R]`. -/
theorem canonTree_sharp_tail_bound (h_init : h A.init = 1) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε < 1)
    (hh : ∀ q', (A.traces I q').Nonempty →
      (1 - ε) * (A.C I q' : ℝ) ≤ h q' ∧ h q' ≤ (1 + ε) * (A.C I q' : ℝ))
    {K : ℕ} (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t)
    {n : ℕ} (hn : ∀ q, A.level q ≤ n) (q : Q) (τ : A.Node I) (M : ℝ) :
    (A.canonTree I h hpos hmono).coins.real
        ({ω | (A.canonTree I h hpos hmono).Retained ω τ} ∩
          {ω | M ≤ ((A.canonTree I h hpos hmono).count (A.nodesAt I q) ω : ℝ)})
      ≤ 4 * Real.exp (-M / Bbar ε K n)
        * (A.canonTree I h hpos hmono).coins.real
            {ω | (A.canonTree I h hpos hmono).Retained ω τ} := by
  have hs := canonTree_spread h hpos hmono K ε hε0 hε1 q hh (hK q)
  have hb := canonTree_bound_le (hpos := hpos) (hmono := hmono) h_init hε0 hε1 hh K hn q
  unfold WTree.bound at hb
  have hΛL := mul_nonneg hs.Λ_nonneg hs.L_nonneg
  -- take `Lm = B̄ - μ`, so that `B* = B̄`
  have h := (A.canonTree I h hpos hmono).sharp_tail_bound hs.hq_pos hs.weight
    (Lm := Bbar ε K n - ((A.nodesAt I q).card : ℝ) * (A.canonTree I h hpos hmono).w
      (A.canonTree I h hpos hmono).root / h q)
    (by linarith) (fun x _ => (hs.condMeanLoss_le x).trans (by linarith)) τ M
  rwa [add_sub_cancel] at h

end LNFA

end CountingToSampling

#print axioms CountingToSampling.WTree.Spread.sharp_moment_bound
#print axioms CountingToSampling.WTree.Spread.sharp_tail_bound
#print axioms CountingToSampling.LNFA.canonTree_sharp_moment_bound
#print axioms CountingToSampling.LNFA.canonTree_sharp_tail_bound
#print axioms CountingToSampling.WTree.sharp_moment_bound_mid
