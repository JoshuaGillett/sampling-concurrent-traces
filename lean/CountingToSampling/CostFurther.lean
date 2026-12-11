import CountingToSampling.CostExponents
import CountingToSampling.CorBLevel

/-!
# Three complements: further samples, a real `K` in Corollary `cor:B`, products with a
deterministic automaton

* **`LNFA.further_sample_queries_le_exponents`**: "each further sample costs
  `Õ(n^(ω+1) m²)` queries", as a statement about the number of queries of the sampling phase
  (`budgetSampleQueries`) with the parameters of Algorithm 4, for every weight vector `W` and
  every sample point: at most `1072 · 2^(ω-1) n^(ω+1) m² |Σ| ln²(1/δ)` for `0 < δ ≤ 1/2`.
  (`sampling_queries_le_exponents` bounds the number `4 R |T|`.)
* `WTree.Spread.mono_spread`: a larger spread constant is also admissible.
* **`LNFA.cor_B_real`**: Corollary `cor:B` for a real upper bound `K` on the factorization
  numbers `K_{j,ℓ'}`, `j ≤ ℓ' ≤ n` (`cor_B_factNumber` has a natural `K`): for example
  `K = (n/ω + 1)^(ω-1)`.
* **`LNFA.card_out_product_le`**: in the product of a layered automaton with at most `m`
  states per level and a deterministic automaton, a product state `(p, d)` has at most
  `m · |Σ|` outgoing transitions (used in the comparison with the baseline on the product with
  the validator automaton).

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open MeasureTheory

noncomputable section

namespace CountingToSampling

namespace WTree

variable {N : Type*} [Fintype N] {T : WTree N}

/-- A larger spread constant is also admissible. -/
theorem Spread.mono_spread {S : Finset N} {hq Λ Λ' L : ℝ} (h : T.Spread S hq Λ L)
    (hΛ : Λ ≤ Λ') : T.Spread S hq Λ' L :=
  ⟨h.hq_pos, h.weight,
    fun a => (h.spread a).trans (mul_le_mul_of_nonneg_right hΛ h.hq_pos.le), h.loss⟩

end WTree

namespace LNFA

variable {α Q : Type*} [Finite α] [Finite Q] {A : LNFA α Q} {I : Indep α}

/-- **Each further sample**: with the parameters of Algorithm 4 and any weights `W`, the
sampling phase asks at most `1072 · 2^(ω-1) n^(ω+1) m² |Σ| ln²(1/δ)` queries, on every sample
point. -/
theorem further_sample_queries_le_exponents {n m ω : ℕ} (hω : 1 ≤ ω)
    (hn1 : 1 ≤ n) (hn : ∀ q, A.level q ≤ n) (hm : ∀ i, A.levelCard i ≤ m) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (I : Indep α) (qF : Q) (W : LNFA.ValidW A)
    (x : Fin (LNFA.Alg4.Rhat (LNFA.Alg4.Kw ω n) n δ qF W)
      → A.Tape n × Fin (LNFA.Alg4.Mhat (LNFA.Alg4.Kw ω n) n δ qF W)) :
    (A.budgetSampleQueries I n qF (LNFA.Alg4.Mhat (LNFA.Alg4.Kw ω n) n δ qF W)
        (4 * LNFA.Alg4.Rhat (LNFA.Alg4.Kw ω n) n δ qF W * Fintype.card A.Trans) x : ℝ)
      ≤ 1072 * 2 ^ (ω - 1) * (n : ℝ) ^ (ω + 1) * m ^ 2 * Nat.card α * Real.log (1 / δ) ^ 2 := by
  have h1 := LNFA.budgetSampleQueries_le I n qF (LNFA.Alg4.Mhat (LNFA.Alg4.Kw ω n) n δ qF W)
    (4 * LNFA.Alg4.Rhat (LNFA.Alg4.Kw ω n) n δ qF W * Fintype.card A.Trans) x
  have h2 := LNFA.Alg4.Rhat_le (LNFA.Alg4.Kw ω n) n hδ0 (by linarith : δ < 1) qF W
  have h3 := LNFA.sampling_queries_le_exponents (A := A) hω hn1 hn hm hδ0 hδ
  have h1' : (A.budgetSampleQueries I n qF (LNFA.Alg4.Mhat (LNFA.Alg4.Kw ω n) n δ qF W)
        (4 * LNFA.Alg4.Rhat (LNFA.Alg4.Kw ω n) n δ qF W * Fintype.card A.Trans) x : ℝ)
      ≤ 4 * (LNFA.Alg4.Rhat (LNFA.Alg4.Kw ω n) n δ qF W : ℝ) * Fintype.card A.Trans := by
    exact_mod_cast h1
  have h2' : (LNFA.Alg4.Rhat (LNFA.Alg4.Kw ω n) n δ qF W : ℝ)
      ≤ LNFA.Alg4.R (LNFA.Alg4.Kw ω n) n δ := by exact_mod_cast h2
  have hT : (0 : ℝ) ≤ Fintype.card A.Trans := Nat.cast_nonneg _
  have h4 : 4 * (LNFA.Alg4.Rhat (LNFA.Alg4.Kw ω n) n δ qF W : ℝ) * Fintype.card A.Trans
      ≤ 4 * (LNFA.Alg4.R (LNFA.Alg4.Kw ω n) n δ : ℝ) * Fintype.card A.Trans :=
    mul_le_mul_of_nonneg_right (by linarith) hT
  linarith

/-- **Corollary `cor:B` for a real `K`.**  If the real number `K` is an upper bound on the
factorization numbers `K_{j,ℓ'}` for `j ≤ ℓ' ≤ n`, then for valid `ε`-accurate weights and a
reachable state `q` of level `ℓ ≤ n` one can take `Λ = (1+ε)/(1-ε) · K` and
`L = min(ℓ, ln h(q))`, and `B ≤ 1/(1-ε) + (1+ε)/(1-ε) · K · min(ℓ, ln h(q))`. -/
theorem cor_B_real (h : Q → ℝ) (hpos : ∀ q, 0 < h q)
    (hmono : ∀ {p a q}, A.δ p a q → h p ≤ h q) (h_init : h A.init = 1) (K : ℝ) (n : ℕ) (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hh : ∀ q', (A.traces I q').Nonempty →
      (1 - ε) * (A.C I q' : ℝ) ≤ h q' ∧ h q' ≤ (1 + ε) * (A.C I q' : ℝ))
    (hK : ∀ j ℓ', j ≤ ℓ' → ℓ' ≤ n → (I.factNumber j ℓ' : ℝ) ≤ K)
    (q : Q) (hq : ∃ w, A.Reach q w) (hn : A.level q ≤ n) :
    (A.canonTree I h hpos hmono).Spread (A.nodesAt I q) (h q) ((1 + ε) / (1 - ε) * K)
        (min (A.level q : ℝ) (Real.log (h q))) ∧
      (A.canonTree I h hpos hmono).bound (A.nodesAt I q) (h q) ((1 + ε) / (1 - ε) * K)
          (min (A.level q : ℝ) (Real.log (h q)))
        ≤ 1 / (1 - ε) + (1 + ε) / (1 - ε) * K * min (A.level q : ℝ) (Real.log (h q)) := by
  have hK1 : (1 : ℝ) ≤ K := by
    have h00 := hK 0 0 le_rfl (Nat.zero_le n)
    rw [Indep.factNumber_zero_zero] at h00
    exact_mod_cast h00
  have hK0 : (0 : ℝ) ≤ K := by linarith
  obtain ⟨hs, hb⟩ := cor_B_factNumber h hpos hmono h_init ⌊K⌋₊ n ε hε0 hε1 hh
    (fun j ℓ' hj hℓ => Nat.le_floor (hK j ℓ' hj hℓ)) q hq hn
  have hc : 0 ≤ (1 + ε) / (1 - ε) := div_nonneg (by linarith) (by linarith)
  have hfl : ((⌊K⌋₊ : ℕ) : ℝ) ≤ K := Nat.floor_le hK0
  have hΛ : (1 + ε) / (1 - ε) * ((⌊K⌋₊ : ℕ) : ℝ) ≤ (1 + ε) / (1 - ε) * K :=
    mul_le_mul_of_nonneg_left hfl hc
  refine ⟨hs.mono_spread hΛ, ?_⟩
  unfold WTree.bound at hb ⊢
  -- the first summand `μ` does not depend on `Λ`
  have hμ : ((A.nodesAt I q).card : ℝ) * (A.canonTree I h hpos hmono).w
        (A.canonTree I h hpos hmono).root / h q ≤ 1 / (1 - ε) := by
    linarith
  linarith

/-- **Products with a deterministic automaton.**  Let `A` have at most `m` states per level and
let `step : D → α → D` be the transition function of a deterministic automaton.  A product
state `(p, d)` has at most `m · |Σ|` outgoing transitions `(a, p', d')`, where `p →a p'` in `A`
and `d' = step d a`. -/
theorem card_out_product_le {D : Type*} (step : D → α → D) {m : ℕ}
    (hm : ∀ i, A.levelCard i ≤ m) (p : Q) (d : D) :
    Nat.card {x : α × Q × D // A.δ p x.1 x.2.1 ∧ x.2.2 = step d x.1} ≤ m * Nat.card α := by
  have hinj : Function.Injective
      (fun x : {x : α × Q × D // A.δ p x.1 x.2.1 ∧ x.2.2 = step d x.1} =>
        ((x.1.1, ⟨x.1.2.1, A.level_δ x.2.1⟩) : α × {q : Q // A.level q = A.level p + 1})) := by
    rintro ⟨⟨a, q, e⟩, hx⟩ ⟨⟨a', q', e'⟩, hx'⟩ heq
    have ha : a = a' := congrArg Prod.fst heq
    have hq : q = q' := congrArg (fun y => (y.2 : Q)) heq
    have he : e = e' := by
      have h1 : e = step d a := hx.2
      have h2 : e' = step d a' := hx'.2
      rw [h1, h2, ha]
    subst ha hq he
    rfl
  calc Nat.card {x : α × Q × D // A.δ p x.1 x.2.1 ∧ x.2.2 = step d x.1}
      ≤ Nat.card (α × {q : Q // A.level q = A.level p + 1}) :=
        Nat.card_le_card_of_injective _ hinj
    _ = Nat.card α * A.levelCard (A.level p + 1) := by
        rw [Nat.card_prod]
        rfl
    _ ≤ Nat.card α * m := Nat.mul_le_mul_left _ (hm _)
    _ = m * Nat.card α := Nat.mul_comm _ _

end LNFA

end CountingToSampling

#print axioms CountingToSampling.WTree.Spread.mono_spread
#print axioms CountingToSampling.LNFA.further_sample_queries_le_exponents
#print axioms CountingToSampling.LNFA.cor_B_real
#print axioms CountingToSampling.LNFA.card_out_product_le
