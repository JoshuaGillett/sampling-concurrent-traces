import CountingToSampling.TightBinaryMoments

/-!
# The two sides of Proposition 7.2 agree up to a factor `1 + O(k²/n)`

The paper says, after Proposition 7.2 (`prop:binary`): "For `k² ≤ n` the two sides of the
proposition agree up to a factor `1 + O(k²/n)`."  The two sides are
`(k+1)! n (n-1) ⋯ (n-k+1) / 4^k` and `(k+1)! ((n+2)/4)^k`.  This file proves it with the explicit
constant `9`.

* `pow_mul_le_descFactorial`: `n^j (n - j(j-1)/2) ≤ n (n-1) ⋯ (n-j+1) · n` for `j ≤ n`
  (the Weierstrass product inequality).
* `add_two_pow_mul_le`: `(n+2)^j · n ≤ n^j (n + 4j)` for `4 j ≤ n + 4`.
* **`add_two_pow_le_descFactorial`**: for `1 ≤ k` and `k² ≤ n`,
  `(n+2)^k ≤ (1 + 9 k²/n) · n (n-1) ⋯ (n-k+1)`.
* `descFactorial_le_add_two_pow`: `n (n-1) ⋯ (n-k+1) ≤ (n+2)^k` (the trivial direction).
* **`sides_le`**: the same for the two sides of Proposition 7.2,
  `(k+1)! ((n+2)/4)^k ≤ (1 + 9 k²/n) · (k+1)! n (n-1) ⋯ (n-k+1) / 4^k`.
* **`moment_le_lower`**, **`upper_le_moment`**: for the two-letter automaton `Tight.aut 1 n` of
  Proposition 7.2 (`TightBinaryMoments.lean`), a node `τ` at the last state, `1 ≤ k` and
  `k² ≤ n`, the moment `E[X^k ; τ ∈ R]` is at most `1 + 9 k²/n` times the lower bound of the
  proposition, and the upper bound of the proposition is at most `1 + 9 k²/n` times the moment.
* **`condMoment_bounds`**: the same for the conditional moment
  `M = E[X^k ; τ ∈ R] / Pr[τ ∈ R]`: with `lo` and `hi` the two sides of the proposition,
  `lo ≤ M ≤ hi`, `M ≤ (1 + 9 k²/n) lo` and `hi ≤ (1 + 9 k²/n) M`.
* `tree_moment_le_lower`, `tree_upper_le_moment`: the same for every tree with `WTree.IsBinary`.

## Deviations from the paper

The `O(k²/n)` of the paper is made explicit: the factor is `1 + 9 k²/n`.  The hypotheses are
those of the sentence, `1 ≤ k` and `k² ≤ n` (this implies `k ≤ n` and `1 ≤ n`).  The constant `9`
is not optimal.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

namespace CountingToSampling

namespace BinaryAsymptotic

/-! ## The arithmetic -/

lemma nat_mul_pred_nonneg (j : ℕ) : (0 : ℝ) ≤ (j : ℝ) * ((j : ℝ) - 1) := by
  rcases Nat.eq_zero_or_pos j with h | h
  · rw [h]
    simp
  · have h1 : (1 : ℝ) ≤ j := by exact_mod_cast h
    exact mul_nonneg (by linarith) (by linarith)

/-- The Weierstrass product inequality for the falling factorial:
`n^j (n - j(j-1)/2) ≤ n (n-1) ⋯ (n-j+1) · n` for `j ≤ n`. -/
lemma pow_mul_le_descFactorial (n : ℕ) :
    ∀ j : ℕ, j ≤ n →
      (n : ℝ) ^ j * ((n : ℝ) - (j : ℝ) * ((j : ℝ) - 1) / 2) ≤ (n.descFactorial j : ℝ) * n := by
  intro j
  induction j with
  | zero =>
    intro _
    simp
  | succ j ih =>
    intro hj
    have hjn : j ≤ n := Nat.le_of_succ_le hj
    have ih' := ih hjn
    have hcast : ((n.descFactorial (j + 1) : ℕ) : ℝ)
        = ((n : ℝ) - j) * (n.descFactorial j : ℝ) := by
      rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hjn]
    have hj1 : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
    rw [hcast, hj1]
    have h1 : (0 : ℝ) ≤ (n : ℝ) - j := sub_nonneg.2 (by exact_mod_cast hjn)
    have h2 : (0 : ℝ) ≤ (n : ℝ) ^ j := by positivity
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have key : ((n : ℝ) - j) * (n.descFactorial j : ℝ) * n
          - (n : ℝ) ^ (j + 1) * ((n : ℝ) - ((j : ℝ) + 1) * ((j : ℝ) + 1 - 1) / 2)
        = ((n : ℝ) - j) * ((n.descFactorial j : ℝ) * n
              - (n : ℝ) ^ j * ((n : ℝ) - (j : ℝ) * ((j : ℝ) - 1) / 2))
          + (n : ℝ) ^ j * ((j : ℝ) * ((j : ℝ) * ((j : ℝ) - 1)) / 2) := by ring
    have h3 : 0 ≤ ((n : ℝ) - j) * ((n.descFactorial j : ℝ) * n
        - (n : ℝ) ^ j * ((n : ℝ) - (j : ℝ) * ((j : ℝ) - 1) / 2)) :=
      mul_nonneg h1 (sub_nonneg.2 ih')
    have h4 : 0 ≤ (n : ℝ) ^ j * ((j : ℝ) * ((j : ℝ) * ((j : ℝ) - 1)) / 2) :=
      mul_nonneg h2 (div_nonneg (mul_nonneg hj0 (nat_mul_pred_nonneg j)) (by norm_num))
    linarith

/-- `(n+2)^j · n ≤ n^j (n + 4j)` for `4 j ≤ n + 4`. -/
lemma add_two_pow_mul_le (n : ℕ) :
    ∀ j : ℕ, 4 * j ≤ n + 4 → ((n : ℝ) + 2) ^ j * n ≤ (n : ℝ) ^ j * ((n : ℝ) + 4 * j) := by
  intro j
  induction j with
  | zero =>
    intro _
    simp
  | succ j ih =>
    intro hj
    have hj' : 4 * j ≤ n := by omega
    have ih' := ih (by omega)
    have hjr : 4 * (j : ℝ) ≤ n := by exact_mod_cast hj'
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hp : (0 : ℝ) ≤ (n : ℝ) ^ j := by positivity
    have hj1 : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
    rw [hj1]
    have key : (n : ℝ) ^ (j + 1) * ((n : ℝ) + 4 * ((j : ℝ) + 1)) - ((n : ℝ) + 2) ^ (j + 1) * n
        = ((n : ℝ) + 2) * ((n : ℝ) ^ j * ((n : ℝ) + 4 * j) - ((n : ℝ) + 2) ^ j * n)
          + (n : ℝ) ^ j * (2 * (n : ℝ) - 8 * j) := by ring
    have h3 : 0 ≤ ((n : ℝ) + 2) * ((n : ℝ) ^ j * ((n : ℝ) + 4 * j) - ((n : ℝ) + 2) ^ j * n) :=
      mul_nonneg (by linarith) (sub_nonneg.2 ih')
    have h4 : 0 ≤ (n : ℝ) ^ j * (2 * (n : ℝ) - 8 * j) := mul_nonneg hp (by linarith)
    linarith

/-- **The two sides of Proposition 7.2, without the common factor `(k+1)!/4^k`.**
For `1 ≤ k` and `k² ≤ n`: `(n+2)^k ≤ (1 + 9 k²/n) · n (n-1) ⋯ (n-k+1)`. -/
theorem add_two_pow_le_descFactorial {n k : ℕ} (hk : 1 ≤ k) (hkn : k ^ 2 ≤ n) :
    ((n : ℝ) + 2) ^ k ≤ (1 + 9 * (k : ℝ) ^ 2 / n) * (n.descFactorial k : ℝ) := by
  have hk2 : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
  have hkn' : k ≤ n := le_trans hk2 hkn
  have hn1 : 1 ≤ n := le_trans hk hkn'
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := by linarith
  have hknr : (k : ℝ) ^ 2 ≤ n := by exact_mod_cast hkn
  have hkle : (k : ℝ) ≤ n := by exact_mod_cast hkn'
  have h4r : 4 * (k : ℝ) ≤ (n : ℝ) + 4 := by nlinarith [sq_nonneg ((k : ℝ) - 2)]
  have h4 : 4 * k ≤ n + 4 := by exact_mod_cast h4r
  have hA := pow_mul_le_descFactorial n k hkn'
  have hB := add_two_pow_mul_le n k h4
  have hd0 : (0 : ℝ) ≤ (n.descFactorial k : ℝ) := Nat.cast_nonneg _
  have hp : (0 : ℝ) ≤ (n : ℝ) ^ k := by positivity
  -- `n^k · n ≤ (n + k²) · n (n-1) ⋯ (n-k+1)`
  have hA' : (n : ℝ) ^ k * n ≤ ((n : ℝ) + (k : ℝ) ^ 2) * (n.descFactorial k : ℝ) := by
    have h5 : (n : ℝ) * n
        ≤ ((n : ℝ) + (k : ℝ) ^ 2) * ((n : ℝ) - (k : ℝ) * ((k : ℝ) - 1) / 2) := by
      nlinarith [mul_le_mul_of_nonneg_left hknr (sq_nonneg (k : ℝ)), mul_nonneg hnpos.le hk0,
        pow_nonneg hk0 3]
    have h6 : ((n : ℝ) ^ k * n) * n
        ≤ (((n : ℝ) + (k : ℝ) ^ 2) * (n.descFactorial k : ℝ)) * n := by
      calc ((n : ℝ) ^ k * n) * n = (n : ℝ) ^ k * ((n : ℝ) * n) := by ring
        _ ≤ (n : ℝ) ^ k
            * (((n : ℝ) + (k : ℝ) ^ 2) * ((n : ℝ) - (k : ℝ) * ((k : ℝ) - 1) / 2)) :=
          mul_le_mul_of_nonneg_left h5 hp
        _ = ((n : ℝ) + (k : ℝ) ^ 2)
            * ((n : ℝ) ^ k * ((n : ℝ) - (k : ℝ) * ((k : ℝ) - 1) / 2)) := by ring
        _ ≤ ((n : ℝ) + (k : ℝ) ^ 2) * ((n.descFactorial k : ℝ) * n) :=
          mul_le_mul_of_nonneg_left hA (by positivity)
        _ = (((n : ℝ) + (k : ℝ) ^ 2) * (n.descFactorial k : ℝ)) * n := by ring
    exact le_of_mul_le_mul_right h6 hnpos
  -- `(n+2)^k · n ≤ (n + 9 k²) · n (n-1) ⋯ (n-k+1)`
  have hfin : ((n : ℝ) + 2) ^ k * n ≤ ((n : ℝ) + 9 * (k : ℝ) ^ 2) * (n.descFactorial k : ℝ) := by
    have hkk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have h7 : ((n : ℝ) + (k : ℝ) ^ 2) * ((n : ℝ) + 4 * k)
        ≤ (n : ℝ) * ((n : ℝ) + 9 * (k : ℝ) ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_left hkle (sq_nonneg (k : ℝ)),
        mul_le_mul_of_nonneg_right hkk hnpos.le]
    have h8 : (((n : ℝ) + 2) ^ k * n) * n
        ≤ (((n : ℝ) + 9 * (k : ℝ) ^ 2) * (n.descFactorial k : ℝ)) * n := by
      calc (((n : ℝ) + 2) ^ k * n) * n ≤ ((n : ℝ) ^ k * ((n : ℝ) + 4 * k)) * n :=
          mul_le_mul_of_nonneg_right hB hnpos.le
        _ = ((n : ℝ) ^ k * n) * ((n : ℝ) + 4 * k) := by ring
        _ ≤ (((n : ℝ) + (k : ℝ) ^ 2) * (n.descFactorial k : ℝ)) * ((n : ℝ) + 4 * k) :=
          mul_le_mul_of_nonneg_right hA' (by positivity)
        _ = (((n : ℝ) + (k : ℝ) ^ 2) * ((n : ℝ) + 4 * k)) * (n.descFactorial k : ℝ) := by ring
        _ ≤ ((n : ℝ) * ((n : ℝ) + 9 * (k : ℝ) ^ 2)) * (n.descFactorial k : ℝ) :=
          mul_le_mul_of_nonneg_right h7 hd0
        _ = (((n : ℝ) + 9 * (k : ℝ) ^ 2) * (n.descFactorial k : ℝ)) * n := by ring
    exact le_of_mul_le_mul_right h8 hnpos
  have e : (1 + 9 * (k : ℝ) ^ 2 / n) * (n.descFactorial k : ℝ)
      = ((n : ℝ) + 9 * (k : ℝ) ^ 2) * (n.descFactorial k : ℝ) / n := by
    field_simp
  rw [e, le_div_iff₀ hnpos]
  exact hfin

/-- The trivial direction: `n (n-1) ⋯ (n-k+1) ≤ (n+2)^k`. -/
theorem descFactorial_le_add_two_pow (n k : ℕ) :
    (n.descFactorial k : ℝ) ≤ ((n : ℝ) + 2) ^ k := by
  have h1 : (n.descFactorial k : ℝ) ≤ (n : ℝ) ^ k := by
    exact_mod_cast Nat.descFactorial_le_pow n k
  exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) k)

/-- The factor `1 + 9 k²/n` is at least `1`. -/
lemma one_le_factor (n k : ℕ) : (1 : ℝ) ≤ 1 + 9 * (k : ℝ) ^ 2 / n :=
  le_add_of_nonneg_right (by positivity)

/-- **The two sides of Proposition 7.2 agree up to the factor `1 + 9 k²/n`**: for `1 ≤ k` and
`k² ≤ n`, `(k+1)! ((n+2)/4)^k ≤ (1 + 9 k²/n) · (k+1)! n (n-1) ⋯ (n-k+1) / 4^k`. -/
theorem sides_le {n k : ℕ} (hk : 1 ≤ k) (hkn : k ^ 2 ≤ n) :
    ((k + 1).factorial : ℝ) * (((n : ℝ) + 2) / 4) ^ k
      ≤ (1 + 9 * (k : ℝ) ^ 2 / n)
        * (((k + 1).factorial : ℝ) * ((n.descFactorial k : ℝ) / 4 ^ k)) := by
  have h := add_two_pow_le_descFactorial hk hkn
  have h4 : (0 : ℝ) < 4 ^ k := by positivity
  have hf : (0 : ℝ) ≤ ((k + 1).factorial : ℝ) := Nat.cast_nonneg _
  calc ((k + 1).factorial : ℝ) * (((n : ℝ) + 2) / 4) ^ k
      = ((k + 1).factorial : ℝ) * (((n : ℝ) + 2) ^ k / 4 ^ k) := by rw [div_pow]
    _ ≤ ((k + 1).factorial : ℝ)
        * ((1 + 9 * (k : ℝ) ^ 2 / n) * (n.descFactorial k : ℝ) / 4 ^ k) :=
      mul_le_mul_of_nonneg_left ((div_le_div_iff_of_pos_right h4).2 h) hf
    _ = (1 + 9 * (k : ℝ) ^ 2 / n)
        * (((k + 1).factorial : ℝ) * ((n.descFactorial k : ℝ) / 4 ^ k)) := by ring

/-- The lower side of Proposition 7.2 is at most the upper side (for all `n`, `k`). -/
theorem lower_le_upper (n k : ℕ) :
    ((k + 1).factorial : ℝ) * ((n.descFactorial k : ℝ) / 4 ^ k)
      ≤ ((k + 1).factorial : ℝ) * (((n : ℝ) + 2) / 4) ^ k := by
  have h4 : (0 : ℝ) < 4 ^ k := by positivity
  rw [div_pow]
  exact mul_le_mul_of_nonneg_left
    ((div_le_div_iff_of_pos_right h4).2 (descFactorial_le_add_two_pow n k)) (Nat.cast_nonneg _)

/-! ## Complete binary trees -/

section Tree

open WTree

variable {N : Type*} [Fintype N] {T : WTree N} {n : ℕ}

/-- On a complete binary tree with retention probability `1/2`, for a node `τ` of depth `n`,
`1 ≤ k` and `k² ≤ n`: the moment `E[X^k ; τ ∈ R]` is at most `1 + 9 k²/n` times the lower bound
of Proposition 7.2. -/
theorem tree_moment_le_lower (hT : T.IsBinary n) (τ : N) {k : ℕ} (hk : 1 ≤ k)
    (hkn : k ^ 2 ≤ n) :
    ∫ ω in {ω | T.Retained ω τ}, (T.count (T.level n) ω : ℝ) ^ k ∂T.coins
      ≤ (1 + 9 * (k : ℝ) ^ 2 / n)
        * (((k + 1).factorial : ℝ) * ((n.descFactorial k : ℝ) / 4 ^ k)
          * T.coins.real {ω | T.Retained ω τ}) := by
  calc ∫ ω in {ω | T.Retained ω τ}, (T.count (T.level n) ω : ℝ) ^ k ∂T.coins
      ≤ ((k + 1).factorial : ℝ) * (((n : ℝ) + 2) / 4) ^ k
        * T.coins.real {ω | T.Retained ω τ} := binary_moment_upper hT τ k
    _ ≤ (1 + 9 * (k : ℝ) ^ 2 / n)
        * (((k + 1).factorial : ℝ) * ((n.descFactorial k : ℝ) / 4 ^ k))
        * T.coins.real {ω | T.Retained ω τ} :=
      mul_le_mul_of_nonneg_right (sides_le hk hkn) measureReal_nonneg
    _ = (1 + 9 * (k : ℝ) ^ 2 / n)
        * (((k + 1).factorial : ℝ) * ((n.descFactorial k : ℝ) / 4 ^ k)
          * T.coins.real {ω | T.Retained ω τ}) := by ring

/-- On a complete binary tree with retention probability `1/2`, for a node `τ` of depth `n`,
`1 ≤ k` and `k² ≤ n`: the upper bound of Proposition 7.2 is at most `1 + 9 k²/n` times the moment
`E[X^k ; τ ∈ R]`. -/
theorem tree_upper_le_moment (hT : T.IsBinary n) {τ : N} (hτ : T.depth τ = n) {k : ℕ}
    (hk : 1 ≤ k) (hkn : k ^ 2 ≤ n) :
    ((k + 1).factorial : ℝ) * (((n : ℝ) + 2) / 4) ^ k * T.coins.real {ω | T.Retained ω τ}
      ≤ (1 + 9 * (k : ℝ) ^ 2 / n)
        * ∫ ω in {ω | T.Retained ω τ}, (T.count (T.level n) ω : ℝ) ^ k ∂T.coins := by
  have h0 : (0 : ℝ) ≤ 1 + 9 * (k : ℝ) ^ 2 / n := le_trans zero_le_one (one_le_factor n k)
  calc ((k + 1).factorial : ℝ) * (((n : ℝ) + 2) / 4) ^ k * T.coins.real {ω | T.Retained ω τ}
      ≤ (1 + 9 * (k : ℝ) ^ 2 / n)
        * (((k + 1).factorial : ℝ) * ((n.descFactorial k : ℝ) / 4 ^ k))
        * T.coins.real {ω | T.Retained ω τ} :=
      mul_le_mul_of_nonneg_right (sides_le hk hkn) measureReal_nonneg
    _ = (1 + 9 * (k : ℝ) ^ 2 / n)
        * (((k + 1).factorial : ℝ) * ((n.descFactorial k : ℝ) / 4 ^ k)
          * T.coins.real {ω | T.Retained ω τ}) := by ring
    _ ≤ (1 + 9 * (k : ℝ) ^ 2 / n)
        * ∫ ω in {ω | T.Retained ω τ}, (T.count (T.level n) ω : ℝ) ^ k ∂T.coins :=
      mul_le_mul_of_nonneg_left (binary_moment_lower hT hτ k) h0

end Tree

/-! ## The automaton of Proposition 7.2 -/

section Automaton

open Tight

variable {n : ℕ}

/-- **Proposition 7.2, sharpness of the lower bound.**  For the two-letter automaton, a node `τ`
at the last state, `1 ≤ k` and `k² ≤ n`:
`E[X^k ; τ ∈ R] ≤ (1 + 9 k²/n) · (k+1)! n (n-1) ⋯ (n-k+1) / 4^k · Pr[τ ∈ R]`. -/
theorem moment_le_lower (τ : (aut 1 n).Node (ind 1)) {k : ℕ} (hk : 1 ≤ k) (hkn : k ^ 2 ≤ n) :
    ∫ ω in {ω | (tree 1 n).Retained ω τ},
        ((tree 1 n).count ((aut 1 n).nodesAt (ind 1) (Fin.last n)) ω : ℝ) ^ k ∂(tree 1 n).coins
      ≤ (1 + 9 * (k : ℝ) ^ 2 / n)
        * (((k + 1).factorial : ℝ) * ((n.descFactorial k : ℝ) / 4 ^ k)
          * (tree 1 n).coins.real {ω | (tree 1 n).Retained ω τ}) := by
  rw [← level_eq]
  exact tree_moment_le_lower (tree_isBinary n) τ hk hkn

/-- **Proposition 7.2, sharpness of the upper bound.**  For the two-letter automaton, a node `τ`
at the last state, `1 ≤ k` and `k² ≤ n`:
`(k+1)! ((n+2)/4)^k · Pr[τ ∈ R] ≤ (1 + 9 k²/n) · E[X^k ; τ ∈ R]`. -/
theorem upper_le_moment (τ : (aut 1 n).Node (ind 1))
    (hτ : τ ∈ (aut 1 n).nodesAt (ind 1) (Fin.last n)) {k : ℕ} (hk : 1 ≤ k) (hkn : k ^ 2 ≤ n) :
    ((k + 1).factorial : ℝ) * (((n : ℝ) + 2) / 4) ^ k
        * (tree 1 n).coins.real {ω | (tree 1 n).Retained ω τ}
      ≤ (1 + 9 * (k : ℝ) ^ 2 / n)
        * ∫ ω in {ω | (tree 1 n).Retained ω τ},
            ((tree 1 n).count ((aut 1 n).nodesAt (ind 1) (Fin.last n)) ω : ℝ) ^ k
              ∂(tree 1 n).coins := by
  rw [← level_eq]
  exact tree_upper_le_moment (tree_isBinary n) ((mem_nodesAt_last_iff τ).1 hτ) hk hkn

/-- **The sentence after Proposition 7.2.**  Let `M = E[X^k | τ ∈ R]` be the conditional moment
for a node `τ` at the last state, and `lo`, `hi` the two sides of the proposition.  Then
`lo ≤ M ≤ hi`, and for `1 ≤ k`, `k² ≤ n` the three numbers agree up to the factor `1 + 9 k²/n`:
`hi ≤ (1 + 9 k²/n) lo`, `M ≤ (1 + 9 k²/n) lo` and `hi ≤ (1 + 9 k²/n) M`. -/
theorem condMoment_bounds (τ : (aut 1 n).Node (ind 1))
    (hτ : τ ∈ (aut 1 n).nodesAt (ind 1) (Fin.last n)) {k : ℕ} (hk : 1 ≤ k) (hkn : k ^ 2 ≤ n) :
    let M := (∫ ω in {ω | (tree 1 n).Retained ω τ},
        ((tree 1 n).count ((aut 1 n).nodesAt (ind 1) (Fin.last n)) ω : ℝ) ^ k ∂(tree 1 n).coins)
      / (tree 1 n).coins.real {ω | (tree 1 n).Retained ω τ}
    let lo := ((k + 1).factorial : ℝ) * ((n.descFactorial k : ℝ) / 4 ^ k)
    let hi := ((k + 1).factorial : ℝ) * (((n : ℝ) + 2) / 4) ^ k
    lo ≤ M ∧ M ≤ hi ∧ hi ≤ (1 + 9 * (k : ℝ) ^ 2 / n) * lo
      ∧ M ≤ (1 + 9 * (k : ℝ) ^ 2 / n) * lo ∧ hi ≤ (1 + 9 * (k : ℝ) ^ 2 / n) * M := by
  intro M lo hi
  have hP : 0 < (tree 1 n).coins.real {ω | (tree 1 n).Retained ω τ} := by
    rw [(tree 1 n).coins_retained]
    exact div_pos ((tree 1 n).w_pos _) ((tree 1 n).w_pos _)
  have hlo : lo ≤ M := (le_div_iff₀ hP).2 (prop_binary_lower τ hτ k)
  have hhi : M ≤ hi := (div_le_iff₀ hP).2 (prop_binary_upper τ k)
  have hs : hi ≤ (1 + 9 * (k : ℝ) ^ 2 / n) * lo := sides_le hk hkn
  have h0 : (0 : ℝ) ≤ 1 + 9 * (k : ℝ) ^ 2 / n := le_trans zero_le_one (one_le_factor n k)
  exact ⟨hlo, hhi, hs, hhi.trans hs, hs.trans (mul_le_mul_of_nonneg_left hlo h0)⟩

end Automaton

end BinaryAsymptotic

end CountingToSampling

#print axioms CountingToSampling.BinaryAsymptotic.add_two_pow_le_descFactorial
#print axioms CountingToSampling.BinaryAsymptotic.sides_le
#print axioms CountingToSampling.BinaryAsymptotic.lower_le_upper
#print axioms CountingToSampling.BinaryAsymptotic.tree_moment_le_lower
#print axioms CountingToSampling.BinaryAsymptotic.tree_upper_le_moment
#print axioms CountingToSampling.BinaryAsymptotic.moment_le_lower
#print axioms CountingToSampling.BinaryAsymptotic.upper_le_moment
#print axioms CountingToSampling.BinaryAsymptotic.condMoment_bounds
