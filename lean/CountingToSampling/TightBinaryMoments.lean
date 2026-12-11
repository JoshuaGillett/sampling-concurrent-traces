import CountingToSampling.Binary
import CountingToSampling.TightBinary

/-!
# Proposition 7.2 for the two-letter automaton

`Tight.aut 1 n` has two dependent letters, one state per level and all transitions;
`Tight.tree 1 n` is its canonical tree with the exact weights `h = C`
(`Tight.canonTree_eq_tree`).  `X` is the number of retained nodes at the last state, that is,
`|S(q_n)|`.

* `tree_isBinary`: this tree is a complete binary tree with retention probability `1/2`.
* **`prop_binary_lower`**, **`prop_binary_upper`** (Proposition 7.2): for a node `τ` at the last
  state and every `k`,
  `(k+1)! n (n-1) ⋯ (n-k+1) / 4^k ≤ E[X^k | τ ∈ R] ≤ (k+1)! ((n+2)/4)^k`,
  stated as inequalities for `E[X^k ; τ ∈ R]` against `Pr[τ ∈ R]`.
* `prop_binary_moment_eq`: the exact value `E[X^k ; τ ∈ R] = (k+1)! [s^(k+1)] A n · Pr[τ ∈ R]`.
* `prop_binary_cond_mean`: `E[X ; τ ∈ R] = (1 + n/2) Pr[τ ∈ R]`, and `prop_binary_bound`:
  the constant `B` of Definition 5.1 is `1 + n/2` with `Λ = 1` and `L = n/2`.
* **`prop_binary_survival`**: `Pr[S(q_n) ≠ ∅] ≤ 4 / (n + 4)`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

namespace CountingToSampling

namespace Tight

open WTree

variable {n : ℕ}

/-- The canonical tree of the two-letter automaton is a complete binary tree with retention
probability `1/2`. -/
theorem tree_isBinary (n : ℕ) : (tree 1 n).IsBinary n where
  depth_root := rfl
  rho := fun x hx => binary_ρ x hx
  two := fun x hx => by
    classical
    unfold WTree.children
    exact binary_children' x hx

/-- The nodes at the last state are the nodes of depth `n`. -/
theorem level_eq (n : ℕ) :
    (tree 1 n).level n = (aut 1 n).nodesAt (ind 1) (Fin.last n) := by
  ext x
  rw [WTree.mem_level, mem_nodesAt_last_iff]

/-- **Proposition 7.2, exact moments.** -/
theorem prop_binary_moment_eq (τ : (aut 1 n).Node (ind 1))
    (hτ : τ ∈ (aut 1 n).nodesAt (ind 1) (Fin.last n)) (k : ℕ) :
    ∫ ω in {ω | (tree 1 n).Retained ω τ},
        ((tree 1 n).count ((aut 1 n).nodesAt (ind 1) (Fin.last n)) ω : ℝ) ^ k ∂(tree 1 n).coins
      = ((k + 1).factorial : ℝ) * PowerSeries.coeff (k + 1) (Binary.A n)
        * (tree 1 n).coins.real {ω | (tree 1 n).Retained ω τ} := by
  rw [← level_eq]
  exact binary_moment_eq (tree_isBinary n) ((mem_nodesAt_last_iff τ).1 hτ) k

/-- **Proposition 7.2, lower bound.**  For a node `τ` at the last state:
`E[X^k ; τ ∈ R] ≥ (k+1)! n (n-1) ⋯ (n-k+1) / 4^k · Pr[τ ∈ R]`. -/
theorem prop_binary_lower (τ : (aut 1 n).Node (ind 1))
    (hτ : τ ∈ (aut 1 n).nodesAt (ind 1) (Fin.last n)) (k : ℕ) :
    ((k + 1).factorial : ℝ) * ((n.descFactorial k : ℝ) / 4 ^ k)
        * (tree 1 n).coins.real {ω | (tree 1 n).Retained ω τ}
      ≤ ∫ ω in {ω | (tree 1 n).Retained ω τ},
          ((tree 1 n).count ((aut 1 n).nodesAt (ind 1) (Fin.last n)) ω : ℝ) ^ k
            ∂(tree 1 n).coins := by
  rw [← level_eq]
  exact binary_moment_lower (tree_isBinary n) ((mem_nodesAt_last_iff τ).1 hτ) k

/-- **Proposition 7.2, upper bound.**  For every node `τ`:
`E[X^k ; τ ∈ R] ≤ (k+1)! ((n+2)/4)^k · Pr[τ ∈ R]`. -/
theorem prop_binary_upper (τ : (aut 1 n).Node (ind 1)) (k : ℕ) :
    ∫ ω in {ω | (tree 1 n).Retained ω τ},
        ((tree 1 n).count ((aut 1 n).nodesAt (ind 1) (Fin.last n)) ω : ℝ) ^ k ∂(tree 1 n).coins
      ≤ ((k + 1).factorial : ℝ) * (((n : ℝ) + 2) / 4) ^ k
        * (tree 1 n).coins.real {ω | (tree 1 n).Retained ω τ} := by
  rw [← level_eq]
  exact binary_moment_upper (tree_isBinary n) τ k

/-- **The conditional mean** on the binary tree is `1 + n/2`. -/
theorem prop_binary_cond_mean (τ : (aut 1 n).Node (ind 1))
    (hτ : τ ∈ (aut 1 n).nodesAt (ind 1) (Fin.last n)) :
    ∫ ω in {ω | (tree 1 n).Retained ω τ},
        ((tree 1 n).count ((aut 1 n).nodesAt (ind 1) (Fin.last n)) ω : ℝ) ∂(tree 1 n).coins
      = (1 + (n : ℝ) / 2) * (tree 1 n).coins.real {ω | (tree 1 n).Retained ω τ} := by
  rw [← level_eq]
  exact binary_cond_mean (tree_isBinary n) ((mem_nodesAt_last_iff τ).1 hτ)

/-- **The constant `B` on the binary tree**: `Λ = 1` and `L = n/2` are admissible and
`B = μ + Λ L = 1 + n/2`, the conditional mean. -/
theorem prop_binary_bound :
    (tree 1 n).Spread ((aut 1 n).nodesAt (ind 1) (Fin.last n)) (2 ^ n) 1 ((n : ℝ) / 2) ∧
      (tree 1 n).bound ((aut 1 n).nodesAt (ind 1) (Fin.last n)) (2 ^ n) 1 ((n : ℝ) / 2)
        = 1 + (n : ℝ) / 2 := by
  have h1 := binary_spread (tree_isBinary n)
  have h2 := binary_bound (tree_isBinary n)
  rw [tree_w_root, mul_one, level_eq] at h1 h2
  exact ⟨h1, h2⟩

/-- **Proposition 7.2, survival.**  `Pr[S(q_n) ≠ ∅] ≤ 4 / (n + 4)`. -/
theorem prop_binary_survival :
    (tree 1 n).coins.real
        {ω | (tree 1 n).count ((aut 1 n).nodesAt (ind 1) (Fin.last n)) ω ≠ 0}
      ≤ 4 / ((n : ℝ) + 4) := by
  rw [← level_eq]
  exact binary_survival (tree_isBinary n)

end Tight

end CountingToSampling

#print axioms CountingToSampling.Tight.tree_isBinary
#print axioms CountingToSampling.Tight.prop_binary_moment_eq
#print axioms CountingToSampling.Tight.prop_binary_lower
#print axioms CountingToSampling.Tight.prop_binary_upper
#print axioms CountingToSampling.Tight.prop_binary_cond_mean
#print axioms CountingToSampling.Tight.prop_binary_bound
#print axioms CountingToSampling.Tight.prop_binary_survival
