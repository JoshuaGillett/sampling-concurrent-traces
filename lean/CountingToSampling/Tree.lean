import Mathlib

/-!
# Weighted rooted trees and the coin measure

Definitions for the probabilistic core of the project, stated for an abstract finite rooted
tree.  The theorems are in `CountingToSampling.Percolation`.

In the application the tree is the canonical tree of a layered automaton modulo trace
equivalence (nodes are pairs of a state and a trace reaching it), the weight of a node is the
frozen count estimate `h` of its state, and the coin of a node decides whether the canonical
extension into that node is kept.

* `WTree`: a rooted tree with positive weights, nondecreasing from parent to child.
* `WTree.coins`: independent coins, the coin of `x` is `true` with probability
  `ρ x = w (par x) / w x`.
* `WTree.Retained ω x`: every coin on the root path of `x` is `true`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators unitInterval

noncomputable section

namespace CountingToSampling

/-- A rooted tree on the node type `N`, given by a parent map and a depth function, together
with positive node weights that are nondecreasing from parent to child. -/
structure WTree (N : Type*) where
  /-- the root -/
  root : N
  /-- the parent map; the root is its own parent -/
  par : N → N
  /-- the depth of a node -/
  depth : N → ℕ
  par_root : par root = root
  depth_par : ∀ x, x ≠ root → depth x = depth (par x) + 1
  /-- the weight of a node -/
  w : N → ℝ
  w_pos : ∀ x, 0 < w x
  w_mono : ∀ x, w (par x) ≤ w x

variable {N : Type*}

namespace WTree

variable (T : WTree N)

/-- `T.Anc a x`: the node `a` is an ancestor of `x`, or `a = x`. -/
def Anc (a x : N) : Prop := ∃ i : ℕ, T.par^[i] x = a

/-- Retention probability of the edge from `par x` to `x`. -/
def ρ (x : N) : ℝ := T.w (T.par x) / T.w x

lemma ρ_mem (x : N) : T.ρ x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (T.w_pos _).le (T.w_pos _).le, (div_le_one (T.w_pos x)).2 (T.w_mono x)⟩

/-- A node is retained under the coin assignment `ω` if the coin of every non-root node on its
root path is `true`. -/
def Retained (ω : N → Bool) (x : N) : Prop := ∀ a, T.Anc a x → a ≠ T.root → ω a = true

variable [Fintype N]

/-- The law of the coins: they are independent and the coin of `x` is `true` with probability
`ρ x`. -/
def coins : Measure (N → Bool) :=
  Measure.pi fun x => bernoulliMeasure true false (⟨T.ρ x, T.ρ_mem x⟩ : I)

open Classical in
/-- The number of retained nodes of `S`. -/
def count (S : Finset N) (ω : N → Bool) : ℕ := (S.filter fun x => T.Retained ω x).card

open Classical in
/-- The number of nodes of `S` in the subtree of `a`. -/
def desc (S : Finset N) (a : N) : ℕ := (S.filter fun x => T.Anc a x).card

open Classical in
/-- The root path of `p`, as a finite set. -/
def path (p : N) : Finset N := Finset.univ.filter fun a => T.Anc a p

open Classical in
/-- The hypotheses of the moment bound for a target set `S` of nodes of common weight `hq`:
the spread constant `Λ` and the path loss `L`. -/
structure Spread (S : Finset N) (hq Λ L : ℝ) : Prop where
  hq_pos : 0 < hq
  weight : ∀ x ∈ S, T.w x = hq
  spread : ∀ a, T.w a * (T.desc S a : ℝ) ≤ Λ * hq
  loss : ∀ p, ∑ y ∈ (T.path p).filter (fun y => y ≠ T.root ∧ T.desc S y ≠ 0), (1 - T.ρ y) ≤ L

/-- The constant `B = μ + Λ L`, where `μ = |S| w(root) / hq` is the expected number of retained
nodes of `S`. -/
def bound (S : Finset N) (hq Λ L : ℝ) : ℝ := (S.card : ℝ) * T.w T.root / hq + Λ * L

end WTree

end CountingToSampling
