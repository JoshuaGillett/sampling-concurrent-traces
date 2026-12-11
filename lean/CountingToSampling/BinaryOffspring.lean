import CountingToSampling.SubtreeMean
import CountingToSampling.TightBinaryMoments

/-!
# The binary tree is a critical Galton–Watson process

The paragraph "A critical branching process" of the paper says about the complete binary tree
with retention probability `1/2`: *each retained node independently has `Bin(2, 1/2)` retained
children (mean one): a critical Galton–Watson process*.  `Binary.lean` works with the moment
series `A (m + 1) = ((1 + A m) / 2)²` and never states the offspring law.  This file does.

Notation: `T : WTree N`, `T.coins` the coin measure, `T.children a` the children of `a`,
`T.IsBinary n` the hypothesis of `Binary.lean` (root of depth `0`, `ρ = 1/2` at every non-root
node, exactly two children for every node of depth `< n`).

## Definitions

* `WTree.offspring a ω`: the number of children `c` of `a` with coin `ω c = true`.
* `WTree.retainedChildren a ω`: the number of retained children of `a`.
  `retainedChildren_of_retained`, `retainedChildren_of_not_retained`: it is `offspring a ω`
  when `a` is retained and `0` otherwise.

## What is proved

For every weighted tree:

* **`WTree.iIndepFun_offspring`**: the offspring counts `(offspring a)_{a ∈ N}` of all nodes
  are mutually independent random variables under `T.coins` (`ProbabilityTheory.iIndepFun`);
  `indepFun_offspring`: those of two different nodes are independent.
* `WTree.coins_retained_inter_offspring`: the offspring count of `a` is independent of the
  event that `a` is retained.
* `WTree.integral_offspring`: `E[offspring a] = ∑_{c child of a} ρ c`.
* `WTree.count_level_zero`, **`WTree.count_level_succ`**, `count_level_succ'`: with the root at
  depth `0`, generation `0` has one retained node, and the number of retained nodes of depth
  `d + 1` is the sum of `offspring a` over the retained nodes `a` of depth `d` (the
  Galton–Watson recursion `Z_{d+1} = ∑_{a ∈ Z_d} ξ_a`).

For a tree with `T.IsBinary n` and a node `a` of depth `< n`:

* **`WTree.coins_offspring_eq`**, `coins_offspring_zero`, `coins_offspring_one`,
  `coins_offspring_two`: `Pr[offspring a = 0, 1, 2] = 1/4, 1/2, 1/4`, and `0` for other values.
* **`WTree.coins_offspring_binomial`**:
  `Pr[offspring a = k] = (2 choose k) (1/2)^k (1 - 1/2)^(2 - k)`.
* **`WTree.hasLaw_offspring`**: `offspring a` has the law `Bin(2, 1/2)`, Mathlib's
  `ProbabilityTheory.binomial 2 oneHalf`, under `T.coins`.
* **`WTree.integral_offspring_binary`**: its mean is `1`.
* **`WTree.coins_retained_inter_retainedChildren`**: given that `a` is retained, the number of
  retained children of `a` has the law `Bin(2, 1/2)`, in the form
  `Pr[a ∈ R, #retained children = k] = Pr[a ∈ R] · (2 choose k) (1/2)^k (1 - 1/2)^(2 - k)`.

`Tight.prop_binary_offspring_law`, `Tight.prop_binary_offspring_hasLaw`,
`Tight.prop_binary_offspring_mean`, `Tight.prop_binary_offspring_indep`,
`Tight.prop_binary_retainedChildren`, `Tight.prop_binary_generation`: the same statements for
`Tight.tree 1 n`, the canonical tree of the two-letter automaton with exact weights.

## Deviations from the paper

* The paper's sentence is informal.  It is rendered as: (i) the number of retained children of
  a retained node `a` is `offspring a`; (ii) the variables `offspring a` are independent, also
  of the event that `a` is retained; (iii) each has the law `Bin(2, 1/2)` for `a` of depth
  `< n`; (iv) the generation sizes satisfy the Galton–Watson recursion.  No definition of a
  Galton–Watson process from Mathlib is used (Mathlib has none); "critical" is the statement
  that the offspring mean is `1`.
* The offspring law is stated for nodes of depth `< n` only: `IsBinary n` says nothing about
  the children of deeper nodes (in `Tight.tree 1 n` the nodes of depth `n` are leaves).
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators unitInterval

noncomputable section

namespace CountingToSampling

/-- The number `1/2` as an element of the unit interval. -/
def oneHalf : I := ⟨1 / 2, by norm_num, by norm_num⟩

@[simp] lemma coe_oneHalf : ((oneHalf : I) : ℝ) = 1 / 2 := rfl

namespace WTree

open Classical

variable {N : Type*} (T : WTree N) [Fintype N]

/-! ## Offspring counts -/

/-- The number of children of `a` whose coin is `true`. -/
def offspring (a : N) (ω : N → Bool) : ℕ := ((T.children a).filter fun c => ω c = true).card

/-- The number of retained children of `a`. -/
def retainedChildren (a : N) (ω : N → Bool) : ℕ :=
  ((T.children a).filter fun c => T.Retained ω c).card

lemma offspring_le (a : N) (ω : N → Bool) : T.offspring a ω ≤ (T.children a).card :=
  Finset.card_filter_le _ _

/-- `offspring a` reads only the coins of the children of `a`. -/
lemma depOn_offspring (a : N) : DepOn (T.offspring a) (T.children a) := by
  intro ω ω' h
  unfold offspring
  congr 1
  exact Finset.filter_congr fun c hc => by rw [h c hc]

/-- Different nodes have disjoint sets of children. -/
lemma disjoint_children {a b : N} (hab : a ≠ b) : Disjoint (T.children a) (T.children b) := by
  rw [Finset.disjoint_left]
  intro c hca hcb
  exact hab ((T.mem_children.1 hca).1.symm.trans (T.mem_children.1 hcb).1)

/-- A child of `a` is retained iff `a` is retained and the coin of the child is `true`. -/
lemma retained_child_iff {a c : N} (hc : c ∈ T.children a) (ω : N → Bool) :
    T.Retained ω c ↔ T.Retained ω a ∧ ω c = true := by
  obtain ⟨hpar, hne⟩ := T.mem_children.1 hc
  constructor
  · intro h
    exact ⟨fun y hya hy => h y (T.anc_trans hya (T.anc_of_mem_children hc)) hy,
      h c (T.anc_refl c) hne⟩
  · rintro ⟨hRa, hωc⟩ y hyc hy
    rcases T.anc_iff.1 hyc with h | h
    · rw [h]
      exact hωc
    · rw [hpar] at h
      exact hRa y h hy

/-- **The retained children of a retained node are counted by `offspring`.** -/
lemma retainedChildren_of_retained {a : N} {ω : N → Bool} (hR : T.Retained ω a) :
    T.retainedChildren a ω = T.offspring a ω := by
  unfold retainedChildren offspring
  congr 1
  refine Finset.filter_congr fun c hc => ?_
  rw [T.retained_child_iff hc ω]
  exact and_iff_right hR

/-- A node that is not retained has no retained children. -/
lemma retainedChildren_of_not_retained {a : N} {ω : N → Bool} (hR : ¬ T.Retained ω a) :
    T.retainedChildren a ω = 0 := by
  unfold retainedChildren
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c hc h
  exact hR ((T.retained_child_iff hc ω).1 h).1

/-! ## Independence -/

/-- The probability of an event is the integral of its indicator. -/
lemma integral_ite_eq_real (p : (N → Bool) → Prop) [DecidablePred p] :
    ∫ ω, (if p ω then (1 : ℝ) else 0) ∂T.coins = T.coins.real {ω | p ω} := by
  rw [← integral_indicator_one MeasurableSet.of_discrete]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  by_cases h : p ω
  · simp [Set.indicator, h]
  · simp [Set.indicator, h]

/-- **The offspring counts of all nodes are mutually independent.** -/
theorem iIndepFun_offspring :
    iIndepFun (fun (a : N) (ω : N → Bool) => T.offspring a ω) T.coins := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  have hdep : ∀ i ∈ S, DepOn (fun ω => if T.offspring i ω ∈ sets i then (1 : ℝ) else 0)
      (T.children i) := fun i _ =>
    (T.depOn_offspring i).comp fun k => if k ∈ sets i then (1 : ℝ) else 0
  have hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (T.children i) (T.children j) :=
    fun i _ j _ hij => T.disjoint_children hij
  have hpt : ∀ ω : N → Bool,
      (if (∀ i ∈ S, T.offspring i ω ∈ sets i) then (1 : ℝ) else 0)
        = ∏ i ∈ S, if T.offspring i ω ∈ sets i then (1 : ℝ) else 0 := fun ω => by
    rw [Finset.prod_boole]
    by_cases h : ∀ i ∈ S, T.offspring i ω ∈ sets i
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]
  have hset : (⋂ i ∈ S, (fun ω => T.offspring i ω) ⁻¹' sets i)
      = {ω : N → Bool | ∀ i ∈ S, T.offspring i ω ∈ sets i} := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_preimage]
    rfl
  have hreal : T.coins.real (⋂ i ∈ S, (fun ω => T.offspring i ω) ⁻¹' sets i)
      = ∏ i ∈ S, T.coins.real ((fun ω => T.offspring i ω) ⁻¹' sets i) := by
    rw [hset, ← T.integral_ite_eq_real fun ω => ∀ i ∈ S, T.offspring i ω ∈ sets i,
      integral_congr_ae (ae_of_all _ hpt),
      T.integral_prod_of_depOn S _ T.children hdisj hdep]
    exact Finset.prod_congr rfl fun i _ =>
      T.integral_ite_eq_real fun ω => T.offspring i ω ∈ sets i
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.prod_ne_top fun i _ => measure_ne_top _ _), ENNReal.toReal_prod]
  exact hreal

/-- **The offspring counts of two different nodes are independent.** -/
theorem indepFun_offspring {a b : N} (hab : a ≠ b) :
    IndepFun (T.offspring a) (T.offspring b) T.coins :=
  T.iIndepFun_offspring.indepFun hab

/-- The root path of `a` and the set of children of `a` are disjoint. -/
lemma disjoint_path_children (a : N) : Disjoint (T.path a) (T.children a) :=
  (T.disjoint_path_sbelow a).mono_right fun _ hc =>
    T.mem_sbelow.2 ⟨T.ne_of_mem_children hc, T.anc_of_mem_children hc⟩

/-- **The offspring count of `a` is independent of the event that `a` is retained.** -/
theorem coins_retained_inter_offspring (a : N) (B : Set ℕ) :
    T.coins.real ({ω | T.Retained ω a} ∩ {ω | T.offspring a ω ∈ B})
      = T.coins.real {ω | T.Retained ω a} * T.coins.real {ω | T.offspring a ω ∈ B} := by
  have hpt : ∀ ω : N → Bool, (if (T.Retained ω a ∧ T.offspring a ω ∈ B) then (1 : ℝ) else 0)
      = (if T.Retained ω a then (1 : ℝ) else 0)
        * (if T.offspring a ω ∈ B then (1 : ℝ) else 0) := by
    intro ω
    by_cases h1 : T.Retained ω a <;> by_cases h2 : T.offspring a ω ∈ B <;> simp [h1, h2]
  have hset : ({ω | T.Retained ω a} ∩ {ω | T.offspring a ω ∈ B} : Set (N → Bool))
      = {ω | T.Retained ω a ∧ T.offspring a ω ∈ B} := rfl
  rw [hset, ← T.integral_ite_eq_real fun ω => T.Retained ω a ∧ T.offspring a ω ∈ B,
    integral_congr_ae (ae_of_all _ hpt),
    T.integral_mul_of_depOn (T.disjoint_path_children a) (T.depOn_retained a)
      ((T.depOn_offspring a).comp fun k => if k ∈ B then (1 : ℝ) else 0),
    T.integral_ite_eq_real fun ω => T.Retained ω a,
    T.integral_ite_eq_real fun ω => T.offspring a ω ∈ B]

/-! ## The mean -/

lemma offspring_eq_sum (a : N) (ω : N → Bool) :
    (T.offspring a ω : ℝ) = ∑ c ∈ T.children a, if ω c = true then (1 : ℝ) else 0 := by
  unfold offspring
  rw [Finset.sum_boole]

/-- The mean offspring count: `E[offspring a] = ∑_{c child of a} ρ c`. -/
theorem integral_offspring (a : N) :
    ∫ ω, (T.offspring a ω : ℝ) ∂T.coins = ∑ c ∈ T.children a, T.ρ c := by
  simp_rw [T.offspring_eq_sum]
  rw [integral_finsetSum _ (fun c _ => Integrable.of_finite)]
  exact Finset.sum_congr rfl fun c _ => T.integral_coin c

/-! ## The Galton–Watson recursion for the generation sizes -/

/-- Generation `0` consists of the root, which is retained. -/
theorem count_level_zero (hroot : T.depth T.root = 0) (ω : N → Bool) :
    T.count (T.level 0) ω = 1 := by
  unfold count
  rw [Finset.card_eq_one]
  refine ⟨T.root, ?_⟩
  ext x
  rw [Finset.mem_filter, T.mem_level, Finset.mem_singleton]
  constructor
  · rintro ⟨hd, -⟩
    exact eq_root_of_depth_zero hd
  · intro hx
    rw [hx]
    exact ⟨hroot, fun a ha hne => absurd (T.anc_root_iff.1 ha) hne⟩

/-- **The generation sizes**: the number of retained nodes of depth `d + 1` is the sum of the
numbers of retained children of the nodes of depth `d`. -/
theorem count_level_succ (hroot : T.depth T.root = 0) (d : ℕ) (ω : N → Bool) :
    T.count (T.level (d + 1)) ω = ∑ a ∈ T.level d, T.retainedChildren a ω := by
  unfold count retainedChildren
  have H : ∀ x ∈ (T.level (d + 1)).filter (fun x => T.Retained ω x), T.par x ∈ T.level d := by
    intro x hx
    have hd := T.mem_level.1 (Finset.mem_filter.1 hx).1
    have hne : x ≠ T.root := fun h => by
      rw [h, hroot] at hd
      omega
    have hp := T.depth_par x hne
    rw [T.mem_level]
    omega
  rw [Finset.card_eq_sum_card_fiberwise H]
  refine Finset.sum_congr rfl fun a ha => ?_
  have had := T.mem_level.1 ha
  congr 1
  ext x
  simp only [Finset.mem_filter, T.mem_level, T.mem_children]
  constructor
  · rintro ⟨⟨hd, hR⟩, hpar⟩
    refine ⟨⟨hpar, fun h => ?_⟩, hR⟩
    rw [h, hroot] at hd
    omega
  · rintro ⟨⟨hpar, hne⟩, hR⟩
    refine ⟨⟨?_, hR⟩, hpar⟩
    rw [T.depth_par x hne, hpar, had]

/-- **The Galton–Watson recursion** `Z_{d+1} = ∑_{a ∈ Z_d} ξ_a`: the number of retained nodes of
depth `d + 1` is the sum of the offspring counts of the retained nodes of depth `d`. -/
theorem count_level_succ' (hroot : T.depth T.root = 0) (d : ℕ) (ω : N → Bool) :
    T.count (T.level (d + 1)) ω
      = ∑ a ∈ (T.level d).filter (fun a => T.Retained ω a), T.offspring a ω := by
  rw [T.count_level_succ hroot, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hR : T.Retained ω a
  · rw [ite_eq_left hR, T.retainedChildren_of_retained hR]
  · rw [ite_eq_right hR, T.retainedChildren_of_not_retained hR]

/-! ## Two coins -/

lemma integral_coin_coin {c₁ c₂ : N} (h : c₁ ≠ c₂) :
    ∫ ω, (if ω c₁ = true then (1 : ℝ) else 0) * (if ω c₂ = true then (1 : ℝ) else 0) ∂T.coins
      = T.ρ c₁ * T.ρ c₂ := by
  have hH : DepOn (fun ω : N → Bool => if ω c₂ = true then (1 : ℝ) else 0) {c₂} :=
    (DepOn.coin c₂ (Finset.mem_singleton_self c₂)).comp fun b => if b = true then (1 : ℝ) else 0
  rw [T.integral_coin_mul hH (Finset.notMem_singleton.2 h), T.integral_coin]

lemma integral_pair_lin {c₁ c₂ : N} (h : c₁ ≠ c₂) (α β γ δ : ℝ) :
    ∫ ω, (α + β * (if ω c₁ = true then (1 : ℝ) else 0)
        + γ * (if ω c₂ = true then (1 : ℝ) else 0)
        + δ * ((if ω c₁ = true then (1 : ℝ) else 0) * (if ω c₂ = true then (1 : ℝ) else 0)))
        ∂T.coins
      = α + β * T.ρ c₁ + γ * T.ρ c₂ + δ * (T.ρ c₁ * T.ρ c₂) := by
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite,
    integral_add (integrable_const _) Integrable.of_finite, integral_const, probReal_univ,
    one_smul, integral_const_mul, integral_const_mul, integral_const_mul, T.integral_coin,
    T.integral_coin, T.integral_coin_coin h]

/-- For a node with exactly two children, `offspring` is the sum of the two coins. -/
lemma offspring_pair {a c₁ c₂ : N} (hch : T.children a = {c₁, c₂}) (hne : c₁ ≠ c₂)
    (ω : N → Bool) :
    T.offspring a ω = (if ω c₁ = true then 1 else 0) + (if ω c₂ = true then 1 else 0) := by
  unfold offspring
  rw [hch]
  by_cases h1 : ω c₁ = true <;> by_cases h2 : ω c₂ = true <;>
    simp [Finset.filter_insert, Finset.filter_singleton, h1, h2, hne]

lemma ite_offspring_pair {a c₁ c₂ : N} (hch : T.children a = {c₁, c₂}) (hne : c₁ ≠ c₂) (k : ℕ)
    (ω : N → Bool) :
    (if T.offspring a ω = k then (1 : ℝ) else 0)
      = (if k = 0 then (1 : ℝ) else 0)
        + ((if k = 1 then (1 : ℝ) else 0) - (if k = 0 then (1 : ℝ) else 0))
          * (if ω c₁ = true then (1 : ℝ) else 0)
        + ((if k = 1 then (1 : ℝ) else 0) - (if k = 0 then (1 : ℝ) else 0))
          * (if ω c₂ = true then (1 : ℝ) else 0)
        + ((if k = 0 then (1 : ℝ) else 0) - 2 * (if k = 1 then (1 : ℝ) else 0)
            + (if k = 2 then (1 : ℝ) else 0))
          * ((if ω c₁ = true then (1 : ℝ) else 0) * (if ω c₂ = true then (1 : ℝ) else 0)) := by
  rw [T.offspring_pair hch hne ω]
  by_cases h1 : ω c₁ = true <;> by_cases h2 : ω c₂ = true <;>
    rcases k with _ | _ | _ | k <;> norm_num [h1, h2]

/-! ## The offspring law of the binary tree -/

section BinaryTree

variable {T} {n : ℕ}

/-- **The offspring law, explicit form.**  In a binary tree, a node `a` of depth `< n` has
`0`, `1`, `2` children with a `true` coin with probabilities `1/4`, `1/2`, `1/4`. -/
theorem coins_offspring_eq (hT : T.IsBinary n) {a : N} (ha : T.depth a < n) (k : ℕ) :
    T.coins.real {ω | T.offspring a ω = k}
      = (if k = 0 then (1 : ℝ) else 0) / 4 + (if k = 1 then (1 : ℝ) else 0) / 2
        + (if k = 2 then (1 : ℝ) else 0) / 4 := by
  obtain ⟨c₁, c₂, hne, hch⟩ := Finset.card_eq_two.1 (hT.two a ha)
  have hc₁ : c₁ ∈ T.children a := by
    rw [hch]
    exact Finset.mem_insert_self _ _
  have hc₂ : c₂ ∈ T.children a := by
    rw [hch]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hρ₁ : T.ρ c₁ = 1 / 2 := hT.rho c₁ (T.mem_children.1 hc₁).2
  have hρ₂ : T.ρ c₂ = 1 / 2 := hT.rho c₂ (T.mem_children.1 hc₂).2
  have hint : ∫ ω, (if T.offspring a ω = k then (1 : ℝ) else 0) ∂T.coins
      = (if k = 0 then (1 : ℝ) else 0) / 4 + (if k = 1 then (1 : ℝ) else 0) / 2
        + (if k = 2 then (1 : ℝ) else 0) / 4 := by
    rw [integral_congr_ae (ae_of_all _ (T.ite_offspring_pair hch hne k)),
      T.integral_pair_lin hne, hρ₁, hρ₂]
    ring
  rw [← hint]
  exact (T.integral_ite_eq_real fun ω => T.offspring a ω = k).symm

theorem coins_offspring_zero (hT : T.IsBinary n) {a : N} (ha : T.depth a < n) :
    T.coins.real {ω | T.offspring a ω = 0} = 1 / 4 := by
  rw [coins_offspring_eq hT ha 0]
  norm_num

theorem coins_offspring_one (hT : T.IsBinary n) {a : N} (ha : T.depth a < n) :
    T.coins.real {ω | T.offspring a ω = 1} = 1 / 2 := by
  rw [coins_offspring_eq hT ha 1]
  norm_num

theorem coins_offspring_two (hT : T.IsBinary n) {a : N} (ha : T.depth a < n) :
    T.coins.real {ω | T.offspring a ω = 2} = 1 / 4 := by
  rw [coins_offspring_eq hT ha 2]
  norm_num

/-- **The offspring law is binomial with parameters `2` and `1/2`**:
`Pr[offspring a = k] = (2 choose k) (1/2)^k (1 - 1/2)^(2 - k)`. -/
theorem coins_offspring_binomial (hT : T.IsBinary n) {a : N} (ha : T.depth a < n) (k : ℕ) :
    T.coins.real {ω | T.offspring a ω = k}
      = (Nat.choose 2 k : ℝ) * (1 / 2) ^ k * (1 - 1 / 2) ^ (2 - k) := by
  rw [coins_offspring_eq hT ha k]
  rcases k with _ | _ | _ | k
  · norm_num
  · norm_num
  · norm_num
  · have hch : Nat.choose 2 (k + 1 + 1 + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hch]
    simp

/-- **`offspring a` has the law `Bin(2, 1/2)`** (Mathlib's `ProbabilityTheory.binomial`). -/
theorem hasLaw_offspring (hT : T.IsBinary n) {a : N} (ha : T.depth a < n) :
    HasLaw (T.offspring a) (binomial 2 oneHalf) T.coins where
  aemeasurable := Measurable.of_discrete.aemeasurable
  map_eq := by
    refine Measure.ext_of_measureReal_singleton fun k => ?_
    rw [map_measureReal_apply Measurable.of_discrete (MeasurableSet.singleton k),
      binomial_real_singleton, coe_oneHalf]
    exact coins_offspring_binomial hT ha k

/-- **The offspring mean is `1`** (the process is critical). -/
theorem integral_offspring_binary (hT : T.IsBinary n) {a : N} (ha : T.depth a < n) :
    ∫ ω, (T.offspring a ω : ℝ) ∂T.coins = 1 := by
  rw [T.integral_offspring,
    Finset.sum_congr rfl fun c hc => hT.rho c (T.mem_children.1 hc).2, Finset.sum_const,
    hT.two a ha]
  norm_num

/-- **Each retained node has `Bin(2, 1/2)` retained children**: for a node `a` of depth `< n`,
`Pr[a ∈ R, a has k retained children] = Pr[a ∈ R] · (2 choose k) (1/2)^k (1 - 1/2)^(2 - k)`. -/
theorem coins_retained_inter_retainedChildren (hT : T.IsBinary n) {a : N}
    (ha : T.depth a < n) (k : ℕ) :
    T.coins.real ({ω | T.Retained ω a} ∩ {ω | T.retainedChildren a ω = k})
      = T.coins.real {ω | T.Retained ω a}
        * ((Nat.choose 2 k : ℝ) * (1 / 2) ^ k * (1 - 1 / 2) ^ (2 - k)) := by
  have hset : ({ω | T.Retained ω a} ∩ {ω | T.retainedChildren a ω = k} : Set (N → Bool))
      = {ω | T.Retained ω a} ∩ {ω | T.offspring a ω ∈ ({k} : Set ℕ)} := by
    ext ω
    constructor
    · rintro ⟨hR, h⟩
      refine ⟨hR, ?_⟩
      show T.offspring a ω = k
      rw [← T.retainedChildren_of_retained hR]
      exact h
    · rintro ⟨hR, h⟩
      refine ⟨hR, ?_⟩
      show T.retainedChildren a ω = k
      rw [T.retainedChildren_of_retained hR]
      exact h
  rw [hset, T.coins_retained_inter_offspring a {k}]
  congr 1
  exact coins_offspring_binomial hT ha k

end BinaryTree

end WTree

/-! ## The canonical tree of the two-letter automaton -/

namespace Tight

open WTree

variable {n : ℕ}

/-- **The offspring law of the two-letter automaton**: every node of depth `< n` of
`tree 1 n` has `Bin(2, 1/2)` children with a `true` coin. -/
theorem prop_binary_offspring_law (x : (aut 1 n).Node (ind 1)) (hx : (tree 1 n).depth x < n)
    (k : ℕ) :
    (tree 1 n).coins.real {ω | (tree 1 n).offspring x ω = k}
      = (Nat.choose 2 k : ℝ) * (1 / 2) ^ k * (1 - 1 / 2) ^ (2 - k) :=
  coins_offspring_binomial (tree_isBinary n) hx k

theorem prop_binary_offspring_hasLaw (x : (aut 1 n).Node (ind 1))
    (hx : (tree 1 n).depth x < n) :
    HasLaw ((tree 1 n).offspring x) (binomial 2 oneHalf) (tree 1 n).coins :=
  hasLaw_offspring (tree_isBinary n) hx

/-- The offspring mean is `1`. -/
theorem prop_binary_offspring_mean (x : (aut 1 n).Node (ind 1)) (hx : (tree 1 n).depth x < n) :
    ∫ ω, ((tree 1 n).offspring x ω : ℝ) ∂(tree 1 n).coins = 1 :=
  integral_offspring_binary (tree_isBinary n) hx

/-- The offspring counts of all nodes are mutually independent. -/
theorem prop_binary_offspring_indep :
    iIndepFun (fun (x : (aut 1 n).Node (ind 1)) (ω : (aut 1 n).Node (ind 1) → Bool) =>
      (tree 1 n).offspring x ω) (tree 1 n).coins :=
  (tree 1 n).iIndepFun_offspring

/-- Each retained node of depth `< n` has `Bin(2, 1/2)` retained children. -/
theorem prop_binary_retainedChildren (x : (aut 1 n).Node (ind 1))
    (hx : (tree 1 n).depth x < n) (k : ℕ) :
    (tree 1 n).coins.real
        ({ω | (tree 1 n).Retained ω x} ∩ {ω | (tree 1 n).retainedChildren x ω = k})
      = (tree 1 n).coins.real {ω | (tree 1 n).Retained ω x}
        * ((Nat.choose 2 k : ℝ) * (1 / 2) ^ k * (1 - 1 / 2) ^ (2 - k)) :=
  coins_retained_inter_retainedChildren (tree_isBinary n) hx k

open Classical in
/-- The Galton–Watson recursion for the generation sizes of `tree 1 n`. -/
theorem prop_binary_generation (d : ℕ) (ω : (aut 1 n).Node (ind 1) → Bool) :
    (tree 1 n).count ((tree 1 n).level (d + 1)) ω
      = ∑ a ∈ ((tree 1 n).level d).filter (fun a => (tree 1 n).Retained ω a),
          (tree 1 n).offspring a ω :=
  (tree 1 n).count_level_succ' (tree_isBinary n).depth_root d ω

end Tight

end CountingToSampling

#print axioms CountingToSampling.WTree.iIndepFun_offspring
#print axioms CountingToSampling.WTree.indepFun_offspring
#print axioms CountingToSampling.WTree.coins_retained_inter_offspring
#print axioms CountingToSampling.WTree.integral_offspring
#print axioms CountingToSampling.WTree.count_level_succ'
#print axioms CountingToSampling.WTree.coins_offspring_eq
#print axioms CountingToSampling.WTree.coins_offspring_binomial
#print axioms CountingToSampling.WTree.hasLaw_offspring
#print axioms CountingToSampling.WTree.integral_offspring_binary
#print axioms CountingToSampling.WTree.coins_retained_inter_retainedChildren
#print axioms CountingToSampling.Tight.prop_binary_offspring_law
#print axioms CountingToSampling.Tight.prop_binary_offspring_hasLaw
#print axioms CountingToSampling.Tight.prop_binary_offspring_mean
#print axioms CountingToSampling.Tight.prop_binary_offspring_indep
#print axioms CountingToSampling.Tight.prop_binary_retainedChildren
#print axioms CountingToSampling.Tight.prop_binary_generation
