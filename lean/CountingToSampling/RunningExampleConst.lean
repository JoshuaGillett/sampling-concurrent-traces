import CountingToSampling.RunningExample

/-!
# The constants of the running example

The running example (`RunningExample.lean`): letters `a`, `b` independent, one state per level
`0, 1, 2`, exact weights `h = C`, target state `q₂`, so `h(q₂) = C(q₂) = 3`.  The target set is
`A.nodesAt I 2 = {xaa, xab, xbb}` and the tree has the six nodes
`root, xa, xb, xaa, xab, xbb` (`node_cases`).

The paper says: "the largest subtree mean is `4/3` at `([b], q₁)`, so take `Λ = 4/3`.  The path
loss is `1/2 + 1/3 = 5/6`, giving `B = 1 + (4/3)(5/6) = 19/9`.  The weighted loss on the path to
`[bb]` is `(1/2)(4/3) + (1/3)(1) = 1`, so `B* = 2`, agreeing with the conditional mean computed
above."  This file proves all of it.

* `desc_root`, `desc_xa`, `desc_xb`, `desc_xaa`, `desc_xab`, `desc_xbb`: the numbers `D(x)` of
  target nodes below a node are `3, 1, 2, 1, 1, 1`.
* `condMeanM_root`, `condMeanM_xa`, `condMeanM_xb`, `condMeanM_xaa`, `condMeanM_xab`,
  `condMeanM_xbb`: the subtree means `m(x) = w x · D(x) / 3` are `1, 2/3, 4/3, 1, 1, 1`;
  **`isGreatest_condMeanM`**: their maximum is `4/3` (attained at `xb = ([b], q₁)`).
* `ρ_xa`, `ρ_xb`, `ρ_xaa`, `ρ_xab`, `ρ_xbb`: the retention probabilities are
  `1/2, 1/2, 2/3, 2/3, 2/3`.
* **`pathLoss_leaf`**: the path loss of every node of `q₂` is exactly `5/6 = 1/2 + 1/3`;
  `pathLoss_le`: the path loss of every node is at most `5/6`.
* **`spread`**: `T.Spread (A.nodesAt I 2) 3 (4/3) (5/6)`, and **`bound_eq`**:
  `B = T.bound (A.nodesAt I 2) 3 (4/3) (5/6) = 19/9`.
  `spread_minimal`: these are the least admissible constants, every admissible pair `(Λ, L)`
  has `4/3 ≤ Λ` and `5/6 ≤ L`.
* **`condMeanLoss_xbb`**, `condMeanLoss_xab`, `condMeanLoss_xaa`: the weighted losses of the
  paths to the three target nodes are `1, 1, 2/3`; **`sup_condMeanLoss`**: the maximum over the
  target set is `L_m = 1`.
* **`bstar_eq`**: `B* = μ + L_m = 2`; **`bstar_eq_condMean_xbb`**: this is the conditional mean
  `T.condMean (A.nodesAt I 2) xbb` of `RunningExample.condMean_xbb`;
  `isGreatest_condMean_two`: `2` is the maximum of `E[X | τ retained]` over all nodes `τ`;
  `bstar_le_bound`: `B* = 2 ≤ 19/9 = B`.

## Deviations from the paper

None in the statements.  The weight `h(q₂)` is written as the numeral `3` (it is `h 2`, and
`h_two : h 2 = 3`); `μ` is written `|N_q| · w(root) / 3` as in `WTree.bound` (`mean_eq : μ = 1`).
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

namespace CountingToSampling

namespace RunningExample

open Classical

/-! ## The six nodes are distinct, and there are no others -/

lemma xa_ne_root : xa ≠ A.root I := ne_of_code (by rw [code_xa, code_root]; decide)
lemma xb_ne_root : xb ≠ A.root I := ne_of_code (by rw [code_xb, code_root]; decide)
lemma xaa_ne_root : xaa ≠ A.root I := ne_of_code (by rw [code_xaa, code_root]; decide)
lemma xab_ne_root : xab ≠ A.root I := ne_of_code (by rw [code_xab, code_root]; decide)
lemma xbb_ne_root : xbb ≠ A.root I := ne_of_code (by rw [code_xbb, code_root]; decide)
lemma xa_ne_xb : xa ≠ xb := ne_of_code (by rw [code_xa, code_xb]; decide)
lemma xaa_ne_xa : xaa ≠ xa := ne_of_code (by rw [code_xaa, code_xa]; decide)
lemma xaa_ne_xb : xaa ≠ xb := ne_of_code (by rw [code_xaa, code_xb]; decide)
lemma xab_ne_xa : xab ≠ xa := ne_of_code (by rw [code_xab, code_xa]; decide)
lemma xab_ne_xb : xab ≠ xb := ne_of_code (by rw [code_xab, code_xb]; decide)
lemma xbb_ne_xa : xbb ≠ xa := ne_of_code (by rw [code_xbb, code_xa]; decide)
lemma xbb_ne_xb : xbb ≠ xb := ne_of_code (by rw [code_xbb, code_xb]; decide)
lemma xaa_ne_xab : xaa ≠ xab := ne_of_code (by rw [code_xaa, code_xab]; decide)
lemma xaa_ne_xbb : xaa ≠ xbb := ne_of_code (by rw [code_xaa, code_xbb]; decide)
lemma xab_ne_xbb : xab ≠ xbb := ne_of_code (by rw [code_xab, code_xbb]; decide)

lemma root_ne_xa : A.root I ≠ xa := xa_ne_root.symm
lemma root_ne_xb : A.root I ≠ xb := xb_ne_root.symm
lemma root_ne_xaa : A.root I ≠ xaa := xaa_ne_root.symm
lemma root_ne_xab : A.root I ≠ xab := xab_ne_root.symm
lemma root_ne_xbb : A.root I ≠ xbb := xbb_ne_root.symm
lemma xb_ne_xa : xb ≠ xa := xa_ne_xb.symm
lemma xa_ne_xaa : xa ≠ xaa := xaa_ne_xa.symm
lemma xb_ne_xaa : xb ≠ xaa := xaa_ne_xb.symm
lemma xa_ne_xab : xa ≠ xab := xab_ne_xa.symm
lemma xb_ne_xab : xb ≠ xab := xab_ne_xb.symm
lemma xa_ne_xbb : xa ≠ xbb := xbb_ne_xa.symm
lemma xb_ne_xbb : xb ≠ xbb := xbb_ne_xb.symm
lemma xab_ne_xaa : xab ≠ xaa := xaa_ne_xab.symm
lemma xbb_ne_xaa : xbb ≠ xaa := xaa_ne_xbb.symm
lemma xbb_ne_xab : xbb ≠ xab := xab_ne_xbb.symm

attribute [local simp] xa_ne_root xb_ne_root xaa_ne_root xab_ne_root xbb_ne_root xa_ne_xb
  xaa_ne_xa xaa_ne_xb xab_ne_xa xab_ne_xb xbb_ne_xa xbb_ne_xb xaa_ne_xab xaa_ne_xbb xab_ne_xbb
  root_ne_xa root_ne_xb root_ne_xaa root_ne_xab root_ne_xbb xb_ne_xa xa_ne_xaa xb_ne_xaa
  xa_ne_xab xb_ne_xab xa_ne_xbb xb_ne_xbb xab_ne_xaa xbb_ne_xaa xbb_ne_xab

/-- The tree of the running example has exactly the six nodes
`root, ([a], q₁), ([b], q₁), ([aa], q₂), ([ab], q₂), ([bb], q₂)`. -/
theorem node_cases (x : A.Node I) :
    x = A.root I ∨ x = xa ∨ x = xb ∨ x = xaa ∨ x = xab ∨ x = xbb := by
  have hfin : ∀ q : Fin 3, q = 0 ∨ q = 1 ∨ q = 2 := by decide
  have ht := x.trace_mem
  rcases hfin x.state with hs | hs | hs
  · exact Or.inl (LNFA.Node.eq_root_of_state hs)
  · rw [hs, traces_one] at ht
    rcases ht with ht | ht
    · exact Or.inr (Or.inl (LNFA.Node.ext hs ht))
    · exact Or.inr (Or.inr (Or.inl (LNFA.Node.ext hs ht)))
  · rw [hs, traces_two] at ht
    rcases ht with ht | ht | ht
    · exact Or.inr (Or.inr (Or.inr (Or.inl (LNFA.Node.ext hs ht))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (LNFA.Node.ext hs ht)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (LNFA.Node.ext hs ht)))))

/-! ## Ancestors and the numbers `D(x)` -/

lemma anc_xaa (a : A.Node I) : T.Anc a xaa ↔ a = xaa ∨ a = xa ∨ a = A.root I := by
  rw [← T.mem_path, path_xaa]
  simp only [Finset.mem_insert, Finset.mem_singleton]

lemma anc_xab (a : A.Node I) : T.Anc a xab ↔ a = xab ∨ a = xb ∨ a = A.root I := by
  rw [← T.mem_path, path_xab]
  simp only [Finset.mem_insert, Finset.mem_singleton]

lemma anc_xbb (a : A.Node I) : T.Anc a xbb ↔ a = xbb ∨ a = xb ∨ a = A.root I := by
  rw [← T.mem_path, path_xbb]
  simp only [Finset.mem_insert, Finset.mem_singleton]

/-- `D(a)` counts which of the three target nodes lie below `a`. -/
lemma desc_eq (a : A.Node I) :
    T.desc (A.nodesAt I 2) a
      = (if T.Anc a xaa then 1 else 0)
        + ((if T.Anc a xab then 1 else 0) + (if T.Anc a xbb then 1 else 0)) := by
  unfold WTree.desc
  rw [Finset.card_filter, nodesAt_two, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · rw [Finset.mem_singleton]
    exact xab_ne_xbb
  · rw [Finset.mem_insert, Finset.mem_singleton]
    rintro (e | e)
    · exact xaa_ne_xab e
    · exact xaa_ne_xbb e

/-- `D(root) = 3`. -/
theorem desc_root : T.desc (A.nodesAt I 2) (A.root I) = 3 := by
  rw [desc_eq]
  simp [anc_xaa, anc_xab, anc_xbb]

/-- `D([a], q₁) = 1`. -/
theorem desc_xa : T.desc (A.nodesAt I 2) xa = 1 := by
  rw [desc_eq]
  simp [anc_xaa, anc_xab, anc_xbb]

/-- `D([b], q₁) = 2`. -/
theorem desc_xb : T.desc (A.nodesAt I 2) xb = 2 := by
  rw [desc_eq]
  simp [anc_xaa, anc_xab, anc_xbb]

/-- `D([aa], q₂) = 1`. -/
theorem desc_xaa : T.desc (A.nodesAt I 2) xaa = 1 := by
  rw [desc_eq]
  simp [anc_xaa, anc_xab, anc_xbb]

/-- `D([ab], q₂) = 1`. -/
theorem desc_xab : T.desc (A.nodesAt I 2) xab = 1 := by
  rw [desc_eq]
  simp [anc_xaa, anc_xab, anc_xbb]

/-- `D([bb], q₂) = 1`. -/
theorem desc_xbb : T.desc (A.nodesAt I 2) xbb = 1 := by
  rw [desc_eq]
  simp [anc_xaa, anc_xab, anc_xbb]

/-- Every node of the example has a target node below it. -/
lemma desc_ne_zero (a : A.Node I) : T.desc (A.nodesAt I 2) a ≠ 0 := by
  rcases node_cases a with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [desc_root]; decide
  · rw [desc_xa]; decide
  · rw [desc_xb]; decide
  · rw [desc_xaa]; decide
  · rw [desc_xab]; decide
  · rw [desc_xbb]; decide

/-! ## The subtree means `m(x) = w x · D(x) / h(q₂)` -/

/-- `m(root) = 1`. -/
theorem condMeanM_root : T.condMeanM (A.nodesAt I 2) 3 (A.root I) = 1 := by
  unfold WTree.condMeanM
  rw [desc_root, w_root]
  norm_num

/-- `m([a], q₁) = 2/3`. -/
theorem condMeanM_xa : T.condMeanM (A.nodesAt I 2) 3 xa = 2 / 3 := by
  unfold WTree.condMeanM
  rw [desc_xa, w_xa]
  norm_num

/-- `m([b], q₁) = 4/3`. -/
theorem condMeanM_xb : T.condMeanM (A.nodesAt I 2) 3 xb = 4 / 3 := by
  unfold WTree.condMeanM
  rw [desc_xb, w_xb]
  norm_num

/-- `m([aa], q₂) = 1`. -/
theorem condMeanM_xaa : T.condMeanM (A.nodesAt I 2) 3 xaa = 1 := by
  unfold WTree.condMeanM
  rw [desc_xaa, w_xaa]
  norm_num

/-- `m([ab], q₂) = 1`. -/
theorem condMeanM_xab : T.condMeanM (A.nodesAt I 2) 3 xab = 1 := by
  unfold WTree.condMeanM
  rw [desc_xab, w_xab]
  norm_num

/-- `m([bb], q₂) = 1`. -/
theorem condMeanM_xbb : T.condMeanM (A.nodesAt I 2) 3 xbb = 1 := by
  unfold WTree.condMeanM
  rw [desc_xbb, w_xbb]
  norm_num

/-- Every subtree mean is at most `4/3`. -/
theorem condMeanM_le (x : A.Node I) : T.condMeanM (A.nodesAt I 2) 3 x ≤ 4 / 3 := by
  rcases node_cases x with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [condMeanM_root]; norm_num
  · rw [condMeanM_xa]; norm_num
  · rw [condMeanM_xb]
  · rw [condMeanM_xaa]; norm_num
  · rw [condMeanM_xab]; norm_num
  · rw [condMeanM_xbb]; norm_num

/-- **The largest subtree mean is `4/3`**, attained at `([b], q₁)`. -/
theorem isGreatest_condMeanM :
    IsGreatest (Set.range (T.condMeanM (A.nodesAt I 2) 3)) (4 / 3) := by
  constructor
  · exact ⟨xb, condMeanM_xb⟩
  · rintro _ ⟨x, rfl⟩
    exact condMeanM_le x

/-! ## Retention probabilities -/

lemma ρ_xa : T.ρ xa = 1 / 2 := by
  unfold WTree.ρ
  rw [T_par, par_xa, w_root, w_xa]

lemma ρ_xb : T.ρ xb = 1 / 2 := by
  unfold WTree.ρ
  rw [T_par, par_xb, w_root, w_xb]

lemma ρ_xaa : T.ρ xaa = 2 / 3 := by
  unfold WTree.ρ
  rw [T_par, par_xaa, w_xa, w_xaa]

lemma ρ_xab : T.ρ xab = 2 / 3 := by
  unfold WTree.ρ
  rw [T_par, par_xab, w_xb, w_xab]

lemma ρ_xbb : T.ρ xbb = 2 / 3 := by
  unfold WTree.ρ
  rw [T_par, par_xbb, w_xb, w_xbb]

/-! ## The root paths without the root -/

lemma erase_pair {x : A.Node I} (hx : x ≠ A.root I) :
    ({x, A.root I} : Finset (A.Node I)).erase (A.root I) = {x} := by
  ext z
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hz, h | h⟩
    · exact h
    · exact absurd h hz
  · intro h
    refine ⟨?_, Or.inl h⟩
    rw [h]
    exact hx

lemma erase_triple {x y : A.Node I} (hx : x ≠ A.root I) (hy : y ≠ A.root I) :
    ({x, y, A.root I} : Finset (A.Node I)).erase (A.root I) = {x, y} := by
  ext z
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hz, h | h | h⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hz
  · rintro (h | h)
    · refine ⟨?_, Or.inl h⟩
      rw [h]
      exact hx
    · refine ⟨?_, Or.inr (Or.inl h)⟩
      rw [h]
      exact hy

lemma erase_path_root : (T.path (A.root I)).erase T.root = ∅ := by
  rw [T_root, path_root', Finset.erase_singleton]

lemma erase_path_xa : (T.path xa).erase T.root = {xa} := by
  rw [T_root, path_xa, erase_pair xa_ne_root]

lemma erase_path_xb : (T.path xb).erase T.root = {xb} := by
  rw [T_root, path_xb, erase_pair xb_ne_root]

lemma erase_path_xaa : (T.path xaa).erase T.root = {xaa, xa} := by
  rw [T_root, path_xaa, erase_triple xaa_ne_root xa_ne_root]

lemma erase_path_xab : (T.path xab).erase T.root = {xab, xb} := by
  rw [T_root, path_xab, erase_triple xab_ne_root xb_ne_root]

lemma erase_path_xbb : (T.path xbb).erase T.root = {xbb, xb} := by
  rw [T_root, path_xbb, erase_triple xbb_ne_root xb_ne_root]

/-! ## The path loss -/

/-- In the example every node has a target node below it, so the path loss of `p` is the sum of
`1 - ρ y` over all non-root nodes `y` of the root path of `p`. -/
lemma pathLoss_eq (p : A.Node I) :
    ∑ y ∈ (T.path p).filter (fun y => y ≠ T.root ∧ T.desc (A.nodesAt I 2) y ≠ 0), (1 - T.ρ y)
      = ∑ y ∈ (T.path p).erase T.root, (1 - T.ρ y) := by
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext y
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨h1, h2, -⟩
    exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h2, h1, desc_ne_zero y⟩

lemma pathLoss_root :
    ∑ y ∈ (T.path (A.root I)).filter (fun y => y ≠ T.root ∧ T.desc (A.nodesAt I 2) y ≠ 0),
      (1 - T.ρ y) = 0 := by
  rw [pathLoss_eq, erase_path_root, Finset.sum_empty]

lemma pathLoss_xa :
    ∑ y ∈ (T.path xa).filter (fun y => y ≠ T.root ∧ T.desc (A.nodesAt I 2) y ≠ 0),
      (1 - T.ρ y) = 1 / 2 := by
  rw [pathLoss_eq, erase_path_xa, Finset.sum_singleton, ρ_xa]
  norm_num

lemma pathLoss_xb :
    ∑ y ∈ (T.path xb).filter (fun y => y ≠ T.root ∧ T.desc (A.nodesAt I 2) y ≠ 0),
      (1 - T.ρ y) = 1 / 2 := by
  rw [pathLoss_eq, erase_path_xb, Finset.sum_singleton, ρ_xb]
  norm_num

/-- The path loss of `([aa], q₂)` is `1/3 + 1/2 = 5/6`. -/
theorem pathLoss_xaa :
    ∑ y ∈ (T.path xaa).filter (fun y => y ≠ T.root ∧ T.desc (A.nodesAt I 2) y ≠ 0),
      (1 - T.ρ y) = 5 / 6 := by
  rw [pathLoss_eq, erase_path_xaa, Finset.sum_pair xaa_ne_xa, ρ_xaa, ρ_xa]
  norm_num

/-- The path loss of `([ab], q₂)` is `1/3 + 1/2 = 5/6`. -/
theorem pathLoss_xab :
    ∑ y ∈ (T.path xab).filter (fun y => y ≠ T.root ∧ T.desc (A.nodesAt I 2) y ≠ 0),
      (1 - T.ρ y) = 5 / 6 := by
  rw [pathLoss_eq, erase_path_xab, Finset.sum_pair xab_ne_xb, ρ_xab, ρ_xb]
  norm_num

/-- The path loss of `([bb], q₂)` is `1/3 + 1/2 = 5/6`. -/
theorem pathLoss_xbb :
    ∑ y ∈ (T.path xbb).filter (fun y => y ≠ T.root ∧ T.desc (A.nodesAt I 2) y ≠ 0),
      (1 - T.ρ y) = 5 / 6 := by
  rw [pathLoss_eq, erase_path_xbb, Finset.sum_pair xbb_ne_xb, ρ_xbb, ρ_xb]
  norm_num

/-- **The path loss of every node of `q₂` is exactly `5/6 = 1/2 + 1/3`.** -/
theorem pathLoss_leaf (x : A.Node I) (hx : x ∈ A.nodesAt I 2) :
    ∑ y ∈ (T.path x).filter (fun y => y ≠ T.root ∧ T.desc (A.nodesAt I 2) y ≠ 0),
      (1 - T.ρ y) = 5 / 6 := by
  rw [nodesAt_two] at hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact pathLoss_xaa
  · exact pathLoss_xab
  · exact pathLoss_xbb

/-- The path loss of every node is at most `5/6`. -/
theorem pathLoss_le (p : A.Node I) :
    ∑ y ∈ (T.path p).filter (fun y => y ≠ T.root ∧ T.desc (A.nodesAt I 2) y ≠ 0),
      (1 - T.ρ y) ≤ 5 / 6 := by
  rcases node_cases p with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [pathLoss_root]; norm_num
  · rw [pathLoss_xa]; norm_num
  · rw [pathLoss_xb]; norm_num
  · rw [pathLoss_xaa]
  · rw [pathLoss_xab]
  · rw [pathLoss_xbb]

/-! ## The constants `Λ = 4/3`, `L = 5/6` and `B = 19/9` -/

lemma weight_three : ∀ x ∈ A.nodesAt I 2, T.w x = 3 := fun x hx => by
  rw [weight_nodesAt x hx, h_two]

/-- **`Λ = 4/3` and `L = 5/6` are admissible** for the target `q₂` with `h(q₂) = 3`. -/
theorem spread : T.Spread (A.nodesAt I 2) 3 (4 / 3) (5 / 6) where
  hq_pos := by norm_num
  weight := weight_three
  spread := fun a => by
    rcases node_cases a with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [desc_root, w_root]; norm_num
    · rw [desc_xa, w_xa]; norm_num
    · rw [desc_xb, w_xb]; norm_num
    · rw [desc_xaa, w_xaa]; norm_num
    · rw [desc_xab, w_xab]; norm_num
    · rw [desc_xbb, w_xbb]; norm_num
  loss := pathLoss_le

/-- `μ = C(q₂) · h(q₀) / h(q₂) = 1`. -/
theorem mean_eq : ((A.nodesAt I 2).card : ℝ) * T.w T.root / 3 = 1 := by
  rw [LNFA.card_nodesAt, C_two, T_root, w_root]
  norm_num

/-- **`B = μ + Λ L = 1 + (4/3)(5/6) = 19/9`.** -/
theorem bound_eq : T.bound (A.nodesAt I 2) 3 (4 / 3) (5 / 6) = 19 / 9 := by
  unfold WTree.bound
  rw [mean_eq]
  norm_num

/-- `Λ = 4/3` and `L = 5/6` are the least admissible constants. -/
theorem spread_minimal {Λ L : ℝ} (hs : T.Spread (A.nodesAt I 2) 3 Λ L) :
    4 / 3 ≤ Λ ∧ 5 / 6 ≤ L := by
  constructor
  · have h1 := hs.spread xb
    rw [desc_xb, w_xb] at h1
    norm_num at h1
    linarith
  · have h2 := hs.loss xbb
    rw [pathLoss_xbb] at h2
    exact h2

/-! ## The weighted loss and `B* = 2` -/

/-- **The weighted loss on the path to `[bb]` is `(1/3)(1) + (1/2)(4/3) = 1`.** -/
theorem condMeanLoss_xbb : T.condMeanLoss (A.nodesAt I 2) 3 xbb = 1 := by
  unfold WTree.condMeanLoss
  rw [erase_path_xbb, Finset.sum_pair xbb_ne_xb, ρ_xbb, ρ_xb, condMeanM_xbb, condMeanM_xb]
  norm_num

/-- The weighted loss on the path to `[ab]` is `(1/3)(1) + (1/2)(4/3) = 1`. -/
theorem condMeanLoss_xab : T.condMeanLoss (A.nodesAt I 2) 3 xab = 1 := by
  unfold WTree.condMeanLoss
  rw [erase_path_xab, Finset.sum_pair xab_ne_xb, ρ_xab, ρ_xb, condMeanM_xab, condMeanM_xb]
  norm_num

/-- The weighted loss on the path to `[aa]` is `(1/3)(1) + (1/2)(2/3) = 2/3`. -/
theorem condMeanLoss_xaa : T.condMeanLoss (A.nodesAt I 2) 3 xaa = 2 / 3 := by
  unfold WTree.condMeanLoss
  rw [erase_path_xaa, Finset.sum_pair xaa_ne_xa, ρ_xaa, ρ_xa, condMeanM_xaa, condMeanM_xa]
  norm_num

lemma nodesAt_two_nonempty : (A.nodesAt I 2).Nonempty := ⟨xbb, LNFA.mem_nodesAt.2 rfl⟩

/-- **The weighted path loss `L_m = max_{x ∈ N_q} loss(x)` is `1`.** -/
theorem sup_condMeanLoss :
    (A.nodesAt I 2).sup' nodesAt_two_nonempty (T.condMeanLoss (A.nodesAt I 2) 3) = 1 := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun x hx => ?_
    rw [nodesAt_two] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · rw [condMeanLoss_xaa]; norm_num
    · rw [condMeanLoss_xab]
    · rw [condMeanLoss_xbb]
  · exact condMeanLoss_xbb.symm.le.trans
      (Finset.le_sup' (T.condMeanLoss (A.nodesAt I 2) 3) (LNFA.mem_nodesAt.2 rfl))

/-- **`B* = μ + L_m = 2`.** -/
theorem bstar_eq :
    ((A.nodesAt I 2).card : ℝ) * T.w T.root / 3
      + (A.nodesAt I 2).sup' nodesAt_two_nonempty (T.condMeanLoss (A.nodesAt I 2) 3) = 2 := by
  rw [mean_eq, sup_condMeanLoss]
  norm_num

/-- **`B*` agrees with the conditional mean** given that `([bb], q₂)` is retained
(`condMean_xbb`). -/
theorem bstar_eq_condMean_xbb :
    ((A.nodesAt I 2).card : ℝ) * T.w T.root / 3
      + (A.nodesAt I 2).sup' nodesAt_two_nonempty (T.condMeanLoss (A.nodesAt I 2) 3)
      = T.condMean (A.nodesAt I 2) xbb := by
  rw [bstar_eq, condMean_xbb]

/-- `B* = 2` is the greatest value of `E[X | τ retained]` over all nodes `τ`
(Lemma `lem:condmean` for the example). -/
theorem isGreatest_condMean_two : IsGreatest (Set.range (T.condMean (A.nodesAt I 2))) 2 := by
  have h := T.isGreatest_condMean weight_three nodesAt_two_nonempty
  rwa [bstar_eq] at h

/-- `B* = 2 ≤ 19/9 = B`. -/
theorem bstar_le_bound :
    ((A.nodesAt I 2).card : ℝ) * T.w T.root / 3
      + (A.nodesAt I 2).sup' nodesAt_two_nonempty (T.condMeanLoss (A.nodesAt I 2) 3)
      ≤ T.bound (A.nodesAt I 2) 3 (4 / 3) (5 / 6) := by
  rw [bstar_eq, bound_eq]
  norm_num

end RunningExample

end CountingToSampling

#print axioms CountingToSampling.RunningExample.node_cases
#print axioms CountingToSampling.RunningExample.isGreatest_condMeanM
#print axioms CountingToSampling.RunningExample.pathLoss_leaf
#print axioms CountingToSampling.RunningExample.spread
#print axioms CountingToSampling.RunningExample.bound_eq
#print axioms CountingToSampling.RunningExample.spread_minimal
#print axioms CountingToSampling.RunningExample.condMeanLoss_xbb
#print axioms CountingToSampling.RunningExample.condMeanLoss_xab
#print axioms CountingToSampling.RunningExample.condMeanLoss_xaa
#print axioms CountingToSampling.RunningExample.sup_condMeanLoss
#print axioms CountingToSampling.RunningExample.bstar_eq
#print axioms CountingToSampling.RunningExample.bstar_eq_condMean_xbb
#print axioms CountingToSampling.RunningExample.isGreatest_condMean_two
#print axioms CountingToSampling.RunningExample.bstar_le_bound
