import CountingToSampling.TightBinaryMoments
import CountingToSampling.AttemptLiteral

/-!
# The binary tree is symmetric: for `ω = 1` all leaves are equivalent

The paper says, after Corollary `cor:cap`: *"For `ω = 1` all leaves are symmetric and a small cap
only lowers the success probability."*  This file proves it for `Tight.tree 1 n`, the canonical
tree of the two-letter automaton `Tight.aut 1 n` with the exact weights (`TightWidth.lean`,
`TightBinary.lean`), and for the attempt of the sampler on it.

## Part 1: automorphisms of a weighted tree (namespace `BinarySymmetry`)

* `IsAut T σ`: the permutation `σ` of the nodes fixes the root, commutes with the parent map and
  preserves the retention probabilities.
* `IsAut.retained_comp`: `Retained (c ∘ σ) x ↔ Retained c (σ x)`.
* `IsAut.map_coins`: the coin measure is invariant under `c ↦ c ∘ σ`.
* `IsAut.count_comp`: `count S (c ∘ σ) = count S c` for a `σ`-invariant set `S`.
* `IsAut.coins_real_retained_inter`: for an event `E` invariant under `c ↦ c ∘ σ`,
  `Pr[σ x ∈ R, E] = Pr[x ∈ R, E]`.

## Part 2: the XOR automorphisms of the binary tree

* `word x`: the Bool-word of a node of `tree 1 n`; `word_length`, `word_injective`, `word_par`
  (the word of the parent is the word without its last letter).
* `xw m v`: the word `v` with its letter of index `i` XOR-ed with `m i`.
* `xorNode m`, `xorPerm m`: the induced permutation of the nodes.  It preserves the state
  (`xorNode_state`), fixes the root, commutes with the parent map (`xorNode_par`) and is an
  automorphism of the weighted tree (`xorPerm_isAut`).
* `exists_xorPerm`: the group acts transitively on the nodes of each state.
* `count_nodesAt_comp`, `queries_comp`, `okSet_comp`: the numbers of retained nodes of every
  state, the number of membership queries and the no-abort event are invariant.

## Part 3: the symmetry statements

For two nodes `x`, `x'` of the same state, every final state `qF` and every cap `M`:

* `binary_retained_inter_symm`: `Pr[x ∈ R, E] = Pr[x' ∈ R, E]` for every event `E` invariant
  under the XOR automorphisms.
* **`binary_abort_symm`**: `Pr[x ∈ R and abort] = Pr[x' ∈ R and abort]`, where abort is the
  complement of `okSet … qF M` (more than `M` retained nodes of state `qF`, or more than `|T|·M`
  queries).  `binary_size_abort_symm`, `binary_query_abort_symm`: the same for each test alone.
  `binary_abort_cond_symm`: the conditional abort probabilities `a_x`, `a_x'` are equal.
* **`binary_sampleLaw_symm`**, **`binary_algAttempt_symm`**: one attempt returns every element of
  `𝒯(qF)` with the same probability, for the model attempt `LNFA.sampleLaw` and for the
  algorithmic attempt `LNFA.algAttemptLaw` with the exact weights `binW n`
  (`algAttemptLaw_real_some_coins` is the transfer from the tape to the coins, for any automaton).
* **`binary_sampleLaw_uniform`**, **`binary_algAttempt_uniform`**: for `M ≥ 1`, each element is
  returned with probability `(1 - Pr[⊥]) / 2 ^ level qF`: conditioned on success the output is
  exactly uniform.
* `pathCoins t`: the coin assignment that keeps exactly the root path of `t`; it has positive
  probability and passes both tests when `M ≥ 1`.  Hence `binary_ok_retained_pos`,
  `binary_algAttempt_some_pos`, `binary_algAttempt_success_pos`: for `M ≥ 1` the success
  probability is positive, so the conditional law is defined.
  **`binary_algAttempt_cond_uniform`**: the conditional probability of each of the
  `2 ^ level qF` words given success is exactly `1 / 2 ^ level qF`;
  `binary_algAttempt_cond_uniform'` is the same with Mathlib's conditional measure
  `μ[|{none}ᶜ]`.
* **`binary_algAttempt_success_eq`**, `binary_algAttempt_success_le`: the success probability is
  `(1 - a) / M ≤ 1 / M`, where `a` is the common conditional abort probability: the two
  truncation tests only lower the success probability, they do not bias the output.
* `binary_litAttempt_symm`, `binary_litAttempt_cond_uniform`: the same for Algorithm 2 as
  written (`LNFA.litAttemptLaw` of `AttemptLiteral.lean`: fresh coins, abort before query
  `|T|·M + 1`, insertion order).

## Modelling choices

* "Abort" is the complement of `LNFA.okSet (aut 1 n) (ind 1) (hC 1 n) … qF M`; the weights are
  the exact counts `hC 1 n q = C(q) = 2 ^ level q`, so that `canonTree … = tree 1 n` by `rfl`.
* The statements hold for every final state `qF : Fin (n + 1)`, not only for the last one, and
  for every pair of nodes of the same state.
* The root coin has `ρ root = 1`; it is fixed by the automorphisms, and `Retained` ignores it.
  All other coins have `ρ = 1/2` (`Tight.binary_ρ`).
* The symmetry is the group of the maps "XOR the word of a node with a prefix of a fixed mask
  `m : ℕ → Bool`"; the mask is an infinite sequence so that one map acts on all levels.
* The algorithmic statements use `LNFA.algAttemptLaw (ind 1) n (binW n) qF M` (tape of length
  `n`); `binW n : ValidW (aut 1 n)` packs the exact weights.
* "Conditioned on success" is stated in three forms: without division
  (`Pr[u] = (1 - Pr[⊥]) / 2 ^ level qF`), as a quotient, and with `ProbabilityTheory.cond`.

There is no `sorry` and no axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable section

namespace CountingToSampling

namespace BinarySymmetry

/-! ## Part 1: automorphisms of a weighted tree -/

section Abstract

variable {N : Type*}

/-- `σ` is an automorphism of the weighted tree `T`: it fixes the root, commutes with the parent
map and preserves the retention probabilities. -/
structure IsAut (T : WTree N) (σ : N ≃ N) : Prop where
  /-- the root is fixed -/
  root : σ T.root = T.root
  /-- `σ` commutes with the parent map -/
  par : ∀ x, σ (T.par x) = T.par (σ x)
  /-- `σ` preserves the retention probabilities -/
  rho : ∀ x, T.ρ (σ x) = T.ρ x

variable {T : WTree N} {σ : N ≃ N}

lemma IsAut.iterate (h : IsAut T σ) (i : ℕ) (x : N) : σ (T.par^[i] x) = T.par^[i] (σ x) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, h.par]

lemma IsAut.anc_iff (h : IsAut T σ) (a x : N) : T.Anc (σ a) (σ x) ↔ T.Anc a x := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, σ.injective (by rw [h.iterate, hi])⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, by rw [← h.iterate, hi]⟩

/-- A node is retained under `c ∘ σ` iff its image is retained under `c`. -/
lemma IsAut.retained_comp (h : IsAut T σ) (c : N → Bool) (x : N) :
    T.Retained (c ∘ σ) x ↔ T.Retained c (σ x) := by
  constructor
  · intro hr a ha hne
    have ha' : T.Anc (σ.symm a) x := (h.anc_iff _ _).1 (by rwa [σ.apply_symm_apply])
    have hne' : σ.symm a ≠ T.root := fun h0 => hne (by rw [← σ.apply_symm_apply a, h0, h.root])
    have h1 := hr (σ.symm a) ha' hne'
    rwa [Function.comp_apply, σ.apply_symm_apply] at h1
  · intro hr a ha hne
    exact hr (σ a) ((h.anc_iff a x).2 ha) fun h0 => hne (σ.injective (h0.trans h.root.symm))

variable [Fintype N]

/-- **The coin measure is invariant** under the permutation of the coordinates induced by an
automorphism. -/
theorem IsAut.map_coins (h : IsAut T σ) :
    T.coins.map (fun c : N → Bool => c ∘ σ) = T.coins := by
  have hpi : T.coins = Measure.pi fun x =>
      bernoulliMeasure true false (⟨T.ρ x, T.ρ_mem x⟩ : unitInterval) := rfl
  symm
  rw [hpi]
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (measurable_of_finite _) (MeasurableSet.univ_pi hs)]
  have hpre : (fun c : N → Bool => c ∘ σ) ⁻¹' Set.pi Set.univ s
      = Set.pi Set.univ fun x => s (σ.symm x) := by
    ext c
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
      Function.comp_apply]
    constructor
    · intro hc x
      have h1 := hc (σ.symm x)
      rwa [σ.apply_symm_apply] at h1
    · intro hc x
      have h1 := hc (σ x)
      rwa [σ.symm_apply_apply] at h1
  rw [hpre, Measure.pi_pi]
  refine Fintype.prod_equiv σ.symm _ _ fun x => ?_
  have hρ : T.ρ x = T.ρ (σ.symm x) := by
    have h1 := h.rho (σ.symm x)
    rwa [σ.apply_symm_apply] at h1
  have hpar : (⟨T.ρ x, T.ρ_mem x⟩ : unitInterval) = ⟨T.ρ (σ.symm x), T.ρ_mem (σ.symm x)⟩ :=
    Subtype.ext hρ
  rw [hpar]

/-- The probability of an event is the probability of its preimage under `c ↦ c ∘ σ`. -/
theorem IsAut.coins_real_preimage (h : IsAut T σ) (E : Set (N → Bool)) :
    T.coins.real {c | c ∘ σ ∈ E} = T.coins.real E := by
  have hm : Measurable (fun c : N → Bool => c ∘ σ) := measurable_of_finite _
  conv_rhs => rw [← h.map_coins]
  rw [map_measureReal_apply hm (Set.toFinite E).measurableSet]
  rfl

omit [Fintype N] in
/-- The number of retained nodes of a `σ`-invariant set is invariant. -/
theorem IsAut.count_comp (h : IsAut T σ) {S : Finset N} (hS : ∀ x, σ x ∈ S ↔ x ∈ S)
    (c : N → Bool) : T.count S (c ∘ σ) = T.count S c := by
  classical
  unfold WTree.count
  refine Finset.card_bij (fun x _ => σ x) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨(hS x).2 hx.1, (h.retained_comp c x).1 hx.2⟩
  · intro x _ y _ hxy
    exact σ.injective hxy
  · intro y hy
    rw [Finset.mem_filter] at hy
    refine ⟨σ.symm y, ?_, σ.apply_symm_apply y⟩
    rw [Finset.mem_filter]
    refine ⟨(hS _).1 (by rw [σ.apply_symm_apply]; exact hy.1),
      (h.retained_comp c _).2 (by rw [σ.apply_symm_apply]; exact hy.2)⟩

/-- **Symmetry.**  For an event `E` invariant under `c ↦ c ∘ σ`, the node `σ x` is retained
together with `E` with the same probability as `x`. -/
theorem IsAut.coins_real_retained_inter (h : IsAut T σ) {E : Set (N → Bool)}
    (hE : ∀ c, c ∘ σ ∈ E ↔ c ∈ E) (x : N) :
    T.coins.real ({c | T.Retained c (σ x)} ∩ E) = T.coins.real ({c | T.Retained c x} ∩ E) := by
  rw [← h.coins_real_preimage ({c | T.Retained c x} ∩ E)]
  congr 1
  ext c
  exact and_congr (h.retained_comp c x).symm (hE c).symm

end Abstract

/-! ## Part 2: the XOR automorphisms of the binary tree -/

open Tight

section Xor

variable {n : ℕ}

/-- The Bool-word of a node of the binary tree. -/
def word (x : (aut 1 n).Node (ind 1)) : List Bool := tproj x.trace (top 1)

lemma word_length (x : (aut 1 n).Node (ind 1)) : (word x).length = x.state.val := by
  rw [state_val_eq, ← sum_length_tproj]
  symm
  exact Finset.sum_eq_single (top 1) (fun g _ hg => absurd (Subsingleton.elim g (top 1)) hg)
    fun h => absurd (Finset.mem_univ _) h

lemma word_length_le (x : (aut 1 n).Node (ind 1)) : (word x).length ≤ n := by
  rw [word_length]
  exact Nat.lt_succ_iff.1 x.state.isLt

lemma word_pnode (v : List Bool) (hv : v.length ≤ n) : word (pnode (ω := 1) v hv) = v :=
  tproj_pnode_top v hv

/-- A node is determined by its word. -/
lemma eq_pnode_word (x : (aut 1 n).Node (ind 1)) {v : List Bool} (hv : v.length ≤ n)
    (h : word x = v) : x = pnode (ω := 1) v hv := by
  refine eq_pnode hv ?_ ?_
  · rw [← h, word_length]
  · rw [← h]
    exact List.prefix_refl _

lemma word_injective : Function.Injective (word (n := n)) := by
  intro x y h
  rw [eq_pnode_word x (word_length_le y) h, ← eq_pnode_word y (word_length_le y) rfl]

lemma word_root : word ((aut 1 n).root (ind 1)) = [] := rfl

/-- The word of the parent is the word without its last letter. -/
lemma word_par (x : (aut 1 n).Node (ind 1)) : word x.par = (word x).dropLast := by
  by_cases hx : x = (aut 1 n).root (ind 1)
  · rw [hx, LNFA.Node.par_root, word_root]
    rfl
  · obtain ⟨b, hb⟩ : ∃ b, x.trace = x.par.trace * Trace.mk (ind 1) [((0 : Fin 1), b)] :=
      ⟨_, trace_eq_par_mul x hx⟩
    have hw : word x = word x.par ++ [b] := by
      show tproj x.trace (top 1) = tproj x.par.trace (top 1) ++ [b]
      have h0 : ((0 : Fin 1), b).1 = top 1 := Subsingleton.elim _ _
      rw [hb, tproj_mul, tproj_mk, proj_singleton, ite_eq_left h0]
    rw [hw, List.dropLast_concat]

/-- The word `v` with its letter of index `i` XOR-ed with `m i`. -/
def xw (m : ℕ → Bool) (v : List Bool) : List Bool := v.mapIdx fun i b => xor b (m i)

lemma xw_length (m : ℕ → Bool) (v : List Bool) : (xw m v).length = v.length :=
  List.length_mapIdx

lemma xw_nil (m : ℕ → Bool) : xw m [] = [] := rfl

lemma xw_concat (m : ℕ → Bool) (v : List Bool) (b : Bool) :
    xw m (v ++ [b]) = xw m v ++ [xor b (m v.length)] :=
  List.mapIdx_concat

lemma xw_xw (m : ℕ → Bool) (v : List Bool) : xw m (xw m v) = v := by
  induction v using List.reverseRecOn with
  | nil => rfl
  | append_singleton v b ih =>
    rw [xw_concat, xw_concat, ih, xw_length]
    have hb : xor (xor b (m v.length)) (m v.length) = b := by
      generalize m v.length = c
      cases b <;> cases c <;> rfl
    rw [hb]

lemma xw_dropLast (m : ℕ → Bool) (v : List Bool) : (xw m v).dropLast = xw m v.dropLast := by
  induction v using List.reverseRecOn with
  | nil => rfl
  | append_singleton v b _ => rw [xw_concat, List.dropLast_concat, List.dropLast_concat]

lemma xw_getElem (m : ℕ → Bool) (v : List Bool) {i : ℕ} (hi : i < v.length) :
    (xw m v)[i]'(by rw [xw_length]; exact hi) = xor v[i] (m i) :=
  List.getElem_mapIdx

/-- Any word is mapped to any word of the same length by a suitable mask. -/
lemma exists_xw {v v' : List Bool} (h : v.length = v'.length) : ∃ m : ℕ → Bool, xw m v = v' := by
  refine ⟨fun i => xor (v.getD i false) (v'.getD i false), ?_⟩
  refine List.ext_getElem (by rw [xw_length, h]) fun i h1 h2 => ?_
  have hi : i < v.length := by rwa [xw_length] at h1
  rw [xw_getElem _ _ hi, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ h2]
  generalize v[i] = a
  generalize v'[i] = b
  cases a <;> cases b <;> rfl

/-- **The XOR map on the nodes**: the node whose word is the word of `x` XOR-ed with the
mask `m`. -/
def xorNode (m : ℕ → Bool) (x : (aut 1 n).Node (ind 1)) : (aut 1 n).Node (ind 1) :=
  pnode (ω := 1) (xw m (word x)) (by rw [xw_length]; exact word_length_le x)

lemma word_xorNode (m : ℕ → Bool) (x : (aut 1 n).Node (ind 1)) :
    word (xorNode m x) = xw m (word x) :=
  word_pnode _ _

/-- The XOR map preserves the state (the level). -/
lemma xorNode_state (m : ℕ → Bool) (x : (aut 1 n).Node (ind 1)) :
    (xorNode m x).state = x.state := by
  refine Fin.ext ?_
  rw [← word_length, ← word_length, word_xorNode, xw_length]

lemma xorNode_xorNode (m : ℕ → Bool) (x : (aut 1 n).Node (ind 1)) :
    xorNode m (xorNode m x) = x :=
  word_injective (by rw [word_xorNode, word_xorNode, xw_xw])

/-- The XOR map commutes with the parent map. -/
lemma xorNode_par (m : ℕ → Bool) (x : (aut 1 n).Node (ind 1)) :
    xorNode m x.par = (xorNode m x).par :=
  word_injective (by rw [word_xorNode, word_par, word_par, word_xorNode, xw_dropLast])

lemma xorNode_root (m : ℕ → Bool) :
    xorNode m ((aut 1 n).root (ind 1)) = (aut 1 n).root (ind 1) :=
  word_injective (by rw [word_xorNode, word_root, xw_nil])

/-- The XOR map as a permutation of the nodes. -/
def xorPerm (m : ℕ → Bool) : Equiv.Perm ((aut 1 n).Node (ind 1)) :=
  Function.Involutive.toPerm (xorNode m) (xorNode_xorNode m)

@[simp] lemma xorPerm_apply (m : ℕ → Bool) (x : (aut 1 n).Node (ind 1)) :
    xorPerm m x = xorNode m x := rfl

/-- **The XOR maps are automorphisms of the weighted binary tree.** -/
theorem xorPerm_isAut (m : ℕ → Bool) : IsAut (tree 1 n) (xorPerm (n := n) m) where
  root := xorNode_root m
  par x := xorNode_par m x
  rho x := by
    show (tree 1 n).w ((tree 1 n).par (xorNode m x)) / (tree 1 n).w (xorNode m x)
      = (tree 1 n).w ((tree 1 n).par x) / (tree 1 n).w x
    rw [tree_par, tree_par, ← xorNode_par, tree_w, tree_w, tree_w, tree_w, xorNode_state,
      xorNode_state]

/-- **Transitivity**: two nodes of the same state are exchanged by an XOR automorphism. -/
theorem exists_xorPerm {x x' : (aut 1 n).Node (ind 1)} (h : x.state = x'.state) :
    ∃ m : ℕ → Bool, xorPerm m x = x' := by
  obtain ⟨m, hm⟩ := exists_xw (v := word x) (v' := word x')
    (by rw [word_length, word_length, h])
  exact ⟨m, word_injective (by rw [xorPerm_apply, word_xorNode, hm])⟩

lemma xorPerm_mem_nodesAt (m : ℕ → Bool) (q : Fin (n + 1)) (x : (aut 1 n).Node (ind 1)) :
    xorPerm m x ∈ (aut 1 n).nodesAt (ind 1) q ↔ x ∈ (aut 1 n).nodesAt (ind 1) q := by
  rw [LNFA.mem_nodesAt, LNFA.mem_nodesAt, xorPerm_apply, xorNode_state]

/-- The number of retained nodes of each state is invariant. -/
theorem count_nodesAt_comp (m : ℕ → Bool) (q : Fin (n + 1))
    (c : (aut 1 n).Node (ind 1) → Bool) :
    (tree 1 n).count ((aut 1 n).nodesAt (ind 1) q) (c ∘ xorPerm m)
      = (tree 1 n).count ((aut 1 n).nodesAt (ind 1) q) c :=
  (xorPerm_isAut m).count_comp (xorPerm_mem_nodesAt m q) c

/-- The number of membership queries is invariant. -/
theorem queries_comp (m : ℕ → Bool) (c : (aut 1 n).Node (ind 1) → Bool) :
    (aut 1 n).queries (ind 1) (hC 1 n) (hC_pos 1 n) (fun h => hC_mono h) (c ∘ xorPerm m)
      = (aut 1 n).queries (ind 1) (hC 1 n) (hC_pos 1 n) (fun h => hC_mono h) c := by
  unfold LNFA.queries
  refine Finset.sum_congr rfl fun j _ => ?_
  exact congrArg (fun k : ℕ => (k : ℝ)) (count_nodesAt_comp m j.1.1 c)

/-- The no-abort event is invariant. -/
theorem okSet_comp (m : ℕ → Bool) (qF : Fin (n + 1)) (M : ℕ)
    (c : (aut 1 n).Node (ind 1) → Bool) :
    c ∘ xorPerm m ∈ (aut 1 n).okSet (ind 1) (hC 1 n) (hC_pos 1 n) (fun h => hC_mono h) qF M ↔
      c ∈ (aut 1 n).okSet (ind 1) (hC 1 n) (hC_pos 1 n) (fun h => hC_mono h) qF M := by
  show (tree 1 n).count ((aut 1 n).nodesAt (ind 1) qF) (c ∘ xorPerm m) ≤ M ∧
      (aut 1 n).queries (ind 1) (hC 1 n) (hC_pos 1 n) (fun h => hC_mono h) (c ∘ xorPerm m)
        ≤ (Fintype.card (aut 1 n).Trans : ℝ) * M ↔
    (tree 1 n).count ((aut 1 n).nodesAt (ind 1) qF) c ≤ M ∧
      (aut 1 n).queries (ind 1) (hC 1 n) (hC_pos 1 n) (fun h => hC_mono h) c
        ≤ (Fintype.card (aut 1 n).Trans : ℝ) * M
  rw [count_nodesAt_comp, queries_comp]

end Xor

/-! ## Part 3: the symmetry statements -/

section Symmetry

variable {n : ℕ}

/-- **All nodes of a state are symmetric.**  For every event `E` of the coins that is invariant
under the XOR automorphisms, two nodes of the same state are retained together with `E` with the
same probability. -/
theorem binary_retained_inter_symm {E : Set ((aut 1 n).Node (ind 1) → Bool)}
    (hE : ∀ (m : ℕ → Bool) c, c ∘ xorPerm m ∈ E ↔ c ∈ E) {x x' : (aut 1 n).Node (ind 1)}
    (h : x.state = x'.state) :
    (tree 1 n).coins.real ({c | (tree 1 n).Retained c x} ∩ E)
      = (tree 1 n).coins.real ({c | (tree 1 n).Retained c x'} ∩ E) := by
  obtain ⟨m, rfl⟩ := exists_xorPerm h
  exact ((xorPerm_isAut m).coins_real_retained_inter (hE m) x).symm

/-- **The abort probability is the same at all leaves.**  For two nodes `x`, `x'` of the same
state, every final state `qF` and every cap `M`:
`Pr[x ∈ R and abort] = Pr[x' ∈ R and abort]`, where abort is the complement of `okSet … qF M`
(more than `M` retained nodes of state `qF`, or more than `|T|·M` membership queries). -/
theorem binary_abort_symm (qF : Fin (n + 1)) (M : ℕ) {x x' : (aut 1 n).Node (ind 1)}
    (h : x.state = x'.state) :
    (tree 1 n).coins.real ({c | (tree 1 n).Retained c x} \
        (aut 1 n).okSet (ind 1) (hC 1 n) (hC_pos 1 n) (fun h => hC_mono h) qF M)
      = (tree 1 n).coins.real ({c | (tree 1 n).Retained c x'} \
        (aut 1 n).okSet (ind 1) (hC 1 n) (hC_pos 1 n) (fun h => hC_mono h) qF M) := by
  rw [Set.sdiff_eq, Set.sdiff_eq]
  exact binary_retained_inter_symm (fun m c => not_congr (okSet_comp m qF M c)) h

/-- The same for the no-abort event: `Pr[x ∈ R, no abort] = Pr[x' ∈ R, no abort]`. -/
theorem binary_ok_symm (qF : Fin (n + 1)) (M : ℕ) {x x' : (aut 1 n).Node (ind 1)}
    (h : x.state = x'.state) :
    (tree 1 n).coins.real ({c | (tree 1 n).Retained c x} ∩
        (aut 1 n).okSet (ind 1) (hC 1 n) (hC_pos 1 n) (fun h => hC_mono h) qF M)
      = (tree 1 n).coins.real ({c | (tree 1 n).Retained c x'} ∩
        (aut 1 n).okSet (ind 1) (hC 1 n) (hC_pos 1 n) (fun h => hC_mono h) qF M) :=
  binary_retained_inter_symm (fun m c => okSet_comp m qF M c) h

/-- The size test alone: `Pr[x ∈ R, |S(qF)| > M] = Pr[x' ∈ R, |S(qF)| > M]`. -/
theorem binary_size_abort_symm (qF : Fin (n + 1)) (M : ℕ) {x x' : (aut 1 n).Node (ind 1)}
    (h : x.state = x'.state) :
    (tree 1 n).coins.real ({c | (tree 1 n).Retained c x} ∩
        {c | M < (tree 1 n).count ((aut 1 n).nodesAt (ind 1) qF) c})
      = (tree 1 n).coins.real ({c | (tree 1 n).Retained c x'} ∩
        {c | M < (tree 1 n).count ((aut 1 n).nodesAt (ind 1) qF) c}) := by
  refine binary_retained_inter_symm (fun m c => ?_) h
  show M < (tree 1 n).count ((aut 1 n).nodesAt (ind 1) qF) (c ∘ xorPerm m) ↔
    M < (tree 1 n).count ((aut 1 n).nodesAt (ind 1) qF) c
  rw [count_nodesAt_comp]

/-- The query test alone:
`Pr[x ∈ R, more than |T|·M queries] = Pr[x' ∈ R, more than |T|·M queries]`. -/
theorem binary_query_abort_symm (M : ℕ) {x x' : (aut 1 n).Node (ind 1)}
    (h : x.state = x'.state) :
    (tree 1 n).coins.real ({c | (tree 1 n).Retained c x} ∩
        {c | (Fintype.card (aut 1 n).Trans : ℝ) * M <
          (aut 1 n).queries (ind 1) (hC 1 n) (hC_pos 1 n) (fun h => hC_mono h) c})
      = (tree 1 n).coins.real ({c | (tree 1 n).Retained c x'} ∩
        {c | (Fintype.card (aut 1 n).Trans : ℝ) * M <
          (aut 1 n).queries (ind 1) (hC 1 n) (hC_pos 1 n) (fun h => hC_mono h) c}) := by
  refine binary_retained_inter_symm (fun m c => ?_) h
  show (Fintype.card (aut 1 n).Trans : ℝ) * M <
      (aut 1 n).queries (ind 1) (hC 1 n) (hC_pos 1 n) (fun h => hC_mono h) (c ∘ xorPerm m) ↔
    (Fintype.card (aut 1 n).Trans : ℝ) * M <
      (aut 1 n).queries (ind 1) (hC 1 n) (hC_pos 1 n) (fun h => hC_mono h) c
  rw [queries_comp]

/-- Two nodes of the same state are retained with the same probability. -/
theorem binary_retained_symm {x x' : (aut 1 n).Node (ind 1)} (h : x.state = x'.state) :
    (tree 1 n).coins.real {c | (tree 1 n).Retained c x}
      = (tree 1 n).coins.real {c | (tree 1 n).Retained c x'} := by
  have h1 := binary_retained_inter_symm (E := Set.univ) (fun _ _ => Iff.rfl) h
  rwa [Set.inter_univ, Set.inter_univ] at h1

/-- **The conditional abort probability `a_x` is the same at all leaves**:
`Pr[abort | x ∈ R] = Pr[abort | x' ∈ R]`. -/
theorem binary_abort_cond_symm (qF : Fin (n + 1)) (M : ℕ) {x x' : (aut 1 n).Node (ind 1)}
    (h : x.state = x'.state) :
    (tree 1 n).coins.real ({c | (tree 1 n).Retained c x} \
        (aut 1 n).okSet (ind 1) (hC 1 n) (hC_pos 1 n) (fun h => hC_mono h) qF M)
        / (tree 1 n).coins.real {c | (tree 1 n).Retained c x}
      = (tree 1 n).coins.real ({c | (tree 1 n).Retained c x'} \
        (aut 1 n).okSet (ind 1) (hC 1 n) (hC_pos 1 n) (fun h => hC_mono h) qF M)
        / (tree 1 n).coins.real {c | (tree 1 n).Retained c x'} := by
  rw [binary_abort_symm qF M h, binary_retained_symm h]

/-! ### The attempt of the sampler -/

/-- **One attempt of the model sampler returns every element of `𝒯(qF)` with the same
probability**, for every cap `M`. -/
theorem binary_sampleLaw_symm (qF : Fin (n + 1)) (M : ℕ) (t t' : (aut 1 n).Tgt (ind 1) qF) :
    ((aut 1 n).sampleLaw (ind 1) (hC 1 n) (hC_pos 1 n) (fun h => hC_mono h) qF M).real {some t}
      = ((aut 1 n).sampleLaw (ind 1) (hC 1 n) (hC_pos 1 n) (fun h => hC_mono h) qF M).real
          {some t'} := by
  classical
  have hval : ∀ s : (aut 1 n).Tgt (ind 1) qF,
      ((aut 1 n).sampleLaw (ind 1) (hC 1 n) (hC_pos 1 n) (fun h => hC_mono h) qF M).real {some s}
        = (1 / M) * (tree 1 n).coins.real ({c | (tree 1 n).Retained c s.1} ∩
            (aut 1 n).okSet (ind 1) (hC 1 n) (hC_pos 1 n) (fun h => hC_mono h) qF M) := by
    intro s
    have h1 := attempt_some (tree 1 n).coins
      ((aut 1 n).termSet (ind 1) (hC 1 n) (hC_pos 1 n) (fun h => hC_mono h) qF)
      ((aut 1 n).okSet (ind 1) (hC 1 n) (hC_pos 1 n) (fun h => hC_mono h) qF M)
      (fun c hc => LNFA.card_termSet_le_of_mem_okSet hc) s
    have hset : (aut 1 n).okSet (ind 1) (hC 1 n) (hC_pos 1 n) (fun h => hC_mono h) qF M ∩
          {c | s ∈ (aut 1 n).termSet (ind 1) (hC 1 n) (hC_pos 1 n) (fun h => hC_mono h) qF c}
        = {c | (tree 1 n).Retained c s.1} ∩
          (aut 1 n).okSet (ind 1) (hC 1 n) (hC_pos 1 n) (fun h => hC_mono h) qF M := by
      ext c
      exact ⟨fun hc => ⟨LNFA.mem_termSet.1 hc.2, hc.1⟩, fun hc => ⟨hc.2, LNFA.mem_termSet.2 hc.1⟩⟩
    rw [hset] at h1
    exact h1
  rw [hval t, hval t',
    binary_ok_symm qF M ((LNFA.mem_nodesAt.1 t.2).trans (LNFA.mem_nodesAt.1 t'.2).symm)]

/-- If a probability law on `Option T` gives the same mass to every `some t`, that mass is
`(1 - mass of none) / |T|`. -/
lemma real_some_mul_card {T : Type*} [Fintype T] (μ : Measure (Option T))
    [IsProbabilityMeasure μ] (h : ∀ t t' : T, μ.real {some t} = μ.real {some t'}) (t : T) :
    μ.real {some t} * Fintype.card T = 1 - μ.real {none} := by
  have hs := sum_measureReal_singleton (μ := μ) (Finset.univ : Finset (Option T))
  rw [Fintype.sum_option, Finset.coe_univ, probReal_univ] at hs
  have hc : ∑ s : T, μ.real {some s} = μ.real {some t} * Fintype.card T := by
    rw [Finset.sum_congr rfl fun s _ => h s t, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_comm]
  linarith

lemma card_Tgt_binary (qF : Fin (n + 1)) :
    Fintype.card ((aut 1 n).Tgt (ind 1) qF) = 2 ^ qF.val := by
  rw [LNFA.card_Tgt, C_eq, cnt_one]

/-- **Conditioned on success, the model attempt is exactly uniform**: for `M ≥ 1`, every
element of `𝒯(qF)` is returned with probability `(1 - Pr[⊥]) / 2 ^ level qF`. -/
theorem binary_sampleLaw_uniform (qF : Fin (n + 1)) {M : ℕ} (hM : 0 < M)
    (t : (aut 1 n).Tgt (ind 1) qF) :
    ((aut 1 n).sampleLaw (ind 1) (hC 1 n) (hC_pos 1 n) (fun h => hC_mono h) qF M).real {some t}
      = (1 - ((aut 1 n).sampleLaw (ind 1) (hC 1 n) (hC_pos 1 n) (fun h => hC_mono h) qF M).real
          {none}) / 2 ^ qF.val := by
  classical
  have hprob : IsProbabilityMeasure
      ((aut 1 n).sampleLaw (ind 1) (hC 1 n) (hC_pos 1 n) (fun h => hC_mono h) qF M) :=
    isProbabilityMeasure_attemptLaw (tree 1 n).coins _ _ hM
  have h := real_some_mul_card _ (binary_sampleLaw_symm qF M) t
  rw [card_Tgt_binary] at h
  rw [eq_div_iff (by positivity)]
  exact_mod_cast h

/-! ### The algorithmic attempt -/

section Transfer

variable {α Q : Type*} [Finite α] [Finite Q] {A : LNFA α Q} {I : Indep α}

open LNFA in
/-- One attempt of the algorithmic sampler returns the canonical word of the target `t` with
probability `(1 / M) · Pr[t ∈ R, no abort]`, computed in the percolation model. -/
theorem algAttemptLaw_real_some_coins {n : ℕ} (hn : ∀ q, A.level q ≤ n) (W : ValidW A) (qF : Q)
    (M : ℕ) (t : A.Tgt I qF) :
    (algAttemptLaw I n W qF M).real {some (canWordOf t)}
      = (1 / M) * (A.canonTree I W.h W.pos W.mono).coins.real
          ({ξ | (A.canonTree I W.h W.pos W.mono).Retained ξ t.1} ∩
            A.okSet I W.h W.pos W.mono qF M) := by
  classical
  have hFT : Fintype (A.Tape n) := Fintype.ofFinite _
  have h1 := attempt_some (A.tapeMeasure W.h W.pos W.mono n) (A.algTermSet I qF)
    (A.algOk I n qF M) (fun ω hω => card_algTermSet_le_of_mem_algOk hω) (canWordOf t)
  have hset : A.algOk I n qF M ∩ {ω | canWordOf t ∈ A.algTermSet I qF ω}
      = {ω | A.coinsOfTape I ω ∈ {ξ | (A.canonTree I W.h W.pos W.mono).Retained ξ t.1} ∩
          A.okSet I W.h W.pos W.mono qF M} := by
    ext ω
    constructor
    · rintro ⟨hok, hmem⟩
      exact ⟨mem_termSet.1 ((canWordOf_mem_algTermSet_iff hn W ω t).1 hmem),
        (mem_algOk_iff hn W qF M ω).1 hok⟩
    · rintro ⟨hret, hok⟩
      exact ⟨(mem_algOk_iff hn W qF M ω).2 hok,
        (canWordOf_mem_algTermSet_iff hn W ω t).2 (mem_termSet.2 hret)⟩
  rw [hset, tape_real_coinsOfTape hn W] at h1
  exact h1

end Transfer

/-- The exact weights of the two-letter automaton, as valid weights. -/
def binW (n : ℕ) : LNFA.ValidW (aut 1 n) where
  h := hC 1 n
  pos := hC_pos 1 n
  mono := fun h => hC_mono h
  init := hC_init 1 n

lemma aut_level_le (q : Fin (n + 1)) : (aut 1 n).level q ≤ n := Nat.lt_succ_iff.1 q.isLt

lemma card_CanWord_binary (qF : Fin (n + 1)) :
    Fintype.card (LNFA.CanWord (aut 1 n) (ind 1) qF) = 2 ^ qF.val := by
  rw [LNFA.card_CanWord, C_eq, cnt_one]

/-- The probability that the algorithmic attempt on the binary tree returns the canonical word
of the target `t`. -/
lemma binary_algAttempt_real_some (qF : Fin (n + 1)) (M : ℕ) (t : (aut 1 n).Tgt (ind 1) qF) :
    (LNFA.algAttemptLaw (ind 1) n (binW n) qF M).real {some (LNFA.canWordOf t)}
      = (1 / M) * (tree 1 n).coins.real ({c | (tree 1 n).Retained c t.1} ∩
          (aut 1 n).okSet (ind 1) (hC 1 n) (hC_pos 1 n) (fun h => hC_mono h) qF M) :=
  algAttemptLaw_real_some_coins aut_level_le (binW n) qF M t

/-- **One attempt of the algorithmic sampler returns every word of `𝒯(qF)` with the same
probability**, for every cap `M`: the attempt `algAttemptLaw` on the two-letter automaton with
the exact weights. -/
theorem binary_algAttempt_symm (qF : Fin (n + 1)) (M : ℕ)
    (u u' : LNFA.CanWord (aut 1 n) (ind 1) qF) :
    (LNFA.algAttemptLaw (ind 1) n (binW n) qF M).real {some u}
      = (LNFA.algAttemptLaw (ind 1) n (binW n) qF M).real {some u'} := by
  obtain ⟨t, rfl⟩ := LNFA.canWordOf_surjective qF u
  obtain ⟨t', rfl⟩ := LNFA.canWordOf_surjective qF u'
  rw [binary_algAttempt_real_some, binary_algAttempt_real_some,
    binary_ok_symm qF M ((LNFA.mem_nodesAt.1 t.2).trans (LNFA.mem_nodesAt.1 t'.2).symm)]

/-- **Conditioned on success, the algorithmic attempt is exactly uniform**: for `M ≥ 1`, every
word of `𝒯(qF)` is returned with probability `(1 - Pr[⊥]) / 2 ^ level qF`, and `𝒯(qF)` has
`2 ^ level qF` words. -/
theorem binary_algAttempt_uniform (qF : Fin (n + 1)) {M : ℕ} (hM : 0 < M)
    (u : LNFA.CanWord (aut 1 n) (ind 1) qF) :
    (LNFA.algAttemptLaw (ind 1) n (binW n) qF M).real {some u}
      = (1 - (LNFA.algAttemptLaw (ind 1) n (binW n) qF M).real {none}) / 2 ^ qF.val := by
  have hprob := LNFA.algAttemptLaw_prob (ind 1) n (binW n) qF hM
  have h := real_some_mul_card _ (binary_algAttempt_symm qF M) u
  rw [card_CanWord_binary] at h
  rw [eq_div_iff (by positivity)]
  exact_mod_cast h

/-! ### The success probability is positive -/

open Classical in
/-- The coin assignment that keeps exactly the root path of `t` (and the root coin). -/
def pathCoins (t : (aut 1 n).Node (ind 1)) : (aut 1 n).Node (ind 1) → Bool :=
  fun a => decide ((tree 1 n).Anc a t ∨ a = (aut 1 n).root (ind 1))

lemma pathCoins_eq_true_iff (t a : (aut 1 n).Node (ind 1)) :
    pathCoins t a = true ↔ (tree 1 n).Anc a t ∨ a = (aut 1 n).root (ind 1) := by
  classical
  unfold pathCoins
  exact decide_eq_true_iff

lemma pathCoins_retained_self (t : (aut 1 n).Node (ind 1)) :
    (tree 1 n).Retained (pathCoins t) t :=
  fun a ha _ => (pathCoins_eq_true_iff t a).2 (Or.inl ha)

lemma anc_of_retained_pathCoins {t y : (aut 1 n).Node (ind 1)}
    (hy : y ≠ (aut 1 n).root (ind 1)) (h : (tree 1 n).Retained (pathCoins t) y) :
    (tree 1 n).Anc y t := by
  have h1 : pathCoins t y = true := h y ((tree 1 n).anc_refl y) hy
  exact ((pathCoins_eq_true_iff t y).1 h1).resolve_right hy

/-- Under `pathCoins t` at most one node of each state is retained. -/
lemma count_nodesAt_pathCoins_le_one (t : (aut 1 n).Node (ind 1)) (q : Fin (n + 1)) :
    (tree 1 n).count ((aut 1 n).nodesAt (ind 1) q) (pathCoins t) ≤ 1 := by
  classical
  unfold WTree.count
  refine Finset.card_le_one.2 fun y hy y' hy' => ?_
  rw [Finset.mem_filter] at hy hy'
  have hs : y.state = q := LNFA.mem_nodesAt.1 hy.1
  have hs' : y'.state = q := LNFA.mem_nodesAt.1 hy'.1
  by_cases hr : y = (aut 1 n).root (ind 1)
  · have h1 : y'.state = (aut 1 n).init := by
      rw [hs', ← hs, hr]
      rfl
    rw [hr, LNFA.Node.eq_root_of_state h1]
  · have hr' : y' ≠ (aut 1 n).root (ind 1) := by
      intro h0
      have h1 : y.state = (aut 1 n).init := by
        rw [hs, ← hs', h0]
        rfl
      exact hr (LNFA.Node.eq_root_of_state h1)
    exact TreeAux.anc_depth_inj (tree 1 n) (anc_of_retained_pathCoins hr hy.2)
      (anc_of_retained_pathCoins hr' hy'.2) (by rw [tree_depth, tree_depth, hs, hs'])

/-- Under `pathCoins t` the run asks at most `|T|` membership queries. -/
lemma queries_pathCoins_le (t : (aut 1 n).Node (ind 1)) :
    (aut 1 n).queries (ind 1) (hC 1 n) (hC_pos 1 n) (fun h => hC_mono h) (pathCoins t)
      ≤ (Fintype.card (aut 1 n).Trans : ℝ) := by
  unfold LNFA.queries
  calc ∑ j : (aut 1 n).Trans,
        (((aut 1 n).canonTree (ind 1) (hC 1 n) (hC_pos 1 n) (fun h => hC_mono h)).count
          ((aut 1 n).nodesAt (ind 1) j.1.1) (pathCoins t) : ℝ)
      ≤ ∑ _j : (aut 1 n).Trans, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
        exact_mod_cast count_nodesAt_pathCoins_le_one t j.1.1
    _ = (Fintype.card (aut 1 n).Trans : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

lemma pathCoins_mem_okSet (t : (aut 1 n).Node (ind 1)) (qF : Fin (n + 1)) {M : ℕ}
    (hM : 0 < M) :
    pathCoins t ∈ (aut 1 n).okSet (ind 1) (hC 1 n) (hC_pos 1 n) (fun h => hC_mono h) qF M := by
  show (tree 1 n).count ((aut 1 n).nodesAt (ind 1) qF) (pathCoins t) ≤ M ∧
      (aut 1 n).queries (ind 1) (hC 1 n) (hC_pos 1 n) (fun h => hC_mono h) (pathCoins t)
        ≤ (Fintype.card (aut 1 n).Trans : ℝ) * M
  refine ⟨(count_nodesAt_pathCoins_le_one t qF).trans hM, (queries_pathCoins_le t).trans ?_⟩
  have h1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h2 : (0 : ℝ) ≤ (Fintype.card (aut 1 n).Trans : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- The coin assignment `pathCoins t` has positive probability. -/
lemma coins_real_singleton_pathCoins_pos (t : (aut 1 n).Node (ind 1)) :
    0 < (tree 1 n).coins.real {pathCoins t} := by
  classical
  have hpi : (tree 1 n).coins = Measure.pi fun x =>
      bernoulliMeasure true false (⟨(tree 1 n).ρ x, (tree 1 n).ρ_mem x⟩ : unitInterval) := rfl
  rw [measureReal_def, hpi, Measure.pi_singleton, ENNReal.toReal_prod]
  refine Finset.prod_pos fun a _ => ?_
  rw [← measureReal_def]
  by_cases hc : pathCoins t a = true
  · rw [hc, bernoulliMeasure_real_apply_of_mem_of_notMem _ (MeasurableSet.singleton _) rfl
      (by simp)]
    exact div_pos ((tree 1 n).w_pos _) ((tree 1 n).w_pos _)
  · have hc' : pathCoins t a = false := by simpa using hc
    have ha : a ≠ (aut 1 n).root (ind 1) := by
      intro h0
      have h1 : pathCoins t a = true := (pathCoins_eq_true_iff t a).2 (Or.inr h0)
      rw [hc'] at h1
      exact Bool.false_ne_true h1
    rw [hc', bernoulliMeasure_real_apply_of_notMem_of_mem _ (MeasurableSet.singleton _)
      (by simp) rfl]
    show 0 < 1 - (tree 1 n).ρ a
    rw [binary_ρ a ha]
    norm_num

/-- **For `M ≥ 1` every node is retained without abort with positive probability.** -/
theorem binary_ok_retained_pos (qF : Fin (n + 1)) {M : ℕ} (hM : 0 < M)
    (t : (aut 1 n).Node (ind 1)) :
    0 < (tree 1 n).coins.real ({c | (tree 1 n).Retained c t} ∩
        (aut 1 n).okSet (ind 1) (hC 1 n) (hC_pos 1 n) (fun h => hC_mono h) qF M) := by
  refine lt_of_lt_of_le (coins_real_singleton_pathCoins_pos t) (measureReal_mono ?_)
  intro c hc
  rw [Set.mem_singleton_iff.1 hc]
  exact ⟨pathCoins_retained_self t, pathCoins_mem_okSet t qF hM⟩

/-- For `M ≥ 1` the algorithmic attempt returns every word of `𝒯(qF)` with positive
probability. -/
theorem binary_algAttempt_some_pos (qF : Fin (n + 1)) {M : ℕ} (hM : 0 < M)
    (u : LNFA.CanWord (aut 1 n) (ind 1) qF) :
    0 < (LNFA.algAttemptLaw (ind 1) n (binW n) qF M).real {some u} := by
  obtain ⟨t, rfl⟩ := LNFA.canWordOf_surjective qF u
  rw [binary_algAttempt_real_some]
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  exact mul_pos (by positivity) (binary_ok_retained_pos qF hM t.1)

/-- **For `M ≥ 1` the attempt succeeds with positive probability.** -/
theorem binary_algAttempt_success_pos (qF : Fin (n + 1)) {M : ℕ} (hM : 0 < M) :
    0 < 1 - (LNFA.algAttemptLaw (ind 1) n (binW n) qF M).real {none} := by
  have hcard : 0 < Fintype.card (LNFA.CanWord (aut 1 n) (ind 1) qF) := by
    rw [card_CanWord_binary]
    positivity
  obtain ⟨u⟩ := Fintype.card_pos_iff.1 hcard
  have h1 := binary_algAttempt_uniform qF hM u
  have h2 := binary_algAttempt_some_pos qF hM u
  rw [h1] at h2
  have h3 : (0 : ℝ) < 2 ^ qF.val := by positivity
  exact (div_pos_iff_of_pos_right h3).1 h2

/-- **Conditioned on success, the output of an attempt is exactly uniform, for every
`M ≥ 1`**: the conditional probability of each of the `2 ^ level qF` words of `𝒯(qF)` given that
the attempt does not return `⊥` is `1 / 2 ^ level qF`. -/
theorem binary_algAttempt_cond_uniform (qF : Fin (n + 1)) {M : ℕ} (hM : 0 < M)
    (u : LNFA.CanWord (aut 1 n) (ind 1) qF) :
    (LNFA.algAttemptLaw (ind 1) n (binW n) qF M).real {some u}
        / (1 - (LNFA.algAttemptLaw (ind 1) n (binW n) qF M).real {none})
      = 1 / 2 ^ qF.val := by
  have hpos := binary_algAttempt_success_pos (n := n) qF hM
  rw [binary_algAttempt_uniform qF hM u]
  field_simp

/-- The same statement with the conditional measure of Mathlib: under the output law
conditioned on `{⊥}ᶜ`, every word of `𝒯(qF)` has probability `1 / 2 ^ level qF`. -/
theorem binary_algAttempt_cond_uniform' (qF : Fin (n + 1)) {M : ℕ} (hM : 0 < M)
    (u : LNFA.CanWord (aut 1 n) (ind 1) qF) :
    ((LNFA.algAttemptLaw (ind 1) n (binW n) qF M)[|({none} : Set (Option _))ᶜ]).real {some u}
      = 1 / 2 ^ qF.val := by
  have hprob := LNFA.algAttemptLaw_prob (ind 1) n (binW n) qF hM
  have hcompl : (LNFA.algAttemptLaw (ind 1) n (binW n) qF M).real ({none} : Set (Option _))ᶜ
      = 1 - (LNFA.algAttemptLaw (ind 1) n (binW n) qF M).real {none} :=
    probReal_compl_eq_one_sub MeasurableSet.of_discrete
  have hinter : (({none} : Set (Option (LNFA.CanWord (aut 1 n) (ind 1) qF)))ᶜ ∩ {some u})
      = {some u} := by
    ext y
    constructor
    · exact fun hy => hy.2
    · intro hy
      refine ⟨?_, hy⟩
      rw [Set.mem_singleton_iff.1 hy]
      exact fun h => Option.some_ne_none u h
  rw [measureReal_def, ProbabilityTheory.cond_apply MeasurableSet.of_discrete, hinter,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, hcompl,
    ← binary_algAttempt_cond_uniform qF hM u]
  ring

/-- **A small cap only lowers the success probability.**  The success probability of an attempt
with the cap `M ≥ 1` is `(1 - a) / M`, where `a = Pr[abort | x ∈ R]` is the conditional abort
probability, the same for every node `x` of state `qF`; the output conditioned on success is
uniform whatever `M` (`binary_algAttempt_cond_uniform`). -/
theorem binary_algAttempt_success_eq (qF : Fin (n + 1)) {M : ℕ} (hM : 0 < M)
    (x : (aut 1 n).Node (ind 1)) (hx : x ∈ (aut 1 n).nodesAt (ind 1) qF) :
    1 - (LNFA.algAttemptLaw (ind 1) n (binW n) qF M).real {none}
      = (1 - (tree 1 n).coins.real ({c | (tree 1 n).Retained c x} \
            (aut 1 n).okSet (ind 1) (hC 1 n) (hC_pos 1 n) (fun h => hC_mono h) qF M)
          / (tree 1 n).coins.real {c | (tree 1 n).Retained c x}) / M := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have h2 : (0 : ℝ) < 2 ^ qF.val := by positivity
  have hu := binary_algAttempt_uniform qF hM (LNFA.canWordOf ⟨x, hx⟩)
  rw [binary_algAttempt_real_some] at hu
  have hret : (tree 1 n).coins.real {c | (tree 1 n).Retained c x} = 1 / 2 ^ qF.val := by
    rw [(tree 1 n).coins_retained, tree_w_root, binary_w, LNFA.mem_nodesAt.1 hx]
  have hsplit : (tree 1 n).coins.real ({c | (tree 1 n).Retained c x} ∩
        (aut 1 n).okSet (ind 1) (hC 1 n) (hC_pos 1 n) (fun h => hC_mono h) qF M)
      + (tree 1 n).coins.real ({c | (tree 1 n).Retained c x} \
        (aut 1 n).okSet (ind 1) (hC 1 n) (hC_pos 1 n) (fun h => hC_mono h) qF M)
      = 1 / 2 ^ qF.val := by
    rw [measureReal_inter_add_sdiff (Set.toFinite _).measurableSet, hret]
  rw [hret]
  have hu' : 1 - (LNFA.algAttemptLaw (ind 1) n (binW n) qF M).real {none}
      = 2 ^ qF.val * (1 / M * (tree 1 n).coins.real ({c | (tree 1 n).Retained c x} ∩
        (aut 1 n).okSet (ind 1) (hC 1 n) (hC_pos 1 n) (fun h => hC_mono h) qF M)) := by
    rw [hu]
    field_simp
  rw [hu']
  have hinter : (tree 1 n).coins.real ({c | (tree 1 n).Retained c x} ∩
        (aut 1 n).okSet (ind 1) (hC 1 n) (hC_pos 1 n) (fun h => hC_mono h) qF M)
      = 1 / 2 ^ qF.val - (tree 1 n).coins.real ({c | (tree 1 n).Retained c x} \
        (aut 1 n).okSet (ind 1) (hC 1 n) (hC_pos 1 n) (fun h => hC_mono h) qF M) := by
    linarith
  rw [hinter]
  field_simp

/-- The success probability of an attempt with the cap `M ≥ 1` is at most `1 / M`, its value
without the two truncation tests. -/
theorem binary_algAttempt_success_le (qF : Fin (n + 1)) {M : ℕ} (hM : 0 < M) :
    1 - (LNFA.algAttemptLaw (ind 1) n (binW n) qF M).real {none} ≤ 1 / M := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hx : (pnode (ω := 1) (List.replicate qF.val true)
      (by rw [List.length_replicate]; exact Nat.lt_succ_iff.1 qF.isLt))
        ∈ (aut 1 n).nodesAt (ind 1) qF :=
    LNFA.mem_nodesAt.2 (Fin.ext (by rw [pnode_state_val, List.length_replicate]))
  rw [binary_algAttempt_success_eq qF hM _ hx]
  refine div_le_div_of_nonneg_right ?_ hMpos.le
  have h0 : 0 ≤ (tree 1 n).coins.real ({c | (tree 1 n).Retained c (pnode (ω := 1)
        (List.replicate qF.val true)
        (by rw [List.length_replicate]; exact Nat.lt_succ_iff.1 qF.isLt))} \
        (aut 1 n).okSet (ind 1) (hC 1 n) (hC_pos 1 n) (fun h => hC_mono h) qF M)
      / (tree 1 n).coins.real {c | (tree 1 n).Retained c (pnode (ω := 1)
        (List.replicate qF.val true)
        (by rw [List.length_replicate]; exact Nat.lt_succ_iff.1 qF.isLt))} :=
    div_nonneg measureReal_nonneg measureReal_nonneg
  linarith

/-! ### Algorithm 2 as written -/

/-- **Algorithm 2 as written returns every word of `𝒯(qF)` with the same probability**, on the
two-letter automaton with the exact weights, for every cap `M`: the literal attempt
`LNFA.litAttemptLaw` (fresh coins, abort before query `|T|·M + 1`, size test, uniform index
into the insertion order). -/
theorem binary_litAttempt_symm (qF : Fin (n + 1)) (M : ℕ)
    {pairs : List ((aut 1 n).Trans × WordsLE (Sig 1) n)} (hp : (aut 1 n).LevelOrdered pairs)
    (u u' : LNFA.CanWord (aut 1 n) (ind 1) qF) :
    (LNFA.litAttemptLaw (ind 1) (binW n) qF M pairs).real {some u.word}
      = (LNFA.litAttemptLaw (ind 1) (binW n) qF M pairs).real {some u'.word} := by
  rw [LNFA.litAttemptLaw_real_some aut_level_le (binW n) qF M hp,
    LNFA.litAttemptLaw_real_some aut_level_le (binW n) qF M hp]
  exact binary_algAttempt_symm qF M u u'

/-- **Conditioned on success, the output of Algorithm 2 as written is exactly uniform, for every
`M ≥ 1`**: each of the `2 ^ level qF` words of `𝒯(qF)` has conditional probability
`1 / 2 ^ level qF` given that the attempt does not return `⊥`, and the attempt succeeds with
positive probability. -/
theorem binary_litAttempt_cond_uniform (qF : Fin (n + 1)) {M : ℕ} (hM : 0 < M)
    {pairs : List ((aut 1 n).Trans × WordsLE (Sig 1) n)} (hp : (aut 1 n).LevelOrdered pairs)
    (u : LNFA.CanWord (aut 1 n) (ind 1) qF) :
    0 < 1 - (LNFA.litAttemptLaw (ind 1) (binW n) qF M pairs).real {none} ∧
      (LNFA.litAttemptLaw (ind 1) (binW n) qF M pairs).real {some u.word}
          / (1 - (LNFA.litAttemptLaw (ind 1) (binW n) qF M pairs).real {none})
        = 1 / 2 ^ qF.val := by
  rw [LNFA.litAttemptLaw_real_some aut_level_le (binW n) qF M hp,
    LNFA.litAttemptLaw_real_none aut_level_le (binW n) qF M hp]
  exact ⟨binary_algAttempt_success_pos qF hM, binary_algAttempt_cond_uniform qF hM u⟩

end Symmetry

end BinarySymmetry

end CountingToSampling

/-! ## Axiom audit -/

section AxiomAudit

open CountingToSampling CountingToSampling.BinarySymmetry

#print axioms IsAut.map_coins
#print axioms IsAut.coins_real_retained_inter
#print axioms xorPerm_isAut
#print axioms exists_xorPerm
#print axioms okSet_comp
#print axioms binary_retained_inter_symm
#print axioms binary_abort_symm
#print axioms binary_size_abort_symm
#print axioms binary_query_abort_symm
#print axioms binary_abort_cond_symm
#print axioms binary_sampleLaw_symm
#print axioms binary_sampleLaw_uniform
#print axioms algAttemptLaw_real_some_coins
#print axioms binary_algAttempt_symm
#print axioms binary_algAttempt_uniform
#print axioms binary_ok_retained_pos
#print axioms binary_algAttempt_success_pos
#print axioms binary_algAttempt_cond_uniform
#print axioms binary_algAttempt_cond_uniform'
#print axioms binary_algAttempt_success_eq
#print axioms binary_algAttempt_success_le
#print axioms binary_litAttempt_symm
#print axioms binary_litAttempt_cond_uniform

end AxiomAudit
