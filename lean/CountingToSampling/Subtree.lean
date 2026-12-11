import CountingToSampling.Percolation

/-!
# Subtree counts and their moment series

Exact identities for percolation on a weighted rooted tree, used by the sharp moment bound
(Theorem 5.11 of the proof notes) and by the binary-tree lower bound (Proposition 7.2).

* `DepOn F A`: the function `F` of the coins reads only the coins of the nodes in `A`.
  `WTree.integral_mul_of_depOn`: functions of disjoint sets of coins are uncorrelated
  (independence of the coins); `integral_prod_of_depOn` for finite families.
* `WTree.ms W Y`: the moment series `∑ₖ E[W Yᵏ] sᵏ / k!` of a random variable `Y` with a
  weight `W` (an indicator in the applications).  `ms_mul`, `ms_sum`: the moment series of a
  sum of independent variables is the product of the moment series.  `ms_coin`,
  `ms_weight_coin`: the effect of one coin.
* `WTree.sub S a ω`: the number `X_a` of nodes `x ∈ S` below `a` such that every coin strictly
  below `a` on the path to `x` is `true`.  `count_eq_sub_root`: `X_root` is the number of
  retained nodes.  `sub_rec`: `X_a = 1[a ∈ S] + ∑_{c child of a} ξ_c X_c` (equation (5.3)).
* `WTree.Φ S a`, the moment series of `X_a`, and `Φ_rec`:
  `Φ_a = (eˢ if a ∈ S) · ∏_{c child of a} (1 - ρ_c + ρ_c Φ_c)`.
* `WTree.Ψ S a τ`, the moment series of `X_a` on the event that the coins of the path from `a`
  (excluded) down to `τ` are `true`, and `Ψ_rec`: for the child `c₀` of `a` towards `τ`,
  `Ψ_a = (eˢ if a ∈ S) · ∏_{c ≠ c₀} (1 - ρ_c + ρ_c Φ_c) · ρ_{c₀} Ψ_{c₀}`.
  `integral_retained_count_pow`: `E[Xᵏ ; τ retained] = k! [sᵏ] Ψ_root`.
-/

open MeasureTheory ProbabilityTheory PowerSeries
open scoped BigOperators unitInterval

noncomputable section

namespace CountingToSampling

variable {N : Type*}

/-! ## Functions of some of the coins -/

/-- `F` reads only the coins of the nodes in `A`. -/
def DepOn {β : Type*} (F : (N → Bool) → β) (A : Finset N) : Prop :=
  ∀ ω ω' : N → Bool, (∀ i ∈ A, ω i = ω' i) → F ω = F ω'

namespace DepOn

variable {β γ δ : Type*}

lemma mono {F : (N → Bool) → β} {A B : Finset N} (h : DepOn F A) (hAB : A ⊆ B) : DepOn F B :=
  fun ω ω' hω => h ω ω' fun i hi => hω i (hAB hi)

lemma const (b : β) (A : Finset N) : DepOn (fun _ : N → Bool => b) A := fun _ _ _ => rfl

lemma comp₂ {F : (N → Bool) → β} {G : (N → Bool) → γ} {A : Finset N} (hF : DepOn F A)
    (hG : DepOn G A) (φ : β → γ → δ) : DepOn (fun ω => φ (F ω) (G ω)) A :=
  fun ω ω' hω => by
    show φ (F ω) (G ω) = φ (F ω') (G ω')
    rw [hF ω ω' hω, hG ω ω' hω]

lemma comp {F : (N → Bool) → β} {A : Finset N} (hF : DepOn F A) (φ : β → γ) :
    DepOn (fun ω => φ (F ω)) A :=
  fun ω ω' hω => by
    show φ (F ω) = φ (F ω')
    rw [hF ω ω' hω]

lemma coin (c : N) {A : Finset N} (hc : c ∈ A) : DepOn (fun ω : N → Bool => ω c) A :=
  fun _ _ hω => hω c hc

lemma finset_prod {ι : Type*} (s : Finset ι) (F : ι → (N → Bool) → ℝ) (Blk : ι → Finset N)
    {A : Finset N} (hF : ∀ i ∈ s, DepOn (F i) (Blk i)) (hA : ∀ i ∈ s, Blk i ⊆ A) :
    DepOn (fun ω => ∏ i ∈ s, F i ω) A :=
  fun ω ω' hω => Finset.prod_congr rfl fun i hi => hF i hi ω ω' fun j hj => hω j (hA i hi hj)

lemma finset_sum {ι : Type*} (s : Finset ι) (F : ι → (N → Bool) → ℝ) (Blk : ι → Finset N)
    {A : Finset N} (hF : ∀ i ∈ s, DepOn (F i) (Blk i)) (hA : ∀ i ∈ s, Blk i ⊆ A) :
    DepOn (fun ω => ∑ i ∈ s, F i ω) A :=
  fun ω ω' hω => Finset.sum_congr rfl fun i hi => hF i hi ω ω' fun j hj => hω j (hA i hi hj)

end DepOn

namespace WTree

section Indep

variable (T : WTree N) [Fintype N]

/-- **Independence of the coins.**  Functions of disjoint sets of coins are uncorrelated. -/
theorem integral_mul_of_depOn {F G : (N → Bool) → ℝ} {A B : Finset N} (hAB : Disjoint A B)
    (hF : DepOn F A) (hG : DepOn G B) :
    ∫ ω, F ω * G ω ∂T.coins = (∫ ω, F ω ∂T.coins) * ∫ ω, G ω ∂T.coins := by
  classical
  have hind : iIndepFun (fun (i : N) (ω : N → Bool) => ω i) T.coins := by
    unfold coins
    exact iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hAB' := hind.indepFun_finset A B hAB (fun i => measurable_pi_apply i)
  -- write `F` and `G` as functions of the restricted coins
  let ext : (S : Finset N) → (S → Bool) → N → Bool :=
    fun S x i => if h : i ∈ S then x ⟨i, h⟩ else false
  have hext : ∀ (S : Finset N) (ω : N → Bool), ∀ i ∈ S, ω i = ext S (fun j : S => ω j) i := by
    intro S ω i hi
    simp only [ext, hi, dite_true]
  have hF' : F = (fun x : A → Bool => F (ext A x)) ∘ (fun ω (i : A) => ω i) := by
    funext ω
    exact hF _ _ (hext A ω)
  have hG' : G = (fun x : B → Bool => G (ext B x)) ∘ (fun ω (i : B) => ω i) := by
    funext ω
    exact hG _ _ (hext B ω)
  have hFG : IndepFun F G T.coins := by
    rw [hF', hG']
    exact hAB'.comp Measurable.of_discrete Measurable.of_discrete
  have h := hFG.integral_mul_eq_mul_integral
    (Measurable.of_discrete.aestronglyMeasurable) (Measurable.of_discrete.aestronglyMeasurable)
  simpa using h

/-- Independence for a finite family of functions of pairwise disjoint sets of coins. -/
theorem integral_prod_of_depOn {ι : Type*} (s : Finset ι) (F : ι → (N → Bool) → ℝ)
    (Blk : ι → Finset N) (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (Blk i) (Blk j))
    (hF : ∀ i ∈ s, DepOn (F i) (Blk i)) :
    ∫ ω, ∏ i ∈ s, F i ω ∂T.coins = ∏ i ∈ s, ∫ ω, F i ω ∂T.coins := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hF' : ∀ i ∈ s, DepOn (F i) (Blk i) := fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have hdisj' : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (Blk i) (Blk j) := fun i hi j hj hij =>
      hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have hrest : DepOn (fun ω => ∏ i ∈ s, F i ω) (s.biUnion Blk) :=
      DepOn.finset_prod s F Blk hF' fun i hi => Finset.subset_biUnion_of_mem Blk hi
    have hd : Disjoint (Blk a) (s.biUnion Blk) := by
      rw [Finset.disjoint_biUnion_right]
      intro i hi
      exact hdisj a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
        (fun h => ha (h ▸ hi))
    simp_rw [Finset.prod_insert ha]
    rw [T.integral_mul_of_depOn hd (hF a (Finset.mem_insert_self a s)) hrest, ih hdisj' hF']

/-- The coin of `c` is `true` with probability `ρ c`. -/
lemma integral_coin (c : N) :
    ∫ ω, (if ω c = true then (1 : ℝ) else 0) ∂T.coins = T.ρ c := by
  classical
  have h := T.coins_allTrue {c}
  rw [Finset.prod_singleton] at h
  have hset : {ω : N → Bool | ∀ y ∈ ({c} : Finset N), ω y = true} = {ω | ω c = true} := by
    ext ω
    simp
  rw [hset] at h
  rw [← h, ← integral_indicator_one MeasurableSet.of_discrete]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  by_cases hω : ω c = true
  · simp [Set.indicator, hω]
  · simp [Set.indicator, hω]

/-- A coin outside the set of coins read by `H` factors out. -/
lemma integral_coin_mul {H : (N → Bool) → ℝ} {B : Finset N} (hH : DepOn H B) {c : N}
    (hc : c ∉ B) :
    ∫ ω, (if ω c = true then (1 : ℝ) else 0) * H ω ∂T.coins = T.ρ c * ∫ ω, H ω ∂T.coins := by
  classical
  have hcoin : DepOn (fun ω : N → Bool => if ω c = true then (1 : ℝ) else 0) {c} :=
    (DepOn.coin c (Finset.mem_singleton_self c)).comp fun b => if b = true then (1 : ℝ) else 0
  rw [T.integral_mul_of_depOn (Finset.disjoint_singleton_left.2 hc) hcoin hH, T.integral_coin]

end Indep

/-! ## Moment series -/

section MomentSeries

variable (T : WTree N) [Fintype N]

/-- The moment series `∑ₖ E[W Yᵏ] sᵏ / k!` of `Y` with the weight `W`. -/
def ms (W Y : (N → Bool) → ℝ) : ℝ⟦X⟧ :=
  PowerSeries.mk fun k => (∫ ω, W ω * Y ω ^ k ∂T.coins) / (k.factorial : ℝ)

lemma coeff_ms (W Y : (N → Bool) → ℝ) (k : ℕ) :
    coeff k (T.ms W Y) = (∫ ω, W ω * Y ω ^ k ∂T.coins) / (k.factorial : ℝ) := by
  rw [ms, coeff_mk]

lemma coeff_ms_nonneg {W Y : (N → Bool) → ℝ} (hW : ∀ ω, 0 ≤ W ω) (hY : ∀ ω, 0 ≤ Y ω) (k : ℕ) :
    0 ≤ coeff k (T.ms W Y) := by
  rw [coeff_ms]
  exact div_nonneg (integral_nonneg fun ω => mul_nonneg (hW ω) (pow_nonneg (hY ω) k))
    (Nat.cast_nonneg _)

lemma ms_congr {W W' Y Y' : (N → Bool) → ℝ} (h : ∀ ω k, W ω * Y ω ^ k = W' ω * Y' ω ^ k) :
    T.ms W Y = T.ms W' Y' := by
  ext k
  rw [coeff_ms, coeff_ms]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun ω => h ω k)

/-- The moment series of the constant `1` is the exponential series. -/
lemma ms_one_one : T.ms (fun _ => 1) (fun _ => 1) = exp ℝ := by
  ext k
  rw [coeff_ms, coeff_exp]
  simp

/-- The moment series of the constant `0` is `1`. -/
lemma ms_one_zero : T.ms (fun _ => 1) (fun _ => 0) = 1 := by
  ext k
  rw [coeff_ms, coeff_one]
  cases k with
  | zero => simp
  | succ k => simp

/-- **Product rule.**  The moment series of a sum of two functions of disjoint sets of coins,
with a product weight, is the product of the moment series. -/
theorem ms_mul {W₁ W₂ Y₁ Y₂ : (N → Bool) → ℝ} {A B : Finset N} (hAB : Disjoint A B)
    (hW₁ : DepOn W₁ A) (hY₁ : DepOn Y₁ A) (hW₂ : DepOn W₂ B) (hY₂ : DepOn Y₂ B) :
    T.ms (fun ω => W₁ ω * W₂ ω) (fun ω => Y₁ ω + Y₂ ω) = T.ms W₁ Y₁ * T.ms W₂ Y₂ := by
  ext k
  rw [coeff_mul, coeff_ms]
  have hexp : ∀ ω : N → Bool, W₁ ω * W₂ ω * (Y₁ ω + Y₂ ω) ^ k
      = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          (k.choose p.1 : ℝ) * ((W₁ ω * Y₁ ω ^ p.1) * (W₂ ω * Y₂ ω ^ p.2)) := by
    intro ω
    rw [(Commute.all (Y₁ ω) (Y₂ ω)).add_pow' k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [nsmul_eq_mul]
    ring
  simp_rw [hexp]
  rw [integral_finsetSum _ (fun p _ => Integrable.of_finite), Finset.sum_div]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpk : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  rw [integral_const_mul,
    T.integral_mul_of_depOn hAB
      (hW₁.comp₂ hY₁ fun w y => w * y ^ p.1) (hW₂.comp₂ hY₂ fun w y => w * y ^ p.2),
    coeff_ms, coeff_ms]
  have hch : (k.choose p.1 : ℝ) * (p.1.factorial : ℝ) * (p.2.factorial : ℝ) = (k.factorial : ℝ) := by
    rw [← hpk]
    have h := Nat.add_choose_mul_factorial_mul_factorial p.1 p.2
    rw [← Nat.choose_symm_add] at h
    exact_mod_cast h
  have hc : (k.choose p.1 : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
  have h1 : (p.1.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h2 : (p.2.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [← hch]
  field_simp

/-- **Product rule for a finite family** of functions of pairwise disjoint sets of coins. -/
theorem ms_sum {ι : Type*} (s : Finset ι) (W Y : ι → (N → Bool) → ℝ) (Blk : ι → Finset N)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (Blk i) (Blk j))
    (hW : ∀ i ∈ s, DepOn (W i) (Blk i)) (hY : ∀ i ∈ s, DepOn (Y i) (Blk i)) :
    T.ms (fun ω => ∏ i ∈ s, W i ω) (fun ω => ∑ i ∈ s, Y i ω) = ∏ i ∈ s, T.ms (W i) (Y i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact T.ms_one_zero
  | insert a s ha ih =>
    have hW' : ∀ i ∈ s, DepOn (W i) (Blk i) := fun i hi => hW i (Finset.mem_insert_of_mem hi)
    have hY' : ∀ i ∈ s, DepOn (Y i) (Blk i) := fun i hi => hY i (Finset.mem_insert_of_mem hi)
    have hdisj' : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (Blk i) (Blk j) := fun i hi j hj hij =>
      hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have hd : Disjoint (Blk a) (s.biUnion Blk) := by
      rw [Finset.disjoint_biUnion_right]
      intro i hi
      exact hdisj a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
        (fun h => ha (h ▸ hi))
    simp_rw [Finset.prod_insert ha, Finset.sum_insert ha]
    rw [T.ms_mul hd (hW a (Finset.mem_insert_self a s)) (hY a (Finset.mem_insert_self a s))
      (DepOn.finset_prod s W Blk hW' fun i hi => Finset.subset_biUnion_of_mem Blk hi)
      (DepOn.finset_sum s Y Blk hY' fun i hi => Finset.subset_biUnion_of_mem Blk hi),
      ih hdisj' hW' hY']

/-- **One coin.**  If `Y` does not read the coin of `c`, the moment series of `ξ_c Y` is
`1 - ρ_c + ρ_c · (moment series of Y)`. -/
theorem ms_coin {Y : (N → Bool) → ℝ} {B : Finset N} (hY : DepOn Y B) {c : N} (hc : c ∉ B) :
    T.ms (fun _ => 1) (fun ω => if ω c = true then Y ω else 0)
      = C (1 - T.ρ c) + C (T.ρ c) * T.ms (fun _ => 1) Y := by
  ext k
  rw [map_add, coeff_C_mul, coeff_ms, coeff_ms]
  cases k with
  | zero =>
    rw [coeff_zero_C]
    simp
  | succ k =>
    have hC : coeff (k + 1) (C (1 - T.ρ c) : ℝ⟦X⟧) = 0 := by
      rw [coeff_C]
      simp
    have hpt : ∀ ω : N → Bool, (1 : ℝ) * (if ω c = true then Y ω else 0) ^ (k + 1)
        = (if ω c = true then (1 : ℝ) else 0) * (1 * Y ω ^ (k + 1)) := by
      intro ω
      by_cases hω : ω c = true
      · simp [hω]
      · simp [hω]
    simp_rw [hpt]
    rw [hC, zero_add, T.integral_coin_mul (hY.comp fun y => 1 * y ^ (k + 1)) hc]
    ring

/-- **One coin in the weight.**  If `W` and `Y` do not read the coin of `c`, the coin factors
out of the moment series as `ρ_c`. -/
theorem ms_weight_coin {W Y : (N → Bool) → ℝ} {B : Finset N} (hW : DepOn W B) (hY : DepOn Y B)
    {c : N} (hc : c ∉ B) :
    T.ms (fun ω => (if ω c = true then (1 : ℝ) else 0) * W ω) Y = C (T.ρ c) * T.ms W Y := by
  ext k
  rw [coeff_C_mul, coeff_ms, coeff_ms]
  simp_rw [mul_assoc]
  rw [T.integral_coin_mul (hW.comp₂ hY fun w y => w * y ^ k) hc]
  ring

end MomentSeries

/-! ## Ancestors, children, subtrees -/

section Tree

open Classical

variable (T : WTree N)

lemma anc_trans {a b c : N} (h₁ : T.Anc a b) (h₂ : T.Anc b c) : T.Anc a c := by
  obtain ⟨j, rfl⟩ := h₂
  obtain ⟨i, rfl⟩ := h₁
  exact ⟨i + j, Function.iterate_add_apply _ i j c⟩

/-- Two ancestors of a node are comparable. -/
lemma anc_total {a b x : N} (ha : T.Anc a x) (hb : T.Anc b x) : T.Anc a b ∨ T.Anc b a := by
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  rcases le_total i j with h | h
  · right
    exact ⟨j - i, by rw [← Function.iterate_add_apply, Nat.sub_add_cancel h]⟩
  · left
    exact ⟨i - j, by rw [← Function.iterate_add_apply, Nat.sub_add_cancel h]⟩

lemma anc_eq_of_depth_eq {a x : N} (h : T.Anc a x) (hd : T.depth a = T.depth x) : a = x := by
  rcases T.anc_iff.1 h with h | h
  · exact h
  · by_cases hx : x = T.root
    · rw [hx, T.par_root] at h
      rw [hx]
      exact T.anc_root_iff.1 h
    · have h1 := T.anc_depth_le h
      have h2 := T.depth_par_lt hx
      omega

lemma anc_antisymm {a b : N} (h₁ : T.Anc a b) (h₂ : T.Anc b a) : a = b :=
  T.anc_eq_of_depth_eq h₁ (le_antisymm (T.anc_depth_le h₁) (T.anc_depth_le h₂))

variable [Fintype N]

/-- The children of a node. -/
def children (a : N) : Finset N := Finset.univ.filter fun c => T.par c = a ∧ c ≠ T.root

lemma mem_children {a c : N} : c ∈ T.children a ↔ T.par c = a ∧ c ≠ T.root := by
  simp [children]

lemma anc_of_mem_children {a c : N} (hc : c ∈ T.children a) : T.Anc a c := by
  rw [← (T.mem_children.1 hc).1]
  exact T.anc_par_left (T.anc_refl c)

lemma depth_of_mem_children {a c : N} (hc : c ∈ T.children a) :
    T.depth c = T.depth a + 1 := by
  obtain ⟨h1, h2⟩ := T.mem_children.1 hc
  rw [← h1]
  exact T.depth_par c h2

lemma ne_of_mem_children {a c : N} (hc : c ∈ T.children a) : c ≠ a := fun h => by
  have := T.depth_of_mem_children hc
  rw [h] at this
  omega

lemma not_anc_child {a c : N} (hc : c ∈ T.children a) : ¬ T.Anc c a := fun h => by
  have h1 := T.depth_of_mem_children hc
  have h2 := T.anc_depth_le h
  omega

/-- A node below two children of `a` determines the child. -/
lemma children_unique {a c c' x : N} (hc : c ∈ T.children a) (hc' : c' ∈ T.children a)
    (hx : T.Anc c x) (hx' : T.Anc c' x) : c = c' := by
  have hd : T.depth c = T.depth c' := by
    rw [T.depth_of_mem_children hc, T.depth_of_mem_children hc']
  rcases T.anc_total hx hx' with h | h
  · exact T.anc_eq_of_depth_eq h hd
  · exact (T.anc_eq_of_depth_eq h hd.symm).symm

/-- A node strictly below `a` is below a child of `a`. -/
lemma exists_child {a : N} : ∀ {x : N}, T.Anc a x → x ≠ a → ∃ c ∈ T.children a, T.Anc c x := by
  intro x
  refine T.tree_induction
    (P := fun x => T.Anc a x → x ≠ a → ∃ c ∈ T.children a, T.Anc c x) ?_ ?_ x
  · intro h hne
    exact absurd (T.anc_root_iff.1 h).symm hne
  · intro x hx ih h hne
    rcases T.anc_iff.1 h with h' | h'
    · exact absurd h'.symm hne
    · by_cases hp : T.par x = a
      · exact ⟨x, T.mem_children.2 ⟨hp, hx⟩, T.anc_refl x⟩
      · obtain ⟨c, hc, hcx⟩ := ih h' hp
        exact ⟨c, hc, T.anc_par hcx⟩

/-- Induction from the children to the parent. -/
theorem children_induction {P : N → Prop} (h : ∀ a, (∀ c ∈ T.children a, P c) → P a) (a : N) :
    P a := by
  have key : ∀ n a, Finset.univ.sup T.depth ≤ T.depth a + n → P a := by
    intro n
    induction n with
    | zero =>
      intro a ha
      refine h a fun c hc => ?_
      have h1 := T.depth_of_mem_children hc
      have h2 : T.depth c ≤ Finset.univ.sup T.depth := Finset.le_sup (Finset.mem_univ c)
      omega
    | succ n ih =>
      intro a ha
      refine h a fun c hc => ih c ?_
      have h1 := T.depth_of_mem_children hc
      omega
  exact key (Finset.univ.sup T.depth) a (Nat.le_add_left _ _)

/-- The nodes weakly below `a`. -/
def below (a : N) : Finset N := Finset.univ.filter fun x => T.Anc a x

/-- The nodes strictly below `a`. -/
def sbelow (a : N) : Finset N := (T.below a).erase a

lemma mem_below {a x : N} : x ∈ T.below a ↔ T.Anc a x := by
  simp [below]

lemma mem_sbelow {a x : N} : x ∈ T.sbelow a ↔ x ≠ a ∧ T.Anc a x := by
  simp [sbelow, mem_below]

lemma sbelow_subset_below (a : N) : T.sbelow a ⊆ T.below a := Finset.erase_subset _ _

lemma self_mem_below (a : N) : a ∈ T.below a := T.mem_below.2 (T.anc_refl a)

lemma self_not_mem_sbelow (a : N) : a ∉ T.sbelow a := fun h => (T.mem_sbelow.1 h).1 rfl

lemma disjoint_below {a c c' : N} (hc : c ∈ T.children a) (hc' : c' ∈ T.children a)
    (hne : c ≠ c') : Disjoint (T.below c) (T.below c') := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  exact hne (T.children_unique hc hc' (T.mem_below.1 hx) (T.mem_below.1 hx'))

/-! ## The subtree count `X_a` -/

/-- `x` is below `a` and every coin on the path from `a` (excluded) to `x` (included) is
`true`. -/
def Kept (ω : N → Bool) (a x : N) : Prop :=
  T.Anc a x ∧ ∀ y, T.Anc a y → T.Anc y x → y ≠ a → ω y = true

omit [Fintype N] in
lemma kept_self (ω : N → Bool) (a : N) : T.Kept ω a a :=
  ⟨T.anc_refl a, fun _ h1 h2 hne => absurd (T.anc_antisymm h2 h1) hne⟩

omit [Fintype N] in
lemma kept_root_iff (ω : N → Bool) (x : N) : T.Kept ω T.root x ↔ T.Retained ω x := by
  unfold Kept Retained
  constructor
  · rintro ⟨_, h⟩ y hy hne
    exact h y (T.anc_root y) hy hne
  · intro h
    exact ⟨T.anc_root x, fun y _ hy hne => h y hy hne⟩

omit [Fintype N] in
lemma kept_allTrue (a x : N) : T.Kept (fun _ => true) a x ↔ T.Anc a x :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ _ _ _ => rfl⟩⟩

lemma kept_child_iff {a c : N} (hc : c ∈ T.children a) (ω : N → Bool) {x : N}
    (hx : T.Anc c x) : T.Kept ω a x ↔ ω c = true ∧ T.Kept ω c x := by
  have hac := T.anc_of_mem_children hc
  constructor
  · rintro ⟨_, h⟩
    refine ⟨h c hac hx (T.ne_of_mem_children hc), hx, fun y hcy hyx hne => ?_⟩
    refine h y (T.anc_trans hac hcy) hyx fun hya => ?_
    rw [hya] at hcy
    exact T.not_anc_child hc hcy
  · rintro ⟨hωc, _, h⟩
    refine ⟨T.anc_trans hac hx, fun y hay hyx hne => ?_⟩
    rcases T.anc_total hx hyx with hcy | hyc
    · by_cases hyc' : y = c
      · rw [hyc']
        exact hωc
      · exact h y hcy hyx hyc'
    · rcases T.anc_iff.1 hyc with hyc' | hyp
      · rw [hyc']
        exact hωc
      · rw [(T.mem_children.1 hc).1] at hyp
        exact absurd (T.anc_antisymm hyp hay) hne

/-- `X_a`: the number of nodes of `S` below `a` that are kept below `a`. -/
def sub (S : Finset N) (a : N) (ω : N → Bool) : ℕ := (S.filter fun x => T.Kept ω a x).card

omit [Fintype N] in
lemma sub_eq_sum (S : Finset N) (a : N) (ω : N → Bool) :
    (T.sub S a ω : ℝ) = ∑ x ∈ S, if T.Kept ω a x then (1 : ℝ) else 0 := by
  unfold sub
  rw [Finset.sum_boole]

omit [Fintype N] in
/-- `X_root` is the number of retained nodes of `S`. -/
lemma count_eq_sub_root (S : Finset N) (ω : N → Bool) : T.count S ω = T.sub S T.root ω := by
  unfold count sub
  congr 1
  exact Finset.filter_congr fun x _ => (T.kept_root_iff ω x).symm

omit [Fintype N] in
/-- With all coins `true`, `X_a` is the number of nodes of `S` below `a`. -/
lemma sub_allTrue (S : Finset N) (a : N) : T.sub S a (fun _ => true) = T.desc S a := by
  unfold sub desc
  congr 1
  exact Finset.filter_congr fun x _ => T.kept_allTrue a x

/-- **The recursion for `X_a`** (equation (5.3)): `X_a = 1[a ∈ S] + ∑_{c child of a} ξ_c X_c`. -/
theorem sub_rec (S : Finset N) (a : N) (ω : N → Bool) :
    (T.sub S a ω : ℝ) = (if a ∈ S then (1 : ℝ) else 0)
      + ∑ c ∈ T.children a, if ω c = true then (T.sub S c ω : ℝ) else 0 := by
  have hpt : ∀ x, (if T.Kept ω a x then (1 : ℝ) else 0)
      = (if x = a then (1 : ℝ) else 0)
        + ∑ c ∈ T.children a, if ω c = true ∧ T.Kept ω c x then (1 : ℝ) else 0 := by
    intro x
    by_cases hxa : x = a
    · subst hxa
      have hz : ∑ c ∈ T.children x, (if ω c = true ∧ T.Kept ω c x then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun c hc => ?_
        have hn : ¬ (ω c = true ∧ T.Kept ω c x) := fun hk => T.not_anc_child hc hk.2.1
        simp only [hn, ↓reduceIte]
      rw [hz, add_zero]
      simp only [T.kept_self ω x, ↓reduceIte]
    · by_cases hax : T.Anc a x
      · obtain ⟨c₀, hc₀, hc₀x⟩ := T.exists_child hax hxa
        have hsum : ∑ c ∈ T.children a, (if ω c = true ∧ T.Kept ω c x then (1 : ℝ) else 0)
            = if ω c₀ = true ∧ T.Kept ω c₀ x then (1 : ℝ) else 0 := by
          refine Finset.sum_eq_single c₀ (fun c hc hne => ?_) (fun h => absurd hc₀ h)
          have hn : ¬ (ω c = true ∧ T.Kept ω c x) := fun hk =>
            hne (T.children_unique hc hc₀ hk.2.1 hc₀x)
          simp only [hn, ↓reduceIte]
        rw [hsum]
        simp only [hxa, ↓reduceIte, zero_add]
        by_cases hk : T.Kept ω a x
        · have hk' := (T.kept_child_iff hc₀ ω hc₀x).1 hk
          simp only [hk, hk', and_self, ↓reduceIte]
        · have hk' : ¬ (ω c₀ = true ∧ T.Kept ω c₀ x) := fun h =>
            hk ((T.kept_child_iff hc₀ ω hc₀x).2 h)
          simp only [hk, hk', ↓reduceIte]
      · have hk : ¬ T.Kept ω a x := fun hk => hax hk.1
        have hz : ∑ c ∈ T.children a, (if ω c = true ∧ T.Kept ω c x then (1 : ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun c hc => ?_
          have hn : ¬ (ω c = true ∧ T.Kept ω c x) := fun hk =>
            hax (T.anc_trans (T.anc_of_mem_children hc) hk.2.1)
          simp only [hn, ↓reduceIte]
        simp only [hk, hxa, hz, ↓reduceIte, add_zero]
  rw [T.sub_eq_sum]
  simp_rw [hpt]
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hω : ω c = true
    · simp only [hω, true_and, ↓reduceIte]
      rw [T.sub_eq_sum]
    · simp [hω]

/-- **The number of nodes of `S` below `a`**: `D(a) = 1[a ∈ S] + ∑_{c child of a} D(c)`. -/
theorem desc_rec (S : Finset N) (a : N) :
    (T.desc S a : ℝ) = (if a ∈ S then (1 : ℝ) else 0) + ∑ c ∈ T.children a, (T.desc S c : ℝ) := by
  have h := T.sub_rec S a (fun _ => true)
  simp only [T.sub_allTrue, ↓reduceIte] at h
  exact h

/-- `X_a` reads only the coins strictly below `a`. -/
lemma depOn_sub (S : Finset N) (a : N) : DepOn (fun ω => (T.sub S a ω : ℝ)) (T.sbelow a) := by
  intro ω ω' h
  have hk : ∀ x, T.Kept ω a x ↔ T.Kept ω' a x := by
    intro x
    unfold Kept
    refine and_congr_right fun _ => forall_congr' fun y => ?_
    refine imp_congr_right fun hay => imp_congr_right fun _ => imp_congr_right fun hne => ?_
    rw [h y (T.mem_sbelow.2 ⟨hne, hay⟩)]
  show ((T.sub S a ω : ℕ) : ℝ) = ((T.sub S a ω' : ℕ) : ℝ)
  unfold sub
  rw [Finset.filter_congr fun x _ => hk x]

/-- `ξ_c X_c` reads only the coins weakly below `c`. -/
lemma depOn_coin_sub (S : Finset N) (c : N) :
    DepOn (fun ω => if ω c = true then (T.sub S c ω : ℝ) else 0) (T.below c) :=
  (DepOn.coin c (T.self_mem_below c)).comp₂
    ((T.depOn_sub S c).mono (T.sbelow_subset_below c)) fun b y => if b = true then y else 0

/-! ## The moment series of `X_a` -/

/-- The moment series `Φ_a = E e^{s X_a}` of the subtree count. -/
def Φ (S : Finset N) (a : N) : ℝ⟦X⟧ := T.ms (fun _ => 1) (fun ω => (T.sub S a ω : ℝ))

lemma coeff_Φ_nonneg (S : Finset N) (a : N) (k : ℕ) : 0 ≤ coeff k (T.Φ S a) :=
  T.coeff_ms_nonneg (fun _ => zero_le_one) (fun _ => Nat.cast_nonneg _) k

lemma coeff_zero_Φ (S : Finset N) (a : N) : coeff 0 (T.Φ S a) = 1 := by
  rw [Φ, coeff_ms]
  simp

/-- **The recursion for the moment series** (equation (5.3)):
`Φ_a = (eˢ if a ∈ S) · ∏_{c child of a} (1 - ρ_c + ρ_c Φ_c)`. -/
theorem Φ_rec (S : Finset N) (a : N) :
    T.Φ S a = (if a ∈ S then exp ℝ else 1)
      * ∏ c ∈ T.children a, (C (1 - T.ρ c) + C (T.ρ c) * T.Φ S c) := by
  have hdisj : ∀ c ∈ T.children a, ∀ c' ∈ T.children a, c ≠ c' →
      Disjoint (T.below c) (T.below c') := fun c hc c' hc' hne => T.disjoint_below hc hc' hne
  have h2 := T.ms_sum (T.children a) (fun _ _ => (1 : ℝ))
    (fun c ω => if ω c = true then (T.sub S c ω : ℝ) else 0) T.below hdisj
    (fun c _ => DepOn.const _ _) (fun c _ => T.depOn_coin_sub S c)
  have h1 := T.ms_mul (A := ∅) (B := (T.children a).biUnion T.below)
    (W₁ := fun _ => (1 : ℝ)) (Y₁ := fun _ => if a ∈ S then (1 : ℝ) else 0)
    (W₂ := fun _ => ∏ _c ∈ T.children a, (1 : ℝ))
    (Y₂ := fun ω => ∑ c ∈ T.children a, if ω c = true then (T.sub S c ω : ℝ) else 0)
    (Finset.disjoint_empty_left _) (DepOn.const _ _) (DepOn.const _ _) (DepOn.const _ _)
    (DepOn.finset_sum (T.children a) _ T.below (fun c _ => T.depOn_coin_sub S c)
      fun c hc => Finset.subset_biUnion_of_mem T.below hc)
  rw [h2] at h1
  simp only [Finset.prod_const_one, mul_one] at h1
  have hY : (fun ω => (T.sub S a ω : ℝ)) = fun ω => (if a ∈ S then (1 : ℝ) else 0)
      + ∑ c ∈ T.children a, if ω c = true then (T.sub S c ω : ℝ) else 0 :=
    funext (T.sub_rec S a)
  have hK : T.ms (fun _ => 1) (fun _ => if a ∈ S then (1 : ℝ) else 0)
      = if a ∈ S then exp ℝ else 1 := by
    by_cases ha : a ∈ S
    · simp only [ha, ↓reduceIte]
      exact T.ms_one_one
    · simp only [ha, ↓reduceIte]
      exact T.ms_one_zero
  rw [Φ, hY, h1, hK]
  congr 1
  refine Finset.prod_congr rfl fun c _ => ?_
  exact T.ms_coin (T.depOn_sub S c) (T.self_not_mem_sbelow c)

/-! ## Conditioning on a retained node -/

/-- The indicator that the coins of the path of `τ` strictly below `a` are all `true`. -/
def pw (a τ : N) (ω : N → Bool) : ℝ :=
  ∏ y ∈ (T.path τ).filter (fun y => T.Anc a y ∧ y ≠ a), if ω y = true then (1 : ℝ) else 0

/-- The part of the path of `τ` strictly below `a` is the child `c` of `a` towards `τ` and
the part strictly below `c`. -/
lemma path_filter_child {a c τ : N} (hc : c ∈ T.children a) (hcτ : T.Anc c τ) :
    (T.path τ).filter (fun y => T.Anc a y ∧ y ≠ a)
      = insert c ((T.path τ).filter (fun y => T.Anc c y ∧ y ≠ c)) := by
  have hac := T.anc_of_mem_children hc
  ext y
  simp only [Finset.mem_filter, T.mem_path, Finset.mem_insert]
  constructor
  · rintro ⟨hyτ, hay, hne⟩
    rcases T.anc_total hcτ hyτ with hcy | hyc
    · by_cases hyc' : y = c
      · exact Or.inl hyc'
      · exact Or.inr ⟨hyτ, hcy, hyc'⟩
    · rcases T.anc_iff.1 hyc with hyc' | hyp
      · exact Or.inl hyc'
      · rw [(T.mem_children.1 hc).1] at hyp
        exact absurd (T.anc_antisymm hyp hay) hne
  · rintro (hyc | ⟨hyτ, hcy, _⟩)
    · rw [hyc]
      exact ⟨hcτ, hac, T.ne_of_mem_children hc⟩
    · refine ⟨hyτ, T.anc_trans hac hcy, fun hya => ?_⟩
      rw [hya] at hcy
      exact T.not_anc_child hc hcy

lemma not_mem_path_filter_self (c τ : N) :
    c ∉ (T.path τ).filter (fun y => T.Anc c y ∧ y ≠ c) := fun h =>
  (Finset.mem_filter.1 h).2.2 rfl

lemma path_filter_self (τ : N) : (T.path τ).filter (fun y => T.Anc τ y ∧ y ≠ τ) = ∅ := by
  refine Finset.filter_false_of_mem fun y hy h => ?_
  exact h.2 (T.anc_antisymm (T.mem_path.1 hy) h.1)

lemma pw_self (τ : N) : T.pw τ τ = fun _ => 1 := by
  funext ω
  rw [pw, T.path_filter_self, Finset.prod_empty]

lemma pw_child {a c τ : N} (hc : c ∈ T.children a) (hcτ : T.Anc c τ) (ω : N → Bool) :
    T.pw a τ ω = (if ω c = true then (1 : ℝ) else 0) * T.pw c τ ω := by
  rw [pw, T.path_filter_child hc hcτ, Finset.prod_insert (T.not_mem_path_filter_self c τ), pw]

lemma depOn_pw (c τ : N) : DepOn (T.pw c τ) (T.sbelow c) := by
  intro ω ω' h
  unfold pw
  refine Finset.prod_congr rfl fun y hy => ?_
  obtain ⟨_, hcy, hne⟩ := Finset.mem_filter.1 hy
  rw [h y (T.mem_sbelow.2 ⟨hne, hcy⟩)]

/-- The weight of the root is the indicator that `τ` is retained. -/
lemma pw_root (τ : N) (ω : N → Bool) :
    T.pw T.root τ ω = if T.Retained ω τ then (1 : ℝ) else 0 := by
  by_cases hR : T.Retained ω τ
  · simp only [hR, ↓reduceIte]
    unfold pw
    refine Finset.prod_eq_one fun y hy => ?_
    obtain ⟨hyτ, _, hne⟩ := Finset.mem_filter.1 hy
    simp only [hR y (T.mem_path.1 hyτ) hne, ↓reduceIte]
  · simp only [hR, ↓reduceIte]
    have hR' := hR
    unfold Retained at hR'
    push Not at hR'
    obtain ⟨y, hyτ, hne, hωy⟩ := hR'
    unfold pw
    refine Finset.prod_eq_zero (i := y)
      (Finset.mem_filter.2 ⟨T.mem_path.2 hyτ, T.anc_root y, hne⟩) ?_
    simp [hωy]

/-- The moment series of `X_a` on the event that the coins of the path of `τ` strictly below
`a` are `true`. -/
def Ψ (S : Finset N) (a τ : N) : ℝ⟦X⟧ := T.ms (T.pw a τ) (fun ω => (T.sub S a ω : ℝ))

lemma pw_nonneg (a τ : N) (ω : N → Bool) : 0 ≤ T.pw a τ ω :=
  Finset.prod_nonneg fun y _ => by split_ifs <;> norm_num

lemma coeff_Ψ_nonneg (S : Finset N) (a τ : N) (k : ℕ) : 0 ≤ coeff k (T.Ψ S a τ) :=
  T.coeff_ms_nonneg (T.pw_nonneg a τ) (fun _ => Nat.cast_nonneg _) k

lemma Ψ_self (S : Finset N) (τ : N) : T.Ψ S τ τ = T.Φ S τ := by
  rw [Ψ, Φ, T.pw_self]

/-- **The recursion along a forced path.**  If `c₀` is the child of `a` towards `τ`, then
`Ψ_a = (eˢ if a ∈ S) · ∏_{c ≠ c₀} (1 - ρ_c + ρ_c Φ_c) · ρ_{c₀} Ψ_{c₀}`. -/
theorem Ψ_rec (S : Finset N) {a c₀ τ : N} (hc₀ : c₀ ∈ T.children a) (hτ : T.Anc c₀ τ) :
    T.Ψ S a τ = (if a ∈ S then exp ℝ else 1)
      * ((∏ c ∈ (T.children a).erase c₀, (C (1 - T.ρ c) + C (T.ρ c) * T.Φ S c))
        * (C (T.ρ c₀) * T.Ψ S c₀ τ)) := by
  set s := (T.children a).erase c₀ with hs
  have hsub : ∀ c ∈ s, c ∈ T.children a := fun c hc => Finset.mem_of_mem_erase hc
  have hdisj : ∀ c ∈ s, ∀ c' ∈ s, c ≠ c' → Disjoint (T.below c) (T.below c') :=
    fun c hc c' hc' hne => T.disjoint_below (hsub c hc) (hsub c' hc') hne
  -- the three independent parts
  have h3 := T.ms_sum s (fun _ _ => (1 : ℝ))
    (fun c ω => if ω c = true then (T.sub S c ω : ℝ) else 0) T.below hdisj
    (fun c _ => DepOn.const _ _) (fun c _ => T.depOn_coin_sub S c)
  have hd2 : Disjoint (s.biUnion T.below) (T.below c₀) := by
    rw [Finset.disjoint_biUnion_left]
    intro c hc
    exact T.disjoint_below (hsub c hc) hc₀ (Finset.ne_of_mem_erase hc)
  have hWc : DepOn (fun ω => (if ω c₀ = true then (1 : ℝ) else 0) * T.pw c₀ τ ω) (T.below c₀) :=
    (DepOn.coin c₀ (T.self_mem_below c₀)).comp₂
      ((T.depOn_pw c₀ τ).mono (T.sbelow_subset_below c₀)) fun b p => (if b = true then 1 else 0) * p
  have h2 := T.ms_mul (A := s.biUnion T.below) (B := T.below c₀)
    (W₁ := fun _ => ∏ _c ∈ s, (1 : ℝ))
    (Y₁ := fun ω => ∑ c ∈ s, if ω c = true then (T.sub S c ω : ℝ) else 0)
    (W₂ := fun ω => (if ω c₀ = true then (1 : ℝ) else 0) * T.pw c₀ τ ω)
    (Y₂ := fun ω => (T.sub S c₀ ω : ℝ)) hd2 (DepOn.const _ _)
    (DepOn.finset_sum s _ T.below (fun c _ => T.depOn_coin_sub S c)
      fun c hc => Finset.subset_biUnion_of_mem T.below hc)
    hWc ((T.depOn_sub S c₀).mono (T.sbelow_subset_below c₀))
  have h1 := T.ms_mul (A := ∅) (B := s.biUnion T.below ∪ T.below c₀)
    (W₁ := fun _ => (1 : ℝ)) (Y₁ := fun _ => if a ∈ S then (1 : ℝ) else 0)
    (W₂ := fun ω => (∏ _c ∈ s, (1 : ℝ)) * ((if ω c₀ = true then (1 : ℝ) else 0) * T.pw c₀ τ ω))
    (Y₂ := fun ω => (∑ c ∈ s, if ω c = true then (T.sub S c ω : ℝ) else 0) + (T.sub S c₀ ω : ℝ))
    (Finset.disjoint_empty_left _) (DepOn.const _ _) (DepOn.const _ _)
    (((DepOn.const (β := ℝ) _ (s.biUnion T.below)).mono Finset.subset_union_left).comp₂
      (hWc.mono Finset.subset_union_right) fun x y => x * y)
    (((DepOn.finset_sum s _ T.below (fun c _ => T.depOn_coin_sub S c)
        fun c hc => Finset.subset_biUnion_of_mem T.below hc).mono Finset.subset_union_left).comp₂
      (((T.depOn_sub S c₀).mono (T.sbelow_subset_below c₀)).mono Finset.subset_union_right)
      fun x y => x + y)
  rw [h2, h3] at h1
  have hK : T.ms (fun _ => 1) (fun _ => if a ∈ S then (1 : ℝ) else 0)
      = if a ∈ S then exp ℝ else 1 := by
    by_cases ha : a ∈ S
    · simp only [ha, ↓reduceIte]
      exact T.ms_one_one
    · simp only [ha, ↓reduceIte]
      exact T.ms_one_zero
  have hcoin : ∀ c ∈ s, T.ms (fun _ => 1) (fun ω => if ω c = true then (T.sub S c ω : ℝ) else 0)
      = C (1 - T.ρ c) + C (T.ρ c) * T.Φ S c := fun c _ =>
    T.ms_coin (T.depOn_sub S c) (T.self_not_mem_sbelow c)
  have hw : T.ms (fun ω => (if ω c₀ = true then (1 : ℝ) else 0) * T.pw c₀ τ ω)
      (fun ω => (T.sub S c₀ ω : ℝ)) = C (T.ρ c₀) * T.Ψ S c₀ τ :=
    T.ms_weight_coin (T.depOn_pw c₀ τ) (T.depOn_sub S c₀) (T.self_not_mem_sbelow c₀)
  rw [hK, Finset.prod_congr rfl hcoin, hw] at h1
  rw [← h1, Ψ]
  -- the two weighted variables agree pointwise
  refine T.ms_congr fun ω k => ?_
  rw [T.pw_child hc₀ hτ ω]
  by_cases hω : ω c₀ = true
  · have hrec := T.sub_rec S a ω
    rw [← Finset.add_sum_erase _ _ hc₀] at hrec
    simp only [hω, ↓reduceIte] at hrec ⊢
    rw [hrec]
    simp only [Finset.prod_const_one, one_mul]
    congr 2
    ring
  · simp [hω]

/-- **Moments on the event that `τ` is retained**: `E[Xᵏ ; τ ∈ R] = k! [sᵏ] Ψ_root`. -/
theorem integral_retained_count_pow (S : Finset N) (τ : N) (k : ℕ) :
    ∫ ω in {ω | T.Retained ω τ}, (T.count S ω : ℝ) ^ k ∂T.coins
      = (k.factorial : ℝ) * coeff k (T.Ψ S T.root τ) := by
  rw [Ψ, coeff_ms, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)),
    ← integral_indicator MeasurableSet.of_discrete]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  show Set.indicator {ω | T.Retained ω τ} (fun ω => (T.count S ω : ℝ) ^ k) ω
    = T.pw T.root τ ω * (T.sub S T.root ω : ℝ) ^ k
  rw [T.pw_root]
  by_cases hR : T.Retained ω τ
  · rw [Set.indicator_of_mem (by exact hR), T.count_eq_sub_root]
    simp only [hR, ↓reduceIte, one_mul]
  · rw [Set.indicator_of_notMem (by exact hR)]
    simp only [hR, ↓reduceIte, zero_mul]

end Tree

end WTree

end CountingToSampling

#print axioms CountingToSampling.WTree.integral_mul_of_depOn
#print axioms CountingToSampling.WTree.ms_mul
#print axioms CountingToSampling.WTree.sub_rec
#print axioms CountingToSampling.WTree.Φ_rec
#print axioms CountingToSampling.WTree.Ψ_rec
#print axioms CountingToSampling.WTree.integral_retained_count_pow
