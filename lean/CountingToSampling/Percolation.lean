import CountingToSampling.Tree

/-!
# Percolation on a weighted rooted tree: moment and tail bounds

The definitions are in `CountingToSampling.Tree`.

* `WTree.coins_retained`: a node is retained with probability `w root / w x`.
* `WTree.moment_bound`: conditional moment bound `E[X^k ; τ retained] ≤ k! B^k Pr[τ retained]`.
* `WTree.mgf_bound`, `WTree.tail_bound`, `WTree.total_tail_bound`: the consequences.

## Structure of the proof

* `WTree.tree_induction`: induction along the parent map.
* `WTree.coins_allTrue`, `WTree.coins_E`: the product formula for the coin measure.
* `WTree.att`: the attachment point of a node to an ancestor-closed set `U`, and
  `WTree.AncClosed.coins_E_union_path`: the attachment lemma
  `Pr[E (U ∪ path x)] = Pr[E U] · w (att U x) / w x`.
* `WTree.Mom`, `WTree.integral_count_pow`: the moments of the count restricted to `E U` satisfy
  an explicit recursion over ancestor-closed sets.
* `WTree.attMass`, `WTree.Spread.attMass_path_le`, `WTree.attMass_union_le`: the attachment mass
  of a path is at most `B · hq`, and the attachment mass is subadditive.
* `WTree.Spread.Mom_le`: the recursion is bounded by a rising product.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators unitInterval

noncomputable section

namespace CountingToSampling

variable {N : Type*}

namespace WTree

section Aux

open Classical

variable (T : WTree N)

/-! ### Tree basics -/

lemma anc_refl (x : N) : T.Anc x x := ⟨0, rfl⟩

lemma anc_par {a x : N} (h : T.Anc a (T.par x)) : T.Anc a x := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i + 1, by rw [Function.iterate_succ_apply]; exact hi⟩

lemma anc_par_left {a x : N} (h : T.Anc a x) : T.Anc (T.par a) x := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i + 1, by rw [Function.iterate_succ_apply', hi]⟩

lemma anc_iff {a x : N} : T.Anc a x ↔ a = x ∨ T.Anc a (T.par x) := by
  constructor
  · rintro ⟨i, hi⟩
    cases i with
    | zero => exact Or.inl hi.symm
    | succ i => exact Or.inr ⟨i, by rw [← Function.iterate_succ_apply]; exact hi⟩
  · rintro (rfl | h)
    · exact T.anc_refl _
    · exact T.anc_par h

lemma anc_root_iff {a : N} : T.Anc a T.root ↔ a = T.root := by
  constructor
  · rintro ⟨i, hi⟩
    rw [Function.iterate_fixed T.par_root] at hi
    exact hi.symm
  · rintro rfl
    exact T.anc_refl _

lemma depth_par_lt {x : N} (hx : x ≠ T.root) : T.depth (T.par x) < T.depth x := by
  rw [T.depth_par x hx]
  exact Nat.lt_succ_self _

lemma depth_par_le (x : N) : T.depth (T.par x) ≤ T.depth x := by
  by_cases hx : x = T.root
  · rw [hx, T.par_root]
  · exact (T.depth_par_lt hx).le

/-- Induction along the parent map. -/
theorem tree_induction {P : N → Prop} (h0 : P T.root)
    (h1 : ∀ x, x ≠ T.root → P (T.par x) → P x) (x : N) : P x := by
  induction hn : T.depth x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    by_cases hx : x = T.root
    · rw [hx]; exact h0
    · exact h1 x hx (ih _ (hn ▸ T.depth_par_lt hx) _ rfl)

lemma anc_root (x : N) : T.Anc T.root x :=
  T.tree_induction (P := fun x => T.Anc T.root x) (T.anc_refl _) (fun _ _ h => T.anc_par h) x

lemma anc_depth_le {a x : N} (h : T.Anc a x) : T.depth a ≤ T.depth x := by
  obtain ⟨i, rfl⟩ := h
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (T.depth_par_le _).trans ih

lemma not_anc_par_self {x : N} (hx : x ≠ T.root) : ¬ T.Anc x (T.par x) := fun h =>
  absurd (T.anc_depth_le h) (not_le.2 (T.depth_par_lt hx))

lemma ρ_root : T.ρ T.root = 1 := by
  unfold ρ
  rw [T.par_root]
  exact div_self (T.w_pos _).ne'

/-! ### Ancestor-closed sets -/

/-- A set of nodes containing the root and closed under taking parents. -/
structure AncClosed (U : Finset N) : Prop where
  root_mem : T.root ∈ U
  par_mem : ∀ y ∈ U, T.par y ∈ U

variable {T} in
lemma AncClosed.union {U V : Finset N} (hU : T.AncClosed U) (hV : T.AncClosed V) :
    T.AncClosed (U ∪ V) :=
  ⟨Finset.mem_union_left _ hU.root_mem, fun y hy => by
    rcases Finset.mem_union.1 hy with h | h
    · exact Finset.mem_union_left _ (hU.par_mem y h)
    · exact Finset.mem_union_right _ (hV.par_mem y h)⟩

variable {T} in
lemma AncClosed.anc_mem {U : Finset N} (hU : T.AncClosed U) {a x : N} (hx : x ∈ U)
    (h : T.Anc a x) : a ∈ U := by
  obtain ⟨i, rfl⟩ := h
  induction i with
  | zero => exact hx
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact hU.par_mem _ ih

/-! ### The attachment point -/

/-- Auxiliary function for `att`, with fuel. -/
def attAux (U : Finset N) : ℕ → N → N
  | 0, x => x
  | n + 1, x => if x ∈ U then x else attAux U n (T.par x)

/-- The attachment point of `x` to `U`: the deepest ancestor of `x` that lies in `U`
(for `U` containing the root). -/
def att (U : Finset N) (x : N) : N := T.attAux U (T.depth x) x

lemma attAux_of_mem {U : Finset N} {x : N} (hx : x ∈ U) (n : ℕ) : T.attAux U n x = x := by
  cases n with
  | zero => rfl
  | succ n => simp [attAux, hx]

lemma attAux_root (U : Finset N) (n : ℕ) : T.attAux U n T.root = T.root := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [attAux, T.par_root, ih, ite_self]

lemma att_of_mem {U : Finset N} {x : N} (hx : x ∈ U) : T.att U x = x :=
  T.attAux_of_mem hx _

lemma att_root (U : Finset N) : T.att U T.root = T.root := T.attAux_root U _

lemma att_of_not_mem {U : Finset N} {x : N} (hx : x ≠ T.root) (hxU : x ∉ U) :
    T.att U x = T.att U (T.par x) := by
  unfold att
  rw [T.depth_par x hx]
  simp [attAux, hxU]

variable {T} in
lemma AncClosed.att_mem {U : Finset N} (hU : T.AncClosed U) (x : N) : T.att U x ∈ U := by
  refine T.tree_induction (P := fun x => T.att U x ∈ U) ?_ ?_ x
  · rw [T.att_root]; exact hU.root_mem
  · intro x hx ih
    by_cases hxU : x ∈ U
    · rw [T.att_of_mem hxU]; exact hxU
    · rw [T.att_of_not_mem hx hxU]; exact ih

lemma att_union (U V : Finset N) (x : N) :
    T.att (U ∪ V) x = T.att U x ∨ T.att (U ∪ V) x = T.att V x := by
  refine T.tree_induction
    (P := fun x => T.att (U ∪ V) x = T.att U x ∨ T.att (U ∪ V) x = T.att V x) ?_ ?_ x
  · left; rw [T.att_root, T.att_root]
  · intro x hx ih
    by_cases hxU : x ∈ U
    · left; rw [T.att_of_mem hxU, T.att_of_mem (Finset.mem_union_left _ hxU)]
    · by_cases hxV : x ∈ V
      · right; rw [T.att_of_mem hxV, T.att_of_mem (Finset.mem_union_right _ hxV)]
      · have hxUV : x ∉ U ∪ V := by
          rw [Finset.mem_union]; exact not_or.2 ⟨hxU, hxV⟩
        rw [T.att_of_not_mem hx hxUV, T.att_of_not_mem hx hxU, T.att_of_not_mem hx hxV]
        exact ih

variable {T} in
/-- Adding a leaf `p` to an ancestor-closed set moves the attachment point of exactly the
descendants of `p`, from `par p` to `p`. -/
lemma AncClosed.att_insert {U : Finset N} (hU : T.AncClosed U) {p : N} (hp : p ∉ U)
    (hpar : T.par p ∈ U) (x : N) :
    (T.Anc p x → T.att (insert p U) x = p ∧ T.att U x = T.par p) ∧
      (¬ T.Anc p x → T.att (insert p U) x = T.att U x) := by
  refine T.tree_induction
    (P := fun x => (T.Anc p x → T.att (insert p U) x = p ∧ T.att U x = T.par p) ∧
      (¬ T.Anc p x → T.att (insert p U) x = T.att U x)) ?_ ?_ x
  · refine ⟨fun h => ?_, fun _ => by rw [T.att_root, T.att_root]⟩
    rw [T.anc_root_iff] at h
    exact absurd (h ▸ hU.root_mem) hp
  · intro x hx ih
    by_cases hxU : x ∈ U
    · have hna : ¬ T.Anc p x := fun h => hp (hU.anc_mem hxU h)
      exact ⟨fun h => absurd h hna, fun _ => by
        rw [T.att_of_mem hxU, T.att_of_mem (Finset.mem_insert_of_mem hxU)]⟩
    · by_cases hxp : x = p
      · subst hxp
        refine ⟨fun _ => ⟨T.att_of_mem (Finset.mem_insert_self _ _), ?_⟩,
          fun h => absurd (T.anc_refl _) h⟩
        rw [T.att_of_not_mem hx hxU, T.att_of_mem hpar]
      · have hxpU : x ∉ insert p U := by
          rw [Finset.mem_insert]; exact not_or.2 ⟨hxp, hxU⟩
        have hiff : T.Anc p x ↔ T.Anc p (T.par x) := by
          rw [T.anc_iff (x := x)]
          exact or_iff_right (fun h => hxp h.symm)
        rw [T.att_of_not_mem hx hxpU, T.att_of_not_mem hx hxU, hiff]
        exact ih

/-- The attachment mass of `U`: the total weight of the attachment points of the nodes of `S`. -/
def attMass (S U : Finset N) : ℝ := ∑ x ∈ S, T.w (T.att U x)

lemma attMass_union_le (S U V : Finset N) :
    T.attMass S (U ∪ V) ≤ T.attMass S U + T.attMass S V := by
  unfold attMass
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rcases T.att_union U V x with h | h
  · rw [h]; linarith [T.w_pos (T.att V x)]
  · rw [h]; linarith [T.w_pos (T.att U x)]

/-- The event that all non-root coins in `U` are `true`. -/
def E (U : Finset N) : Set (N → Bool) := {ω | ∀ y ∈ U, y ≠ T.root → ω y = true}

lemma E_union (U V : Finset N) : T.E (U ∪ V) = T.E U ∩ T.E V := by
  ext ω
  simp only [E, Set.mem_ofPred_eq, Set.mem_inter_iff, Finset.mem_union]
  exact ⟨fun h => ⟨fun y hy => h y (Or.inl hy), fun y hy => h y (Or.inr hy)⟩,
    fun h y hy => hy.elim (h.1 y) (h.2 y)⟩

lemma prod_fact (B : ℝ) (k : ℕ) :
    ∏ i ∈ Finset.range k, (B + (i : ℝ) * B) = (k.factorial : ℝ) * B ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
    push_cast
    ring

/-! ### Paths -/

variable [Fintype N]

lemma mem_path {a p : N} : a ∈ T.path p ↔ T.Anc a p := by
  simp [path]

lemma path_root : T.path T.root = {T.root} := by
  ext a
  rw [mem_path, anc_root_iff, Finset.mem_singleton]

lemma path_eq_insert (x : N) : T.path x = insert x (T.path (T.par x)) := by
  ext a
  rw [Finset.mem_insert, mem_path, mem_path]
  exact T.anc_iff

lemma not_mem_path_par {x : N} (hx : x ≠ T.root) : x ∉ T.path (T.par x) := fun h =>
  T.not_anc_par_self hx (T.mem_path.1 h)

lemma ancClosed_path (p : N) : T.AncClosed (T.path p) :=
  ⟨T.mem_path.2 (T.anc_root p), fun _ hy => T.mem_path.2 (T.anc_par_left (T.mem_path.1 hy))⟩

variable {T} in
lemma AncClosed.path_subset {U : Finset N} (hU : T.AncClosed U) {x : N} (hx : x ∈ U) :
    T.path x ⊆ U := fun _ ha => hU.anc_mem hx (T.mem_path.1 ha)

lemma retained_eq (x : N) : {ω | T.Retained ω x} = T.E (T.path x) := by
  ext ω
  simp only [E, Set.mem_ofPred_eq, Retained, mem_path]

/-! ### The coin measure -/

instance : IsProbabilityMeasure T.coins := by
  unfold coins
  infer_instance

/-- **Product formula.** The coins of a set `F` of nodes are all `true` with probability
`∏ y ∈ F, ρ y`. -/
lemma coins_allTrue (F : Finset N) :
    T.coins.real {ω | ∀ y ∈ F, ω y = true} = ∏ y ∈ F, T.ρ y := by
  have hset : {ω : N → Bool | ∀ y ∈ F, ω y = true}
      = Set.univ.pi (fun y => if y ∈ F then ({true} : Set Bool) else Set.univ) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro h y
      split_ifs with hy
      · exact h y hy
      · trivial
    · intro h y hy
      simpa only [hy, ite_true, Set.mem_singleton_iff] using h y
  have hprod : ∏ y ∈ F, T.ρ y = ∏ y, if y ∈ F then T.ρ y else 1 := by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  rw [measureReal_def, hset, coins, Measure.pi_pi, ENNReal.toReal_prod, hprod]
  refine Finset.prod_congr rfl fun y _ => ?_
  by_cases hy : y ∈ F
  · simp only [hy, ite_true]
    rw [← measureReal_def,
      bernoulliMeasure_real_apply_of_mem_of_notMem _ (MeasurableSet.singleton _) rfl (by simp)]
  · simp only [hy, ite_false]
    rw [measure_univ, ENNReal.toReal_one]

lemma coins_E (U : Finset N) : T.coins.real (T.E U) = ∏ y ∈ U, T.ρ y := by
  have hE : T.E U = {ω | ∀ y ∈ U.erase T.root, ω y = true} := by
    ext ω
    simp only [E, Set.mem_ofPred_eq, Finset.mem_erase]
    exact ⟨fun h y hy => h y hy.2 hy.1, fun h y hy hne => h y ⟨hne, hy⟩⟩
  rw [hE, coins_allTrue, Finset.prod_erase _ T.ρ_root]

variable {T} in
/-- **Attachment lemma**, product form. -/
lemma AncClosed.prod_union_path {U : Finset N} (hU : T.AncClosed U) (x : N) :
    ∏ y ∈ U ∪ T.path x, T.ρ y = (∏ y ∈ U, T.ρ y) * (T.w (T.att U x) / T.w x) := by
  refine T.tree_induction (P := fun x =>
    ∏ y ∈ U ∪ T.path x, T.ρ y = (∏ y ∈ U, T.ρ y) * (T.w (T.att U x) / T.w x)) ?_ ?_ x
  · rw [T.path_root, Finset.union_eq_left.2 (Finset.singleton_subset_iff.2 hU.root_mem),
      T.att_root, div_self (T.w_pos _).ne', mul_one]
  · intro x hx ih
    by_cases hxU : x ∈ U
    · rw [Finset.union_eq_left.2 (hU.path_subset hxU), T.att_of_mem hxU,
        div_self (T.w_pos _).ne', mul_one]
    · have hx' : x ∉ U ∪ T.path (T.par x) := by
        rw [Finset.mem_union]
        exact not_or.2 ⟨hxU, T.not_mem_path_par hx⟩
      rw [T.path_eq_insert x, Finset.union_insert, Finset.prod_insert hx', ih,
        T.att_of_not_mem hx hxU]
      have h1 := (T.w_pos x).ne'
      have h2 := (T.w_pos (T.par x)).ne'
      unfold ρ
      field_simp

variable {T} in
/-- **Attachment lemma.** -/
lemma AncClosed.coins_E_union_path {U : Finset N} (hU : T.AncClosed U) (x : N) :
    T.coins.real (T.E (U ∪ T.path x)) = T.coins.real (T.E U) * (T.w (T.att U x) / T.w x) := by
  rw [coins_E, coins_E, hU.prod_union_path]

/-! ### Integrals over the coin space -/

omit [Fintype N] in
lemma count_eq_sum (S : Finset N) (ω : N → Bool) :
    (T.count S ω : ℝ) = ∑ x ∈ S, if T.Retained ω x then (1 : ℝ) else 0 := by
  unfold count
  rw [Finset.sum_boole]

/-- The moment recursion. -/
def Mom (S : Finset N) (hq : ℝ) : ℕ → Finset N → ℝ
  | 0, _ => 1
  | k + 1, U => ∑ x ∈ S, T.w (T.att U x) / hq * Mom S hq k (U ∪ T.path x)

lemma Mom_zero (S : Finset N) (hq : ℝ) (U : Finset N) : T.Mom S hq 0 U = 1 := rfl

lemma Mom_succ (S : Finset N) (hq : ℝ) (k : ℕ) (U : Finset N) :
    T.Mom S hq (k + 1) U = ∑ x ∈ S, T.w (T.att U x) / hq * T.Mom S hq k (U ∪ T.path x) := rfl

/-- **Moment recursion.** -/
lemma integral_count_pow {S : Finset N} {hq : ℝ} (hw : ∀ x ∈ S, T.w x = hq) (k : ℕ) :
    ∀ {U : Finset N}, T.AncClosed U →
      ∫ ω in T.E U, (T.count S ω : ℝ) ^ k ∂T.coins
        = T.coins.real (T.E U) * T.Mom S hq k U := by
  induction k with
  | zero =>
    intro U _
    simp only [pow_zero, Mom_zero, mul_one]
    rw [setIntegral_const, smul_eq_mul, mul_one]
  | succ k ih =>
    intro U hU
    have key : ∀ ω, (T.count S ω : ℝ) ^ (k + 1)
        = ∑ x ∈ S, Set.indicator {ω | T.Retained ω x} (fun ω => (T.count S ω : ℝ) ^ k) ω := by
      intro ω
      have h1 : (T.count S ω : ℝ) ^ (k + 1)
          = (∑ x ∈ S, if T.Retained ω x then (1 : ℝ) else 0) * (T.count S ω : ℝ) ^ k := by
        rw [← T.count_eq_sum, pow_succ']
      rw [h1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : T.Retained ω x
      · rw [Set.indicator_of_mem (by exact hx)]; simp [hx]
      · rw [Set.indicator_of_notMem (by exact hx)]; simp [hx]
    simp_rw [key]
    rw [integral_finsetSum _ (fun x _ => Integrable.of_finite), T.Mom_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [setIntegral_indicator MeasurableSet.of_discrete, T.retained_eq, ← T.E_union,
      ih (hU.union (T.ancClosed_path x)), hU.coins_E_union_path, hw x hx]
    ring

/-! ### The attachment mass of a path -/

omit [Fintype N] in
variable {T} in
lemma AncClosed.attMass_insert (S : Finset N) {U : Finset N} (hU : T.AncClosed U) {p : N}
    (hp : p ∉ U) (hpar : T.par p ∈ U) :
    T.attMass S (insert p U)
      = T.attMass S U + (T.w p - T.w (T.par p)) * (T.desc S p : ℝ) := by
  have hdesc : (T.desc S p : ℝ) = ∑ x ∈ S, if T.Anc p x then (1 : ℝ) else 0 := by
    unfold desc
    rw [Finset.sum_boole]
  unfold attMass
  rw [hdesc, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : T.Anc p x
  · obtain ⟨h1, h2⟩ := (hU.att_insert hp hpar x).1 hx
    rw [h1, h2]
    simp [hx]
  · rw [(hU.att_insert hp hpar x).2 hx]
    simp [hx]

lemma att_path_root (x : N) : T.att (T.path T.root) x = T.root := by
  have h := (T.ancClosed_path T.root).att_mem x
  generalize T.att (T.path T.root) x = z at h ⊢
  rwa [T.path_root, Finset.mem_singleton] at h

lemma attMass_path_root (S : Finset N) :
    T.attMass S (T.path T.root) = (S.card : ℝ) * T.w T.root := by
  unfold attMass
  simp only [T.att_path_root, Finset.sum_const, nsmul_eq_mul]

variable {T}

lemma Spread.Λ_nonneg {S : Finset N} {hq Λ L : ℝ} (h : T.Spread S hq Λ L) : 0 ≤ Λ := by
  have h1 := h.spread T.root
  have h2 : 0 ≤ T.w T.root * (T.desc S T.root : ℝ) :=
    mul_nonneg (T.w_pos _).le (Nat.cast_nonneg _)
  by_contra hneg
  have := mul_neg_of_neg_of_pos (not_le.1 hneg) h.hq_pos
  linarith

lemma Spread.L_nonneg {S : Finset N} {hq Λ L : ℝ} (h : T.Spread S hq Λ L) : 0 ≤ L :=
  le_trans (Finset.sum_nonneg fun y _ => sub_nonneg.2 (T.ρ_mem y).2) (h.loss T.root)

lemma Spread.bound_nonneg {S : Finset N} {hq Λ L : ℝ} (h : T.Spread S hq Λ L) :
    0 ≤ T.bound S hq Λ L := by
  unfold bound
  exact add_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (T.w_pos _).le) h.hq_pos.le)
    (mul_nonneg h.Λ_nonneg h.L_nonneg)

lemma Spread.attMass_path_le_aux {S : Finset N} {hq Λ L : ℝ} (h : T.Spread S hq Λ L) (p : N) :
    T.attMass S (T.path p) ≤ (S.card : ℝ) * T.w T.root
      + Λ * hq * ∑ y ∈ (T.path p).filter (fun y => y ≠ T.root ∧ T.desc S y ≠ 0),
          (1 - T.ρ y) := by
  have hΛ : 0 ≤ Λ * hq := mul_nonneg h.Λ_nonneg h.hq_pos.le
  refine T.tree_induction (P := fun p => T.attMass S (T.path p) ≤ (S.card : ℝ) * T.w T.root
      + Λ * hq * ∑ y ∈ (T.path p).filter (fun y => y ≠ T.root ∧ T.desc S y ≠ 0),
          (1 - T.ρ y)) ?_ ?_ p
  · rw [T.attMass_path_root]
    exact le_add_of_nonneg_right
      (mul_nonneg hΛ (Finset.sum_nonneg fun y _ => sub_nonneg.2 (T.ρ_mem y).2))
  · intro p hp ih
    have hp' := T.not_mem_path_par hp
    rw [T.path_eq_insert p,
      (T.ancClosed_path (T.par p)).attMass_insert S hp' (T.mem_path.2 (T.anc_refl _)),
      Finset.sum_filter, Finset.sum_insert hp', ← Finset.sum_filter]
    have hterm : (T.w p - T.w (T.par p)) * (T.desc S p : ℝ)
        ≤ Λ * hq * (if p ≠ T.root ∧ T.desc S p ≠ 0 then 1 - T.ρ p else 0) := by
      by_cases hd : T.desc S p = 0
      · simp [hd]
      · simp only [hp, hd, ne_eq, not_false_eq_true, and_self, ite_true]
        have hwp := (T.w_pos p).ne'
        have h1 : (T.w p - T.w (T.par p)) * (T.desc S p : ℝ)
            = (1 - T.ρ p) * (T.w p * (T.desc S p : ℝ)) := by
          unfold ρ
          field_simp
        rw [h1, mul_comm (Λ * hq)]
        exact mul_le_mul_of_nonneg_left (h.spread p) (sub_nonneg.2 (T.ρ_mem p).2)
    rw [mul_add]
    linarith

lemma Spread.attMass_path_le {S : Finset N} {hq Λ L : ℝ} (h : T.Spread S hq Λ L) (p : N) :
    T.attMass S (T.path p) ≤ T.bound S hq Λ L * hq := by
  have h1 := h.attMass_path_le_aux p
  have h2 := mul_le_mul_of_nonneg_left (h.loss p) (mul_nonneg h.Λ_nonneg h.hq_pos.le)
  have hq0 := h.hq_pos.ne'
  have h3 : T.bound S hq Λ L * hq = (S.card : ℝ) * T.w T.root + Λ * hq * L := by
    unfold bound
    field_simp
  rw [h3]
  linarith

/-- The moment recursion is bounded by a rising product. -/
lemma Spread.Mom_le {S : Finset N} {hq Λ L : ℝ} (h : T.Spread S hq Λ L) (k : ℕ) :
    ∀ {U : Finset N} {a : ℝ}, T.AncClosed U → 0 ≤ a → T.attMass S U ≤ a * hq →
      T.Mom S hq k U ≤ ∏ i ∈ Finset.range k, (a + (i : ℝ) * T.bound S hq Λ L) := by
  have hB := h.bound_nonneg
  induction k with
  | zero =>
    intro U a _ _ _
    simp [Mom_zero]
  | succ k ih =>
    intro U a hU ha hA
    rw [Finset.prod_range_succ', T.Mom_succ]
    have hstep : ∀ x ∈ S, T.w (T.att U x) / hq * T.Mom S hq k (U ∪ T.path x)
        ≤ T.w (T.att U x) / hq
          * ∏ i ∈ Finset.range k, (a + ((i + 1 : ℕ) : ℝ) * T.bound S hq Λ L) := by
      intro x _
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (T.w_pos _).le h.hq_pos.le)
      have hA' : T.attMass S (U ∪ T.path x) ≤ (a + T.bound S hq Λ L) * hq := by
        have h1 := T.attMass_union_le S U (T.path x)
        have h2 := h.attMass_path_le x
        linarith
      refine (ih (hU.union (T.ancClosed_path x)) (add_nonneg ha hB) hA').trans (le_of_eq ?_)
      refine Finset.prod_congr rfl fun i _ => ?_
      push_cast
      ring
    refine (Finset.sum_le_sum hstep).trans ?_
    rw [← Finset.sum_mul, ← Finset.sum_div]
    have hprod : 0 ≤ ∏ i ∈ Finset.range k, (a + ((i + 1 : ℕ) : ℝ) * T.bound S hq Λ L) :=
      Finset.prod_nonneg fun i _ => add_nonneg ha (mul_nonneg (Nat.cast_nonneg _) hB)
    have hdiv : (∑ x ∈ S, T.w (T.att U x)) / hq ≤ a := (div_le_iff₀ h.hq_pos).2 hA
    refine (mul_le_mul_of_nonneg_right hdiv hprod).trans (le_of_eq ?_)
    rw [Nat.cast_zero, zero_mul, add_zero, mul_comm]

end Aux

variable (T : WTree N) [Fintype N]

/-- **Inclusion probability.** A node is retained with probability `w root / w x`. -/
theorem coins_retained (x : N) :
    T.coins.real {ω | T.Retained ω x} = T.w T.root / T.w x := by
  classical
  have hU := T.ancClosed_path T.root
  have hsub : T.path T.root ∪ T.path x = T.path x := by
    rw [T.path_root]
    exact Finset.union_eq_right.2 (Finset.singleton_subset_iff.2 (T.ancClosed_path x).root_mem)
  have h := hU.coins_E_union_path x
  rw [hsub, T.att_path_root, T.coins_E (T.path T.root), T.path_root, Finset.prod_singleton, T.ρ_root,
    one_mul] at h
  rw [T.retained_eq, h]

/-- **Conditional moment bound.** On the event that `τ` is retained, the `k`-th moment of the
number of retained nodes of `S` is at most `k! B^k`. -/
theorem moment_bound {S : Finset N} {hq Λ L : ℝ} (h : T.Spread S hq Λ L) (τ : N) (k : ℕ) :
    ∫ ω in {ω | T.Retained ω τ}, (T.count S ω : ℝ) ^ k ∂T.coins
      ≤ (k.factorial : ℝ) * T.bound S hq Λ L ^ k * T.coins.real {ω | T.Retained ω τ} := by
  classical
  rw [T.retained_eq, T.integral_count_pow h.weight k (T.ancClosed_path τ)]
  have hM := h.Mom_le k (T.ancClosed_path τ) h.bound_nonneg (h.attMass_path_le τ)
  rw [prod_fact] at hM
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hM measureReal_nonneg

/-- **Unconditional moment bound.** -/
theorem moment_bound_uncond {S : Finset N} {hq Λ L : ℝ} (h : T.Spread S hq Λ L) (k : ℕ) :
    ∫ ω, (T.count S ω : ℝ) ^ k ∂T.coins
      ≤ ∏ i ∈ Finset.range k,
          ((S.card : ℝ) * T.w T.root / hq + (i : ℝ) * T.bound S hq Λ L) := by
  classical
  have hE : T.E (T.path T.root) = Set.univ := by
    ext ω
    simp only [E, T.path_root, Finset.mem_singleton, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    intro y hy hne
    exact absurd hy hne
  have hint := T.integral_count_pow h.weight k (T.ancClosed_path T.root)
  rw [hE, setIntegral_univ, probReal_univ, one_mul] at hint
  rw [hint]
  refine h.Mom_le k (T.ancClosed_path T.root)
    (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (T.w_pos _).le) h.hq_pos.le) ?_
  rw [T.attMass_path_root, div_mul_cancel₀ _ h.hq_pos.ne']

/-- Chernoff bound at the scale `2B`, for an arbitrary event `G` and random variable `X`
on the coin space. -/
lemma tail_of_mgf_half {G : Set (N → Bool)} {X : (N → Bool) → ℝ} {B : ℝ} (hB : 0 < B)
    (hmgf : ∫ ω in G, Real.exp (1 / (2 * B) * X ω) ∂T.coins ≤ 2 * T.coins.real G) (M : ℝ) :
    T.coins.real (G ∩ {ω | M ≤ X ω}) ≤ 2 * Real.exp (-M / (2 * B)) * T.coins.real G := by
  have hs : 0 < 1 / (2 * B) := by positivity
  have h1 : Real.exp (1 / (2 * B) * M) * T.coins.real (G ∩ {ω | M ≤ X ω})
      ≤ ∫ ω in G, Real.exp (1 / (2 * B) * X ω) ∂T.coins := by
    have hle : (G ∩ {ω | M ≤ X ω}).indicator (fun _ => Real.exp (1 / (2 * B) * M))
        ≤ G.indicator (fun ω => Real.exp (1 / (2 * B) * X ω)) := by
      intro ω
      by_cases hω : ω ∈ G ∩ {ω | M ≤ X ω}
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω.1]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hω.2 hs.le)
      · rw [Set.indicator_of_notMem hω]
        exact Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) ω
    have := integral_mono (μ := T.coins) Integrable.of_finite Integrable.of_finite hle
    rwa [integral_indicator_const _ MeasurableSet.of_discrete,
      integral_indicator MeasurableSet.of_discrete, smul_eq_mul, mul_comm] at this
  have h2 : T.coins.real (G ∩ {ω | M ≤ X ω})
      = Real.exp (-M / (2 * B))
        * (Real.exp (1 / (2 * B) * M) * T.coins.real (G ∩ {ω | M ≤ X ω})) := by
    rw [← mul_assoc, ← Real.exp_add, show -M / (2 * B) + 1 / (2 * B) * M = 0 by ring,
      Real.exp_zero, one_mul]
  calc T.coins.real (G ∩ {ω | M ≤ X ω})
      = Real.exp (-M / (2 * B))
        * (Real.exp (1 / (2 * B) * M) * T.coins.real (G ∩ {ω | M ≤ X ω})) := h2
    _ ≤ Real.exp (-M / (2 * B)) * (2 * T.coins.real G) :=
        mul_le_mul_of_nonneg_left (h1.trans hmgf) (Real.exp_pos _).le
    _ = 2 * Real.exp (-M / (2 * B)) * T.coins.real G := by ring

/-- **Conditional moment generating function.** -/
theorem mgf_bound {S : Finset N} {hq Λ L : ℝ} (h : T.Spread S hq Λ L) (τ : N) {s : ℝ}
    (hs : 0 ≤ s) (hsB : s * T.bound S hq Λ L < 1) :
    ∫ ω in {ω | T.Retained ω τ}, Real.exp (s * (T.count S ω : ℝ)) ∂T.coins
      ≤ (1 - s * T.bound S hq Λ L)⁻¹ * T.coins.real {ω | T.Retained ω τ} := by
  have hsB0 : 0 ≤ s * T.bound S hq Λ L := mul_nonneg hs h.bound_nonneg
  have hF_nonneg : ∀ (k : ℕ) (ω : N → Bool),
      0 ≤ (s * (T.count S ω : ℝ)) ^ k / (k.factorial : ℝ) := fun k ω =>
    div_nonneg (pow_nonneg (mul_nonneg hs (Nat.cast_nonneg _)) _) (Nat.cast_nonneg _)
  have hF_int : ∀ k : ℕ,
      ∫ ω in {ω | T.Retained ω τ}, (s * (T.count S ω : ℝ)) ^ k / (k.factorial : ℝ) ∂T.coins
        ≤ (s * T.bound S hq Λ L) ^ k * T.coins.real {ω | T.Retained ω τ} := by
    intro k
    have hmom := T.moment_bound h τ k
    have hfk : (0 : ℝ) < k.factorial := Nat.cast_pos.2 (Nat.factorial_pos k)
    have heq : ∀ ω : N → Bool, (s * (T.count S ω : ℝ)) ^ k / (k.factorial : ℝ)
        = s ^ k / (k.factorial : ℝ) * (T.count S ω : ℝ) ^ k := fun ω => by
      rw [mul_pow]; ring
    simp_rw [heq]
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hmom (div_nonneg (pow_nonneg hs _) hfk.le)).trans
      (le_of_eq ?_)
    rw [mul_pow]
    field_simp
  have hsum : Summable fun k : ℕ =>
      ∫ ω in {ω | T.Retained ω τ}, ‖(s * (T.count S ω : ℝ)) ^ k / (k.factorial : ℝ)‖ ∂T.coins := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun ω => norm_nonneg _)
      (fun k => ?_)
      ((summable_geometric_of_lt_one hsB0 hsB).mul_right (T.coins.real {ω | T.Retained ω τ}))
    simp_rw [Real.norm_of_nonneg (hF_nonneg k _)]
    exact hF_int k
  have hhas := hasSum_integral_of_summable_integral_norm
    (μ := T.coins.restrict {ω | T.Retained ω τ})
    (F := fun (k : ℕ) (ω : N → Bool) => (s * (T.count S ω : ℝ)) ^ k / (k.factorial : ℝ))
    (fun k => Integrable.of_finite) hsum
  have hexp : ∀ ω : N → Bool,
      ∑' k : ℕ, (s * (T.count S ω : ℝ)) ^ k / (k.factorial : ℝ)
        = Real.exp (s * (T.count S ω : ℝ)) := fun ω => by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (s * (T.count S ω : ℝ))).tsum_eq
  simp_rw [hexp] at hhas
  exact hasSum_le hF_int hhas
    ((hasSum_geometric_of_lt_one hsB0 hsB).mul_right (T.coins.real {ω | T.Retained ω τ}))

/-- **Conditional exponential tail bound.** -/
theorem tail_bound {S : Finset N} {hq Λ L : ℝ} (h : T.Spread S hq Λ L) (τ : N) (M : ℝ) :
    T.coins.real ({ω | T.Retained ω τ} ∩ {ω | M ≤ (T.count S ω : ℝ)})
      ≤ 2 * Real.exp (-M / (2 * T.bound S hq Λ L)) * T.coins.real {ω | T.Retained ω τ} := by
  rcases h.bound_nonneg.eq_or_lt with hB0 | hB
  · rw [← hB0, mul_zero, div_zero, Real.exp_zero, mul_one]
    have h1 : T.coins.real ({ω | T.Retained ω τ} ∩ {ω | M ≤ (T.count S ω : ℝ)})
        ≤ T.coins.real {ω | T.Retained ω τ} := measureReal_mono Set.inter_subset_left
    have h2 : 0 ≤ T.coins.real {ω | T.Retained ω τ} := measureReal_nonneg
    linarith
  · refine T.tail_of_mgf_half hB ?_ M
    have hsB : 1 / (2 * T.bound S hq Λ L) * T.bound S hq Λ L = 1 / 2 := by
      field_simp
    have hmgf := T.mgf_bound h τ (s := 1 / (2 * T.bound S hq Λ L)) (by positivity)
      (by rw [hsB]; norm_num)
    have hhalf : (1 - (1 : ℝ) / 2)⁻¹ = 2 := by norm_num
    rw [hsB, hhalf] at hmgf
    exact hmgf

/-- **Total-size tail bound.** For a finite family of target sets, the sum of the numbers of
retained nodes has the same exponential tail at scale `|J| · B`, without a union bound. -/
theorem total_tail_bound {J : Type*} [Fintype J] [Nonempty J] (S : J → Finset N)
    (hq Λ L : J → ℝ) (h : ∀ j, T.Spread (S j) (hq j) (Λ j) (L j)) {B : ℝ} (hB : 0 < B)
    (hBj : ∀ j, T.bound (S j) (hq j) (Λ j) (L j) ≤ B) (τ : N) (M : ℝ) :
    T.coins.real ({ω | T.Retained ω τ} ∩
        {ω | (Fintype.card J : ℝ) * M ≤ ∑ j, (T.count (S j) ω : ℝ)})
      ≤ 2 * Real.exp (-M / (2 * B)) * T.coins.real {ω | T.Retained ω τ} := by
  have hc : (0 : ℝ) < Fintype.card J := Nat.cast_pos.2 Fintype.card_pos
  have hs : 0 < 1 / (2 * B) := by positivity
  -- each moment generating function is at most `2 Pr[τ retained]`
  have hj : ∀ j, ∫ ω in {ω | T.Retained ω τ},
      Real.exp (1 / (2 * B) * (T.count (S j) ω : ℝ)) ∂T.coins
        ≤ 2 * T.coins.real {ω | T.Retained ω τ} := by
    intro j
    have hsBj : 1 / (2 * B) * T.bound (S j) (hq j) (Λ j) (L j) ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left (hBj j) hs.le
      rwa [show 1 / (2 * B) * B = 1 / 2 by field_simp] at this
    have hmgf := T.mgf_bound (h j) τ (s := 1 / (2 * B)) hs.le (by linarith)
    refine hmgf.trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
    rw [show (2 : ℝ) = (1 / 2)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) (by linarith)
  -- Jensen
  have hJ : ∀ ω : N → Bool,
      Real.exp (1 / (2 * B) * (1 / (Fintype.card J : ℝ) * ∑ j, (T.count (S j) ω : ℝ)))
        ≤ ∑ j, 1 / (Fintype.card J : ℝ) * Real.exp (1 / (2 * B) * (T.count (S j) ω : ℝ)) := by
    intro ω
    have hconv := convexOn_exp.map_sum_le (t := Finset.univ)
      (w := fun _ : J => 1 / (Fintype.card J : ℝ))
      (p := fun j => 1 / (2 * B) * (T.count (S j) ω : ℝ)) (fun _ _ => by positivity)
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp)
      (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at hconv
    refine le_of_eq_of_le (congrArg Real.exp ?_) hconv
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hmgf : ∫ ω in {ω | T.Retained ω τ},
      Real.exp (1 / (2 * B) * (1 / (Fintype.card J : ℝ) * ∑ j, (T.count (S j) ω : ℝ))) ∂T.coins
        ≤ 2 * T.coins.real {ω | T.Retained ω τ} := by
    refine (integral_mono Integrable.of_finite Integrable.of_finite hJ).trans ?_
    rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
    simp_rw [integral_const_mul]
    refine (Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hj j) (by positivity)).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have hset : {ω : N → Bool | (Fintype.card J : ℝ) * M ≤ ∑ j, (T.count (S j) ω : ℝ)}
      = {ω | M ≤ 1 / (Fintype.card J : ℝ) * ∑ j, (T.count (S j) ω : ℝ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [one_div, inv_mul_eq_div, le_div_iff₀' hc]
  rw [hset]
  exact T.tail_of_mgf_half hB hmgf M

end WTree

end CountingToSampling

#print axioms CountingToSampling.WTree.coins_retained
#print axioms CountingToSampling.WTree.moment_bound
#print axioms CountingToSampling.WTree.moment_bound_uncond
#print axioms CountingToSampling.WTree.mgf_bound
#print axioms CountingToSampling.WTree.tail_bound
#print axioms CountingToSampling.WTree.total_tail_bound
