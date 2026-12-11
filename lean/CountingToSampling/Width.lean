import CountingToSampling.Traces

/-!
# Width-based bounds on the number of factorizations of a trace

`Indep.WidthLE I ω` says that every set of pairwise independent letters has at most `ω` elements.
This file bounds the factorization number `Indep.FactBound` (see `Traces.lean`) in terms of the
width.

## Route

* **Marked words** (`Marking`).  A marking of a word is a list `m : List (α × Bool)`;
  `m.map Prod.fst` is the word, `Marking.left m` are the letters marked `true`, `Marking.right m`
  the others.  A marking is `Marking.Good` if every unmarked letter is independent of every later
  marked letter.  `Marking.exists_good_marking`: if `u ++ v ~ w` then `w` has a good marking with
  `left ~ u` and `right ~ v`.  (Mark `u` in `u ++ v` and transport the marking along the
  commutations.)
* **Positions** (`Width.posRel`, `Width.marks`).  A marking of `w` is the same as its set of
  marked positions `Width.marks w.length m : Finset (Fin w.length)`; the marking is good iff this
  set is a down-set of the relation `posRel I w i i' := i < i' ∧ ¬ I.rel w[i] w[i']`.
  `Width.factBound_of_card_downsets` reduces a factorization bound to a bound on the number of
  down-sets of size `j`.
* **Stage 1** (`Width.card_downsets_le_sum_choose`): a down-set is determined by the set of its
  maximal elements, which is an antichain; this gives `Indep.factBound_antichain` (W1) and the
  cruder `Indep.factBound_antichain_pow` (W1').
* **Stage 2.**  `Width.dilworth` is Dilworth's theorem for a strict partial order on a finite set
  (Galvin's proof; Mathlib has no Dilworth theorem).  `Width.card_downsets_le_prod`: a down-set
  of size `j` is determined by the sizes of its intersections with all chains but one.
  `Width.card_downsets_le_width` combines the two with the inequality between the arithmetic and
  the geometric mean; this gives `Indep.factBound_width` (W2).  The order on the positions is the
  transitive closure of `posRel` (which is not transitive itself).
* `LNFA.canonTree_spread_antichain`, `LNFA.canonTree_spread_width`: the resulting instances of the
  hypothesis `WTree.Spread` of the moment bound, with the factorization hypothesis of
  `LNFA.canonTree_spread` discharged by W1, resp. W2.

## What is proved, and under which hypotheses

There is no `sorry` and no axiom beyond `propext`, `Classical.choice`, `Quot.sound`.

* W1: `I.WidthLE ω → t.length ≤ n → I.FactBound (∑ k ∈ range (ω + 1), n.choose k) j t`.
* W1': the same with the constant `(n + 1) ^ ω`.
* W2: `1 ≤ ω → I.WidthLE ω → t.length ≤ n → I.FactBound ⌊(n / ω + 1) ^ (ω - 1)⌋₊ j t`.

No finiteness or decidability assumption on the alphabet is needed (a word has finitely many
positions).  The bounds hold for every `j`; W1 and W1' do not use `j`.

## Deviations from the paper argument (none changes the statements)

* The paper labels positions by `(letter, occurrence number)` and uses that equivalent words have
  the same dependence order on labels.  Here a factorization is transported to a marking of the
  chosen representative along the commutations, so positions of different words are never
  compared.
* The chains of Dilworth's theorem are the colour classes of a colouring `f : ι → ℕ` with values
  `< ω`; empty classes are allowed, so no case distinction on the exact width is needed.
-/

open scoped BigOperators

noncomputable section

namespace CountingToSampling

variable {α : Type*}

/-- The width of the concurrent alphabet is at most `ω`: every set of pairwise independent
letters has at most `ω` elements. -/
def Indep.WidthLE (I : Indep α) (ω : ℕ) : Prop :=
  ∀ s : Finset α, (∀ a ∈ s, ∀ b ∈ s, a ≠ b → I.rel a b) → s.card ≤ ω

/-! ## Marked words -/

namespace Marking

/-- The left factor of a marked word: the letters marked `true`. -/
def left (m : List (α × Bool)) : List α := (m.filter fun x => x.2).map Prod.fst

/-- The right factor of a marked word: the letters marked `false`. -/
def right (m : List (α × Bool)) : List α := (m.filter fun x => !x.2).map Prod.fst

/-- A marking is good (the marked letters form a down-set) if every unmarked letter is
independent of every later marked letter. -/
def Good (I : Indep α) (m : List (α × Bool)) : Prop :=
  m.Pairwise fun x y => x.2 = false → y.2 = true → I.rel x.1 y.1

lemma left_append (m₁ m₂ : List (α × Bool)) : left (m₁ ++ m₂) = left m₁ ++ left m₂ := by
  simp [left]

lemma right_append (m₁ m₂ : List (α × Bool)) : right (m₁ ++ m₂) = right m₁ ++ right m₂ := by
  simp [right]

lemma left_cons_true (a : α) (m : List (α × Bool)) : left ((a, true) :: m) = a :: left m := by
  simp [left]

lemma left_cons_false (a : α) (m : List (α × Bool)) : left ((a, false) :: m) = left m := by
  simp [left]

lemma right_cons_true (a : α) (m : List (α × Bool)) : right ((a, true) :: m) = right m := by
  simp [right]

lemma right_cons_false (a : α) (m : List (α × Bool)) :
    right ((a, false) :: m) = a :: right m := by
  simp [right]

lemma left_map_true (u : List α) : left (u.map fun a => (a, true)) = u := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [List.map_cons, left_cons_true, ih]

lemma left_map_false (v : List α) : left (v.map fun a => (a, false)) = [] := by
  induction v with
  | nil => rfl
  | cons a v ih => rw [List.map_cons, left_cons_false, ih]

lemma right_map_true (u : List α) : right (u.map fun a => (a, true)) = [] := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [List.map_cons, right_cons_true, ih]

lemma right_map_false (v : List α) : right (v.map fun a => (a, false)) = v := by
  induction v with
  | nil => rfl
  | cons a v ih => rw [List.map_cons, right_cons_false, ih]

variable {I : Indep α}

/-- Marking the prefix `u` of `u ++ v` is good: no unmarked letter precedes a marked one. -/
lemma good_base (I : Indep α) (u v : List α) :
    Good I ((u.map fun a => (a, true)) ++ v.map fun a => (a, false)) := by
  refine List.pairwise_append.2 ⟨?_, ?_, ?_⟩
  · refine List.pairwise_map.2 (List.pairwise_of_forall fun a b h => ?_)
    exact absurd h (by simp)
  · refine List.pairwise_map.2 (List.pairwise_of_forall fun a b _ h => ?_)
    exact absurd h (by simp)
  · intro x hx y _ hx2 _
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    exact absurd hx2 (by simp)

/-- Swapping two adjacent marked letters whose letters are independent preserves goodness. -/
lemma good_swap {m₁ m₂ : List (α × Bool)} {x y : α × Bool} (hxy : I.rel x.1 y.1)
    (hg : Good I (m₁ ++ x :: y :: m₂)) : Good I (m₁ ++ y :: x :: m₂) := by
  obtain ⟨h1, h2, h3⟩ := List.pairwise_append.1 hg
  obtain ⟨hx, h4⟩ := List.pairwise_cons.1 h2
  obtain ⟨hy, h5⟩ := List.pairwise_cons.1 h4
  refine List.pairwise_append.2
    ⟨h1, List.pairwise_cons.2 ⟨?_, List.pairwise_cons.2 ⟨?_, h5⟩⟩, ?_⟩
  · intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact fun _ _ => I.symm hxy
    · exact hy z hz
  · intro z hz
    exact hx z (List.mem_cons_of_mem _ hz)
  · intro c hc z hz
    refine h3 c hc z ?_
    simp only [List.mem_cons] at hz ⊢
    tauto

/-- Swapping two adjacent marked letters with independent letters changes the left factor by at
most one commutation. -/
lemma left_swap (m₁ m₂ : List (α × Bool)) {x y : α × Bool} (hxy : I.rel x.1 y.1) :
    I.TraceEq (left (m₁ ++ y :: x :: m₂)) (left (m₁ ++ x :: y :: m₂)) := by
  obtain ⟨a, sa⟩ := x
  obtain ⟨b, sb⟩ := y
  rw [left_append, left_append]
  refine Indep.TraceEq.append_left _ ?_
  cases sa <;> cases sb
  · exact Indep.TraceEq.of_eq (by simp only [left_cons_false])
  · exact Indep.TraceEq.of_eq (by simp only [left_cons_false, left_cons_true])
  · exact Indep.TraceEq.of_eq (by simp only [left_cons_false, left_cons_true])
  · simp only [left_cons_true]
    exact Indep.TraceEq.of_step (Indep.Step.swap [] _ (I.symm hxy))

/-- Swapping two adjacent marked letters with independent letters changes the right factor by at
most one commutation. -/
lemma right_swap (m₁ m₂ : List (α × Bool)) {x y : α × Bool} (hxy : I.rel x.1 y.1) :
    I.TraceEq (right (m₁ ++ y :: x :: m₂)) (right (m₁ ++ x :: y :: m₂)) := by
  obtain ⟨a, sa⟩ := x
  obtain ⟨b, sb⟩ := y
  rw [right_append, right_append]
  refine Indep.TraceEq.append_left _ ?_
  cases sa <;> cases sb
  · simp only [right_cons_false]
    exact Indep.TraceEq.of_step (Indep.Step.swap [] _ (I.symm hxy))
  · exact Indep.TraceEq.of_eq (by simp only [right_cons_false, right_cons_true])
  · exact Indep.TraceEq.of_eq (by simp only [right_cons_false, right_cons_true])
  · exact Indep.TraceEq.of_eq (by simp only [right_cons_true])

/-- `Splits I u v w`: the word `w` has a good marking whose left factor is equivalent to `u` and
whose right factor is equivalent to `v`. -/
def Splits (I : Indep α) (u v w : List α) : Prop :=
  ∃ m : List (α × Bool), m.map Prod.fst = w ∧ Good I m ∧
    I.TraceEq (left m) u ∧ I.TraceEq (right m) v

/-- A commutation transports a good marking to a good marking. -/
lemma Splits.step {u v x y : List α} (h : I.Step x y) (hx : Splits I u v x) :
    Splits I u v y := by
  obtain ⟨p, q, hab⟩ := h
  obtain ⟨m, hm, hg, hl, hr⟩ := hx
  obtain ⟨m₁, m', rfl, rfl, h2⟩ := List.map_eq_append_iff.1 hm
  obtain ⟨x, m'', rfl, rfl, h3⟩ := List.map_eq_cons_iff.1 h2
  obtain ⟨y, m₂, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 h3
  exact ⟨m₁ ++ y :: x :: m₂, by simp, good_swap hab hg, (left_swap m₁ m₂ hab).trans hl,
    (right_swap m₁ m₂ hab).trans hr⟩

lemma Splits.congr {u v x y : List α} (h : I.TraceEq x y) :
    Splits I u v x ↔ Splits I u v y := by
  induction h with
  | rel x y h => exact ⟨Splits.step h, Splits.step h.symm⟩
  | refl x => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **Every factorization comes from a good marking of any representative.**  If `u ++ v ~ w`
then `w` has a good marking `m` with `left m ~ u` and `right m ~ v`. -/
theorem exists_good_marking {u v w : List α} (h : I.TraceEq (u ++ v) w) :
    ∃ m : List (α × Bool), m.map Prod.fst = w ∧ Good I m ∧
      I.TraceEq (left m) u ∧ I.TraceEq (right m) v := by
  refine (Splits.congr h).1 ⟨(u.map fun a => (a, true)) ++ v.map fun a => (a, false), ?_,
    good_base I u v, ?_, ?_⟩
  · simp [Function.comp_def]
  · rw [left_append, left_map_true, left_map_false, List.append_nil]
    exact Indep.TraceEq.refl _
  · rw [right_append, right_map_true, right_map_false, List.nil_append]
    exact Indep.TraceEq.refl _

end Marking

/-! ## Down-sets of a relation on a finite type -/

namespace Width

section Abstract

variable {ι : Type*}

/-- `J` is a down-set of the relation `r` (read `r a b` as "`a` is below `b`"). -/
def IsDownSet (r : ι → ι → Prop) (J : Finset ι) : Prop := ∀ a b, r a b → b ∈ J → a ∈ J

/-- `A` is an antichain of the relation `r`: no two of its elements are related. -/
def IsAC (r : ι → ι → Prop) (A : Finset ι) : Prop := ∀ a ∈ A, ∀ b ∈ A, ¬ r a b

open Classical in
/-- The set of maximal elements of `J`. -/
def maxOf (r : ι → ι → Prop) (J : Finset ι) : Finset ι := J.filter fun a => ∀ b ∈ J, ¬ r a b

lemma mem_maxOf {r : ι → ι → Prop} {J : Finset ι} {a : ι} :
    a ∈ maxOf r J ↔ a ∈ J ∧ ∀ b ∈ J, ¬ r a b := by
  simp [maxOf]

lemma maxOf_subset (r : ι → ι → Prop) (J : Finset ι) : maxOf r J ⊆ J :=
  fun _ ha => (mem_maxOf.1 ha).1

lemma isAC_maxOf (r : ι → ι → Prop) (J : Finset ι) : IsAC r (maxOf r J) :=
  fun _ ha b hb => (mem_maxOf.1 ha).2 b (maxOf_subset r J hb)

/-- A down-set that contains the maximal elements of `J` contains `J`. -/
lemma subset_of_maxOf_subset {r : ι → ι → Prop} (hwf : WellFounded (Function.swap r))
    {J J' : Finset ι} (hJ' : IsDownSet r J') (hmax : maxOf r J ⊆ J') : J ⊆ J' := by
  intro a
  induction a using hwf.induction with
  | _ a ih =>
    intro ha
    by_cases hm : ∃ b ∈ J, r a b
    · obtain ⟨b, hb, hab⟩ := hm
      exact hJ' a b hab (ih b hab hb)
    · exact hmax (mem_maxOf.2 ⟨ha, fun b hb hab => hm ⟨b, hb, hab⟩⟩)

/-- A down-set is determined by the set of its maximal elements. -/
lemma eq_of_maxOf_eq {r : ι → ι → Prop} (hwf : WellFounded (Function.swap r))
    {J J' : Finset ι} (hJ : IsDownSet r J) (hJ' : IsDownSet r J')
    (h : maxOf r J = maxOf r J') : J = J' :=
  Finset.Subset.antisymm
    (subset_of_maxOf_subset hwf hJ' (h ▸ maxOf_subset r J'))
    (subset_of_maxOf_subset hwf hJ (h ▸ maxOf_subset r J))

/-- **Antichain bound for down-sets.**  If every antichain has at most `ω` elements, then the
number of down-sets is at most the number of subsets with at most `ω` elements. -/
theorem card_downsets_le_sum_choose [Fintype ι] (r : ι → ι → Prop)
    (hwf : WellFounded (Function.swap r)) (ω : ℕ)
    (hω : ∀ A : Finset ι, IsAC r A → A.card ≤ ω)
    (𝒟 : Finset (Finset ι)) (h𝒟 : ∀ J ∈ 𝒟, IsDownSet r J) :
    𝒟.card ≤ ∑ k ∈ Finset.range (ω + 1), (Fintype.card ι).choose k := by
  classical
  calc 𝒟.card
      ≤ ((Finset.range (ω + 1)).biUnion fun k =>
          Finset.powersetCard k (Finset.univ : Finset ι)).card := by
        refine Finset.card_le_card_of_injOn (maxOf r) ?_ ?_
        · intro J _
          refine Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨(maxOf r J).card, ?_, ?_⟩)
          · exact Finset.mem_range.2 (Nat.lt_succ_of_le (hω _ (isAC_maxOf r J)))
          · exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, rfl⟩
        · intro J hJ J' hJ' h
          exact eq_of_maxOf_eq hwf (h𝒟 J hJ) (h𝒟 J' hJ') h
    _ ≤ ∑ k ∈ Finset.range (ω + 1),
          (Finset.powersetCard k (Finset.univ : Finset ι)).card := Finset.card_biUnion_le
    _ = ∑ k ∈ Finset.range (ω + 1), (Fintype.card ι).choose k := by
        simp only [Finset.card_powersetCard, Finset.card_univ]

/-! ### Dilworth's theorem -/

/-- A nonempty finite set has a maximal element for a strict partial order. -/
lemma exists_maximal_of_nonempty {r : ι → ι → Prop} (hirr : ∀ a, ¬ r a a)
    (htr : ∀ a b c, r a b → r b c → r a c) {s : Finset ι} (hs : s.Nonempty) :
    ∃ a ∈ s, ∀ b ∈ s, ¬ r a b := by
  classical
  obtain ⟨a, ha, hmax⟩ :=
    Finset.exists_max_image s (fun a => (s.filter fun c => r c a).card) hs
  refine ⟨a, ha, fun b hb hab => ?_⟩
  have hlt : (s.filter fun c => r c a).card < (s.filter fun c => r c b).card := by
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).2 ?_)
    · intro c hc
      obtain ⟨hc1, hc2⟩ := Finset.mem_filter.1 hc
      exact Finset.mem_filter.2 ⟨hc1, htr c a b hc2 hab⟩
    · exact ⟨a, Finset.mem_filter.2 ⟨ha, hab⟩, fun h => hirr a (Finset.mem_filter.1 h).2⟩
  exact absurd (hmax b hb) (not_le.2 hlt)

/-- `f` colours the set `s` with the colours `0, …, k - 1` so that every colour class is a chain
of the relation `r`. -/
def ChainCol (r : ι → ι → Prop) (s : Finset ι) (k : ℕ) (f : ι → ℕ) : Prop :=
  (∀ a ∈ s, f a < k) ∧ ∀ a ∈ s, ∀ b ∈ s, f a = f b → a = b ∨ r a b ∨ r b a

/-- **Dilworth's theorem** for a strict partial order `r` on a finite set `s`: if every antichain
contained in `s` has at most `ω` elements, then `s` is the union of `ω` chains (some possibly
empty), given as the colour classes of a colouring `f` with values `< ω`.  The proof is
Galvin's: remove a maximal element and induct. -/
theorem dilworth {r : ι → ι → Prop} (hirr : ∀ a, ¬ r a a)
    (htr : ∀ a b c, r a b → r b c → r a c) (s : Finset ι) :
    ∀ ω : ℕ, (∀ A ⊆ s, IsAC r A → A.card ≤ ω) → ∃ f : ι → ℕ, ChainCol r s ω f := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    intro ω hω
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨fun _ => 0, fun a ha => absurd ha (Finset.notMem_empty a),
        fun a ha => absurd ha (Finset.notMem_empty a)⟩
    obtain ⟨a, ha, hamax⟩ := exists_maximal_of_nonempty hirr htr hs
    have : Nonempty ι := ⟨a⟩
    -- the set `P` obtained by removing the maximal element `a`
    obtain ⟨P, hPdef⟩ : ∃ P, P = s.erase a := ⟨_, rfl⟩
    have hmemP : ∀ x, x ∈ P ↔ x ≠ a ∧ x ∈ s := fun x => by rw [hPdef, Finset.mem_erase]
    have hPs : P ⊂ s := hPdef ▸ Finset.erase_ssubset ha
    -- a largest antichain `A₀` of `P`, of size `k`
    obtain ⟨A₀, hA₀mem, hA₀max⟩ := Finset.exists_max_image (P.powerset.filter (IsAC r))
      Finset.card ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset P,
        fun a ha => absurd ha (Finset.notMem_empty a)⟩⟩
    obtain ⟨hA₀P, hA₀⟩ : A₀ ⊆ P ∧ IsAC r A₀ := by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hA₀mem
      exact ⟨Finset.mem_powerset.1 h1, h2⟩
    obtain ⟨k, hk⟩ : ∃ k, k = A₀.card := ⟨_, rfl⟩
    have hkmax : ∀ A ⊆ P, IsAC r A → A.card ≤ k := fun A hA hAC =>
      hk ▸ hA₀max A (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hA, hAC⟩)
    have hkω : k ≤ ω := hk ▸ hω A₀ (hA₀P.trans hPs.subset) hA₀
    obtain ⟨f, hf1, hf2⟩ := ih P hPs k hkmax
    -- every antichain of size `k` in `P` meets every colour class
    have hmeet : ∀ A ⊆ P, IsAC r A → A.card = k → ∀ i < k, ∃ x ∈ A, f x = i := by
      intro A hA hAC hAk i hi
      have hinj : Set.InjOn f (A : Set ι) := by
        intro x hx y hy hxy
        rcases hf2 x (hA hx) y (hA hy) hxy with h | h | h
        · exact h
        · exact absurd h (hAC x hx y hy)
        · exact absurd h (hAC y hy x hx)
      have himg : A.image f = Finset.range k := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro c hc
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hc
          exact Finset.mem_range.2 (hf1 x (hA hx))
        · rw [Finset.card_image_of_injOn hinj, Finset.card_range, hAk]
      have hi' : i ∈ A.image f := by rw [himg]; exact Finset.mem_range.2 hi
      obtain ⟨x, hx, hxi⟩ := Finset.mem_image.1 hi'
      exact ⟨x, hx, hxi⟩
    -- the greatest element `g i` of colour `i` that lies in an antichain of size `k`
    have hg : ∀ i < k, ∃ x, x ∈ P ∧ f x = i ∧ (∃ A ⊆ P, IsAC r A ∧ A.card = k ∧ x ∈ A) ∧
        ∀ y ∈ P, f y = i → (∃ A ⊆ P, IsAC r A ∧ A.card = k ∧ y ∈ A) → y = x ∨ r y x := by
      intro i hi
      have hUne : (P.filter fun x => f x = i ∧
          ∃ A ⊆ P, IsAC r A ∧ A.card = k ∧ x ∈ A).Nonempty := by
        obtain ⟨x, hx, hxi⟩ := hmeet A₀ hA₀P hA₀ hk.symm i hi
        exact ⟨x, Finset.mem_filter.2 ⟨hA₀P hx, hxi, A₀, hA₀P, hA₀, hk.symm, hx⟩⟩
      obtain ⟨x, hxU, hxmax⟩ := exists_maximal_of_nonempty hirr htr hUne
      obtain ⟨hxP, hxi, hxA⟩ := Finset.mem_filter.1 hxU
      refine ⟨x, hxP, hxi, hxA, fun y hyP hyi hyA => ?_⟩
      rcases hf2 y hyP x hxP (hyi.trans hxi.symm) with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h (hxmax y (Finset.mem_filter.2 ⟨hyP, hyi, hyA⟩))
    choose! g hgP hgf hgA hgmax using hg
    -- the elements `g i` form an antichain
    have hgAC : ∀ i < k, ∀ j < k, i ≠ j → ¬ r (g j) (g i) := by
      intro i hi j hj hij hr
      obtain ⟨A, hAP, hAC, hAk, hgiA⟩ := hgA i hi
      obtain ⟨y, hyA, hyj⟩ := hmeet A hAP hAC hAk j hj
      have hyi : r y (g i) := by
        rcases hgmax j hj y (hAP hyA) hyj ⟨A, hAP, hAC, hAk, hyA⟩ with rfl | hy
        · exact hr
        · exact htr _ _ _ hy hr
      exact hAC y hyA (g i) hgiA hyi
    by_cases hcase : ∃ i < k, r (g i) a
    · -- some `g i` is below `a`: remove the chain `K = {a} ∪ {z of colour i, z ≤ g i}`
      obtain ⟨i, hi, hia⟩ := hcase
      obtain ⟨K, hKdef⟩ : ∃ K, K = insert a (P.filter fun z => f z = i ∧ (z = g i ∨ r z (g i))) :=
        ⟨_, rfl⟩
      have hmemK : ∀ x, x ∈ K ↔ x = a ∨ (x ∈ P ∧ f x = i ∧ (x = g i ∨ r x (g i))) := fun x => by
        rw [hKdef, Finset.mem_insert, Finset.mem_filter]
      have haK : a ∈ K := (hmemK a).2 (Or.inl rfl)
      have hsK : s \ K ⊂ s := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.sdiff_subset, fun h => ?_⟩
        have ha' : a ∈ s \ K := by rw [h]; exact ha
        exact (Finset.mem_sdiff.1 ha').2 haK
      have hwidth : ∀ B ⊆ s \ K, IsAC r B → B.card ≤ k - 1 := by
        intro B hB hBAC
        have hBP : B ⊆ P := by
          intro x hx
          have hx' := Finset.mem_sdiff.1 (hB hx)
          exact (hmemP x).2 ⟨fun h => hx'.2 (h ▸ haK), hx'.1⟩
        have hBk := hkmax B hBP hBAC
        by_contra hlt
        have hBk' : B.card = k := by omega
        obtain ⟨y, hyB, hyi⟩ := hmeet B hBP hBAC hBk' i hi
        have hy := hgmax i hi y (hBP hyB) hyi ⟨B, hBP, hBAC, hBk', hyB⟩
        exact (Finset.mem_sdiff.1 (hB hyB)).2 ((hmemK y).2 (Or.inr ⟨hBP hyB, hyi, hy⟩))
      obtain ⟨f₂, hf₂1, hf₂2⟩ := ih (s \ K) hsK (k - 1) hwidth
      have hbelow : ∀ x ∈ K, x ≠ a → x ∈ P ∧ f x = i ∧ r x a := by
        intro x hx hxa
        rcases (hmemK x).1 hx with h | ⟨h1, h2, h3⟩
        · exact absurd h hxa
        · refine ⟨h1, h2, ?_⟩
          rcases h3 with rfl | h3
          · exact hia
          · exact htr _ _ _ h3 hia
      refine ⟨fun x => if x ∈ K then k - 1 else f₂ x, ?_, ?_⟩
      · intro x hx
        by_cases hxK : x ∈ K
        · simp only [hxK, ↓reduceIte]
          omega
        · simp only [hxK, ↓reduceIte]
          have := hf₂1 x (Finset.mem_sdiff.2 ⟨hx, hxK⟩)
          omega
      · intro x hx y hy hxy
        by_cases hxK : x ∈ K <;> by_cases hyK : y ∈ K
        · by_cases hxa : x = a <;> by_cases hya : y = a
          · exact Or.inl (hxa.trans hya.symm)
          · exact Or.inr (Or.inr (hxa ▸ (hbelow y hyK hya).2.2))
          · exact Or.inr (Or.inl (hya ▸ (hbelow x hxK hxa).2.2))
          · obtain ⟨hx1, hx2, -⟩ := hbelow x hxK hxa
            obtain ⟨hy1, hy2, -⟩ := hbelow y hyK hya
            exact hf2 x hx1 y hy1 (hx2.trans hy2.symm)
        · simp only [hxK, hyK, ↓reduceIte] at hxy
          have := hf₂1 y (Finset.mem_sdiff.2 ⟨hy, hyK⟩)
          omega
        · simp only [hxK, hyK, ↓reduceIte] at hxy
          have := hf₂1 x (Finset.mem_sdiff.2 ⟨hx, hxK⟩)
          omega
        · simp only [hxK, hyK, ↓reduceIte] at hxy
          exact hf₂2 x (Finset.mem_sdiff.2 ⟨hx, hxK⟩) y (Finset.mem_sdiff.2 ⟨hy, hyK⟩) hxy
    · -- no `g i` is below `a`: the `g i` and `a` form an antichain of size `k + 1`
      have hginj : Set.InjOn g (Finset.range k : Set ℕ) := by
        intro i hi j hj hij
        have hi' := Finset.mem_range.1 (Finset.mem_coe.1 hi)
        have hj' := Finset.mem_range.1 (Finset.mem_coe.1 hj)
        rw [← hgf i hi', ← hgf j hj', hij]
      have hanot : a ∉ (Finset.range k).image g := by
        intro h
        obtain ⟨i, hi, hia⟩ := Finset.mem_image.1 h
        exact ((hmemP (g i)).1 (hgP i (Finset.mem_range.1 hi))).1 hia
      have hAC : IsAC r (insert a ((Finset.range k).image g)) := by
        intro x hx y hy hxy
        rcases Finset.mem_insert.1 hx with hxa | hx' <;>
          rcases Finset.mem_insert.1 hy with hya | hy'
        · rw [hxa, hya] at hxy
          exact hirr _ hxy
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy'
          rw [hxa] at hxy
          exact hamax _ (((hmemP _).1 (hgP j (Finset.mem_range.1 hj))).2) hxy
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx'
          rw [hya] at hxy
          exact hcase ⟨i, Finset.mem_range.1 hi, hxy⟩
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx'
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy'
          by_cases hij : i = j
          · rw [hij] at hxy
            exact hirr _ hxy
          · exact hgAC j (Finset.mem_range.1 hj) i (Finset.mem_range.1 hi) (Ne.symm hij) hxy
      have hsub : insert a ((Finset.range k).image g) ⊆ s := by
        intro x hx
        rcases Finset.mem_insert.1 hx with hxa | hx'
        · rw [hxa]
          exact ha
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx'
          exact ((hmemP _).1 (hgP i (Finset.mem_range.1 hi))).2
      have hk1 : k + 1 ≤ ω := by
        have := hω _ hsub hAC
        rwa [Finset.card_insert_of_notMem hanot, Finset.card_image_of_injOn hginj,
          Finset.card_range] at this
      refine ⟨fun x => if x = a then k else f x, ?_, ?_⟩
      · intro x hx
        by_cases hxa : x = a
        · simp only [hxa, ↓reduceIte]
          omega
        · simp only [hxa, ↓reduceIte]
          have := hf1 x ((hmemP x).2 ⟨hxa, hx⟩)
          omega
      · intro x hx y hy hxy
        by_cases hxa : x = a <;> by_cases hya : y = a
        · exact Or.inl (hxa.trans hya.symm)
        · simp only [hxa, hya, ↓reduceIte] at hxy
          have := hf1 y ((hmemP y).2 ⟨hya, hy⟩)
          omega
        · simp only [hxa, hya, ↓reduceIte] at hxy
          have := hf1 x ((hmemP x).2 ⟨hxa, hx⟩)
          omega
        · simp only [hxa, hya, ↓reduceIte] at hxy
          exact hf2 x ((hmemP x).2 ⟨hxa, hx⟩) y ((hmemP y).2 ⟨hya, hy⟩) hxy

/-! ### Counting down-sets along a chain decomposition -/

/-- Two down-sets that meet a chain (a colour class of `f`) in the same number of elements meet
it in the same set: both intersections are initial segments of the chain. -/
lemma filter_eq_of_card_eq {r : ι → ι → Prop} {f : ι → ℕ}
    (hchain : ∀ a b, f a = f b → a = b ∨ r a b ∨ r b a) {J J' : Finset ι}
    (hJ : IsDownSet r J) (hJ' : IsDownSet r J') (i : ℕ)
    (hc : (J.filter fun a => f a = i).card = (J'.filter fun a => f a = i).card) :
    (J.filter fun a => f a = i) = J'.filter fun a => f a = i := by
  by_cases hsub : (J.filter fun a => f a = i) ⊆ J'.filter fun a => f a = i
  · exact Finset.eq_of_subset_of_card_le hsub hc.ge
  · obtain ⟨x, hx, hx'⟩ := Finset.not_subset.1 hsub
    obtain ⟨hxJ, hxi⟩ := Finset.mem_filter.1 hx
    refine (Finset.eq_of_subset_of_card_le ?_ hc.le).symm
    intro y hy
    obtain ⟨hyJ', hyi⟩ := Finset.mem_filter.1 hy
    rcases hchain y x (hyi.trans hxi.symm) with h | h | h
    · rw [h]
      exact hx
    · exact Finset.mem_filter.2 ⟨hJ y x h hxJ, hyi⟩
    · exact absurd (Finset.mem_filter.2 ⟨hJ' x y h hyJ', hxi⟩) hx'

/-- **Counting down-sets along a chain decomposition.**  If `ι` is the union of `ω` chains (the
colour classes of `f`), then a down-set of size `j` is determined by the sizes of its
intersections with all chains but one (`i₀`).  Hence the number of down-sets of size `j` is at
most the product of `|C_i| + 1` over the other chains. -/
theorem card_downsets_le_prod [Fintype ι] {r : ι → ι → Prop} {ω : ℕ} (f : ι → ℕ)
    (hf : ∀ a, f a < ω) (hchain : ∀ a b, f a = f b → a = b ∨ r a b ∨ r b a) (i₀ : ℕ)
    (hi₀ : i₀ < ω) (j : ℕ) (𝒟 : Finset (Finset ι))
    (h𝒟 : ∀ J ∈ 𝒟, IsDownSet r J ∧ J.card = j) :
    𝒟.card ≤ ∏ i ∈ (Finset.range ω).erase i₀,
      ((Finset.univ.filter fun a => f a = i).card + 1) := by
  classical
  have hcardpi : (((Finset.range ω).erase i₀).pi fun i =>
      Finset.range ((Finset.univ.filter fun a => f a = i).card + 1)).card =
      ∏ i ∈ (Finset.range ω).erase i₀, ((Finset.univ.filter fun a => f a = i).card + 1) := by
    rw [Finset.card_pi]
    exact Finset.prod_congr rfl fun i _ => Finset.card_range _
  rw [← hcardpi]
  have hfib : ∀ J : Finset ι,
      J.card = ∑ i ∈ Finset.range ω, (J.filter fun a => f a = i).card := fun J =>
    Finset.card_eq_sum_card_fiberwise fun a _ => Finset.mem_coe.2 (Finset.mem_range.2 (hf a))
  refine Finset.card_le_card_of_injOn
    (fun J i _ => (J.filter fun a => f a = i).card) ?_ ?_
  · intro J _
    refine Finset.mem_coe.2 (Finset.mem_pi.2 fun i _ =>
      Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.card_le_card ?_)))
    exact Finset.filter_subset_filter _ (Finset.subset_univ J)
  · intro J hJ J' hJ' h
    have hne : ∀ i ∈ (Finset.range ω).erase i₀,
        (J.filter fun a => f a = i).card = (J'.filter fun a => f a = i).card :=
      fun i hi => congrFun (congrFun h i) hi
    have h0 : (J.filter fun a => f a = i₀).card = (J'.filter fun a => f a = i₀).card := by
      have e1 := hfib J
      have e2 := hfib J'
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 hi₀)] at e1 e2
      rw [Finset.sum_congr rfl hne, (h𝒟 J hJ).2] at e1
      rw [(h𝒟 J' hJ').2] at e2
      omega
    have hall : ∀ i < ω, (J.filter fun a => f a = i) = J'.filter fun a => f a = i := by
      intro i hi
      by_cases hii : i = i₀
      · rw [hii]
        exact filter_eq_of_card_eq hchain (h𝒟 J hJ).1 (h𝒟 J' hJ').1 _ h0
      · exact filter_eq_of_card_eq hchain (h𝒟 J hJ).1 (h𝒟 J' hJ').1 _
          (hne i (Finset.mem_erase.2 ⟨hii, Finset.mem_range.2 hi⟩))
    ext a
    constructor
    · intro ha
      have h1 : a ∈ J'.filter fun b => f b = f a := by
        rw [← hall (f a) (hf a)]
        exact Finset.mem_filter.2 ⟨ha, rfl⟩
      exact (Finset.mem_filter.1 h1).1
    · intro ha
      have h1 : a ∈ J.filter fun b => f b = f a := by
        rw [hall (f a) (hf a)]
        exact Finset.mem_filter.2 ⟨ha, rfl⟩
      exact (Finset.mem_filter.1 h1).1

/-- The inequality between the arithmetic and the geometric mean, in the form
`∏ (x_i + 1) ≤ ((∑ x_i) / m + 1) ^ m`. -/
lemma prod_add_one_le {κ : Type*} (E : Finset κ) (x : κ → ℝ) (hx : ∀ i ∈ E, 0 ≤ x i) :
    ∏ i ∈ E, (x i + 1) ≤ ((∑ i ∈ E, x i) / E.card + 1) ^ E.card := by
  rcases E.eq_empty_or_nonempty with rfl | hE
  · simp
  have hm : E.card ≠ 0 := Finset.card_ne_zero.2 hE
  have hm' : (0 : ℝ) < E.card := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hpos : ∀ i ∈ E, 0 ≤ x i + 1 := fun i hi => by have := hx i hi; linarith
  have key := Real.geom_mean_le_arith_mean E (fun _ => (1 : ℝ)) (fun i => x i + 1)
    (fun _ _ => zero_le_one) (by simpa using hm') hpos
  have hsum : ∑ i ∈ E, (x i + 1) = ∑ i ∈ E, x i + E.card := by
    rw [Finset.sum_add_distrib]
    simp
  simp only [Real.rpow_one, Finset.sum_const, nsmul_eq_mul, mul_one, one_mul, hsum] at key
  have h2 := pow_le_pow_left₀ (Real.rpow_nonneg (Finset.prod_nonneg hpos) _) key E.card
  rw [Real.rpow_inv_natCast_pow (Finset.prod_nonneg hpos) hm] at h2
  calc ∏ i ∈ E, (x i + 1) ≤ ((∑ i ∈ E, x i + E.card) / E.card) ^ E.card := h2
    _ = ((∑ i ∈ E, x i) / E.card + 1) ^ E.card := by
      congr 1
      field_simp

/-- The arithmetic behind the Dilworth bound: if `N = c₀ + ∑ i ∈ E, c i` with `|E| = m` and
`N ≤ (m + 1) c₀` (the dropped term is a largest one), then
`∏ i ∈ E, (c i + 1) ≤ (N / (m + 1) + 1) ^ m`. -/
lemma prod_le_of_largest {κ : Type*} (m : ℕ) (E : Finset κ) (hE : E.card = m) (c : κ → ℕ)
    (c₀ N : ℕ) (hsplit : c₀ + ∑ i ∈ E, c i = N) (hN : N ≤ (m + 1) * c₀) :
    ((∏ i ∈ E, (c i + 1) : ℕ) : ℝ) ≤ ((N : ℝ) / ((m + 1 : ℕ) : ℝ) + 1) ^ m := by
  have h2 := prod_add_one_le E (fun i => (c i : ℝ)) fun i _ => Nat.cast_nonneg _
  rw [hE] at h2
  have hN' : (N : ℝ) ≤ ((m : ℝ) + 1) * (c₀ : ℝ) := by exact_mod_cast hN
  have hsplit' : (c₀ : ℝ) + ∑ i ∈ E, (c i : ℝ) = N := by exact_mod_cast hsplit
  have hS : 0 ≤ ∑ i ∈ E, (c i : ℝ) := Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
  have hdiv : (∑ i ∈ E, (c i : ℝ)) / m ≤ (N : ℝ) / ((m + 1 : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos m with hm0 | hm0
    · rw [hm0, Nat.cast_zero, div_zero]
      positivity
    · have hmpos : (0 : ℝ) < m := by exact_mod_cast hm0
      have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      rw [div_le_div_iff₀ hmpos hm1]
      push_cast
      nlinarith [hN', hsplit', hS]
  have h0 : 0 ≤ (∑ i ∈ E, (c i : ℝ)) / m + 1 := by positivity
  calc ((∏ i ∈ E, (c i + 1) : ℕ) : ℝ) = ∏ i ∈ E, ((c i : ℝ) + 1) := by push_cast; rfl
    _ ≤ ((∑ i ∈ E, (c i : ℝ)) / m + 1) ^ m := h2
    _ ≤ ((N : ℝ) / ((m + 1 : ℕ) : ℝ) + 1) ^ m := pow_le_pow_left₀ h0 (add_le_add hdiv le_rfl) m

/-- **Dilworth bound for down-sets.**  Let `r` be a strict partial order on a finite type with
`n` elements in which every antichain has at most `ω ≥ 1` elements.  Then the number of down-sets
of size `j` is at most `(n / ω + 1) ^ (ω - 1)`. -/
theorem card_downsets_le_width [Fintype ι] {r : ι → ι → Prop} (hirr : ∀ a, ¬ r a a)
    (htr : ∀ a b c, r a b → r b c → r a c) {ω : ℕ} (hω1 : 1 ≤ ω)
    (hω : ∀ A : Finset ι, IsAC r A → A.card ≤ ω) (j : ℕ) (𝒟 : Finset (Finset ι))
    (h𝒟 : ∀ J ∈ 𝒟, IsDownSet r J ∧ J.card = j) :
    (𝒟.card : ℝ) ≤ ((Fintype.card ι : ℝ) / ω + 1) ^ (ω - 1) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, ω = m + 1 := ⟨ω - 1, by omega⟩
  obtain ⟨f, hf1, hf2⟩ := dilworth hirr htr Finset.univ (m + 1) fun A _ => hω A
  have hf : ∀ a, f a < m + 1 := fun a => hf1 a (Finset.mem_univ a)
  have hchain : ∀ a b, f a = f b → a = b ∨ r a b ∨ r b a := fun a b =>
    hf2 a (Finset.mem_univ a) b (Finset.mem_univ b)
  -- the sizes of the chains, and a largest chain `i₀`
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ, c = fun i => (Finset.univ.filter fun a => f a = i).card :=
    ⟨_, rfl⟩
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image (Finset.range (m + 1)) c
    ⟨0, Finset.mem_range.2 hω1⟩
  have hsum : Fintype.card ι = ∑ i ∈ Finset.range (m + 1), c i := by
    rw [← Finset.card_univ, hc]
    exact Finset.card_eq_sum_card_fiberwise fun a _ =>
      Finset.mem_coe.2 (Finset.mem_range.2 (hf a))
  have hN : Fintype.card ι ≤ (m + 1) * c i₀ := by
    have h := Finset.sum_le_card_nsmul (Finset.range (m + 1)) c (c i₀) hmax
    rwa [Finset.card_range, smul_eq_mul, ← hsum] at h
  have hsplit : c i₀ + ∑ i ∈ (Finset.range (m + 1)).erase i₀, c i = Fintype.card ι := by
    rw [hsum]
    exact Finset.add_sum_erase (Finset.range (m + 1)) c hi₀
  have hE : ((Finset.range (m + 1)).erase i₀).card = m := by
    rw [Finset.card_erase_of_mem hi₀, Finset.card_range, Nat.add_sub_cancel]
  have h1 : 𝒟.card ≤ ∏ i ∈ (Finset.range (m + 1)).erase i₀, (c i + 1) := by
    rw [hc]
    exact card_downsets_le_prod f hf hchain i₀ (Finset.mem_range.1 hi₀) j 𝒟 h𝒟
  rw [Nat.add_sub_cancel]
  exact (Nat.cast_le.2 h1).trans (prod_le_of_largest m _ hE c (c i₀) _ hsplit hN)

end Abstract

/-! ## The positions of a word -/

variable {I : Indep α}

/-- The dependence relation on the positions of a word: `i` is before `i'` and their letters are
dependent or equal. -/
def posRel (I : Indep α) (w : List α) (i i' : Fin w.length) : Prop :=
  i < i' ∧ ¬ I.rel (w.get i) (w.get i')

lemma posRel_wf (I : Indep α) (w : List α) : WellFounded (Function.swap (posRel I w)) :=
  Subrelation.wf (r := (· > ·)) (fun h => h.1) wellFounded_gt

/-- The letters at the positions of an antichain are pairwise independent, hence an antichain of
positions has at most `ω` elements. -/
lemma card_le_of_isAC {ω : ℕ} (hI : I.WidthLE ω) (w : List α) (A : Finset (Fin w.length))
    (hA : IsAC (posRel I w) A) : A.card ≤ ω := by
  classical
  have hrel : ∀ i ∈ A, ∀ i' ∈ A, i ≠ i' → I.rel (w.get i) (w.get i') := by
    intro i hi i' hi' hne
    rcases lt_or_gt_of_ne hne with h | h
    · by_contra hn
      exact hA i hi i' hi' ⟨h, hn⟩
    · by_contra hn
      exact hA i' hi' i hi ⟨h, fun h' => hn (I.symm h')⟩
  have hinj : Set.InjOn w.get (A : Set (Fin w.length)) := by
    intro i hi i' hi' heq
    by_contra hne
    have := hrel i hi i' hi' hne
    rw [heq] at this
    exact I.irrefl _ this
  rw [← Finset.card_image_of_injOn hinj]
  refine hI _ fun a ha b hb hab => ?_
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨i', hi', rfl⟩ := Finset.mem_image.1 hb
  exact hrel i hi i' hi' fun h => hab (h ▸ rfl)

/-- The set of marked positions of a marking, as a set of positions of a word of length `n`. -/
def marks (n : ℕ) (m : List (α × Bool)) : Finset (Fin n) :=
  Finset.univ.filter fun i => (m[i.1]?).map Prod.snd = some true

lemma mem_marks {n : ℕ} {m : List (α × Bool)} {i : Fin n} (h : i.1 < m.length) :
    i ∈ marks n m ↔ (m[i.1]).2 = true := by
  simp [marks, List.getElem?_eq_getElem h]

/-- A marking of `w` is determined by its set of marked positions. -/
lemma eq_of_marks_eq {w : List α} {m m' : List (α × Bool)} (hm : m.map Prod.fst = w)
    (hm' : m'.map Prod.fst = w) (h : marks w.length m = marks w.length m') : m = m' := by
  have hl : m.length = w.length := by rw [← hm, List.length_map]
  have hl' : m'.length = w.length := by rw [← hm', List.length_map]
  refine List.ext_getElem (hl.trans hl'.symm) fun i h₁ h₂ => ?_
  have e1 : (m[i]).1 = (m'[i]).1 := by
    have a1 : (m.map Prod.fst)[i]? = (m'.map Prod.fst)[i]? := by rw [hm, hm']
    simpa [List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂] using a1
  have e2 : (m[i]).2 = (m'[i]).2 := by
    have b1 := mem_marks (n := w.length) (i := ⟨i, hl ▸ h₁⟩) (m := m) h₁
    have b2 := mem_marks (n := w.length) (i := ⟨i, hl ▸ h₁⟩) (m := m') h₂
    rw [h] at b1
    exact Bool.eq_iff_iff.2 (b1.symm.trans b2)
  exact Prod.ext e1 e2

/-- The marked positions of a good marking form a down-set. -/
lemma isDownSet_marks {w : List α} {m : List (α × Bool)} (hm : m.map Prod.fst = w)
    (hg : Marking.Good I m) : IsDownSet (posRel I w) (marks w.length m) := by
  subst hm
  rintro i i' ⟨hlt, hrel⟩ hi'
  by_contra hi
  have hl : (m.map Prod.fst).length = m.length := List.length_map _
  have h1 : i.1 < m.length := hl ▸ i.2
  have h2 : i'.1 < m.length := hl ▸ i'.2
  rw [mem_marks h2] at hi'
  rw [mem_marks h1] at hi
  have := List.pairwise_iff_getElem.1 hg i.1 i'.1 h1 h2 hlt (by simpa using hi) hi'
  apply hrel
  simpa [List.get_eq_getElem] using this

lemma card_marks_eq_range (n : ℕ) (m : List (α × Bool)) :
    (marks n m).card =
      ((Finset.range n).filter fun i => (m[i]?).map Prod.snd = some true).card := by
  rw [← Finset.card_map Fin.valEmbedding]
  congr 1
  ext i
  simp only [marks, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.valEmbedding_apply, Finset.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k.2, hk⟩
  · rintro ⟨hi, hk⟩
    exact ⟨⟨i, hi⟩, hk, rfl⟩

lemma card_filter_range (m : List (α × Bool)) :
    ((Finset.range m.length).filter fun i => (m[i]?).map Prod.snd = some true).card =
      (Marking.left m).length := by
  induction m using List.reverseRecOn with
  | nil => rfl
  | append_singleton m x ih =>
    have h1 : ((Finset.range m.length).filter fun i =>
          ((m ++ [x])[i]?).map Prod.snd = some true) =
        (Finset.range m.length).filter fun i => (m[i]?).map Prod.snd = some true := by
      refine Finset.filter_congr fun i hi => ?_
      rw [List.getElem?_append_left (Finset.mem_range.1 hi)]
    have h2 : ((m ++ [x])[m.length]?).map Prod.snd = some x.2 := by simp
    rw [List.length_append, List.length_singleton, Finset.range_add_one, Finset.filter_insert,
      h1, h2, Marking.left_append, List.length_append, ← ih]
    obtain ⟨a, s⟩ := x
    cases s
    · simp [Marking.left]
    · rw [ite_eq_left rfl, Finset.card_insert_of_notMem (by simp)]
      simp [Marking.left]

/-- The number of marked positions is the length of the left factor. -/
lemma card_marks {n : ℕ} {m : List (α × Bool)} (h : m.length = n) :
    (marks n m).card = (Marking.left m).length := by
  subst h
  rw [card_marks_eq_range, card_filter_range]

/-- **Reduction to down-sets.**  If the word `w` has at most `K` down-sets of positions of size
`j`, then the trace of `w` has at most `K` factorizations with a left factor of length `j`. -/
theorem factBound_of_card_downsets (w : List α) (j K : ℕ)
    (hK : ∀ 𝒟 : Finset (Finset (Fin w.length)),
      (∀ J ∈ 𝒟, IsDownSet (posRel I w) J ∧ J.card = j) → 𝒟.card ≤ K) :
    I.FactBound K j (Trace.mk I w) := by
  classical
  have key : ∀ p ∈ {p : Trace I × Trace I | p.1.length = j ∧ p.1 * p.2 = Trace.mk I w},
      ∃ m : List (α × Bool), m.map Prod.fst = w ∧ Marking.Good I m ∧
        Trace.mk I (Marking.left m) = p.1 ∧ Trace.mk I (Marking.right m) = p.2 := by
    rintro ⟨t₁, t₂⟩ ⟨-, h⟩
    induction t₁ using Trace.ind with | _ u
    induction t₂ using Trace.ind with | _ v
    obtain ⟨m, hm, hg, hl, hr⟩ := Marking.exists_good_marking (Trace.mk_eq_mk.1 h)
    exact ⟨m, hm, hg, Trace.mk_eq_mk.2 hl, Trace.mk_eq_mk.2 hr⟩
  choose! g hg using key
  have hinj : Set.InjOn (fun p : Trace I × Trace I => marks w.length (g p))
      {p : Trace I × Trace I | p.1.length = j ∧ p.1 * p.2 = Trace.mk I w} := by
    intro p hp q hq hpq
    have e : g p = g q := eq_of_marks_eq (hg p hp).1 (hg q hq).1 hpq
    obtain ⟨-, -, hp1, hp2⟩ := hg p hp
    obtain ⟨-, -, hq1, hq2⟩ := hg q hq
    rw [e] at hp1 hp2
    exact Prod.ext (hp1.symm.trans hq1) (hp2.symm.trans hq2)
  have hfin : {p : Trace I × Trace I | p.1.length = j ∧ p.1 * p.2 = Trace.mk I w}.Finite :=
    Set.Finite.of_injOn (Set.mapsTo_univ _ _) hinj Set.finite_univ
  refine ⟨hfin, ?_⟩
  have hcard := hK (hfin.toFinset.image fun p => marks w.length (g p)) ?_
  · rwa [Finset.card_image_of_injOn (by simpa using hinj),
      ← Set.ncard_eq_toFinset_card _ hfin] at hcard
  · intro J hJ
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hJ
    have hp' := (Set.Finite.mem_toFinset _).1 hp
    obtain ⟨hm, hgood, hp1, -⟩ := hg p hp'
    refine ⟨isDownSet_marks hm hgood, ?_⟩
    rw [card_marks (by rw [← hm, List.length_map]), ← hp'.1, ← hp1, Trace.length_mk]

/-- A down-set of a relation is a down-set of its transitive closure. -/
lemma isDownSet_transGen {ι : Type*} {r : ι → ι → Prop} {J : Finset ι} (h : IsDownSet r J) :
    IsDownSet (Relation.TransGen r) J := by
  intro a b hab
  induction hab with
  | single hab => exact h a _ hab
  | tail _ hbc ih => exact fun hc => ih (h _ _ hbc hc)

/-- An antichain of the transitive closure of a relation is an antichain of the relation. -/
lemma isAC_of_transGen {ι : Type*} {r : ι → ι → Prop} {A : Finset ι}
    (h : IsAC (Relation.TransGen r) A) : IsAC r A :=
  fun a ha b hb hab => h a ha b hb (Relation.TransGen.single hab)

/-- The dependence order on positions (the transitive closure of `posRel`) is contained in the
order of the positions. -/
lemma lt_of_transGen_posRel {w : List α} {i i' : Fin w.length}
    (h : Relation.TransGen (posRel I w) i i') : i < i' := by
  induction h with
  | single h => exact h.1
  | tail _ h ih => exact ih.trans h.1

end Width

/-! ## Stage 1: the antichain bound -/

namespace Indep

variable {I : Indep α}

/-- **Theorem W1 (antichain bound).**  If the width is at most `ω`, a trace of length at most
`n` has at most `∑ k ≤ ω, C(n, k)` factorizations `t = t₁ · t₂` with `|t₁| = j`: the
factorizations inject into the down-sets of positions of a representative, and a down-set is
determined by the antichain of its maximal elements. -/
theorem factBound_antichain {ω : ℕ} (hI : I.WidthLE ω) (n j : ℕ) (t : Trace I)
    (ht : t.length ≤ n) : I.FactBound (∑ k ∈ Finset.range (ω + 1), n.choose k) j t := by
  induction t using Trace.ind with | _ w
  refine (Width.factBound_of_card_downsets w j
    (∑ k ∈ Finset.range (ω + 1), w.length.choose k) fun 𝒟 h𝒟 => ?_).mono
    (Finset.sum_le_sum fun k _ => Nat.choose_le_choose k ht)
  have := Width.card_downsets_le_sum_choose (Width.posRel I w) (Width.posRel_wf I w) ω
    (fun A hA => Width.card_le_of_isAC hI w A hA) 𝒟 fun J hJ => (h𝒟 J hJ).1
  rwa [Fintype.card_fin] at this

/-- `∑ k ≤ ω, C(n, k) ≤ (n + 1) ^ ω`. -/
lemma sum_choose_le_pow (n ω : ℕ) :
    ∑ k ∈ Finset.range (ω + 1), n.choose k ≤ (n + 1) ^ ω := by
  induction ω with
  | zero => simp
  | succ ω ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h1 : n.choose (ω + 1) ≤ (n + 1) ^ ω * n := by
      refine (Nat.choose_le_pow n (ω + 1)).trans ?_
      rw [pow_succ]
      exact Nat.mul_le_mul_right n (Nat.pow_le_pow_left (Nat.le_succ n) ω)
    calc ∑ k ∈ Finset.range (ω + 1), n.choose k + n.choose (ω + 1)
        ≤ (n + 1) ^ ω + (n + 1) ^ ω * n := Nat.add_le_add ih h1
      _ = (n + 1) ^ ω * (n + 1) := by ring

/-- **Corollary W1'.**  If the width is at most `ω`, a trace of length at most `n` has at most
`(n + 1) ^ ω` factorizations. -/
theorem factBound_antichain_pow {ω : ℕ} (hI : I.WidthLE ω) (n j : ℕ) (t : Trace I)
    (ht : t.length ≤ n) : I.FactBound ((n + 1) ^ ω) j t :=
  (factBound_antichain hI n j t ht).mono (sum_choose_le_pow n ω)

/-! ## Stage 2: the Dilworth bound -/

/-- **Theorem W2 (Dilworth bound).**  If the width is at most `ω ≥ 1`, a trace of length at most
`n` has at most `⌊(n / ω + 1) ^ (ω - 1)⌋` factorizations `t = t₁ · t₂` with `|t₁| = j`.  The
positions of a representative, ordered by the dependence order (the transitive closure of
`Width.posRel`), are a union of `ω` chains by Dilworth's theorem (`Width.dilworth`); a down-set of
size `j` is determined by the sizes of its intersections with all chains but a largest one. -/
theorem factBound_width {ω : ℕ} (hω : 1 ≤ ω) (hI : I.WidthLE ω) (n j : ℕ) (t : Trace I)
    (ht : t.length ≤ n) : I.FactBound ⌊((n : ℝ) / ω + 1) ^ (ω - 1)⌋₊ j t := by
  induction t using Trace.ind with | _ w
  refine (Width.factBound_of_card_downsets w j ⌊((w.length : ℝ) / ω + 1) ^ (ω - 1)⌋₊
    fun 𝒟 h𝒟 => Nat.le_floor ?_).mono (Nat.floor_le_floor ?_)
  · have := Width.card_downsets_le_width (r := Relation.TransGen (Width.posRel I w))
      (fun a h => lt_irrefl a (Width.lt_of_transGen_posRel h))
      (fun a b c h₁ h₂ => h₁.trans h₂) hω
      (fun A hA => Width.card_le_of_isAC hI w A (Width.isAC_of_transGen hA)) j 𝒟
      (fun J hJ => ⟨Width.isDownSet_transGen (h𝒟 J hJ).1, (h𝒟 J hJ).2⟩)
    rwa [Fintype.card_fin] at this
  · have h : (w.length : ℝ) ≤ n := by exact_mod_cast ht
    gcongr

end Indep

/-! ## The spread hypothesis with the width bounds -/

namespace LNFA

variable {Q : Type*} {A : LNFA α Q} {I : Indep α}

/-- The hypothesis `WTree.Spread` of the moment bound for the canonical tree, with the antichain
bound W1 for the factorization number: `K = ∑ k ≤ ω, C(level q, k)`. -/
theorem canonTree_spread_antichain [Finite α] [Finite Q] (h : Q → ℝ) (hpos : ∀ q, 0 < h q)
    (hmono : ∀ {p a q}, A.δ p a q → h p ≤ h q) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1) (q : Q)
    (hh : ∀ q', (A.traces I q').Nonempty →
      (1 - ε) * (A.C I q' : ℝ) ≤ h q' ∧ h q' ≤ (1 + ε) * (A.C I q' : ℝ))
    {ω : ℕ} (hI : I.WidthLE ω) :
    (A.canonTree I h hpos hmono).Spread (A.nodesAt I q) (h q)
      ((∑ k ∈ Finset.range (ω + 1), (A.level q).choose k : ℕ) * (1 + ε) / (1 - ε))
      (A.level q) :=
  canonTree_spread h hpos hmono _ ε hε0 hε1 q hh fun j _ t ht =>
    Indep.factBound_antichain hI (A.level q) j t (length_of_mem_traces ht).le

/-- The hypothesis `WTree.Spread` of the moment bound for the canonical tree, with the Dilworth
bound W2 for the factorization number: `K = ⌊(level q / ω + 1) ^ (ω - 1)⌋`. -/
theorem canonTree_spread_width [Finite α] [Finite Q] (h : Q → ℝ) (hpos : ∀ q, 0 < h q)
    (hmono : ∀ {p a q}, A.δ p a q → h p ≤ h q) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1) (q : Q)
    (hh : ∀ q', (A.traces I q').Nonempty →
      (1 - ε) * (A.C I q' : ℝ) ≤ h q' ∧ h q' ≤ (1 + ε) * (A.C I q' : ℝ))
    {ω : ℕ} (hω : 1 ≤ ω) (hI : I.WidthLE ω) :
    (A.canonTree I h hpos hmono).Spread (A.nodesAt I q) (h q)
      ((⌊((A.level q : ℝ) / ω + 1) ^ (ω - 1)⌋₊ : ℕ) * (1 + ε) / (1 - ε)) (A.level q) :=
  canonTree_spread h hpos hmono _ ε hε0 hε1 q hh fun j _ t ht =>
    Indep.factBound_width hω hI (A.level q) j t (length_of_mem_traces ht).le

end LNFA

end CountingToSampling

/-! ## Axiom audit -/

section AxiomAudit

open CountingToSampling

#print axioms Marking.exists_good_marking
#print axioms Width.factBound_of_card_downsets
#print axioms Width.card_downsets_le_sum_choose
#print axioms Indep.factBound_antichain
#print axioms Indep.factBound_antichain_pow
#print axioms Width.dilworth
#print axioms Width.card_downsets_le_width
#print axioms Indep.factBound_width
#print axioms LNFA.canonTree_spread_antichain
#print axioms LNFA.canonTree_spread_width

end AxiomAudit
