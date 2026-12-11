import CountingToSampling.FactB

/-!
# The factorization number `K_{j,ℓ}` (Definition `def:fact`) and the remarks around it

`Traces.lean` has only the predicate `Indep.FactBound I K j t` ("`K` bounds the number of
factorizations `t = t₁ · t₂` with `|t₁| = j`").  This file defines the objects of the paper and
proves the side claims of Definition `def:fact` and of the paragraph after Proposition
`prop:fact`.

## Definitions

* `Indep.factSet I j t`: the set of pairs `(t₁, t₂)` with `|t₁| = j` and `t₁ · t₂ = t`.
* `Indep.factNum I j t`: its number of elements (an `ncard`).
* `Indep.factNumber I j ℓ`: the **factorization number** `K_{j,ℓ}`, the supremum (`sSup` in `ℕ`)
  of `factNum I j t` over the traces `t` of length `ℓ`.

## What is proved

* `Indep.factSet_finite`, `Indep.factNum_le_choose`: a trace of length `ℓ` has finitely many
  factorizations with left length `j`, at most `C(ℓ, j)`.
* `Indep.factBound_iff`: `I.FactBound K j t ↔ I.factNum j t ≤ K` (the finiteness clause of
  `FactBound` always holds).
* `Indep.traces_length_finite`: for a finite alphabet the set of traces of length `ℓ` is finite.
* The supremum is a maximum: `Indep.factNum_le_factNumber`,
  `Indep.exists_factNum_eq_factNumber` (it is attained), `Indep.isGreatest_factNumber`,
  `Indep.factNumber_eq_sup` (the same number as a `Finset.sup` over the finite set of traces of
  length `ℓ`), and `Indep.factNumber_le_iff`:
  `K_{j,ℓ} ≤ K ↔ ∀ t, |t| = ℓ → I.FactBound K j t`, so "an upper bound `K` on the numbers
  `K_{j,ℓ}`" is the hypothesis used by the theorems of the project.
* **"`K_{j,ℓ} ≥ 1` and `K_{0,0} = 1`"**: `Indep.one_le_factNum` (`j ≤ |t|`),
  `Indep.one_le_factNumber` (`j ≤ ℓ`), `Indep.factNumber_zero_zero`.
  `Indep.factNum_eq_zero_of_lt`: there is no factorization with `j > |t|`.
* **"For `ℓ = 0` the only factorization is the trivial one"**:
  `Indep.factSet_of_length_zero`, `Indep.eq_one_of_mem_factSet`, `Indep.factNum_of_length_zero`.
* **"(b) requires `ℓ ≥ 1`"**: `Indep.not_factBound_omega_pow_zero`:
  `¬ I.FactBound (ω * 0 ^ ω) 0 1` for `ω ≥ 1`, and `Indep.not_forall_factBound_omega_pow`.
* **"For `n ≥ 1`, both (b) and (c) bound `K` when evaluated at `n`"**:
  `Indep.factNumber_le_width_of_le`, `Indep.factNumber_le_omega_pow_of_le` (for `ℓ ≤ n`).
* **"When `ω = 1`, every trace has exactly one prefix of each length, and (c) gives `K = 1`"**:
  `Indep.widthLE_one_iff` (width `≤ 1` iff no two letters are independent),
  `Indep.factNum_eq_one_of_widthLE_one`, `Indep.existsUnique_factorization_of_widthLE_one`,
  `Indep.existsUnique_prefix_of_widthLE_one`, `Indep.factNumber_eq_one_of_widthLE_one`, and
  `Indep.floor_width_one`: the bound (c) `⌊(n/1 + 1)^(1-1)⌋` is `1`.
* `LNFA.card_mul_desc_le_factNumber`: Lemma `lem:desc` with the constant `K_{j,ℓ}` itself:
  `C(st a) · D(a) ≤ K_{j,ℓ} · C(q)` for a node `a` at level `j` and a state `q` at level `ℓ`.

## Deviations from the paper and added hypotheses

* No finiteness of the alphabet is needed for the definitions or for the fact that the supremum
  is attained: the values `factNum I j t`, `|t| = ℓ`, are bounded by `C(ℓ, j)`.  (The paper fixes
  a finite alphabet; `traces_length_finite` and `factNumber_eq_sup` are the statements for that
  case.)
* `K_{j,ℓ} ≥ 1` needs a trace of length `ℓ` to exist, i.e. a nonempty alphabet or `ℓ = 0`
  (hypothesis `Nonempty α ∨ ℓ = 0`).  Over the empty alphabet with `ℓ ≥ 1` there is no trace of
  length `ℓ` and the supremum of the empty set is `0` (`Indep.factNumber_eq_zero_of_isEmpty`).
  The paper's alphabet contains the letters of the automaton, so this case does not occur there.
* `factNumber` is defined for all `j`, `ℓ`; for `j > ℓ` it is `0`.
* In (c) the bound is rounded down, as in `Indep.factBound_width`.

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open scoped BigOperators

noncomputable section

namespace CountingToSampling

variable {α : Type*}

namespace Indep

/-! ## Definitions -/

/-- The set of factorizations `t = t₁ · t₂` of the trace `t` with `|t₁| = j`. -/
def factSet (I : Indep α) (j : ℕ) (t : Trace I) : Set (Trace I × Trace I) :=
  {p | p.1.length = j ∧ p.1 * p.2 = t}

/-- The number of factorizations `t = t₁ · t₂` of the trace `t` with `|t₁| = j`. -/
def factNum (I : Indep α) (j : ℕ) (t : Trace I) : ℕ := (I.factSet j t).ncard

/-- The **factorization number** `K_{j,ℓ}` (Definition `def:fact`): the largest number of
factorizations `t = t₁ · t₂` with `|t₁| = j`, over all traces `t` of length `ℓ`. -/
def factNumber (I : Indep α) (j ℓ : ℕ) : ℕ := sSup (I.factNum j '' {t : Trace I | t.length = ℓ})

variable {I : Indep α}

lemma mem_factSet {j : ℕ} {t : Trace I} {p : Trace I × Trace I} :
    p ∈ I.factSet j t ↔ p.1.length = j ∧ p.1 * p.2 = t := Iff.rfl

/-! ## Finiteness -/

/-- A trace of length `ℓ` has at most `C(ℓ, j)` factorizations with left factor of length `j`:
they inject into the sets of `j` positions of a representative.  No hypothesis on the alphabet. -/
theorem factBound_choose (j : ℕ) (t : Trace I) : I.FactBound (t.length.choose j) j t := by
  classical
  induction t using Trace.ind with | _ w
  show I.FactBound (w.length.choose j) j (Trace.mk I w)
  refine Width.factBound_of_card_downsets w j _ fun 𝒟 h𝒟 => ?_
  calc 𝒟.card ≤ (Finset.powersetCard j (Finset.univ : Finset (Fin w.length))).card :=
        Finset.card_le_card fun J hJ =>
          Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, (h𝒟 J hJ).2⟩
    _ = w.length.choose j := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- The set of factorizations of a trace is finite. -/
theorem factSet_finite (j : ℕ) (t : Trace I) : (I.factSet j t).Finite := (factBound_choose j t).1

theorem factNum_le_choose (j : ℕ) (t : Trace I) : I.factNum j t ≤ t.length.choose j :=
  (factBound_choose j t).2

/-- **`FactBound` in terms of the number of factorizations**: `K` is a factorization bound for
`t` at `j` iff `t` has at most `K` factorizations with left factor of length `j`. -/
theorem factBound_iff {K j : ℕ} {t : Trace I} : I.FactBound K j t ↔ I.factNum j t ≤ K :=
  ⟨fun h => h.2, fun h => ⟨factSet_finite j t, h⟩⟩

/-- The same with the finiteness clause displayed. -/
theorem factBound_iff_finite_and {K j : ℕ} {t : Trace I} :
    I.FactBound K j t ↔ (I.factSet j t).Finite ∧ I.factNum j t ≤ K := Iff.rfl

variable (I) in
/-- For a finite alphabet, the set of traces of a given length is finite. -/
theorem traces_length_finite [Finite α] (ℓ : ℕ) : {t : Trace I | t.length = ℓ}.Finite := by
  refine ((List.finite_length_eq α ℓ).image (Trace.mk I)).subset ?_
  intro t ht
  obtain ⟨w, rfl⟩ := t.exists_rep
  exact ⟨w, ht, rfl⟩

/-! ## The supremum is a maximum -/

variable (I) in
lemma bddAbove_factNum (j ℓ : ℕ) : BddAbove (I.factNum j '' {t : Trace I | t.length = ℓ}) := by
  refine ⟨ℓ.choose j, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have h := factNum_le_choose j t
  rwa [show t.length = ℓ from ht] at h

/-- Every trace of length `ℓ` has at most `K_{j,ℓ}` factorizations with left length `j`. -/
theorem factNum_le_factNumber {j ℓ : ℕ} {t : Trace I} (ht : t.length = ℓ) :
    I.factNum j t ≤ I.factNumber j ℓ :=
  le_csSup (bddAbove_factNum I j ℓ) ⟨t, ht, rfl⟩

/-- **Upper bounds of `K_{j,ℓ}`**: `K_{j,ℓ} ≤ K` iff `K` is a factorization bound at `j` for
every trace of length `ℓ`. -/
theorem factNumber_le_iff {j ℓ K : ℕ} :
    I.factNumber j ℓ ≤ K ↔ ∀ t : Trace I, t.length = ℓ → I.FactBound K j t := by
  constructor
  · intro h t ht
    exact factBound_iff.2 ((factNum_le_factNumber ht).trans h)
  · intro h
    refine csSup_le' ?_
    rintro _ ⟨t, ht, rfl⟩
    exact factBound_iff.1 (h t ht)

variable (I) in
/-- There is a trace of length `ℓ` when the alphabet is nonempty or `ℓ = 0`. -/
lemma exists_trace_length {ℓ : ℕ} (h : Nonempty α ∨ ℓ = 0) : ∃ t : Trace I, t.length = ℓ := by
  rcases h with ⟨⟨a⟩⟩ | h0
  · exact ⟨Trace.mk I (List.replicate ℓ a), by rw [Trace.length_mk, List.length_replicate]⟩
  · exact ⟨1, by rw [h0, Trace.length_one]⟩

/-- **The maximum is attained**: some trace of length `ℓ` has exactly `K_{j,ℓ}` factorizations
with left length `j`. -/
theorem exists_factNum_eq_factNumber (j : ℕ) {ℓ : ℕ} (h : Nonempty α ∨ ℓ = 0) :
    ∃ t : Trace I, t.length = ℓ ∧ I.factNum j t = I.factNumber j ℓ := by
  obtain ⟨t₀, ht₀⟩ := exists_trace_length I h
  have hne : (I.factNum j '' {t : Trace I | t.length = ℓ}).Nonempty := ⟨_, t₀, ht₀, rfl⟩
  obtain ⟨t, ht, he⟩ := Nat.sSup_mem hne (bddAbove_factNum I j ℓ)
  exact ⟨t, ht, he⟩

/-- `K_{j,ℓ}` is the greatest element of the set of the numbers of factorizations of the traces
of length `ℓ`. -/
theorem isGreatest_factNumber (j : ℕ) {ℓ : ℕ} (h : Nonempty α ∨ ℓ = 0) :
    IsGreatest (I.factNum j '' {t : Trace I | t.length = ℓ}) (I.factNumber j ℓ) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨t, ht, he⟩ := exists_factNum_eq_factNumber (I := I) j h
    exact ⟨t, ht, he⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact factNum_le_factNumber ht

/-- For a finite alphabet, `K_{j,ℓ}` is the `Finset.sup` of the numbers of factorizations over
the finite set of traces of length `ℓ`. -/
theorem factNumber_eq_sup [Finite α] (j ℓ : ℕ) :
    I.factNumber j ℓ = (traces_length_finite I ℓ).toFinset.sup (I.factNum j) := by
  refine le_antisymm (csSup_le' ?_) (Finset.sup_le fun t ht => ?_)
  · rintro _ ⟨t, ht, rfl⟩
    exact Finset.le_sup (f := I.factNum j) ((Set.Finite.mem_toFinset _).2 ht)
  · exact factNum_le_factNumber ((Set.Finite.mem_toFinset _).1 ht)

/-- Over the empty alphabet there is no trace of positive length, and `K_{j,ℓ} = 0`. -/
theorem factNumber_eq_zero_of_isEmpty [IsEmpty α] (j : ℕ) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    I.factNumber j ℓ = 0 := by
  have hempty : {t : Trace I | t.length = ℓ} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun t ht => ?_
    obtain ⟨w, rfl⟩ := t.exists_rep
    have hlen : w.length = ℓ := ht
    cases w with
    | nil =>
      rw [List.length_nil] at hlen
      omega
    | cons a _ => exact isEmptyElim a
  rw [factNumber, hempty, Set.image_empty, csSup_empty]
  rfl

/-! ## `K_{j,ℓ} ≥ 1` -/

/-- A trace of length at least `j` has a factorization with left factor of length `j`. -/
theorem factSet_nonempty {j : ℕ} {t : Trace I} (hj : j ≤ t.length) : (I.factSet j t).Nonempty := by
  induction t using Trace.ind with | _ w
  have hj' : j ≤ w.length := hj
  refine ⟨(Trace.mk I (w.take j), Trace.mk I (w.drop j)), ?_, ?_⟩
  · show (w.take j).length = j
    rw [List.length_take]
    exact Nat.min_eq_left hj'
  · show Trace.mk I (w.take j ++ w.drop j) = Trace.mk I w
    rw [List.take_append_drop]

/-- A trace of length at least `j` has at least one factorization with left length `j`. -/
theorem one_le_factNum {j : ℕ} {t : Trace I} (hj : j ≤ t.length) : 1 ≤ I.factNum j t :=
  (Set.ncard_pos (factSet_finite j t)).2 (factSet_nonempty hj)

/-- The left factor of a factorization is at most as long as the trace. -/
lemma le_length_of_mem_factSet {j : ℕ} {t : Trace I} {p : Trace I × Trace I}
    (hp : p ∈ I.factSet j t) : j ≤ t.length := by
  obtain ⟨h1, h2⟩ := hp
  rw [← h2, Trace.length_mul, h1]
  exact Nat.le_add_right _ _

/-- There is no factorization with a left factor longer than the trace. -/
theorem factNum_eq_zero_of_lt {j : ℕ} {t : Trace I} (hj : t.length < j) : I.factNum j t = 0 := by
  have hempty : I.factSet j t = ∅ :=
    Set.eq_empty_of_forall_notMem fun p hp => absurd (le_length_of_mem_factSet hp) (not_le.2 hj)
  rw [factNum, hempty, Set.ncard_empty]

theorem one_le_factNum_iff {j : ℕ} {t : Trace I} : 1 ≤ I.factNum j t ↔ j ≤ t.length := by
  constructor
  · intro h
    by_contra hlt
    rw [factNum_eq_zero_of_lt (not_le.1 hlt)] at h
    exact absurd h (by norm_num)
  · exact one_le_factNum

/-- **`K_{j,ℓ} ≥ 1`** for `j ≤ ℓ` (Definition `def:fact`), when a trace of length `ℓ` exists. -/
theorem one_le_factNumber {j ℓ : ℕ} (hj : j ≤ ℓ) (h : Nonempty α ∨ ℓ = 0) :
    1 ≤ I.factNumber j ℓ := by
  obtain ⟨t, ht⟩ := exists_trace_length I h
  have hj' : j ≤ t.length := by rw [ht]; exact hj
  exact (one_le_factNum hj').trans (factNum_le_factNumber ht)

/-! ## Length `0`: the only factorization is the trivial one -/

/-- The only trace of length `0` is the empty trace. -/
lemma trace_eq_one_of_length_eq_zero {t : Trace I} (h : t.length = 0) : t = 1 := by
  induction t using Trace.ind with | _ w
  have hw : w.length = 0 := h
  rw [List.length_eq_zero_iff.1 hw]
  rfl

/-- **For `ℓ = 0` the only factorization is the trivial one**: every factorization of a trace of
length `0` is `(1, 1)`. -/
theorem eq_one_of_mem_factSet {j : ℕ} {t : Trace I} (ht : t.length = 0) {p : Trace I × Trace I}
    (hp : p ∈ I.factSet j t) : p = (1, 1) := by
  obtain ⟨t₁, t₂⟩ := p
  obtain ⟨-, h2⟩ := hp
  have h2' : t₁ * t₂ = t := h2
  have hlen : t₁.length + t₂.length = 0 := by rw [← Trace.length_mul, h2', ht]
  have e1 : t₁ = 1 := trace_eq_one_of_length_eq_zero (by omega)
  have e2 : t₂ = 1 := trace_eq_one_of_length_eq_zero (by omega)
  rw [e1, e2]

/-- The set of factorizations of a trace of length `0`, at `j = 0`, is `{(1, 1)}`. -/
theorem factSet_of_length_zero {t : Trace I} (ht : t.length = 0) :
    I.factSet 0 t = {(1, 1)} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨?_, fun p hp => eq_one_of_mem_factSet ht hp⟩
  rw [trace_eq_one_of_length_eq_zero ht]
  exact ⟨rfl, one_mul 1⟩

/-- A trace of length `0` has exactly one factorization. -/
theorem factNum_of_length_zero {t : Trace I} (ht : t.length = 0) : I.factNum 0 t = 1 := by
  rw [factNum, factSet_of_length_zero ht, Set.ncard_singleton]

variable (I) in
/-- **`K_{0,0} = 1`** (Definition `def:fact`). -/
theorem factNumber_zero_zero : I.factNumber 0 0 = 1 :=
  le_antisymm
    (factNumber_le_iff.2 fun _ ht => factBound_iff.2 (factNum_of_length_zero ht).le)
    (one_le_factNumber le_rfl (Or.inr rfl))

/-! ## The bound (b) fails for `ℓ = 0` -/

variable (I) in
/-- **(b) requires `ℓ ≥ 1`.**  For `ω ≥ 1` the number `ω · 0^ω = 0` is not a factorization bound
for the empty trace, which has one factorization. -/
theorem not_factBound_omega_pow_zero {ω : ℕ} (hω : 1 ≤ ω) :
    ¬ I.FactBound (ω * 0 ^ ω) 0 (1 : Trace I) := by
  intro h
  have h1 := factBound_iff.1 h
  rw [factNum_of_length_zero Trace.length_one, zero_pow (by omega), mul_zero] at h1
  exact absurd h1 (by norm_num)

variable (I) in
/-- The bound (b) of Proposition `prop:fact`, `ω · |t|^ω`, does not hold for all traces: the
hypothesis `|t| ≥ 1` of `Indep.factBound_omega_pow_length` cannot be dropped. -/
theorem not_forall_factBound_omega_pow {ω : ℕ} (hω : 1 ≤ ω) :
    ¬ ∀ (j : ℕ) (t : Trace I), I.FactBound (ω * t.length ^ ω) j t := fun h =>
  not_factBound_omega_pow_zero I hω (h 0 1)

/-! ## The bounds (b) and (c) for `K_{j,ℓ}` -/

/-- Bound (c) of Proposition `prop:fact` for the factorization numbers: for `ℓ ≤ n`,
`K_{j,ℓ} ≤ ⌊(n/ω + 1)^(ω-1)⌋`. -/
theorem factNumber_le_width_of_le {ω : ℕ} (hω : 1 ≤ ω) (hI : I.WidthLE ω) (j : ℕ) {ℓ n : ℕ}
    (hℓ : ℓ ≤ n) : I.factNumber j ℓ ≤ ⌊((n : ℝ) / ω + 1) ^ (ω - 1)⌋₊ :=
  factNumber_le_iff.2 fun t ht => factBound_width hω hI n j t (by rw [ht]; exact hℓ)

/-- Bound (b) of Proposition `prop:fact` for the factorization numbers: for `ℓ ≤ n` and `n ≥ 1`,
`K_{j,ℓ} ≤ ω · n^ω`.  (`ℓ = 0` is allowed.) -/
theorem factNumber_le_omega_pow_of_le {ω : ℕ} (hω : 1 ≤ ω) (hI : I.WidthLE ω) (j : ℕ) {ℓ n : ℕ}
    (hℓ : ℓ ≤ n) (hn : 1 ≤ n) : I.factNumber j ℓ ≤ ω * n ^ ω :=
  factNumber_le_iff.2 fun t ht => factBound_omega_pow hω hI hn j t (by rw [ht]; exact hℓ)

/-! ## Width one -/

/-- The width is at most `1` iff no two letters are independent. -/
theorem widthLE_one_iff : I.WidthLE 1 ↔ ∀ a b, ¬ I.rel a b := by
  classical
  constructor
  · intro h a b hab
    have hne : a ≠ b := rel_ne hab
    have hcard := h {a, b} (by
      intro x hx y hy hxy
      rcases Finset.mem_insert.1 hx with hxa | hxb
      · rcases Finset.mem_insert.1 hy with hya | hyb
        · exact absurd (hxa.trans hya.symm) hxy
        · rw [hxa, Finset.mem_singleton.1 hyb]
          exact hab
      · rcases Finset.mem_insert.1 hy with hya | hyb
        · rw [Finset.mem_singleton.1 hxb, hya]
          exact I.symm hab
        · exact absurd ((Finset.mem_singleton.1 hxb).trans (Finset.mem_singleton.1 hyb).symm) hxy)
    rw [Finset.card_pair hne] at hcard
    omega
  · intro h s hs
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    by_contra hab
    exact h a b (hs a ha b hb hab)

/-- The bound (c) of Proposition `prop:fact` at `ω = 1` is `1`. -/
theorem floor_width_one (n : ℕ) : ⌊((n : ℝ) / ((1 : ℕ) : ℝ) + 1) ^ (1 - 1)⌋₊ = 1 := by
  rw [Nat.sub_self, pow_zero, Nat.floor_one]

/-- **Width one**: every trace has exactly one factorization with a left factor of each length
`j ≤ |t|`. -/
theorem factNum_eq_one_of_widthLE_one (hI : I.WidthLE 1) {j : ℕ} {t : Trace I}
    (hj : j ≤ t.length) : I.factNum j t = 1 := by
  refine le_antisymm ?_ (one_le_factNum hj)
  have h := factBound_iff.1 (factBound_width le_rfl hI t.length j t le_rfl)
  rwa [floor_width_one] at h

/-- Width one: the factorization with left length `j` is unique. -/
theorem existsUnique_factorization_of_widthLE_one (hI : I.WidthLE 1) {j : ℕ} {t : Trace I}
    (hj : j ≤ t.length) : ∃! p : Trace I × Trace I, p.1.length = j ∧ p.1 * p.2 = t := by
  obtain ⟨p, hp⟩ := Set.ncard_eq_one.1 (factNum_eq_one_of_widthLE_one hI hj)
  have hmem : ∀ p', p' ∈ I.factSet j t ↔ p' = p := fun p' => by
    rw [hp, Set.mem_singleton_iff]
  exact ⟨p, (hmem p).2 rfl, fun p' hp' => (hmem p').1 hp'⟩

/-- **Width one: every trace has exactly one prefix of each length** `j ≤ |t|`. -/
theorem existsUnique_prefix_of_widthLE_one (hI : I.WidthLE 1) {j : ℕ} {t : Trace I}
    (hj : j ≤ t.length) : ∃! t₁ : Trace I, t₁.length = j ∧ ∃ t₂ : Trace I, t₁ * t₂ = t := by
  obtain ⟨p, ⟨hp1, hp2⟩, huniq⟩ := existsUnique_factorization_of_widthLE_one hI hj
  refine ⟨p.1, ⟨hp1, p.2, hp2⟩, ?_⟩
  rintro t₁ ⟨h1, t₂, h2⟩
  have := huniq (t₁, t₂) ⟨h1, h2⟩
  rw [← this]

/-- **Width one: `K_{j,ℓ} = 1`** for `j ≤ ℓ`. -/
theorem factNumber_eq_one_of_widthLE_one (hI : I.WidthLE 1) {j ℓ : ℕ} (hj : j ≤ ℓ)
    (h : Nonempty α ∨ ℓ = 0) : I.factNumber j ℓ = 1 :=
  le_antisymm
    (factNumber_le_iff.2 fun t ht =>
      factBound_iff.2 (factNum_eq_one_of_widthLE_one hI (by rw [ht]; exact hj)).le)
    (one_le_factNumber hj h)

end Indep

/-! ## Lemma `lem:desc` with the factorization number -/

namespace LNFA

variable {Q : Type*} {A : LNFA α Q} {I : Indep α}

/-- **Lemma `lem:desc`** with the constant of the paper: for a node `a` at level `j` and a state
`q` at level `ℓ`, `C(st a) · D(a) ≤ K_{j,ℓ} · C(q)`. -/
theorem card_mul_desc_le_factNumber [Finite α] [Finite Q] (h : Q → ℝ) (hpos : ∀ q, 0 < h q)
    (hmono : ∀ {p a q}, A.δ p a q → h p ≤ h q) (a : A.Node I) (q : Q) :
    A.C I a.state * (A.canonTree I h hpos hmono).desc (A.nodesAt I q) a
      ≤ I.factNumber (A.level a.state) (A.level q) * A.C I q :=
  card_mul_desc_le h hpos hmono _ a q fun _ ht =>
    Indep.factBound_iff.2 (Indep.factNum_le_factNumber (length_of_mem_traces ht))

end LNFA

end CountingToSampling

/-! ## Axiom audit -/

section AxiomAudit

open CountingToSampling

#print axioms Indep.factSet_finite
#print axioms Indep.factBound_iff
#print axioms Indep.traces_length_finite
#print axioms Indep.factNumber_le_iff
#print axioms Indep.exists_factNum_eq_factNumber
#print axioms Indep.isGreatest_factNumber
#print axioms Indep.factNumber_eq_sup
#print axioms Indep.factNumber_eq_zero_of_isEmpty
#print axioms Indep.one_le_factNum_iff
#print axioms Indep.one_le_factNumber
#print axioms Indep.factSet_of_length_zero
#print axioms Indep.factNumber_zero_zero
#print axioms Indep.not_factBound_omega_pow_zero
#print axioms Indep.not_forall_factBound_omega_pow
#print axioms Indep.factNumber_le_width_of_le
#print axioms Indep.factNumber_le_omega_pow_of_le
#print axioms Indep.widthLE_one_iff
#print axioms Indep.floor_width_one
#print axioms Indep.factNum_eq_one_of_widthLE_one
#print axioms Indep.existsUnique_factorization_of_widthLE_one
#print axioms Indep.existsUnique_prefix_of_widthLE_one
#print axioms Indep.factNumber_eq_one_of_widthLE_one
#print axioms LNFA.card_mul_desc_le_factNumber

end AxiomAudit
