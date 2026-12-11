import CountingToSampling.Traces

/-!
# The trace monoid of the tightness construction (§7, Proposition 7.1)

The alphabet is `Sig ω = Fin ω × Bool`: the letter `(g, true)` is `a_g` and `(g, false)` is
`b_g`.  Two letters are independent exactly when their indices differ (`ind ω`).

## What is proved

* `proj w g`: the Bool-word of the letters of index `g` in the word `w`.
  `proj_traceEq`: it is invariant under trace equivalence.
  `traceEq_of_proj_eq`: conversely, two words with the same projections are trace equivalent.
* `tproj`: the induced map `Trace (ind ω) → (Fin ω → List Bool)`; `tproj_injective`,
  `tproj_surjective`, `tproj_mul`, `sum_length_tproj`.  So a trace is a tuple of Bool-words.
* `card_tuples`, `ncard_traces_length`: the number of traces of length `i` is
  `2 ^ i * (ω + i - 1).choose i`, and `ncard_traces_length'`: for `ω ≥ 1` this is
  `2 ^ i * (i + ω - 1).choose (ω - 1)`, the value `C(q_i)` in the proof of Proposition 7.1.

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open scoped BigOperators

noncomputable section

namespace CountingToSampling

namespace Tight

/-- The alphabet `{a_g, b_g : g < ω}`: `(g, true)` is `a_g` and `(g, false)` is `b_g`. -/
abbrev Sig (ω : ℕ) : Type := Fin ω × Bool

/-- Two letters are independent exactly when they have different indices. -/
def ind (ω : ℕ) : Indep (Sig ω) where
  rel c c' := c.1 ≠ c'.1
  symm h := Ne.symm h
  irrefl _ h := h rfl

variable {ω : ℕ}

/-! ## Projections of words -/

/-- The Bool-word of the letters of index `g` in `w`. -/
def proj (w : List (Sig ω)) (g : Fin ω) : List Bool :=
  (w.filter fun c => c.1 = g).map Prod.snd

@[simp] lemma proj_nil (g : Fin ω) : proj ([] : List (Sig ω)) g = [] := rfl

lemma proj_cons (c : Sig ω) (w : List (Sig ω)) (g : Fin ω) :
    proj (c :: w) g = if c.1 = g then c.2 :: proj w g else proj w g := by
  unfold proj
  by_cases h : c.1 = g <;> simp [h]

lemma proj_cons_self (c : Sig ω) (w : List (Sig ω)) : proj (c :: w) c.1 = c.2 :: proj w c.1 := by
  rw [proj_cons]; simp

lemma proj_cons_of_ne {c : Sig ω} {g : Fin ω} (h : c.1 ≠ g) (w : List (Sig ω)) :
    proj (c :: w) g = proj w g := by
  rw [proj_cons]; simp [h]

lemma proj_append (u v : List (Sig ω)) (g : Fin ω) : proj (u ++ v) g = proj u g ++ proj v g := by
  simp [proj]

lemma proj_singleton (c : Sig ω) (g : Fin ω) : proj [c] g = if c.1 = g then [c.2] else [] := by
  rw [proj_cons]; rfl

/-- The projection of a word written with letters of one index `g'`. -/
lemma proj_map_mk (g' g : Fin ω) (l : List Bool) :
    proj (l.map (Prod.mk g')) g = if g' = g then l else [] := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.map_cons, proj_cons, ih]
    by_cases h : g' = g <;> simp [h]

/-- The lengths of the projections add up to the length of the word. -/
lemma sum_length_proj (w : List (Sig ω)) : ∑ g, (proj w g).length = w.length := by
  induction w with
  | nil => simp
  | cons c w ih =>
    have h : ∀ g, (proj (c :: w) g).length = (proj w g).length + if c.1 = g then 1 else 0 := by
      intro g
      rw [proj_cons]
      by_cases hg : c.1 = g <;> simp [hg]
    simp only [h, Finset.sum_add_distrib, ih, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      List.length_cons]

lemma proj_step {x y : List (Sig ω)} (h : (ind ω).Step x y) : proj x = proj y := by
  obtain ⟨u, v, hab⟩ := h
  rename_i a b
  have hab' : a.1 ≠ b.1 := hab
  funext g
  simp only [proj_append, proj_cons]
  by_cases ha : a.1 = g
  · have hb : b.1 ≠ g := fun hb => hab' (ha.trans hb.symm)
    simp [ha, hb]
  · simp [ha]

/-- The projections are invariant under trace equivalence. -/
lemma proj_traceEq {x y : List (Sig ω)} (h : (ind ω).TraceEq x y) : proj x = proj y := by
  induction h with
  | rel x y h => exact proj_step h
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- If the `g`-projection of `v` starts with `x`, the letter `(g, x)` can be moved to the front
of `v`. -/
lemma exists_cons_of_proj {v : List (Sig ω)} {g : Fin ω} {x : Bool} {r : List Bool}
    (h : proj v g = x :: r) :
    ∃ v', (ind ω).TraceEq v ((g, x) :: v') ∧
      ∀ g', proj v' g' = if g' = g then r else proj v g' := by
  induction v with
  | nil => simp at h
  | cons d v ih =>
    by_cases hd : d.1 = g
    · rw [proj_cons] at h
      simp only [hd, ↓reduceIte] at h
      obtain ⟨h1, h2⟩ := List.cons.inj h
      refine ⟨v, Indep.TraceEq.of_eq ?_, fun g' => ?_⟩
      · rw [← hd, ← h1]
      · by_cases hg : g' = g
        · simp only [hg, ↓reduceIte]
          exact h2
        · simp only [hg, ↓reduceIte]
          rw [proj_cons_of_ne (fun h' => hg (h'.symm.trans hd))]
    · rw [proj_cons_of_ne hd] at h
      obtain ⟨v', hv', hp⟩ := ih h
      refine ⟨d :: v', ?_, fun g' => ?_⟩
      · have h1 : (ind ω).TraceEq (d :: v) (d :: (g, x) :: v') := hv'.append_left [d]
        have h2 : (ind ω).Step (d :: (g, x) :: v') ((g, x) :: d :: v') :=
          Indep.Step.swap (I := ind ω) [] v' (a := d) (b := (g, x)) hd
        exact h1.trans (Indep.TraceEq.of_step h2)
      · rw [proj_cons, hp g']
        by_cases hg : g' = g
        · have hd' : d.1 ≠ g' := fun h' => hd (h'.trans hg)
          simp [hg, hd]
        · simp only [hg, ↓reduceIte]
          rw [proj_cons]

/-- **Words with the same projections are trace equivalent.** -/
theorem traceEq_of_proj_eq :
    ∀ {u v : List (Sig ω)}, (∀ g, proj u g = proj v g) → (ind ω).TraceEq u v
  | [], v, h => by
    cases v with
    | nil => exact Indep.TraceEq.refl _
    | cons d v =>
      have := h d.1
      rw [proj_cons_self] at this
      simp at this
  | c :: u, v, h => by
    have hc : proj v c.1 = c.2 :: proj u c.1 := by rw [← h, proj_cons_self]
    obtain ⟨v', hv', hp⟩ := exists_cons_of_proj hc
    have huv : (ind ω).TraceEq u v' := traceEq_of_proj_eq fun g' => by
      rw [hp]
      by_cases hg : g' = c.1
      · simp [hg]
      · simp only [hg, ↓reduceIte]
        rw [← h, proj_cons_of_ne (Ne.symm hg)]
    exact (huv.append_left [c]).trans hv'.symm

/-! ## Projections of traces -/

/-- The tuple of Bool-words of a trace. -/
def tproj : Trace (ind ω) → Fin ω → List Bool :=
  Quotient.lift (s := (ind ω).setoid) proj fun _ _ h => proj_traceEq h

@[simp] lemma tproj_mk (w : List (Sig ω)) : tproj (Trace.mk (ind ω) w) = proj w := rfl

@[simp] lemma tproj_one (g : Fin ω) : tproj (1 : Trace (ind ω)) g = [] := rfl

/-- A trace is determined by its tuple of Bool-words. -/
theorem tproj_injective : Function.Injective (tproj (ω := ω)) := by
  intro s t h
  induction s using Trace.ind with | _ u
  induction t using Trace.ind with | _ v
  exact Trace.mk_eq_mk.2 (traceEq_of_proj_eq fun g => congrFun h g)

lemma tproj_mul (s t : Trace (ind ω)) (g : Fin ω) : tproj (s * t) g = tproj s g ++ tproj t g := by
  induction s using Trace.ind with | _ u
  induction t using Trace.ind with | _ v
  exact proj_append u v g

lemma sum_length_tproj (t : Trace (ind ω)) : ∑ g, (tproj t g).length = t.length := by
  induction t using Trace.ind with | _ w
  exact sum_length_proj w

/-- The word that lists the components of a tuple by increasing index. -/
def ofTuple (f : Fin ω → List Bool) : List (Sig ω) :=
  (List.finRange ω).flatMap fun g => (f g).map (Prod.mk g)

lemma proj_flatMap (f : Fin ω → List Bool) (g : Fin ω) :
    ∀ l : List (Fin ω), l.Nodup →
      proj (l.flatMap fun g' => (f g').map (Prod.mk g')) g = if g ∈ l then f g else []
  | [], _ => by simp
  | g' :: l, hl => by
    obtain ⟨hg', hl'⟩ := List.nodup_cons.1 hl
    rw [List.flatMap_cons, proj_append, proj_map_mk, proj_flatMap f g l hl']
    by_cases h : g' = g
    · have hgl : g ∉ l := h ▸ hg'
      simp [h, hgl]
    · have hmem : (g ∈ g' :: l) ↔ g ∈ l := by
        rw [List.mem_cons]
        exact or_iff_right (fun h' => h h'.symm)
      simp [h, hmem]

lemma proj_ofTuple (f : Fin ω → List Bool) : proj (ofTuple f) = f := by
  funext g
  rw [ofTuple, proj_flatMap f g _ (List.nodup_finRange ω)]
  simp

/-- Every tuple of Bool-words is the tuple of a trace. -/
theorem tproj_surjective : Function.Surjective (tproj (ω := ω)) := fun f =>
  ⟨Trace.mk (ind ω) (ofTuple f), proj_ofTuple f⟩

/-! ## Counting the traces of a given length -/

/-- The Bool-words of length `m`. -/
def wordsLen (m : ℕ) : Finset (List Bool) :=
  (Finset.univ : Finset (List.Vector Bool m)).map ⟨List.Vector.toList, List.Vector.toList_injective⟩

lemma mem_wordsLen {m : ℕ} {l : List Bool} : l ∈ wordsLen m ↔ l.length = m := by
  simp only [wordsLen, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and]
  exact ⟨fun ⟨v, hv⟩ => hv ▸ v.toList_length, fun h => ⟨⟨l, h⟩, rfl⟩⟩

lemma card_wordsLen (m : ℕ) : (wordsLen m).card = 2 ^ m := by
  rw [wordsLen, Finset.card_map, Finset.card_univ, card_vector, Fintype.card_bool]

/-- The tuples of Bool-words of total length `i`. -/
def tuples (ω i : ℕ) : Finset (Fin ω → List Bool) :=
  (Finset.Nat.antidiagonalTuple ω i).biUnion fun k => Fintype.piFinset fun g => wordsLen (k g)

lemma mem_tuples {i : ℕ} {f : Fin ω → List Bool} :
    f ∈ tuples ω i ↔ ∑ g, (f g).length = i := by
  simp only [tuples, Finset.mem_biUnion, Finset.Nat.mem_antidiagonalTuple, Fintype.mem_piFinset,
    mem_wordsLen]
  constructor
  · rintro ⟨k, hk, hf⟩
    rw [← hk]
    exact Finset.sum_congr rfl fun g _ => hf g
  · intro h
    exact ⟨fun g => (f g).length, h, fun _ => rfl⟩

lemma card_antidiagonalTuple (ω i : ℕ) :
    (Finset.Nat.antidiagonalTuple ω i).card = (ω + i - 1).choose i := by
  have h1 : Nat.card {P : Fin ω → ℕ // ∑ g, P g = i} = (Finset.Nat.antidiagonalTuple ω i).card :=
    Nat.subtype_card _ fun _ => Finset.Nat.mem_antidiagonalTuple
  have h2 : Nat.card (Sym (Fin ω) i) = Nat.card {P : Fin ω → ℕ // ∑ g, P g = i} :=
    Nat.card_congr (Sym.equivNatSumOfFintype (Fin ω) i)
  rw [← h1, ← h2, Nat.card_eq_fintype_card, Sym.card_sym_eq_choose, Fintype.card_fin]

/-- The number of tuples of Bool-words of total length `i`. -/
theorem card_tuples (ω i : ℕ) : (tuples ω i).card = 2 ^ i * (ω + i - 1).choose i := by
  classical
  rw [tuples, Finset.card_biUnion]
  · have h : ∀ k ∈ Finset.Nat.antidiagonalTuple ω i,
        (Fintype.piFinset fun g => wordsLen (k g)).card = 2 ^ i := by
      intro k hk
      rw [Fintype.card_piFinset]
      simp only [card_wordsLen]
      rw [Finset.prod_pow_eq_pow_sum, Finset.Nat.mem_antidiagonalTuple.1 hk]
    rw [Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul, card_antidiagonalTuple, mul_comm]
  · intro k _ k' _ hkk'
    refine Finset.disjoint_left.2 fun f hf hf' => hkk' ?_
    funext g
    rw [← mem_wordsLen.1 (Fintype.mem_piFinset.1 hf g), mem_wordsLen.1 (Fintype.mem_piFinset.1 hf' g)]

/-- **The number of traces of length `i`** is `2 ^ i * (ω + i - 1).choose i`. -/
theorem ncard_traces_length (ω i : ℕ) :
    {t : Trace (ind ω) | t.length = i}.ncard = 2 ^ i * (ω + i - 1).choose i := by
  rw [← card_tuples, ← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ tproj_injective]
  congr 1
  ext f
  simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, mem_tuples]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [sum_length_tproj, ht]
  · intro hf
    obtain ⟨t, rfl⟩ := tproj_surjective f
    exact ⟨t, by rw [← sum_length_tproj, hf], rfl⟩

/-- The count `C(q_i) = 2^i · C(i+ω-1, ω-1)` of the proof of Proposition 7.1. -/
def cnt (ω i : ℕ) : ℕ := 2 ^ i * (i + ω - 1).choose (ω - 1)

/-- For `ω ≥ 1`, the number of traces of length `i` is `2 ^ i * (i + ω - 1).choose (ω - 1)`. -/
theorem ncard_traces_length' (ω i : ℕ) (hω : 0 < ω) :
    {t : Trace (ind ω) | t.length = i}.ncard = cnt ω i := by
  obtain ⟨d, rfl⟩ : ∃ d, ω = d + 1 := ⟨ω - 1, by omega⟩
  rw [ncard_traces_length, cnt]
  congr 1
  rw [show d + 1 + i - 1 = i + d by omega, show i + (d + 1) - 1 = i + d by omega,
    Nat.add_sub_cancel]
  exact Nat.choose_symm_add

end Tight

end CountingToSampling

/-! ## Axiom audit -/

section AxiomAudit

open CountingToSampling

#print axioms Tight.proj_traceEq
#print axioms Tight.traceEq_of_proj_eq
#print axioms Tight.tproj_injective
#print axioms Tight.tproj_surjective
#print axioms Tight.card_tuples
#print axioms Tight.ncard_traces_length
#print axioms Tight.ncard_traces_length'

end AxiomAudit
