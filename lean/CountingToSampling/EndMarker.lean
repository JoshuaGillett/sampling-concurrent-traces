import CountingToSampling.Width

/-!
# Reduction to one final state by an end marker (Remark `rem:final`)

Given a layered automaton `A : LNFA α Q`, an independence relation `I`, a set `F` of final
states and the level `n` at which they are read, this file builds the automaton with one more
letter `#`, one more state `qF` and the transitions `(f, #, qF)` for the final states `f` of
level `n`, and proves the claims of the remark.

## Construction

* `Indep.withMarker I : Indep (Option α)`: the letters are `some a` for `a : α` and the end
  marker `# = none`; two letters are independent iff both are old letters that are independent
  in `I`.  So `#` is dependent on every letter.
* `LNFA.withMarker A F n : LNFA (Option α) (Option Q)`: the states are `some q` for `q : Q` and
  `qF = none`, of level `n + 1`; the transitions are the old ones and `(some f, #, qF)` for
  `f ∈ F` with `level f = n`.  The rank of the old transitions is `2 · ord`, so their order is
  preserved (`LNFA.withMarker_ord_lt_iff`); the alphabet and the state set are assumed countable
  so that the new triples can be ranked.
* `Trace.lift I : Trace I → Trace I.withMarker`, induced by `List.map some`, and
  `LNFA.addMarker I t = Trace.lift I t * [#]`.
* `LNFA.langTraces A I F n`: the traces of the language, `{[w] : w reaches some f ∈ F of level
  n}`.

## Results

* `Indep.withMarker_traceEq_map_some`: `u.map some ~ v.map some` in `I#` iff `u ~ v` in `I`;
  `Trace.lift_injective`.
* `LNFA.reach_withMarker_some`, `LNFA.reach_withMarker_none`: the words reaching the states of
  `A#`.
* (i) `LNFA.bijOn_addMarker`: `t ↦ t · [#]` is a bijection from the traces of the language onto
  `𝒯(qF)` of `A#` (injective by cancellation); `LNFA.C_withMarker_none`: `C(qF)` is the number
  of traces of the language.  Also `LNFA.traces_withMarker_some`, `LNFA.C_withMarker_some`: the
  counts of the old states do not change.
* (ii) `Indep.withMarker_widthLE_iff`: for `ω ≥ 1`, `I#` has width at most `ω` iff `I` has.
* (iii) `LNFA.withMarker_level_le`: all levels of `A#` are at most `n + 1` if all levels of `A`
  are at most `n`; `LNFA.withMarker_reachable`: every state of `A#` is reachable if every state
  of `A` is and some final state has level `n`; `LNFA.traces_withMarker_none_nonempty_iff`: `qF`
  is reachable iff the language is nonempty.
-/

open scoped BigOperators

noncomputable section

namespace CountingToSampling

variable {α Q : Type*}

/-! ## The independence relation with an end marker -/

namespace Indep

/-- The independence relation `I#` on `Option α`: the end marker `none` is dependent on every
letter, and the old letters keep their relation. -/
def withMarker (I : Indep α) : Indep (Option α) where
  rel a b := ∃ a' b', a = some a' ∧ b = some b' ∧ I.rel a' b'
  symm := by
    rintro _ _ ⟨a, b, rfl, rfl, h⟩
    exact ⟨b, a, rfl, rfl, I.symm h⟩
  irrefl := by
    rintro _ ⟨a, b, rfl, hb, h⟩
    rw [Option.some.inj hb] at h
    exact I.irrefl b h

variable {I : Indep α}

lemma withMarker_rel_some {a b : α} : I.withMarker.rel (some a) (some b) ↔ I.rel a b := by
  constructor
  · rintro ⟨a', b', ha, hb, h⟩
    rw [Option.some.inj ha, Option.some.inj hb]
    exact h
  · intro h
    exact ⟨a, b, rfl, rfl, h⟩

lemma not_withMarker_rel_none_left (b : Option α) : ¬ I.withMarker.rel none b := by
  rintro ⟨a', b', ha, -, -⟩
  exact Option.some_ne_none a' ha.symm

lemma not_withMarker_rel_none_right (a : Option α) : ¬ I.withMarker.rel a none := by
  rintro ⟨a', b', -, hb, -⟩
  exact Option.some_ne_none b' hb.symm

lemma Step.map_some {x y : List α} (h : I.Step x y) :
    I.withMarker.Step (x.map some) (y.map some) := by
  obtain ⟨u, v, hab⟩ := h
  simp only [List.map_append, List.map_cons]
  exact Step.swap _ _ (withMarker_rel_some.2 hab)

lemma Step.reduceOption {x y : List (Option α)} (h : I.withMarker.Step x y) :
    I.Step x.reduceOption y.reduceOption := by
  obtain ⟨u, v, hab⟩ := h
  obtain ⟨a, b, rfl, rfl, hab'⟩ := hab
  simp only [List.reduceOption_append, List.reduceOption_cons_of_some]
  exact Step.swap _ _ hab'

lemma reduceOption_map_some (u : List α) : (u.map some).reduceOption = u := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [List.map_cons, List.reduceOption_cons_of_some, ih]

/-- Two words over the old alphabet are equivalent for `I#` iff they are equivalent for `I`. -/
theorem withMarker_traceEq_map_some {u v : List α} :
    I.withMarker.TraceEq (u.map some) (v.map some) ↔ I.TraceEq u v := by
  constructor
  · intro h
    have h' := TraceEq.map_of_step (J := I) List.reduceOption
      (fun _ _ hs => Or.inr (Step.reduceOption hs)) h
    rwa [reduceOption_map_some, reduceOption_map_some] at h'
  · intro h
    exact TraceEq.map_of_step (J := I.withMarker) (List.map some)
      (fun _ _ hs => Or.inr hs.map_some) h

/-- **The width does not grow** (Remark `rem:final`): the end marker is dependent on every
letter, so a set of pairwise independent letters that contains it is a singleton. -/
theorem withMarker_widthLE {ω : ℕ} (hω : 1 ≤ ω) (hI : I.WidthLE ω) : I.withMarker.WidthLE ω := by
  classical
  intro s hs
  by_cases hnone : none ∈ s
  · have hs1 : s = {none} := by
      ext b
      rw [Finset.mem_singleton]
      constructor
      · intro hb
        by_contra hne
        exact not_withMarker_rel_none_left b (hs none hnone b hb (Ne.symm hne))
      · intro hb
        rw [hb]
        exact hnone
    rw [hs1, Finset.card_singleton]
    exact hω
  · rw [← Finset.card_eraseNone_of_notMem hnone]
    refine hI _ fun a ha b hb hab => ?_
    rw [Finset.mem_eraseNone] at ha hb
    exact withMarker_rel_some.1 (hs _ ha _ hb fun h => hab (Option.some.inj h))

/-- The width does not shrink either. -/
theorem widthLE_of_withMarker {ω : ℕ} (h : I.withMarker.WidthLE ω) : I.WidthLE ω := by
  classical
  intro s hs
  have h1 := h (s.image some) (by
    intro a ha b hb hab
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hb
    exact withMarker_rel_some.2 (hs a' ha' b' hb' fun h' => hab (by rw [h'])))
  rwa [Finset.card_image_of_injective _ (Option.some_injective α)] at h1

/-- **The width does not change** (Remark `rem:final`), for `ω ≥ 1`. -/
theorem withMarker_widthLE_iff {ω : ℕ} (hω : 1 ≤ ω) : I.withMarker.WidthLE ω ↔ I.WidthLE ω :=
  ⟨widthLE_of_withMarker, withMarker_widthLE hω⟩

end Indep

/-! ## Traces over the old alphabet as traces over the new one -/

namespace Trace

variable {I : Indep α}

/-- The embedding of the traces over `α` into the traces over `Option α`. -/
def lift (I : Indep α) : Trace I → Trace I.withMarker :=
  Quotient.map (List.map some) fun _ _ h => Indep.withMarker_traceEq_map_some.2 h

lemma lift_mk (w : List α) : lift I (mk I w) = mk I.withMarker (w.map some) := rfl

theorem lift_injective : Function.Injective (lift I) := by
  intro s t
  induction s using ind with | _ u
  induction t using ind with | _ v
  intro h
  rw [lift_mk, lift_mk] at h
  exact mk_eq_mk.2 (Indep.withMarker_traceEq_map_some.1 (mk_eq_mk.1 h))

lemma length_lift (t : Trace I) : (lift I t).length = t.length := by
  induction t using ind with | _ u
  rw [lift_mk, length_mk, length_mk, List.length_map]

end Trace

/-! ## The automaton with an end marker -/

namespace LNFA

/-- The old transition encoded by a triple over the new states and letters, if there is one. -/
def oldTrans (t : Option Q × Option α × Option Q) : Option (Q × α × Q) :=
  t.1.bind fun p => t.2.1.bind fun a => t.2.2.map fun q => (p, a, q)

lemma oldTrans_some (p : Q) (a : α) (q : Q) :
    oldTrans (some p, some a, some q) = some (p, a, q) := rfl

lemma eq_of_oldTrans_eq_some {t : Option Q × Option α × Option Q} {s : Q × α × Q}
    (h : oldTrans t = some s) : t = (some s.1, some s.2.1, some s.2.2) := by
  obtain ⟨p, a, q⟩ := t
  cases p with
  | none => exact absurd h (by simp [oldTrans])
  | some p =>
    cases a with
    | none => exact absurd h (by simp [oldTrans])
    | some a =>
      cases q with
      | none => exact absurd h (by simp [oldTrans])
      | some q =>
        rw [oldTrans_some] at h
        rw [← Option.some.inj h]

variable [Countable α] [Countable Q]

/-- The rank of the triples of the automaton with an end marker: `2 · ord` on the old
transitions, and odd numbers on the other triples. -/
def markerOrd (A : LNFA α Q) (t : Option Q × Option α × Option Q) : ℕ :=
  (oldTrans t).elim
    (2 * Classical.choose (exists_injective_nat (Option Q × Option α × Option Q)) t + 1)
    fun s => 2 * A.ord s

lemma markerOrd_some (A : LNFA α Q) (p : Q) (a : α) (q : Q) :
    markerOrd A (some p, some a, some q) = 2 * A.ord (p, a, q) := rfl

lemma markerOrd_injective (A : LNFA α Q) : Function.Injective (markerOrd A) := by
  intro t t' h
  unfold markerOrd at h
  cases hs : oldTrans t with
  | none =>
    cases hs' : oldTrans t' with
    | none =>
      rw [hs, hs'] at h
      simp only [Option.elim_none] at h
      exact Classical.choose_spec (exists_injective_nat (Option Q × Option α × Option Q))
        (by omega)
    | some s' =>
      rw [hs, hs'] at h
      simp only [Option.elim_none, Option.elim_some] at h
      omega
  | some s =>
    cases hs' : oldTrans t' with
    | none =>
      rw [hs, hs'] at h
      simp only [Option.elim_none, Option.elim_some] at h
      omega
    | some s' =>
      rw [hs, hs'] at h
      simp only [Option.elim_some] at h
      have hss : s = s' := A.ord_inj (by omega)
      rw [eq_of_oldTrans_eq_some hs, eq_of_oldTrans_eq_some hs', hss]

/-- **The automaton with an end marker** (Remark `rem:final`): one more letter `# = none`, one
more state `qF = none` of level `n + 1`, and the transitions `(f, #, qF)` for the final states
`f ∈ F` of level `n`. -/
def withMarker (A : LNFA α Q) (F : Set Q) (n : ℕ) : LNFA (Option α) (Option Q) where
  init := some A.init
  level q := q.elim (n + 1) A.level
  δ p a q := (∃ p' a' q', p = some p' ∧ a = some a' ∧ q = some q' ∧ A.δ p' a' q') ∨
    ∃ f, p = some f ∧ a = none ∧ q = none ∧ f ∈ F ∧ A.level f = n
  level_init := A.level_init
  level_δ := by
    rintro p a q (⟨p', a', q', rfl, rfl, rfl, h⟩ | ⟨f, rfl, rfl, rfl, -, hf⟩)
    · exact A.level_δ h
    · show n + 1 = A.level f + 1
      rw [hf]
  ord := markerOrd A
  ord_inj := markerOrd_injective A

variable {A : LNFA α Q} {I : Indep α} {F : Set Q} {n : ℕ}

lemma withMarker_δ_iff {p : Option Q} {a : Option α} {q : Option Q} :
    (A.withMarker F n).δ p a q ↔
      (∃ p' a' q', p = some p' ∧ a = some a' ∧ q = some q' ∧ A.δ p' a' q') ∨
        ∃ f, p = some f ∧ a = none ∧ q = none ∧ f ∈ F ∧ A.level f = n := Iff.rfl

lemma withMarker_δ_some {p q : Q} {a : α} :
    (A.withMarker F n).δ (some p) (some a) (some q) ↔ A.δ p a q := by
  rw [withMarker_δ_iff]
  constructor
  · rintro (⟨p', a', q', hp, ha, hq, h⟩ | ⟨f, -, ha, -⟩)
    · rw [Option.some.inj hp, Option.some.inj ha, Option.some.inj hq]
      exact h
    · exact absurd ha (Option.some_ne_none a)
  · intro h
    exact Or.inl ⟨p, a, q, rfl, rfl, rfl, h⟩

lemma withMarker_δ_marker {f : Q} :
    (A.withMarker F n).δ (some f) none none ↔ f ∈ F ∧ A.level f = n := by
  rw [withMarker_δ_iff]
  constructor
  · rintro (⟨p', a', q', -, ha, -⟩ | ⟨f', hf', -, -, hF, hn⟩)
    · exact absurd ha.symm (Option.some_ne_none a')
    · rw [Option.some.inj hf']
      exact ⟨hF, hn⟩
  · rintro ⟨hF, hn⟩
    exact Or.inr ⟨f, rfl, rfl, rfl, hF, hn⟩

lemma withMarker_level_some (q : Q) : (A.withMarker F n).level (some q) = A.level q := rfl

lemma withMarker_level_none : (A.withMarker F n).level none = n + 1 := rfl

lemma withMarker_init : (A.withMarker F n).init = some A.init := rfl

/-- The order of the old transitions is preserved. -/
theorem withMarker_ord_lt_iff {p q p' q' : Q} {a a' : α} :
    (A.withMarker F n).ord (some p, some a, some q)
        < (A.withMarker F n).ord (some p', some a', some q')
      ↔ A.ord (p, a, q) < A.ord (p', a', q') := by
  show markerOrd A (some p, some a, some q) < markerOrd A (some p', some a', some q') ↔ _
  rw [markerOrd_some, markerOrd_some]
  omega

/-- **(iii)** If all levels of `A` are at most `n`, all levels of `A#` are at most `n + 1`. -/
theorem withMarker_level_le (hn : ∀ q, A.level q ≤ n) :
    ∀ q' : Option Q, (A.withMarker F n).level q' ≤ n + 1
  | none => le_rfl
  | some q => (hn q).trans (Nat.le_succ n)

/-! ### Reachability -/

/-- A word reaching `q` in `A` reaches `some q` in `A#`. -/
lemma Reach.withMarker {q : Q} {w : List α} (h : A.Reach q w) :
    (A.withMarker F n).Reach (some q) (w.map some) := by
  induction h with
  | nil => exact Reach.nil
  | snoc _ hδ ih =>
    rw [List.map_append]
    exact Reach.snoc ih (withMarker_δ_some.2 hδ)

/-- A word reaching a state of `A#` is a word of `A` reaching an old state, or a word of the
language followed by the end marker, reaching `qF`. -/
lemma reach_withMarker_cases {q' : Option Q} {w' : List (Option α)}
    (h : (A.withMarker F n).Reach q' w') :
    (∃ q w, q' = some q ∧ w' = w.map some ∧ A.Reach q w) ∨
      ∃ f w, q' = none ∧ w' = w.map some ++ [none] ∧ f ∈ F ∧ A.level f = n ∧ A.Reach f w := by
  induction h with
  | nil => exact Or.inl ⟨A.init, [], rfl, rfl, Reach.nil⟩
  | snoc _ hδ ih =>
    rcases withMarker_δ_iff.1 hδ with ⟨p, a, q, rfl, rfl, rfl, hδ'⟩ | ⟨f, rfl, rfl, rfl, hfF, hfn⟩
    · rcases ih with ⟨p₀, w, hp, rfl, hw⟩ | ⟨f, w, hp, -⟩
      · rw [← Option.some.inj hp] at hw
        exact Or.inl ⟨q, w ++ [a], rfl, by rw [List.map_append]; rfl, hw.snoc hδ'⟩
      · exact absurd hp (Option.some_ne_none p)
    · rcases ih with ⟨p₀, w, hp, rfl, hw⟩ | ⟨f', w, hp, -⟩
      · rw [← Option.some.inj hp] at hw
        exact Or.inr ⟨f, w, rfl, rfl, hfF, hfn, hw⟩
      · exact absurd hp (Option.some_ne_none f)

/-- The words reaching an old state of `A#` are the words of `A` reaching it. -/
theorem reach_withMarker_some {q : Q} {w' : List (Option α)} :
    (A.withMarker F n).Reach (some q) w' ↔ ∃ w, w' = w.map some ∧ A.Reach q w := by
  constructor
  · intro h
    rcases reach_withMarker_cases h with ⟨q₀, w, hq, hw', hw⟩ | ⟨f, w, hq, -⟩
    · rw [← Option.some.inj hq] at hw
      exact ⟨w, hw', hw⟩
    · exact absurd hq (Option.some_ne_none q)
  · rintro ⟨w, rfl, hw⟩
    exact hw.withMarker

/-- The words reaching `qF` are the words of the language followed by the end marker. -/
theorem reach_withMarker_none {w' : List (Option α)} :
    (A.withMarker F n).Reach none w' ↔
      ∃ f w, f ∈ F ∧ A.level f = n ∧ A.Reach f w ∧ w' = w.map some ++ [none] := by
  constructor
  · intro h
    rcases reach_withMarker_cases h with ⟨q₀, w, hq, -⟩ | ⟨f, w, -, hw', hF, hn, hw⟩
    · exact absurd hq.symm (Option.some_ne_none q₀)
    · exact ⟨f, w, hF, hn, hw, hw'⟩
  · rintro ⟨f, w, hF, hn, hw, rfl⟩
    exact Reach.snoc hw.withMarker (withMarker_δ_marker.2 ⟨hF, hn⟩)

/-- **(iii)** Reachability is preserved: if every state of `A` is reachable and some final state
has level `n`, every state of `A#` is reachable. -/
theorem withMarker_reachable (hreach : ∀ q, ∃ w, A.Reach q w) (hF : ∃ f ∈ F, A.level f = n) :
    ∀ q' : Option Q, ∃ w', (A.withMarker F n).Reach q' w'
  | none => by
    obtain ⟨f, hfF, hfn⟩ := hF
    obtain ⟨w, hw⟩ := hreach f
    exact ⟨w.map some ++ [none], reach_withMarker_none.2 ⟨f, w, hfF, hfn, hw, rfl⟩⟩
  | some q => by
    obtain ⟨w, hw⟩ := hreach q
    exact ⟨w.map some, hw.withMarker⟩

/-! ### Traces -/

/-- The traces of the language of `A` with final states `F`, read at level `n`:
`{[w] : w reaches some f ∈ F of level n}`. -/
def langTraces (A : LNFA α Q) (I : Indep α) (F : Set Q) (n : ℕ) : Set (Trace I) :=
  {t | ∃ f ∈ F, A.level f = n ∧ t ∈ A.traces I f}

/-- The map `t ↦ t · [#]`. -/
def addMarker (I : Indep α) (t : Trace I) : Trace I.withMarker :=
  Trace.lift I t * Trace.mk I.withMarker [none]

omit [Countable α] in
lemma addMarker_mk (w : List α) :
    addMarker I (Trace.mk I w) = Trace.mk I.withMarker (w.map some ++ [none]) := rfl

omit [Countable α] in
/-- `t ↦ t · [#]` is injective, by cancellation. -/
theorem addMarker_injective : Function.Injective (addMarker I) := fun _ _ h =>
  Trace.lift_injective (mul_right_cancel h)

omit [Countable α] in
lemma length_addMarker (t : Trace I) : (addMarker I t).length = t.length + 1 := by
  unfold addMarker
  rw [Trace.length_mul, Trace.length_lift, Trace.length_mk, List.length_singleton]

/-- The traces of an old state do not change. -/
theorem traces_withMarker_some (q : Q) :
    (A.withMarker F n).traces I.withMarker (some q) = Trace.lift I '' A.traces I q := by
  ext t
  constructor
  · rintro ⟨w', hw', rfl⟩
    obtain ⟨w, rfl, hw⟩ := reach_withMarker_some.1 hw'
    exact ⟨Trace.mk I w, ⟨w, hw, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w.map some, hw.withMarker, rfl⟩

/-- The traces of `qF` are the traces of the language, multiplied by the end marker. -/
theorem traces_withMarker_none :
    (A.withMarker F n).traces I.withMarker none = addMarker I '' A.langTraces I F n := by
  ext t
  constructor
  · rintro ⟨w', hw', rfl⟩
    obtain ⟨f, w, hF, hn, hw, rfl⟩ := reach_withMarker_none.1 hw'
    exact ⟨Trace.mk I w, ⟨f, hF, hn, w, hw, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨f, hF, hn, w, hw, rfl⟩, rfl⟩
    exact ⟨w.map some ++ [none], reach_withMarker_none.2 ⟨f, w, hF, hn, hw, rfl⟩, rfl⟩

/-- **(i)** The map `t ↦ t · [#]` is a bijection from the traces of the language onto `𝒯(qF)`
(Remark `rem:final`). -/
theorem bijOn_addMarker :
    Set.BijOn (addMarker I) (A.langTraces I F n)
      ((A.withMarker F n).traces I.withMarker none) := by
  rw [traces_withMarker_none]
  exact (addMarker_injective.injOn).bijOn_image

/-- **(i)** `C(qF)` is the number of traces of the language. -/
theorem C_withMarker_none :
    (A.withMarker F n).C I.withMarker none = (A.langTraces I F n).ncard := by
  unfold C
  rw [traces_withMarker_none, Set.ncard_image_of_injective _ addMarker_injective]

/-- The counts of the old states do not change. -/
theorem C_withMarker_some (q : Q) : (A.withMarker F n).C I.withMarker (some q) = A.C I q := by
  unfold C
  rw [traces_withMarker_some, Set.ncard_image_of_injective _ Trace.lift_injective]

/-- `qF` is reachable iff the language is nonempty. -/
theorem traces_withMarker_none_nonempty_iff :
    ((A.withMarker F n).traces I.withMarker none).Nonempty ↔ (A.langTraces I F n).Nonempty := by
  rw [traces_withMarker_none, Set.image_nonempty]

end LNFA

end CountingToSampling

#print axioms CountingToSampling.Indep.withMarker_traceEq_map_some
#print axioms CountingToSampling.Indep.withMarker_widthLE_iff
#print axioms CountingToSampling.Trace.lift_injective
#print axioms CountingToSampling.LNFA.withMarker_ord_lt_iff
#print axioms CountingToSampling.LNFA.withMarker_level_le
#print axioms CountingToSampling.LNFA.reach_withMarker_some
#print axioms CountingToSampling.LNFA.reach_withMarker_none
#print axioms CountingToSampling.LNFA.withMarker_reachable
#print axioms CountingToSampling.LNFA.traces_withMarker_some
#print axioms CountingToSampling.LNFA.traces_withMarker_none
#print axioms CountingToSampling.LNFA.bijOn_addMarker
#print axioms CountingToSampling.LNFA.C_withMarker_none
#print axioms CountingToSampling.LNFA.C_withMarker_some
#print axioms CountingToSampling.LNFA.traces_withMarker_none_nonempty_iff
