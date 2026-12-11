import CountingToSampling.FreshCoinsQueries
import CountingToSampling.BudgetSampler

/-!
# Algorithm 2 (`Attempt`) as written

Algorithm 2 of the paper reads: *run `Generate(h)`, aborting with `⊥` before query `|T|·M + 1`;
if `|S(qF)| > M` return `⊥`; draw `i` uniformly from `{1, …, M}`; if `i ≤ |S(qF)|` return the
`i`-th word of `S(qF)` in insertion order, otherwise `⊥`.*

The object used in the rest of the development, `LNFA.algAttemptLaw` (`EndToEnd.lean`), runs
`LNFA.generate` on the whole tape, returns `none` when the *complete* run has more than `|T|·M`
queries or `|S(qF)| > M`, and otherwise the word of index `i` in the fixed enumeration
`Finset.equivFin`.  This file proves that the two have the same output law, jointly with the
number of membership queries.

## Part 1: the order of the words (namespace `CountingToSampling`)

* `IsEnumAttempt S ok out`: the map `out : Ω → Fin M → Option T` is "an attempt with some
  enumeration": `out ω i = none` iff the run aborted or `i ≥ |S ω|`, and on a run that did not
  abort every element of `S ω` is `out ω i` for exactly one index `i`.
* `attemptOutE S e ok`: the attempt that uses an arbitrary family of enumerations
  `e ω : {x // x ∈ S ω} ≃ Fin (S ω).card` (it may depend on the outcome `ω` of the generation);
  `attemptOut S ok = attemptOutE S (fun ω => (S ω).equivFin) ok` (`attemptOut_eq_attemptOutE`).
  `attemptOutL S ℓ ok`: the attempt that returns the entry of index `i` of a list `ℓ ω` that
  lists `S ω` without repetition.  Both are `IsEnumAttempt` (`attemptOutE_isEnum`,
  `attemptOutL_isEnum`).
* `IsEnumAttempt.uniformFin_some`: for fixed `ω`, the index hits `t` with probability `1 / M`
  if the run did not abort and `t ∈ S ω`, and `0` otherwise, whatever the enumeration.
* **`IsEnumAttempt.map_prod_eq`**: two attempts with (possibly different) enumerations have the
  same law jointly with the generation outcome: for every `F : Ω → Option T → Z`,
  `(P ⊗ uniform).map (fun p => F p.1 (out p.1 p.2))` does not depend on the enumeration.
* **`IsEnumAttempt.map_eq_attemptLaw`**, `attemptOutE_law`, `attemptOutL_law`: the output law is
  `attemptLaw P S ok M`.  `IsEnumAttempt.real_some`:
  `Pr[output = some t] = (1 / M) * P (ok ∩ {t ∈ S})` whatever the enumeration.
* `IsEnumAttempt.map`, `attemptLaw_relabel`: renaming the outputs by an injective map.

## Part 2: truncation and insertion order (namespace `LNFA`)

* `LitState`: the state of the literal procedure: the family `fam` of sample sets, the query
  counter `cnt`, the flag `aborted`, and the list `ins` of the words of `S(qF)` in the order of
  insertion.
* `litNeed`, `litStep`, `litInit`: the sequential procedure of `FreshCoinsQueries.lean`
  (`algNeedQ`, `algStepQ`) with a query budget `b`.  At the pair `(τ, w)`: if the run has
  aborted, nothing happens; if `w ∈ S(src τ)` (a membership query is due) and `b` queries have
  already been asked, the run aborts *before* that query; otherwise the query is made, a fresh
  coin is flipped iff the child test succeeds, and on `true` the word `w a` is inserted in
  `S(tgt τ)` and, if `tgt τ = qF` and the word is new, appended to `ins`.
* `litRun`: the procedure on a tape; `litLaw`: its law with fresh coins (`FreshCoins.seqLaw`);
  `litLaw_eq_map_litRun`: fresh coins are tape coins.
* **Truncation, deterministic** (`litRun_trunc` for every prefix of every list of pairs; then for
  `LevelOrdered pairs` and `∀ q, level q ≤ N`):
  `litRun_aborted_iff` (the truncated run aborts iff `b < genQueries I ω N`),
  `litRun_fam` (if it does not abort, its sample sets are `generate I ω N`),
  `litRun_cnt` (it asks `min (genQueries I ω N) b` queries; `litRun_cnt_eq_attemptCost`: for
  `b = |T|·M` this is `attemptCost`), `litRun_cnt_le` (never more than `b`).
* **Truncation, in law** (`litLaw_map_trunc`): with fresh coins, the triple (aborted, number of
  queries asked, sample sets if not aborted) has the law of
  `(b < genQueries, min genQueries b, generate if genQueries ≤ b)` on a random tape.
* **Insertion order** (`litRun_ins_nodup`, `litRun_mem_ins`, `litRun_length_ins`): `ins` lists
  the current `S(qF)` without repetition, at every moment of every run.
* `litOut qF M s i`: steps 2–9 of Algorithm 2 on the final state `s` with the index `i`;
  `litAttemptLaw I W qF M pairs`: **the output law of the literal Algorithm 2**.
* **`litAttemptLaw_eq`**: `litAttemptLaw I W qF M pairs =
  (algAttemptLaw I n W qF M).map (Option.map CanWord.word)`;
  **`litAttemptLaw_map_wordToCan`**: read as canonical words of `𝒯(qF)`, the literal law *is*
  `algAttemptLaw I n W qF M`; `litAttemptLaw_real_some`, `litAttemptLaw_real_none`,
  `litAttemptLaw_real_some_eq` (`Pr[output = u] = Pr[u ∈ S(qF), no abort] / M`).
* **`litAttempt_joint_law`**: the pair (output, number of membership queries) of the literal
  Algorithm 2 has the joint law of `(attemptOut …, attemptCost …)` on a random tape and a
  uniform index, the pair used in `BudgetSampler.lean`.
* `algAttemptLaw_eq_of_enum`: `algAttemptLaw` is also the law of the attempt with any family of
  enumerations of the terminal sets.

## Modelling choices

* Those of `FreshCoins.lean` and `FreshCoinsQueries.lean`: the loop over the pairs
  (transition, word) follows a list `pairs` with `LevelOrdered pairs` (every pair once, sorted by
  the level of the target; the order inside a level is arbitrary); one membership query is
  counted for every pair `(τ, w)` with `w ∈ S(src τ)` when the pair is reached; a fresh coin is
  a `Measure.bind`.
* "Aborting before query `|T|·M + 1`": the run aborts at the first pair at which a query is due
  while the counter is already `b = |T|·M`.  An aborted run keeps its state (no further query,
  coin or insertion).  The remaining pairs of the list are still traversed, as no-ops.
* "Insertion order": `ins` starts as the list of the initial `S(qF)` (`[λ]` if `qF` is the
  initial state, `[]` otherwise) and a word is appended when it is inserted in `S(qF)` and is
  not yet in `ins`.  The `i`-th word is `ins[i-1]`; the index is `i : Fin M`, i.e. `0 ≤ i < M`,
  and the test `i ≤ |S(qF)|` of the paper is `(i : ℕ) < |S(qF)|`.
* The literal procedure outputs a *word* (`Option (List α)`), `algAttemptLaw` a canonical word
  of `𝒯(qF)` (`Option (CanWord A I qF)`).  `litAttemptLaw_eq` compares them through the injective
  map `Option.map CanWord.word`; `litAttemptLaw_map_wordToCan` through its left inverse
  `wordToCan`.
* `LitState` carries the discrete σ-algebra.  The general statements of Part 1 assume, as
  `attempt_some` does, that `Ω` is a finite type with measurable singletons, and that the
  output type `T` is countable.
* The uniform index and the generation coins are independent: the law is the pushforward of
  the product of the law of the final state and the uniform law on `Fin M`.

There is no `sorry` and no axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable section

namespace CountingToSampling

/-! ## Part 1: the order of the words -/

section Enumeration

variable {Ω T : Type*}

/-- `out` is **an attempt with some enumeration** of the terminal sets `S ω`: it returns `none`
exactly when the run aborted or the index is at least `|S ω|`, and on a run that did not abort
every element of `S ω` is returned for exactly one index. -/
structure IsEnumAttempt (S : Ω → Finset T) (ok : Set Ω) {M : ℕ} (out : Ω → Fin M → Option T) :
    Prop where
  /-- `none` iff the run aborted or the index is too large -/
  none_iff : ∀ ω i, out ω i = none ↔ ¬ (ω ∈ ok ∧ (i : ℕ) < (S ω).card)
  /-- the values are the elements of `S ω`, on the runs that did not abort -/
  exists_iff : ∀ ω t, (∃ i, out ω i = some t) ↔ ω ∈ ok ∧ t ∈ S ω
  /-- no element is returned for two indices -/
  inj : ∀ ω i j t, out ω i = some t → out ω j = some t → i = j

open Classical in
/-- The attempt that uses the enumeration `e ω` of `S ω`, which may depend on the outcome `ω` of
the generation: if the run did not abort and `i < |S ω|`, output the element of index `i` under
`e ω`; otherwise `none`. -/
def attemptOutE (S : Ω → Finset T) (e : ∀ ω, {x // x ∈ S ω} ≃ Fin (S ω).card) (ok : Set Ω)
    {M : ℕ} (ω : Ω) (i : Fin M) : Option T :=
  if h : ω ∈ ok ∧ (i : ℕ) < (S ω).card then some ((e ω).symm ⟨i, h.2⟩ : T) else none

/-- `attemptOut` is the attempt with the enumerations `Finset.equivFin`. -/
lemma attemptOut_eq_attemptOutE (S : Ω → Finset T) (ok : Set Ω) {M : ℕ} :
    (attemptOut S ok : Ω → Fin M → Option T) = attemptOutE S (fun ω => (S ω).equivFin) ok :=
  rfl

open Classical in
/-- The attempt that returns the entry of index `i` of the list `ℓ ω`: if the run did not abort
and `i < |S ω|`, output `(ℓ ω)[i]`; otherwise `none`. -/
def attemptOutL (S : Ω → Finset T) (ℓ : Ω → List T) (ok : Set Ω) {M : ℕ} (ω : Ω) (i : Fin M) :
    Option T :=
  if ω ∈ ok ∧ (i : ℕ) < (S ω).card then (ℓ ω)[(i : ℕ)]? else none

/-- The attempt with any family of enumerations is an attempt with some enumeration. -/
theorem attemptOutE_isEnum (S : Ω → Finset T) (e : ∀ ω, {x // x ∈ S ω} ≃ Fin (S ω).card)
    (ok : Set Ω) {M : ℕ} (hM : ∀ ω ∈ ok, (S ω).card ≤ M) :
    IsEnumAttempt S ok (attemptOutE S e ok (M := M)) where
  none_iff ω i := by
    unfold attemptOutE
    by_cases h : ω ∈ ok ∧ (i : ℕ) < (S ω).card
    · rw [dite_eq_left h]
      exact ⟨fun h' => absurd h' (Option.some_ne_none _), fun h' => absurd h h'⟩
    · rw [dite_eq_right h]
      exact ⟨fun _ => h, fun _ => rfl⟩
  exists_iff ω t := by
    constructor
    · rintro ⟨i, hi⟩
      unfold attemptOutE at hi
      by_cases h : ω ∈ ok ∧ (i : ℕ) < (S ω).card
      · rw [dite_eq_left h] at hi
        have h1 : ((e ω).symm ⟨i, h.2⟩ : T) = t := Option.some.inj hi
        exact ⟨h.1, h1 ▸ ((e ω).symm ⟨i, h.2⟩).2⟩
      · rw [dite_eq_right h] at hi
        exact absurd hi.symm (Option.some_ne_none _)
    · rintro ⟨hok, ht⟩
      have hlt : ((e ω ⟨t, ht⟩ : Fin (S ω).card) : ℕ) < M :=
        lt_of_lt_of_le (Fin.is_lt _) (hM ω hok)
      refine ⟨⟨(e ω ⟨t, ht⟩ : Fin (S ω).card), hlt⟩, ?_⟩
      have hi : ω ∈ ok ∧ (((⟨(e ω ⟨t, ht⟩ : Fin (S ω).card), hlt⟩ : Fin M) : ℕ)) < (S ω).card :=
        ⟨hok, (e ω ⟨t, ht⟩).is_lt⟩
      unfold attemptOutE
      rw [dite_eq_left hi]
      have h2 : (⟨((⟨(e ω ⟨t, ht⟩ : Fin (S ω).card), hlt⟩ : Fin M) : ℕ), hi.2⟩ : Fin (S ω).card)
          = e ω ⟨t, ht⟩ := Fin.ext rfl
      rw [h2, Equiv.symm_apply_apply]
  inj ω i j t hi hj := by
    unfold attemptOutE at hi hj
    by_cases h : ω ∈ ok ∧ (i : ℕ) < (S ω).card
    · by_cases h' : ω ∈ ok ∧ (j : ℕ) < (S ω).card
      · rw [dite_eq_left h] at hi
        rw [dite_eq_left h'] at hj
        have h1 : (e ω).symm ⟨i, h.2⟩ = (e ω).symm ⟨j, h'.2⟩ :=
          Subtype.ext ((Option.some.inj hi).trans (Option.some.inj hj).symm)
        have h2 : (⟨i, h.2⟩ : Fin (S ω).card) = ⟨j, h'.2⟩ := (e ω).symm.injective h1
        have h3 : (i : ℕ) = (j : ℕ) := congrArg (fun k : Fin (S ω).card => (k : ℕ)) h2
        exact Fin.ext h3
      · rw [dite_eq_right h'] at hj
        exact absurd hj.symm (Option.some_ne_none _)
    · rw [dite_eq_right h] at hi
      exact absurd hi.symm (Option.some_ne_none _)

/-- `attemptOut` is an attempt with some enumeration. -/
theorem attemptOut_isEnum (S : Ω → Finset T) (ok : Set Ω) {M : ℕ}
    (hM : ∀ ω ∈ ok, (S ω).card ≤ M) : IsEnumAttempt S ok (attemptOut S ok (M := M)) :=
  attemptOutE_isEnum S (fun ω => (S ω).equivFin) ok hM

/-- The attempt that indexes a list of `S ω` without repetition is an attempt with some
enumeration.  The hypotheses on the list are needed only on the runs that do not abort. -/
theorem attemptOutL_isEnum (S : Ω → Finset T) (ℓ : Ω → List T) (ok : Set Ω) {M : ℕ}
    (hM : ∀ ω ∈ ok, (S ω).card ≤ M) (hnd : ∀ ω ∈ ok, (ℓ ω).Nodup)
    (hmem : ∀ ω ∈ ok, ∀ t, t ∈ ℓ ω ↔ t ∈ S ω) :
    IsEnumAttempt S ok (attemptOutL S ℓ ok (M := M)) := by
  classical
  have hlen : ∀ ω ∈ ok, (ℓ ω).length = (S ω).card := by
    intro ω hω
    rw [← List.toFinset_card_of_nodup (hnd ω hω)]
    congr 1
    ext t
    rw [List.mem_toFinset]
    exact hmem ω hω t
  refine ⟨fun ω i => ?_, fun ω t => ?_, fun ω i j t hi hj => ?_⟩
  · unfold attemptOutL
    by_cases h : ω ∈ ok ∧ (i : ℕ) < (S ω).card
    · rw [ite_eq_left h]
      refine ⟨fun h' => ?_, fun h' => absurd h h'⟩
      have h1 : (ℓ ω).length ≤ (i : ℕ) := List.getElem?_eq_none_iff.1 h'
      rw [hlen ω h.1] at h1
      exact absurd h.2 (not_lt.2 h1)
    · rw [ite_eq_right h]
      exact ⟨fun _ => h, fun _ => rfl⟩
  · constructor
    · rintro ⟨i, hi⟩
      unfold attemptOutL at hi
      by_cases h : ω ∈ ok ∧ (i : ℕ) < (S ω).card
      · rw [ite_eq_left h] at hi
        exact ⟨h.1, (hmem ω h.1 t).1 (List.mem_of_getElem? hi)⟩
      · rw [ite_eq_right h] at hi
        exact absurd hi.symm (Option.some_ne_none _)
    · rintro ⟨hok, ht⟩
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 ((hmem ω hok t).2 ht)
      obtain ⟨hk', -⟩ := List.getElem?_eq_some_iff.1 hk
      rw [hlen ω hok] at hk'
      refine ⟨⟨k, lt_of_lt_of_le hk' (hM ω hok)⟩, ?_⟩
      have hc : ω ∈ ok ∧ (((⟨k, lt_of_lt_of_le hk' (hM ω hok)⟩ : Fin M) : ℕ)) < (S ω).card :=
        ⟨hok, hk'⟩
      unfold attemptOutL
      rw [ite_eq_left hc]
      exact hk
  · unfold attemptOutL at hi hj
    by_cases h : ω ∈ ok ∧ (i : ℕ) < (S ω).card
    · by_cases h' : ω ∈ ok ∧ (j : ℕ) < (S ω).card
      · rw [ite_eq_left h] at hi
        rw [ite_eq_left h'] at hj
        obtain ⟨hi', ei⟩ := List.getElem?_eq_some_iff.1 hi
        obtain ⟨hj', ej⟩ := List.getElem?_eq_some_iff.1 hj
        exact Fin.ext (((hnd ω h.1).getElem_inj_iff).1 (ei.trans ej.symm))
      · rw [ite_eq_right h'] at hj
        exact absurd hj.symm (Option.some_ne_none _)
    · rw [ite_eq_right h] at hi
      exact absurd hi.symm (Option.some_ne_none _)

/-- Renaming the outputs of an attempt by an injective map gives an attempt with some
enumeration of the renamed terminal sets. -/
theorem IsEnumAttempt.map {T' : Type*} {S : Ω → Finset T} {ok : Set Ω} {M : ℕ}
    {out : Ω → Fin M → Option T} (h : IsEnumAttempt S ok out) {f : T → T'}
    (hf : Function.Injective f) {S' : Ω → Finset T'}
    (hS' : ∀ ω t', t' ∈ S' ω ↔ ∃ t ∈ S ω, f t = t') :
    IsEnumAttempt S' ok (fun ω i => Option.map f (out ω i)) := by
  classical
  have hcard : ∀ ω, (S' ω).card = (S ω).card := by
    intro ω
    have himg : S' ω = (S ω).image f := by
      ext t'
      rw [hS', Finset.mem_image]
    rw [himg, Finset.card_image_of_injective _ hf]
  refine ⟨fun ω i => ?_, fun ω t' => ?_, fun ω i j t' hi hj => ?_⟩
  · rw [Option.map_eq_none_iff, hcard]
    exact h.none_iff ω i
  · constructor
    · rintro ⟨i, hi⟩
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hi
      obtain ⟨hok, hmem⟩ := (h.exists_iff ω t).1 ⟨i, ht⟩
      exact ⟨hok, (hS' ω _).2 ⟨t, hmem, rfl⟩⟩
    · rintro ⟨hok, ht'⟩
      obtain ⟨t, ht, rfl⟩ := (hS' ω t').1 ht'
      obtain ⟨i, hi⟩ := (h.exists_iff ω t).2 ⟨hok, ht⟩
      exact ⟨i, by rw [hi]; rfl⟩
  · obtain ⟨t, ht, hft⟩ := Option.map_eq_some_iff.1 hi
    obtain ⟨s, hs, hfs⟩ := Option.map_eq_some_iff.1 hj
    have hts : t = s := hf (hft.trans hfs.symm)
    rw [← hts] at hs
    exact h.inj ω i j t ht hs

lemma uniformFin_singleton {M : ℕ} (j : Fin M) : uniformFin M {j} = (M : ℝ≥0∞)⁻¹ := by
  rw [uniformOn_univ, Measure.count_singleton, Fintype.card_fin, one_div]

/-- For fixed generation randomness `ω`, the index hits a given `t` with probability `1 / M` if
the run did not abort and `t ∈ S ω`, and with probability `0` otherwise: **whatever the
enumeration**. -/
theorem IsEnumAttempt.uniformFin_some {S : Ω → Finset T} {ok : Set Ω} {M : ℕ}
    {out : Ω → Fin M → Option T} (h : IsEnumAttempt S ok out) (ω : Ω) (t : T) :
    uniformFin M {i | out ω i = some t}
      = (ok ∩ {ω | t ∈ S ω}).indicator (fun _ => (M : ℝ≥0∞)⁻¹) ω := by
  by_cases hω : ω ∈ ok ∩ {ω | t ∈ S ω}
  · obtain ⟨j, hj⟩ := (h.exists_iff ω t).2 hω
    have hset : {i : Fin M | out ω i = some t} = {j} := by
      ext i
      exact ⟨fun hi => h.inj ω i j t hi hj, fun hi => by rw [Set.mem_singleton_iff.1 hi]; exact hj⟩
    rw [hset, Set.indicator_of_mem hω, uniformFin_singleton]
  · have hset : {i : Fin M | out ω i = some t} = ∅ := by
      ext i
      exact ⟨fun hi => absurd ((h.exists_iff ω t).1 ⟨i, hi⟩) hω, fun hi => absurd hi id⟩
    rw [hset, measure_empty, Set.indicator_of_notMem hω]

/-- For fixed generation randomness, two attempts with some enumeration return each value with
the same probability. -/
theorem IsEnumAttempt.uniformFin_fiber {S : Ω → Finset T} {ok : Set Ω} {M : ℕ}
    {out out' : Ω → Fin M → Option T} (h : IsEnumAttempt S ok out)
    (h' : IsEnumAttempt S ok out') (ω : Ω) (y : Option T) :
    uniformFin M {i | out ω i = y} = uniformFin M {i | out' ω i = y} := by
  cases y with
  | none =>
    have hset : {i : Fin M | out ω i = none} = {i | out' ω i = none} := by
      ext i
      exact (h.none_iff ω i).trans (h'.none_iff ω i).symm
    rw [hset]
  | some t => rw [h.uniformFin_some, h'.uniformFin_some]

/-- For fixed generation randomness, two attempts with some enumeration have the same output
law. -/
theorem IsEnumAttempt.map_uniformFin_eq [Countable T] {S : Ω → Finset T} {ok : Set Ω} {M : ℕ}
    {out out' : Ω → Fin M → Option T} (h : IsEnumAttempt S ok out)
    (h' : IsEnumAttempt S ok out') (ω : Ω) :
    (uniformFin M).map (out ω) = (uniformFin M).map (out' ω) := by
  refine Measure.ext_of_singleton fun y => ?_
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  exact h.uniformFin_fiber h' ω y

variable [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- **The enumeration does not matter, jointly with the generation outcome.**  Two attempts
with some enumeration of the same terminal sets (the enumerations may depend on the outcome of
the generation) give the same law to every function of the generation outcome and of the
output. -/
theorem IsEnumAttempt.map_prod_eq [Countable T] {Z : Type*} [MeasurableSpace Z] (P : Measure Ω)
    {S : Ω → Finset T} {ok : Set Ω} {M : ℕ} {out out' : Ω → Fin M → Option T}
    (h : IsEnumAttempt S ok out) (h' : IsEnumAttempt S ok out') (F : Ω → Option T → Z) :
    (P.prod (uniformFin M)).map (fun p => F p.1 (out p.1 p.2))
      = (P.prod (uniformFin M)).map (fun p => F p.1 (out' p.1 p.2)) := by
  ext B hB
  have hm : ∀ o : Ω → Fin M → Option T,
      Measurable (fun p : Ω × Fin M => F p.1 (o p.1 p.2)) := fun o => Measurable.of_discrete
  rw [Measure.map_apply (hm out) hB, Measure.map_apply (hm out') hB,
    Measure.prod_apply MeasurableSet.of_discrete, Measure.prod_apply MeasurableSet.of_discrete]
  refine lintegral_congr fun ω => ?_
  have key : ∀ o : Ω → Fin M → Option T,
      uniformFin M (Prod.mk ω ⁻¹' ((fun p : Ω × Fin M => F p.1 (o p.1 p.2)) ⁻¹' B))
        = ((uniformFin M).map (o ω)) {y | F ω y ∈ B} := by
    intro o
    rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    rfl
  rw [key out, key out', h.map_uniformFin_eq h' ω]

/-- **The order of the words does not matter**: an attempt with some enumeration of the
terminal sets has the output law `attemptLaw P S ok M`. -/
theorem IsEnumAttempt.map_eq_attemptLaw [Countable T] (P : Measure Ω) {S : Ω → Finset T}
    {ok : Set Ω} {M : ℕ} (hM : ∀ ω ∈ ok, (S ω).card ≤ M) {out : Ω → Fin M → Option T}
    (h : IsEnumAttempt S ok out) :
    (P.prod (uniformFin M)).map (fun p => out p.1 p.2) = attemptLaw P S ok M :=
  h.map_prod_eq P (attemptOut_isEnum S ok hM) fun _ y => y

/-- Whatever the enumeration, the output is `some t` with probability
`(1 / M) * P (ok ∩ {t ∈ S})`. -/
theorem IsEnumAttempt.real_some [Countable T] (P : Measure Ω) {S : Ω → Finset T} {ok : Set Ω}
    {M : ℕ} (hM : ∀ ω ∈ ok, (S ω).card ≤ M) {out : Ω → Fin M → Option T}
    (h : IsEnumAttempt S ok out) (t : T) :
    ((P.prod (uniformFin M)).map (fun p => out p.1 p.2)).real {some t}
      = (1 / M) * P.real (ok ∩ {ω | t ∈ S ω}) := by
  rw [h.map_eq_attemptLaw P hM, attempt_some P S ok hM t]

/-- **Arbitrary enumerations.**  The attempt that outputs the element of index `i` under an
enumeration `e ω` of `S ω`, which may be different for every outcome `ω` of the generation, has
the output law `attemptLaw P S ok M` (which uses `Finset.equivFin`). -/
theorem attemptOutE_law [Countable T] (P : Measure Ω) (S : Ω → Finset T)
    (e : ∀ ω, {x // x ∈ S ω} ≃ Fin (S ω).card) (ok : Set Ω) {M : ℕ}
    (hM : ∀ ω ∈ ok, (S ω).card ≤ M) :
    (P.prod (uniformFin M)).map (fun p => attemptOutE S e ok p.1 p.2) = attemptLaw P S ok M :=
  (attemptOutE_isEnum S e ok hM).map_eq_attemptLaw P hM

/-- With an arbitrary family of enumerations the output is `some t` with probability
`(1 / M) * P (ok ∩ {t ∈ S})`. -/
theorem attemptOutE_real_some [Countable T] (P : Measure Ω) (S : Ω → Finset T)
    (e : ∀ ω, {x // x ∈ S ω} ≃ Fin (S ω).card) (ok : Set Ω) {M : ℕ}
    (hM : ∀ ω ∈ ok, (S ω).card ≤ M) (t : T) :
    ((P.prod (uniformFin M)).map (fun p => attemptOutE S e ok p.1 p.2)).real {some t}
      = (1 / M) * P.real (ok ∩ {ω | t ∈ S ω}) :=
  (attemptOutE_isEnum S e ok hM).real_some P hM t

/-- **Lists.**  The attempt that outputs the entry of index `i` of a list `ℓ ω` of `S ω` without
repetition has the output law `attemptLaw P S ok M`. -/
theorem attemptOutL_law [Countable T] (P : Measure Ω) (S : Ω → Finset T) (ℓ : Ω → List T)
    (ok : Set Ω) {M : ℕ} (hM : ∀ ω ∈ ok, (S ω).card ≤ M) (hnd : ∀ ω ∈ ok, (ℓ ω).Nodup)
    (hmem : ∀ ω ∈ ok, ∀ t, t ∈ ℓ ω ↔ t ∈ S ω) :
    (P.prod (uniformFin M)).map (fun p => attemptOutL S ℓ ok p.1 p.2) = attemptLaw P S ok M :=
  (attemptOutL_isEnum S ℓ ok hM hnd hmem).map_eq_attemptLaw P hM

/-- **Renaming the outputs.**  If `f` is injective and `S' ω` is the image of `S ω` under `f`,
the attempt for `S'` has the law of the attempt for `S` with the outputs renamed by `f`. -/
theorem attemptLaw_relabel {T' : Type*} [Countable T'] (P : Measure Ω) (S : Ω → Finset T)
    (ok : Set Ω) {M : ℕ} (hM : ∀ ω ∈ ok, (S ω).card ≤ M) {f : T → T'}
    (hf : Function.Injective f) {S' : Ω → Finset T'}
    (hS' : ∀ ω t', t' ∈ S' ω ↔ ∃ t ∈ S ω, f t = t') :
    attemptLaw P S' ok M = (attemptLaw P S ok M).map (Option.map f) := by
  classical
  have hM' : ∀ ω ∈ ok, (S' ω).card ≤ M := by
    intro ω hω
    have himg : S' ω = (S ω).image f := by
      ext t'
      rw [hS', Finset.mem_image]
    rw [himg, Finset.card_image_of_injective _ hf]
    exact hM ω hω
  have h := ((attemptOut_isEnum S ok hM).map hf hS').map_eq_attemptLaw P hM'
  rw [← h, attemptLaw, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  rfl

end Enumeration

/-! ## Part 2: truncation and insertion order -/

namespace LNFA

/-- **The state of the literal Algorithm 2** during the generation: the family of sample sets,
the number of membership queries asked so far, the flag "aborted", and the words of `S(qF)` in
the order of insertion. -/
structure LitState (α Q : Type*) where
  /-- the family of sample sets -/
  fam : Q → Finset (List α)
  /-- the number of membership queries asked so far -/
  cnt : ℕ
  /-- the run was aborted because the query budget is exhausted -/
  aborted : Bool
  /-- the words of `S(qF)` in the order of insertion -/
  ins : List (List α)

/-- The discrete σ-algebra on the states. -/
instance LitState.instMeasurableSpace (α Q : Type*) : MeasurableSpace (LitState α Q) := ⊤

instance LitState.instDiscreteMeasurableSpace (α Q : Type*) :
    DiscreteMeasurableSpace (LitState α Q) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

variable {α Q : Type*} [Finite α] [Finite Q] (A : LNFA α Q) (I : Indep α) {N : ℕ}

/-- The initial state: the initial sample sets, no query, not aborted, and the list of the
initial `S(qF)` (`[λ]` if `qF` is the initial state, `[]` otherwise). -/
def litInit (qF : Q) : LitState α Q :=
  { fam := A.algInit
    cnt := 0
    aborted := false
    ins := (A.algInit qF).toList }

/-- **The condition for flipping a coin** in the procedure with the query budget `b`: the run
has not aborted, it does not abort at this pair, and the condition `algNeed` of Algorithm 1
holds (the word is in the sample set of the source and the child test succeeds). -/
def litNeed (b : ℕ) (s : LitState α Q) (x : A.Trans × WordsLE α N) : Prop :=
  s.aborted = false ∧ ¬ (x.2.1 ∈ s.fam x.1.src ∧ b ≤ s.cnt) ∧ A.algNeed I s.fam x

open Classical in
/-- **The update of the procedure with the query budget `b`** at the pair `(τ, w)`,
`τ = (p, a, q)`, with the coin `c`.  If the run has aborted, nothing changes.  If `w ∈ S(p)`,
so that a membership query is due, and `b` queries have already been asked, the run aborts
before the query.  Otherwise the family and the counter are updated as in `algStepQ`, and the
word `w a` is appended to the insertion list if it is inserted in `S(qF)` and is not yet in the
list. -/
def litStep (b : ℕ) (qF : Q) (s : LitState α Q) (x : A.Trans × WordsLE α N) (c : Bool) :
    LitState α Q :=
  if s.aborted = true then s
  else if x.2.1 ∈ s.fam x.1.src ∧ b ≤ s.cnt then { s with aborted := true }
  else
    { fam := A.algStep s.fam x c
      cnt := if x.2.1 ∈ s.fam x.1.src then s.cnt + 1 else s.cnt
      aborted := false
      ins := if c = true ∧ x.1.tgt = qF ∧ x.2.1 ++ [x.1.letter] ∉ s.ins then
          s.ins ++ [x.2.1 ++ [x.1.letter]]
        else s.ins }

open Classical in
/-- The generation with the query budget `b` on a tape. -/
def litRun (b : ℕ) (qF : Q) (ω : A.Tape N) (pairs : List (A.Trans × WordsLE α N)) :
    LitState α Q :=
  FreshCoins.tapeRun (A.litNeed I b) (A.litStep b qF) ω pairs (A.litInit qF)

variable {A I}

/-! ### The deterministic statements -/

section Deterministic

variable {b : ℕ} {qF : Q} {ω : A.Tape N}

omit [Finite α] [Finite Q] in
open Classical in
lemma litRun_concat (b : ℕ) (qF : Q) (ω : A.Tape N) (L : List (A.Trans × WordsLE α N))
    (x : A.Trans × WordsLE α N) :
    A.litRun I b qF ω (L ++ [x]) =
      A.litStep b qF (A.litRun I b qF ω L) x
        (if A.litNeed I b (A.litRun I b qF ω L) x then ω x else false) :=
  FreshCoins.tapeRun_concat (A.litNeed I b) (A.litStep b qF) ω L x (A.litInit qF)

omit [Finite α] [Finite Q] in
lemma litStep_of_aborted {s : LitState α Q} (hs : s.aborted = true)
    (x : A.Trans × WordsLE α N) (c : Bool) : A.litStep b qF s x c = s := by
  unfold litStep
  rw [ite_eq_left hs]

omit [Finite α] [Finite Q] in
lemma litStep_of_abort {s : LitState α Q} (hs : s.aborted = false)
    {x : A.Trans × WordsLE α N} (hx : x.2.1 ∈ s.fam x.1.src ∧ b ≤ s.cnt) (c : Bool) :
    A.litStep b qF s x c = { s with aborted := true } := by
  classical
  have hs' : ¬ s.aborted = true := by rw [hs]; exact Bool.false_ne_true
  unfold litStep
  rw [ite_eq_right hs', ite_eq_left hx]

omit [Finite α] [Finite Q] in
open Classical in
lemma litStep_of_step {s : LitState α Q} (hs : s.aborted = false)
    {x : A.Trans × WordsLE α N} (hx : ¬ (x.2.1 ∈ s.fam x.1.src ∧ b ≤ s.cnt)) (c : Bool) :
    A.litStep b qF s x c =
      { fam := A.algStep s.fam x c
        cnt := if x.2.1 ∈ s.fam x.1.src then s.cnt + 1 else s.cnt
        aborted := false
        ins := if c = true ∧ x.1.tgt = qF ∧ x.2.1 ++ [x.1.letter] ∉ s.ins then
            s.ins ++ [x.2.1 ++ [x.1.letter]]
          else s.ins } := by
  have hs' : ¬ s.aborted = true := by rw [hs]; exact Bool.false_ne_true
  unfold litStep
  rw [ite_eq_right hs', ite_eq_right hx]

omit [Finite α] [Finite Q] in
/-- **The insertion list is preserved by a step**: if it lists `S(qF)` without repetition
before the step, it does so after the step. -/
lemma litStep_ins {s : LitState α Q} (x : A.Trans × WordsLE α N) (c : Bool)
    (hs : s.ins.Nodup ∧ ∀ v, v ∈ s.ins ↔ v ∈ s.fam qF) :
    (A.litStep b qF s x c).ins.Nodup ∧
      ∀ v, v ∈ (A.litStep b qF s x c).ins ↔ v ∈ (A.litStep b qF s x c).fam qF := by
  classical
  by_cases ha : s.aborted = true
  · rw [litStep_of_aborted ha]
    exact hs
  · have ha' : s.aborted = false := by simpa using ha
    by_cases hx : x.2.1 ∈ s.fam x.1.src ∧ b ≤ s.cnt
    · rw [litStep_of_abort ha' hx]
      exact hs
    · rw [litStep_of_step ha' hx]
      show (if c = true ∧ x.1.tgt = qF ∧ x.2.1 ++ [x.1.letter] ∉ s.ins then
            s.ins ++ [x.2.1 ++ [x.1.letter]] else s.ins).Nodup ∧
          ∀ v, v ∈ (if c = true ∧ x.1.tgt = qF ∧ x.2.1 ++ [x.1.letter] ∉ s.ins then
            s.ins ++ [x.2.1 ++ [x.1.letter]] else s.ins) ↔ v ∈ A.algStep s.fam x c qF
      by_cases hc : c = true ∧ x.1.tgt = qF ∧ x.2.1 ++ [x.1.letter] ∉ s.ins
      · rw [ite_eq_left hc]
        refine ⟨List.Nodup.append hs.1 (List.nodup_singleton _) ?_, fun v => ?_⟩
        · intro a ha1 ha2
          rw [List.mem_singleton] at ha2
          rw [ha2] at ha1
          exact hc.2.2 ha1
        · rw [List.mem_append, List.mem_singleton, mem_algStep, hs.2 v]
          exact or_congr_right ⟨fun h => ⟨hc.1, hc.2.1.symm, h⟩, fun h => h.2.2⟩
      · rw [ite_eq_right hc]
        refine ⟨hs.1, fun v => ?_⟩
        rw [mem_algStep, hs.2 v]
        refine ⟨fun h => Or.inl h, fun h => h.elim id fun h' => ?_⟩
        obtain ⟨h1, h2, h3⟩ := h'
        by_contra hv
        refine hc ⟨h1, h2.symm, fun hin => hv ?_⟩
        rw [h3]
        exact (hs.2 _).1 hin

omit [Finite α] [Finite Q] in
/-- **Insertion order.**  At every moment of every run, the insertion list lists the current
sample set `S(qF)` without repetition. -/
theorem litRun_ins (b : ℕ) (qF : Q) (ω : A.Tape N) (L : List (A.Trans × WordsLE α N)) :
    (A.litRun I b qF ω L).ins.Nodup ∧
      ∀ v, v ∈ (A.litRun I b qF ω L).ins ↔ v ∈ (A.litRun I b qF ω L).fam qF := by
  classical
  induction L using List.reverseRecOn with
  | nil =>
    show ((A.algInit qF).toList).Nodup ∧ ∀ v, v ∈ (A.algInit qF).toList ↔ v ∈ A.algInit qF
    exact ⟨Finset.nodup_toList _, fun v => Finset.mem_toList⟩
  | append_singleton L x ih =>
    rw [litRun_concat]
    exact litStep_ins x _ ih

omit [Finite α] [Finite Q] in
/-- The insertion list has no repetition. -/
theorem litRun_ins_nodup (b : ℕ) (qF : Q) (ω : A.Tape N) (L : List (A.Trans × WordsLE α N)) :
    (A.litRun I b qF ω L).ins.Nodup := (litRun_ins b qF ω L).1

omit [Finite α] [Finite Q] in
/-- The insertion list contains exactly the words of the current `S(qF)`. -/
theorem litRun_mem_ins (b : ℕ) (qF : Q) (ω : A.Tape N) (L : List (A.Trans × WordsLE α N))
    (v : List α) :
    v ∈ (A.litRun I b qF ω L).ins ↔ v ∈ (A.litRun I b qF ω L).fam qF := (litRun_ins b qF ω L).2 v

omit [Finite α] [Finite Q] in
/-- The insertion list has as many entries as `S(qF)` has words. -/
theorem litRun_length_ins (b : ℕ) (qF : Q) (ω : A.Tape N) (L : List (A.Trans × WordsLE α N)) :
    (A.litRun I b qF ω L).ins.length = ((A.litRun I b qF ω L).fam qF).card := by
  classical
  rw [← List.toFinset_card_of_nodup (litRun_ins_nodup b qF ω L)]
  congr 1
  ext v
  rw [List.mem_toFinset]
  exact litRun_mem_ins b qF ω L v

omit [Finite α] [Finite Q] in
/-- The query counter of the complete run does not decrease. -/
lemma algRunQ_snd_mono (ω : A.Tape N) (L : List (A.Trans × WordsLE α N))
    (x : A.Trans × WordsLE α N) : (A.algRunQ I ω L).2 ≤ (A.algRunQ I ω (L ++ [x])).2 := by
  classical
  have hstep : (A.algRunQ I ω (L ++ [x])).2 =
      if x.2.1 ∈ (A.algRunQ I ω L).1 x.1.src then (A.algRunQ I ω L).2 + 1
      else (A.algRunQ I ω L).2 := by
    rw [algRunQ_concat]
    rfl
  rw [hstep]
  split_ifs <;> omega

omit [Finite α] [Finite Q] in
/-- **Truncated and complete runs on the same tape.**  After every prefix `L` of every list of
pairs: either the truncated run has not aborted, it is in the state of the complete run, and
the complete run has asked at most `b` queries; or the truncated run has aborted after exactly
`b` queries and the complete run has asked more than `b` queries. -/
theorem litRun_trunc (b : ℕ) (qF : Q) (ω : A.Tape N) (L : List (A.Trans × WordsLE α N)) :
    ((A.litRun I b qF ω L).aborted = false ∧
        (A.litRun I b qF ω L).fam = (A.algRunQ I ω L).1 ∧
        (A.litRun I b qF ω L).cnt = (A.algRunQ I ω L).2 ∧ (A.algRunQ I ω L).2 ≤ b) ∨
      ((A.litRun I b qF ω L).aborted = true ∧ b < (A.algRunQ I ω L).2 ∧
        (A.litRun I b qF ω L).cnt = b) := by
  classical
  induction L using List.reverseRecOn with
  | nil => exact Or.inl ⟨rfl, rfl, rfl, Nat.zero_le b⟩
  | append_singleton L x ih =>
    have hmono := algRunQ_snd_mono (I := I) ω L x
    have hfull : A.algRunQ I ω (L ++ [x]) =
        A.algStepQ (A.algRunQ I ω L) x
          (if A.algNeed I (A.algRunQ I ω L).1 x then ω x else false) := algRunQ_concat ω L x
    have hfull2 : (A.algRunQ I ω (L ++ [x])).2 =
        if x.2.1 ∈ (A.algRunQ I ω L).1 x.1.src then (A.algRunQ I ω L).2 + 1
        else (A.algRunQ I ω L).2 := by
      rw [hfull]
      rfl
    rw [litRun_concat]
    rcases ih with ⟨ha, hfam, hcnt, hle⟩ | ⟨ha, hlt, hcnt⟩
    · by_cases hx : x.2.1 ∈ (A.litRun I b qF ω L).fam x.1.src ∧ b ≤ (A.litRun I b qF ω L).cnt
      · -- the run aborts before this query
        rw [litStep_of_abort ha hx]
        have hmem : x.2.1 ∈ (A.algRunQ I ω L).1 x.1.src := by rw [← hfam]; exact hx.1
        have hb : b ≤ (A.algRunQ I ω L).2 := by rw [← hcnt]; exact hx.2
        refine Or.inr ⟨rfl, ?_, ?_⟩
        · rw [hfull2, ite_eq_left hmem]
          omega
        · show (A.litRun I b qF ω L).cnt = b
          omega
      · -- an ordinary step, the same as in the complete run
        rw [litStep_of_step ha hx]
        have hneed : A.litNeed I b (A.litRun I b qF ω L) x ↔
            A.algNeed I (A.algRunQ I ω L).1 x := by
          unfold litNeed
          rw [hfam] at hx ⊢
          exact ⟨fun h => h.2.2, fun h => ⟨ha, hx, h⟩⟩
        have hcoin : (if A.litNeed I b (A.litRun I b qF ω L) x then ω x else false) =
            (if A.algNeed I (A.algRunQ I ω L).1 x then ω x else false) := by
          by_cases hn : A.algNeed I (A.algRunQ I ω L).1 x
          · rw [ite_eq_left hn, ite_eq_left (hneed.2 hn)]
          · rw [ite_eq_right hn, ite_eq_right (fun h => hn (hneed.1 h))]
        refine Or.inl ⟨rfl, ?_, ?_, ?_⟩
        · show A.algStep (A.litRun I b qF ω L).fam x _ = (A.algRunQ I ω (L ++ [x])).1
          rw [hfull, hcoin, hfam]
          rfl
        · show (if x.2.1 ∈ (A.litRun I b qF ω L).fam x.1.src then
              (A.litRun I b qF ω L).cnt + 1 else (A.litRun I b qF ω L).cnt)
            = (A.algRunQ I ω (L ++ [x])).2
          rw [hfull2, hfam, hcnt]
        · rw [hfull2]
          by_cases hmem : x.2.1 ∈ (A.algRunQ I ω L).1 x.1.src
          · rw [ite_eq_left hmem]
            have hnb : ¬ b ≤ (A.litRun I b qF ω L).cnt := fun hb =>
              hx ⟨by rw [hfam]; exact hmem, hb⟩
            omega
          · rw [ite_eq_right hmem]
            exact hle
    · rw [litStep_of_aborted ha]
      exact Or.inr ⟨ha, lt_of_lt_of_le hlt hmono, hcnt⟩

omit [Finite α] [Finite Q] in
/-- The truncated run never asks more than `b` queries. -/
theorem litRun_cnt_le (b : ℕ) (qF : Q) (ω : A.Tape N) (L : List (A.Trans × WordsLE α N)) :
    (A.litRun I b qF ω L).cnt ≤ b := by
  rcases litRun_trunc (I := I) b qF ω L with ⟨-, -, hcnt, hle⟩ | ⟨-, -, hcnt⟩
  · rw [hcnt]
    exact hle
  · exact hcnt.le

omit [Finite α] [Finite Q] in
/-- The truncated run aborts iff the complete run over the same list of pairs asks more than `b`
queries (any list of pairs). -/
theorem litRun_aborted_iff_algRunQ (b : ℕ) (qF : Q) (ω : A.Tape N)
    (L : List (A.Trans × WordsLE α N)) :
    (A.litRun I b qF ω L).aborted = true ↔ b < (A.algRunQ I ω L).2 := by
  rcases litRun_trunc (I := I) b qF ω L with ⟨ha, -, -, hle⟩ | ⟨ha, hlt, -⟩
  · rw [ha]
    exact ⟨fun h => absurd h Bool.false_ne_true, fun h => absurd hle (not_le.2 h)⟩
  · exact ⟨fun _ => hlt, fun _ => ha⟩

omit [Finite α] [Finite Q] in
/-- The truncated run asks `min (queries of the complete run) b` queries (any list of
pairs). -/
theorem litRun_cnt_algRunQ (b : ℕ) (qF : Q) (ω : A.Tape N) (L : List (A.Trans × WordsLE α N)) :
    (A.litRun I b qF ω L).cnt = min (A.algRunQ I ω L).2 b := by
  rcases litRun_trunc (I := I) b qF ω L with ⟨-, -, hcnt, hle⟩ | ⟨-, hlt, hcnt⟩
  · rw [hcnt, min_eq_left hle]
  · rw [hcnt, min_eq_right hlt.le]

variable {pairs : List (A.Trans × WordsLE α N)}

/-- **The truncated run aborts iff the complete run asks more than `b` queries.** -/
theorem litRun_aborted_iff (hN : ∀ q, A.level q ≤ N) (hp : A.LevelOrdered pairs) (b : ℕ)
    (qF : Q) (ω : A.Tape N) :
    (A.litRun I b qF ω pairs).aborted = true ↔ b < A.genQueries I ω N := by
  rw [litRun_aborted_iff_algRunQ, algRunQ_eq hN hp ω]

/-- **If the truncated run does not abort, its final sample sets are those of the complete
run.** -/
theorem litRun_fam (hN : ∀ q, A.level q ≤ N) (hp : A.LevelOrdered pairs) (b : ℕ) (qF : Q)
    (ω : A.Tape N) (ha : (A.litRun I b qF ω pairs).aborted = false) :
    (A.litRun I b qF ω pairs).fam = A.generate I ω N := by
  rcases litRun_trunc (I := I) b qF ω pairs with ⟨-, hfam, -, -⟩ | ⟨ha', -, -⟩
  · rw [hfam, algRunQ_eq hN hp ω]
  · rw [ha] at ha'
    exact absurd ha' Bool.false_ne_true

/-- **The truncated run asks `min (genQueries) b` membership queries.** -/
theorem litRun_cnt (hN : ∀ q, A.level q ≤ N) (hp : A.LevelOrdered pairs) (b : ℕ) (qF : Q)
    (ω : A.Tape N) :
    (A.litRun I b qF ω pairs).cnt = min (A.genQueries I ω N) b := by
  rw [litRun_cnt_algRunQ, algRunQ_eq hN hp ω]

/-- With the budget `|T|·M` of Algorithm 2, the number of queries of the truncated run is
`attemptCost`. -/
theorem litRun_cnt_eq_attemptCost (hN : ∀ q, A.level q ≤ N) (hp : A.LevelOrdered pairs)
    (M : ℕ) (qF : Q) (ω : A.Tape N) :
    (A.litRun I (Fintype.card A.Trans * M) qF ω pairs).cnt = A.attemptCost I N M ω :=
  litRun_cnt hN hp _ qF ω

end Deterministic

/-! ### Steps 2–9 of Algorithm 2 -/

/-- **Steps 2–9 of Algorithm 2** on the final state `s` of the generation, with the index `i`:
`⊥` if the generation aborted or `|S(qF)| > M` or `i ≥ |S(qF)|`; otherwise the word of index `i`
of `S(qF)` in the order of insertion. -/
def litOut (qF : Q) (M : ℕ) (s : LitState α Q) (i : Fin M) : Option (List α) :=
  if s.aborted = false ∧ (s.fam qF).card ≤ M ∧ (i : ℕ) < (s.fam qF).card then s.ins[(i : ℕ)]?
  else none

/-- A word is read as a canonical word of `𝒯(qF)` (`none` if it is not one). -/
def wordToCan (A : LNFA α Q) (I : Indep α) (qF : Q) (y : Option (List α)) :
    Option (CanWord A I qF) :=
  open Classical in
  y.bind fun w => if h : ∃ u : CanWord A I qF, u.word = w then some h.choose else none

lemma wordToCan_map_word (qF : Q) (y : Option (CanWord A I qF)) :
    wordToCan A I qF (Option.map CanWord.word y) = y := by
  classical
  cases y with
  | none => rfl
  | some u =>
    have hex : ∃ v : CanWord A I qF, v.word = u.word := ⟨u, rfl⟩
    show (if h : ∃ v : CanWord A I qF, v.word = u.word then some h.choose else none) = some u
    rw [dite_eq_left hex]
    exact congrArg some (CanWord.word_injective qF hex.choose_spec)

lemma optionMap_word_injective (qF : Q) :
    Function.Injective (Option.map (CanWord.word (A := A) (I := I) (qF := qF))) :=
  Option.map_injective (CanWord.word_injective qF)

/-! ### The laws -/

section Law

variable {n : ℕ} {pairs : List (A.Trans × WordsLE α n)}

open Classical in
/-- **The generation of Algorithm 2 with fresh coins**: the law of the final state of the
sequential procedure with the query budget `b`. -/
def litLaw (I : Indep α) (W : ValidW A) (b : ℕ) (qF : Q)
    (pairs : List (A.Trans × WordsLE α n)) : Measure (LitState α Q) :=
  FreshCoins.seqLaw (A.algBias W.h W.pos W.mono) (A.litNeed I b) (A.litStep b qF) pairs
    (A.litInit qF)

/-- **The output law of Algorithm 2 as written**: generation with fresh coins, aborted before
query `|T|·M + 1`; size test; uniform index; the word of that index in the order of
insertion. -/
def litAttemptLaw (I : Indep α) (W : ValidW A) (qF : Q) (M : ℕ)
    (pairs : List (A.Trans × WordsLE α n)) : Measure (Option (List α)) :=
  ((litLaw I W (Fintype.card A.Trans * M) qF pairs).prod (uniformFin M)).map
    fun p => litOut qF M p.1 p.2

/-- **Fresh coins are tape coins** for the truncated procedure. -/
theorem litLaw_eq_map_litRun (W : ValidW A) (b : ℕ) (qF : Q) (hnd : pairs.Nodup) :
    litLaw I W b qF pairs =
      (A.tapeMeasure W.h W.pos W.mono n).map fun ω => A.litRun I b qF ω pairs := by
  classical
  exact FreshCoins.seqLaw_eq_map_tapeRun (A.litNeed I b) (A.litStep b qF)
    (A.algBias W.h W.pos W.mono) hnd (A.litInit qF)

/-- **Truncation, in law.**  With fresh coins, the triple (aborted, number of queries asked,
sample sets if the run did not abort) of the procedure with the query budget `b` has the law of
`(b < genQueries, min genQueries b, generate if genQueries ≤ b)` on a random tape. -/
theorem litLaw_map_trunc (hn : ∀ q, A.level q ≤ n) (W : ValidW A) (b : ℕ) (qF : Q)
    (hp : A.LevelOrdered pairs) :
    (litLaw I W b qF pairs).map
        (fun s => (s.aborted, s.cnt, if s.aborted = true then none else some s.fam))
      = (A.tapeMeasure W.h W.pos W.mono n).map fun ω =>
          (decide (b < A.genQueries I ω n), min (A.genQueries I ω n) b,
            if b < A.genQueries I ω n then none else some (A.generate I ω n)) := by
  rw [litLaw_eq_map_litRun W b qF hp.nodup,
    Measure.map_map Measurable.of_discrete (measurable_of_finite _)]
  refine congrArg (fun f => Measure.map f _) (funext fun ω => ?_)
  have hab := litRun_aborted_iff (I := I) hn hp b qF ω
  have hcnt := litRun_cnt (I := I) hn hp b qF ω
  by_cases hlt : b < A.genQueries I ω n
  · have ha : (A.litRun I b qF ω pairs).aborted = true := hab.2 hlt
    simp only [Function.comp_apply, ha, hcnt, hlt, ↓reduceIte, decide_true]
  · have ha : (A.litRun I b qF ω pairs).aborted = false := by
      cases h : (A.litRun I b qF ω pairs).aborted with
      | false => rfl
      | true => exact absurd (hab.1 h) hlt
    have hfam := litRun_fam (I := I) hn hp b qF ω ha
    simp only [Function.comp_apply, ha, hcnt, hlt, hfam, ↓reduceIte, decide_false,
      Bool.false_eq_true]

/-- Transfer of a function of the final state and of the index to the tape. -/
lemma litLaw_prod_map {Z : Type*} [MeasurableSpace Z] (W : ValidW A) (b : ℕ) (qF : Q) (M : ℕ)
    (hnd : pairs.Nodup) (G : LitState α Q → Fin M → Z) :
    ((litLaw I W b qF pairs).prod (uniformFin M)).map (fun p => G p.1 p.2)
      = ((A.tapeMeasure W.h W.pos W.mono n).prod (uniformFin M)).map
          fun p => G (A.litRun I b qF p.1 pairs) p.2 := by
  have hG : Measurable (fun p : LitState α Q × Fin M => G p.1 p.2) :=
    measurable_from_prod_countable_left fun _ => Measurable.of_discrete
  have hrun : Measurable (fun ω : A.Tape n => A.litRun I b qF ω pairs) := measurable_of_finite _
  have hprod := Measure.map_prod_map (A.tapeMeasure W.h W.pos W.mono n) (uniformFin M) hrun
    (measurable_id (α := Fin M))
  rw [Measure.map_id] at hprod
  rw [litLaw_eq_map_litRun W b qF hnd, hprod,
    Measure.map_map hG (hrun.prodMap measurable_id)]
  rfl

/-- The literal attempt on a tape: the generation with the budget `|T|·M` on the tape `ω`,
then steps 2–9 with the index `i`. -/
def litOutTape (I : Indep α) (qF : Q) (M : ℕ) (pairs : List (A.Trans × WordsLE α n))
    (ω : A.Tape n) (i : Fin M) : Option (List α) :=
  litOut qF M (A.litRun I (Fintype.card A.Trans * M) qF ω pairs) i

/-- On a tape, the literal attempt is the attempt that indexes the insertion list of the
truncated run, with the abort event `algOk` of the complete run. -/
lemma litOutTape_eq (hn : ∀ q, A.level q ≤ n) (hp : A.LevelOrdered pairs) (qF : Q) (M : ℕ) :
    litOutTape I qF M pairs =
      attemptOutL (fun ω => A.generate I ω n qF)
        (fun ω => (A.litRun I (Fintype.card A.Trans * M) qF ω pairs).ins) (A.algOk I n qF M) := by
  classical
  funext ω i
  have hab := litRun_aborted_iff (I := I) hn hp (Fintype.card A.Trans * M) qF ω
  unfold litOutTape litOut attemptOutL
  by_cases hlt : Fintype.card A.Trans * M < A.genQueries I ω n
  · -- the truncated run aborts, and the complete run is not in `algOk`
    have ha : (A.litRun I (Fintype.card A.Trans * M) qF ω pairs).aborted = true := hab.2 hlt
    have hnok : ω ∉ A.algOk I n qF M := fun hω =>
      absurd (genQueries_le_of_mem_algOk hω) (not_le.2 hlt)
    have h1 : ¬ ((A.litRun I (Fintype.card A.Trans * M) qF ω pairs).aborted = false ∧
        ((A.litRun I (Fintype.card A.Trans * M) qF ω pairs).fam qF).card ≤ M ∧
        (i : ℕ) < ((A.litRun I (Fintype.card A.Trans * M) qF ω pairs).fam qF).card) := by
      rw [ha]
      exact fun h => absurd h.1 (by decide)
    have h2 : ¬ (ω ∈ A.algOk I n qF M ∧ (i : ℕ) < (A.generate I ω n qF).card) :=
      fun h => hnok h.1
    rw [ite_eq_right h1, ite_eq_right h2]
  · have ha : (A.litRun I (Fintype.card A.Trans * M) qF ω pairs).aborted = false := by
      cases h : (A.litRun I (Fintype.card A.Trans * M) qF ω pairs).aborted with
      | false => rfl
      | true => exact absurd (hab.1 h) hlt
    have hfam := litRun_fam (I := I) hn hp (Fintype.card A.Trans * M) qF ω ha
    have hq : (A.genQueries I ω n : ℝ) ≤ (Fintype.card A.Trans : ℝ) * M := by
      exact_mod_cast not_lt.1 hlt
    have hiff : ((A.litRun I (Fintype.card A.Trans * M) qF ω pairs).aborted = false ∧
        ((A.litRun I (Fintype.card A.Trans * M) qF ω pairs).fam qF).card ≤ M ∧
        (i : ℕ) < ((A.litRun I (Fintype.card A.Trans * M) qF ω pairs).fam qF).card) ↔
        (ω ∈ A.algOk I n qF M ∧ (i : ℕ) < (A.generate I ω n qF).card) := by
      rw [hfam]
      exact ⟨fun h => ⟨⟨h.2.1, hq⟩, h.2.2⟩, fun h => ⟨ha, h.1.1, h.2⟩⟩
    by_cases hc : ω ∈ A.algOk I n qF M ∧ (i : ℕ) < (A.generate I ω n qF).card
    · rw [ite_eq_left hc, ite_eq_left (hiff.2 hc)]
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hiff.1 h))]

/-- On a tape, the literal attempt is an attempt with some enumeration (the order of insertion)
of the sample sets `S(qF)` of the complete run, with the abort event `algOk`. -/
theorem litOutTape_isEnum (hn : ∀ q, A.level q ≤ n) (hp : A.LevelOrdered pairs) (qF : Q)
    (M : ℕ) :
    IsEnumAttempt (fun ω => A.generate I ω n qF) (A.algOk I n qF M)
      (litOutTape I qF M pairs) := by
  rw [litOutTape_eq hn hp qF M]
  have hnab : ∀ ω ∈ A.algOk I n qF M,
      (A.litRun I (Fintype.card A.Trans * M) qF ω pairs).aborted = false := by
    intro ω hω
    cases h : (A.litRun I (Fintype.card A.Trans * M) qF ω pairs).aborted with
    | false => rfl
    | true =>
      exact absurd (genQueries_le_of_mem_algOk hω)
        (not_le.2 ((litRun_aborted_iff (I := I) hn hp _ qF ω).1 h))
  refine attemptOutL_isEnum _ _ _ (fun ω hω => hω.1) (fun ω _ => litRun_ins_nodup _ qF ω pairs)
    fun ω hω t => ?_
  rw [litRun_mem_ins, litRun_fam hn hp _ qF ω (hnab ω hω)]

/-- The attempt of `algAttemptLaw`, with its outputs read as words, is an attempt with some
enumeration of the sample sets `S(qF)`. -/
theorem attemptOut_word_isEnum (qF : Q) (M : ℕ) :
    IsEnumAttempt (M := M) (fun ω => A.generate I ω n qF) (A.algOk I n qF M)
      (fun ω (i : Fin M) => Option.map CanWord.word
        (attemptOut (A.algTermSet I qF) (A.algOk I n qF M) ω i : Option (CanWord A I qF))) := by
  classical
  refine (attemptOut_isEnum (A.algTermSet I qF) (A.algOk I n qF M)
    fun ω hω => card_algTermSet_le_of_mem_algOk hω).map (CanWord.word_injective qF) fun ω w => ?_
  rw [← algTermSet_image_word qF ω, Finset.mem_image]

/-- **The joint law of the output and of the number of queries of the literal Algorithm 2.**
Let all levels be at most `n` and let `pairs` satisfy the order hypothesis.  The pair (output,
number of membership queries asked) of Algorithm 2 as written — fresh coins, abort before query
`|T|·M + 1`, size test, uniform index into the insertion order — has the joint law of
`(attemptOut (algTermSet) (algOk) ω i, attemptCost I n M ω)` for a random tape `ω` and an
independent uniform index `i`, the outputs being read as words. -/
theorem litAttempt_joint_law (hn : ∀ q, A.level q ≤ n) (W : ValidW A) (qF : Q) (M : ℕ)
    (hp : A.LevelOrdered pairs) :
    ((litLaw I W (Fintype.card A.Trans * M) qF pairs).prod (uniformFin M)).map
        (fun p => (litOut qF M p.1 p.2, p.1.cnt))
      = ((A.tapeMeasure W.h W.pos W.mono n).prod (uniformFin M)).map
          (fun p => (Option.map CanWord.word
            (attemptOut (A.algTermSet I qF) (A.algOk I n qF M) p.1 p.2 :
              Option (CanWord A I qF)), A.attemptCost I n M p.1)) := by
  have hFT : Fintype (A.Tape n) := Fintype.ofFinite _
  rw [litLaw_prod_map W _ qF M hp.nodup (fun s i => (litOut qF M s i, s.cnt))]
  have h1 : (fun p : A.Tape n × Fin M =>
        (litOut qF M (A.litRun I (Fintype.card A.Trans * M) qF p.1 pairs) p.2,
          (A.litRun I (Fintype.card A.Trans * M) qF p.1 pairs).cnt))
      = fun p => (litOutTape I qF M pairs p.1 p.2, A.attemptCost I n M p.1) := by
    funext p
    rw [litRun_cnt_eq_attemptCost hn hp M qF p.1]
    rfl
  rw [h1]
  exact (litOutTape_isEnum hn hp qF M).map_prod_eq (A.tapeMeasure W.h W.pos W.mono n)
    (attemptOut_word_isEnum qF M) fun ω y => (y, A.attemptCost I n M ω)

/-- **Algorithm 2 as written has the output law `algAttemptLaw`.**  Let all levels be at most
`n` and let `pairs` satisfy the order hypothesis.  The output law of the literal Algorithm 2 —
generation with fresh coins, aborted before query `|T|·M + 1`; `⊥` if `|S(qF)| > M`; a uniform
index `i`; the `i`-th word of `S(qF)` in the order of insertion — is the law `algAttemptLaw`
of the development (complete run on a tape, test `genQueries ≤ |T|·M`, enumeration
`Finset.equivFin`), with the canonical words of `𝒯(qF)` read as words. -/
theorem litAttemptLaw_eq (hn : ∀ q, A.level q ≤ n) (W : ValidW A) (qF : Q) (M : ℕ)
    (hp : A.LevelOrdered pairs) :
    litAttemptLaw I W qF M pairs = (algAttemptLaw I n W qF M).map (Option.map CanWord.word) := by
  have hFT : Fintype (A.Tape n) := Fintype.ofFinite _
  unfold litAttemptLaw
  rw [litLaw_prod_map W _ qF M hp.nodup (fun s i => litOut qF M s i)]
  have h := (litOutTape_isEnum (I := I) hn hp qF M).map_prod_eq
    (A.tapeMeasure W.h W.pos W.mono n) (attemptOut_word_isEnum qF M) fun _ y => y
  unfold algAttemptLaw attemptLaw
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  exact h

/-- **Algorithm 2 as written has the output law `algAttemptLaw`**, the output word being read as
a canonical word of `𝒯(qF)`. -/
theorem litAttemptLaw_map_wordToCan (hn : ∀ q, A.level q ≤ n) (W : ValidW A) (qF : Q) (M : ℕ)
    (hp : A.LevelOrdered pairs) :
    (litAttemptLaw I W qF M pairs).map (wordToCan A I qF) = algAttemptLaw I n W qF M := by
  rw [litAttemptLaw_eq hn W qF M hp, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  have hid : wordToCan A I qF ∘ Option.map CanWord.word = id :=
    funext fun y => wordToCan_map_word qF y
  rw [hid, Measure.map_id]

/-- The literal Algorithm 2 returns the canonical word `u` with the probability that
`algAttemptLaw` gives to `u`. -/
theorem litAttemptLaw_real_some (hn : ∀ q, A.level q ≤ n) (W : ValidW A) (qF : Q) (M : ℕ)
    (hp : A.LevelOrdered pairs) (u : CanWord A I qF) :
    (litAttemptLaw I W qF M pairs).real {some u.word}
      = (algAttemptLaw I n W qF M).real {some u} := by
  rw [litAttemptLaw_eq hn W qF M hp,
    map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete]
  congr 1
  ext y
  constructor
  · intro hy
    exact optionMap_word_injective qF (Set.mem_singleton_iff.1 hy)
  · intro hy
    rw [Set.mem_singleton_iff.1 hy]
    rfl

/-- The literal Algorithm 2 returns `⊥` with the probability that `algAttemptLaw` gives to
`none`. -/
theorem litAttemptLaw_real_none (hn : ∀ q, A.level q ≤ n) (W : ValidW A) (qF : Q) (M : ℕ)
    (hp : A.LevelOrdered pairs) :
    (litAttemptLaw I W qF M pairs).real {none} = (algAttemptLaw I n W qF M).real {none} := by
  rw [litAttemptLaw_eq hn W qF M hp,
    map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete]
  congr 1
  ext y
  constructor
  · intro hy
    exact Option.map_eq_none_iff.1 (Set.mem_singleton_iff.1 hy)
  · intro hy
    rw [Set.mem_singleton_iff.1 hy]
    rfl

/-- **Lemma `lem:attempt` for the literal algorithm, exact form.**  Algorithm 2 as written
returns the canonical word `u` of `𝒯(qF)` with probability
`(1 / M) · Pr[u ∈ S(qF) and the complete run passes both tests]`. -/
theorem litAttemptLaw_real_some_eq (hn : ∀ q, A.level q ≤ n) (W : ValidW A) (qF : Q) (M : ℕ)
    (hp : A.LevelOrdered pairs) (u : CanWord A I qF) :
    (litAttemptLaw I W qF M pairs).real {some u.word}
      = (1 / M) * (A.tapeMeasure W.h W.pos W.mono n).real
          (A.algOk I n qF M ∩ {ω | u ∈ A.algTermSet I qF ω}) := by
  have hFT : Fintype (A.Tape n) := Fintype.ofFinite _
  rw [litAttemptLaw_real_some hn W qF M hp u]
  exact attempt_some (A.tapeMeasure W.h W.pos W.mono n) (A.algTermSet I qF) (A.algOk I n qF M)
    (fun ω hω => card_algTermSet_le_of_mem_algOk hω) u

/-- `algAttemptLaw` is the law of the attempt with **any** family of enumerations of the
terminal sets (possibly different on every tape). -/
theorem algAttemptLaw_eq_of_enum (W : ValidW A) (qF : Q) (M : ℕ)
    (e : ∀ ω : A.Tape n,
      {u // u ∈ A.algTermSet I qF ω} ≃ Fin (A.algTermSet I qF ω).card) :
    ((A.tapeMeasure W.h W.pos W.mono n).prod (uniformFin M)).map
        (fun p => attemptOutE (A.algTermSet I qF) e (A.algOk I n qF M) p.1 p.2)
      = algAttemptLaw I n W qF M := by
  have hFT : Fintype (A.Tape n) := Fintype.ofFinite _
  exact attemptOutE_law (A.tapeMeasure W.h W.pos W.mono n) (A.algTermSet I qF) e
    (A.algOk I n qF M) fun ω hω => card_algTermSet_le_of_mem_algOk hω

end Law

end LNFA

end CountingToSampling

/-! ## Axiom audit -/

section AxiomAudit

open CountingToSampling CountingToSampling.LNFA

#print axioms attemptOutE_isEnum
#print axioms attemptOutL_isEnum
#print axioms IsEnumAttempt.uniformFin_some
#print axioms IsEnumAttempt.map_prod_eq
#print axioms IsEnumAttempt.map_eq_attemptLaw
#print axioms IsEnumAttempt.real_some
#print axioms attemptOutE_law
#print axioms attemptOutE_real_some
#print axioms attemptOutL_law
#print axioms attemptLaw_relabel
#print axioms litRun_ins
#print axioms litRun_trunc
#print axioms litRun_aborted_iff
#print axioms litRun_fam
#print axioms litRun_cnt
#print axioms litRun_cnt_eq_attemptCost
#print axioms litLaw_eq_map_litRun
#print axioms litLaw_map_trunc
#print axioms litOutTape_isEnum
#print axioms litAttempt_joint_law
#print axioms litAttemptLaw_eq
#print axioms litAttemptLaw_map_wordToCan
#print axioms litAttemptLaw_real_some
#print axioms litAttemptLaw_real_none
#print axioms litAttemptLaw_real_some_eq
#print axioms algAttemptLaw_eq_of_enum

end AxiomAudit
