import CountingToSampling.Main

/-!
# Step 1 of Algorithm 4: keep the states that reach `qF`

Algorithm 4 (`SAMPLE`), step 1: "Keep the states that reach `q_F`".  For a layered automaton
`A : LNFA α Q` and a state `qF` that is reachable from the initial state, this file defines the
restriction of `A` to the states with a path to `qF` and proves that nothing the sampler
depends on changes.

## Definitions

* `A.CoState qF = {q // ∃ v, A.Path q v qF}`: the states that reach `qF`.
* `A.coPrune qF h : LNFA α (A.CoState qF)`, for `h : ∃ v, A.Path A.init v qF`: the restriction
  of `A`, with the induced `level`, `δ` and `ord`.
* `A.coFinal qF : A.CoState qF`: the state `qF` of the restriction.

## Results

* `coPrune_reach_iff`: a word reaches a state of the restriction iff it reaches it in `A`
  (every state on a path from `init` to a state that reaches `qF` reaches `qF`);
  `coPrune_reach_final_iff`: in particular for `qF`.
* `coPrune_traces`, `coPrune_C` (and `coPrune_traces_final`, `coPrune_C_final`): the trace
  sets `𝒯(q)` and the counts `C(q)` are unchanged, in particular at `qF`.
* `coPrune_reachable`, `coPrune_traces_nonempty`: every state of the restriction is reachable
  if every state of `A` is.
* `coPrune_level`, `coPrune_level_le`: the levels are unchanged.
* `coPrune_co`: the restriction satisfies the hypothesis `hco` of `AdaptivePipeline.lean`,
  every state has a path to `qF` inside the restriction (`Path.coPrune`, `coPrune_path_iff`).
* `coPrune_factBound`: a factorization bound for `A` is one for the restriction.  The alphabet
  and the independence relation are the same, so the width is the same.
* `coPrune_ord_lt_iff`: the order of the transitions is the order of `A`.
* `coPrune_card_trans_le`, `coPrune_card_states_le`: the restriction has at most as many
  transitions and states as `A`.

There is no `sorry` and no axiom beyond `propext`, `Classical.choice`, `Quot.sound`.

## Deviations from the paper

* None.  The paper does not prove these facts; it uses them in the proof of Theorem 10.1
  ("these states reach `q_F` and so `h(q) ≤ h(q_F)`").
* The restriction needs `qF` to be reachable from the initial state (`h`), so that the initial
  state is kept; Algorithm 4 returns `⊥` before this step otherwise.
-/

noncomputable section

namespace CountingToSampling

namespace LNFA

variable {α Q : Type*}

/-- A path can be extended by a transition at its source. -/
private lemma path_cons {A : LNFA α Q} {p q r : Q} {a : α} {v : List α} (hδ : A.δ p a q)
    (hv : A.Path q v r) : A.Path p (a :: v) r := by
  induction hv with
  | nil => exact (Path.nil p).snoc hδ
  | snoc _ hδ' ih => exact ih.snoc hδ'

/-- **The states that reach `qF`.** -/
abbrev CoState (A : LNFA α Q) (qF : Q) : Type _ := {q : Q // ∃ v, A.Path q v qF}

/-- **The restriction of `A` to the states that reach `qF`** (step 1 of Algorithm 4), for a
state `qF` that is reachable from the initial state.  Levels, transitions and the order of
the transitions are those of `A`. -/
def coPrune (A : LNFA α Q) (qF : Q) (h : ∃ v, A.Path A.init v qF) : LNFA α (A.CoState qF) where
  init := ⟨A.init, h⟩
  level q := A.level q.1
  δ p a q := A.δ p.1 a q.1
  level_init := A.level_init
  level_δ := fun hδ => A.level_δ hδ
  ord t := A.ord (t.1.1, t.2.1, t.2.2.1)
  ord_inj := by
    rintro ⟨⟨p, hp⟩, a, ⟨q, hq⟩⟩ ⟨⟨p', hp'⟩, a', ⟨q', hq'⟩⟩ hord
    have h3 : (p, a, q) = (p', a', q') := A.ord_inj hord
    simp only [Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl, rfl⟩ := h3
    rfl

/-- The state `qF` of the restriction. -/
def coFinal (A : LNFA α Q) (qF : Q) : A.CoState qF := ⟨qF, [], Path.nil qF⟩

variable {A : LNFA α Q} {qF : Q} {h : ∃ v, A.Path A.init v qF}

@[simp] lemma coFinal_val : (A.coFinal qF).1 = qF := rfl

/-- **The levels are unchanged.** -/
@[simp] lemma coPrune_level (q : A.CoState qF) : (A.coPrune qF h).level q = A.level q.1 := rfl

lemma coPrune_init : (A.coPrune qF h).init = ⟨A.init, h⟩ := rfl

lemma coPrune_δ_iff {p q : A.CoState qF} {a : α} :
    (A.coPrune qF h).δ p a q ↔ A.δ p.1 a q.1 := Iff.rfl

/-- The order of the transitions is the order of `A`. -/
theorem coPrune_ord_lt_iff {p q p' q' : A.CoState qF} {a a' : α} :
    (A.coPrune qF h).ord (p, a, q) < (A.coPrune qF h).ord (p', a', q')
      ↔ A.ord (p.1, a, q.1) < A.ord (p'.1, a', q'.1) := Iff.rfl

/-- All levels of the restriction are at most `n` if all levels of `A` are. -/
theorem coPrune_level_le {n : ℕ} (hn : ∀ q, A.level q ≤ n) :
    ∀ q : A.CoState qF, (A.coPrune qF h).level q ≤ n := fun q => hn q.1

/-! ## Reachability -/

/-- A word that reaches a state of the restriction reaches it in `A`. -/
lemma Reach.of_coPrune {q : A.CoState qF} {w : List α} (hw : (A.coPrune qF h).Reach q w) :
    A.Reach q.1 w := by
  induction hw with
  | nil => exact Reach.nil
  | snoc _ hδ ih => exact ih.snoc hδ

/-- A word that reaches in `A` a state with a path to `qF` reaches it in the restriction:
every state on the way has a path to `qF`. -/
lemma Reach.coPrune {q : Q} {w : List α} (hw : A.Reach q w) :
    ∀ hq : ∃ v, A.Path q v qF, (A.coPrune qF h).Reach ⟨q, hq⟩ w := by
  induction hw with
  | nil =>
    intro hq
    exact Reach.nil
  | snoc _ hδ ih =>
    rintro ⟨v, hv⟩
    exact Reach.snoc (ih ⟨_, path_cons hδ hv⟩) hδ

/-- **A word reaches a state of the restriction iff it reaches it in `A`.** -/
theorem coPrune_reach_iff {q : A.CoState qF} {w : List α} :
    (A.coPrune qF h).Reach q w ↔ A.Reach q.1 w :=
  ⟨Reach.of_coPrune, fun hw => Reach.coPrune hw q.2⟩

/-- **A word reaches `qF` in the restriction iff it reaches `qF` in `A`.** -/
theorem coPrune_reach_final_iff {w : List α} :
    (A.coPrune qF h).Reach (A.coFinal qF) w ↔ A.Reach qF w := coPrune_reach_iff

/-- **Every state of the restriction is reachable**, if every state of `A` is. -/
theorem coPrune_reachable (hreach : ∀ q, ∃ w, A.Reach q w) :
    ∀ q : A.CoState qF, ∃ w, (A.coPrune qF h).Reach q w := fun q =>
  (hreach q.1).imp fun _ hw => coPrune_reach_iff.2 hw

/-! ## Traces and counts -/

/-- **The traces of a state are unchanged.** -/
theorem coPrune_traces (I : Indep α) (q : A.CoState qF) :
    (A.coPrune qF h).traces I q = A.traces I q.1 := by
  ext t
  exact ⟨fun ⟨w, hw, ht⟩ => ⟨w, coPrune_reach_iff.1 hw, ht⟩,
    fun ⟨w, hw, ht⟩ => ⟨w, coPrune_reach_iff.2 hw, ht⟩⟩

/-- **The counts are unchanged.** -/
theorem coPrune_C (I : Indep α) (q : A.CoState qF) :
    (A.coPrune qF h).C I q = A.C I q.1 := by
  unfold C
  rw [coPrune_traces]

/-- **`𝒯(qF)` is unchanged.** -/
theorem coPrune_traces_final (I : Indep α) :
    (A.coPrune qF h).traces I (A.coFinal qF) = A.traces I qF := coPrune_traces I _

/-- **`C(qF)` is unchanged.** -/
theorem coPrune_C_final (I : Indep α) :
    (A.coPrune qF h).C I (A.coFinal qF) = A.C I qF := coPrune_C I _

/-- Every state of the restriction has a nonempty trace set, if every state of `A` has. -/
theorem coPrune_traces_nonempty (I : Indep α) (hreach : ∀ q, (A.traces I q).Nonempty) :
    ∀ q : A.CoState qF, ((A.coPrune qF h).traces I q).Nonempty := fun q => by
  rw [coPrune_traces]
  exact hreach q.1

/-- **Factorization bounds are unaffected**: a factorization bound for the traces of `A` is
one for the traces of the restriction (same alphabet, same independence relation, same
traces). -/
theorem coPrune_factBound {I : Indep α} {K : ℕ}
    (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t) :
    ∀ q : A.CoState qF, ∀ j ≤ (A.coPrune qF h).level q,
      ∀ t ∈ (A.coPrune qF h).traces I q, I.FactBound K j t := fun q j hj t ht =>
  hK q.1 j hj t (by rwa [coPrune_traces] at ht)

/-! ## Paths: the restriction is co-reachable -/

/-- A path of the restriction is a path of `A`. -/
lemma Path.of_coPrune {p q : A.CoState qF} {v : List α} (hv : (A.coPrune qF h).Path p v q) :
    A.Path p.1 v q.1 := by
  induction hv with
  | nil => exact Path.nil _
  | snoc _ hδ ih => exact ih.snoc hδ

/-- A path of `A` that ends in a state with a path to `qF` is a path of the restriction: every
state on it has a path to `qF`. -/
lemma Path.coPrune {p r : Q} {v : List α} (hv : A.Path p v r) :
    ∀ (hr : ∃ u, A.Path r u qF) (hp : ∃ u, A.Path p u qF),
      (A.coPrune qF h).Path ⟨p, hp⟩ v ⟨r, hr⟩ := by
  induction hv with
  | nil =>
    intro hr hp
    exact Path.nil _
  | snoc _ hδ ih =>
    rintro ⟨u, hu⟩ hp
    exact Path.snoc (ih ⟨_, path_cons hδ hu⟩ hp) hδ

/-- The paths of the restriction are the paths of `A` between its states. -/
theorem coPrune_path_iff {p q : A.CoState qF} {v : List α} :
    (A.coPrune qF h).Path p v q ↔ A.Path p.1 v q.1 :=
  ⟨Path.of_coPrune, fun hv => Path.coPrune hv q.2 p.2⟩

/-- **The restriction satisfies `hco`**: every state has a path to `qF` inside the
restriction. -/
theorem coPrune_co : ∀ q : A.CoState qF, ∃ v, (A.coPrune qF h).Path q v (A.coFinal qF) := by
  rintro ⟨q, v, hv⟩
  exact ⟨v, Path.coPrune hv _ _⟩

/-! ## Sizes -/

/-- The restriction has at most as many states as `A`. -/
theorem coPrune_card_states_le [Finite Q] (A : LNFA α Q) (qF : Q) :
    Nat.card (A.CoState qF) ≤ Nat.card Q :=
  Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-- The transition of `A` under a transition of the restriction. -/
def coTransVal (τ : (A.coPrune qF h).Trans) : A.Trans :=
  ⟨(τ.1.1.1, τ.1.2.1, τ.1.2.2.1), τ.2⟩

lemma coTransVal_injective :
    Function.Injective (coTransVal (A := A) (qF := qF) (h := h)) := by
  rintro ⟨⟨⟨p, hp⟩, a, ⟨q, hq⟩⟩, hτ⟩ ⟨⟨⟨p', hp'⟩, a', ⟨q', hq'⟩⟩, hτ'⟩ heq
  have h3 : (p, a, q) = (p', a', q') := congrArg Subtype.val heq
  simp only [Prod.mk.injEq] at h3
  obtain ⟨rfl, rfl, rfl⟩ := h3
  rfl

/-- The restriction has at most as many transitions as `A`. -/
theorem coPrune_card_trans_le [Finite α] [Finite Q] :
    Fintype.card (A.coPrune qF h).Trans ≤ Fintype.card A.Trans :=
  Fintype.card_le_of_injective _ coTransVal_injective

end LNFA

end CountingToSampling

/-! ## Axiom audit -/

#print axioms CountingToSampling.LNFA.coPrune
#print axioms CountingToSampling.LNFA.coPrune_ord_lt_iff
#print axioms CountingToSampling.LNFA.coPrune_level_le
#print axioms CountingToSampling.LNFA.coPrune_reach_iff
#print axioms CountingToSampling.LNFA.coPrune_reach_final_iff
#print axioms CountingToSampling.LNFA.coPrune_reachable
#print axioms CountingToSampling.LNFA.coPrune_traces
#print axioms CountingToSampling.LNFA.coPrune_C
#print axioms CountingToSampling.LNFA.coPrune_traces_final
#print axioms CountingToSampling.LNFA.coPrune_C_final
#print axioms CountingToSampling.LNFA.coPrune_traces_nonempty
#print axioms CountingToSampling.LNFA.coPrune_factBound
#print axioms CountingToSampling.LNFA.coPrune_path_iff
#print axioms CountingToSampling.LNFA.coPrune_co
#print axioms CountingToSampling.LNFA.coPrune_card_states_le
#print axioms CountingToSampling.LNFA.coPrune_card_trans_le
