import CountingToSampling.RoundDependence
import CountingToSampling.EndToEnd

/-!
# Remark `rem:rand`: dependent set sizes in an actual run of the counter

The paper says about the level-restart counter (Algorithm 3): "The numbers `X^r(q)` and
`X^r(q̃)` of one run are dependent, since they extend the same sets of level `i − 1`."  Here
`X^r(q)` is the size of the sample set of the state `q` in run `r` of round `i`.

The file `RoundDependence.lean` gives an automaton and weights for which the two sizes are
dependent, but those weights are not the weights that the counter computes on that automaton.
This file has two sections.

## Section 1: a witness from an actual run (namespace `RoundDependenceRun`)

**The automaton.**  The alphabet is `Bool` with the letters `a = false`, `b = true` and the
empty independence relation `I` (the two letters are dependent, so a trace is a word:
`eq_of_traceEq`, `mk_injective`).  The automaton `A` has the states `0, 1, 2, 3 : Fin 4`: the
initial state `0` (level `0`), the state `p = 1` (level `1`) and the two states `q = 2`,
`q̃ = 3` (level `2`), with the four transitions

  `0 -a→ p`,  `0 -b→ p`,  `p -a→ q`,  `p -a→ q̃`.

The canonical tree has seven nodes: the root, the two nodes `xp c = (p, [c])`, and the nodes
`xq c = (q, [c a])`, `xq' c = (q̃, [c a])` for the two letters `c` (`nodesAt_one`, `nodesAt_two`,
`nodesAt_three`); the parent of `xq c` and of `xq' c` is `xp c` (`par_xq`, `par_xq'`).  So
`C(p) = C(q) = C(q̃) = 2` (`C_p`, `C_q`, `C_q'`).

**Round `1`.**  The working weights of round `1` are `1` at the initial state and
`g(p) = max h(pred) = 1` at `p` (`work_one_h`), so every run of round `1` retains both nodes of
`p` almost surely (`round_one_sizes`); every batch mean is `2`, the median is `2`, and the new
weight is `max (g p) (g p · 2) = 2`:

* **`counter_round_one`**: for `γ ≥ 1` and `β ≥ 1`, after round `1` of the counter
  `counterLaw (A.Gmodel I) γ β`, `h(p) = 2` almost surely.

**Round `2`.**  The working weights of round `2` at a weight vector `W` are `h(p)` at `p` and
`g(q) = g(q̃) = h(p)` at `q` and `q̃` (`work_two_h`).  So each of the two nodes of `p` is
retained with probability `1 / h(p)`, independently, and the nodes of `q`, `q̃` are retained
with their parents (probability `1`).  For weights `W'` with `h(q) = h(q̃) = h(p) = c`:

* `prob_full_q`, `prob_full_q'`, `prob_full_both`: `Pr[X(q) = 2] = Pr[X(q̃) = 2]
  = Pr[X(q) = 2 and X(q̃) = 2] = 1 / c²` under the coin measure of the canonical tree;
  `gmodel_prob_q`, `gmodel_prob_q'`, `gmodel_prob_both`: the same under the size law `Gmodel`.
* `gmodel_not_indep`: for `c > 1` the coordinates at `q` and `q̃` are not independent
  (`1/c² ≠ 1/c⁴`).
* `round_two_dependent`: for every valid `W` with `h(p) > 1`, the sizes at `q` and `q̃` in a
  run of round `2` (size law `A.Gmodel I 2 (work 2 W)`) are not independent.
* `round_two_probabilities`: for `h(p) = 2` the three probabilities are `1/4`, `1/4`, `1/4`.

**The run.**

* **`counter_round_two_dependent`**: for `γ ≥ 1`, `β ≥ 1`, for almost every state `s` of the
  counter after round `1`, the sizes at `q` and `q̃` of a run of round `2` (size law
  `A.Gmodel I 2 (work 2 s.weights)`) are not independent.
* **`counter_round_two_probabilities`**: for almost every such `s`,
  `Pr[X(q) = 2] = Pr[X(q̃) = 2] = Pr[X(q) = 2, X(q̃) = 2] = 1/4` (not `1/16`).
* **`counter_round_one_concentrated`**: the law of the state after round `1` gives mass `1` to
  the set of states for which the size law of round `2` has dependent coordinates `q`, `q̃`.
* **`alg_counter_round_two_dependent`**, `alg_counter_round_two_probabilities`,
  `alg_counter_round_one_concentrated`: the same for the procedure on tapes of length `n ≥ 2`
  (size law `A.Galg I n`), by `LNFA.Galg_eq_Gmodel`.
* **`algCounterLaw_run_dependent`**: the law `A.algCounterLaw I 2 γ β` of the counter run with
  the procedure is the mixture, over the state `s` after round `1`, of the images of the
  products of `γ · β` copies of `A.Galg I 2 2 (work 2 s.weights)`, and for almost every `s`
  this factor has dependent coordinates `q`, `q̃`.
* `counter_round_one_trivial`, `counter_round_two_independent_of_trivial`: the hypotheses
  `γ ≥ 1`, `β ≥ 1` are needed: for `γ = 0` or `β = 0` the median of the batch means is `0`,
  round `1` returns `h(p) = 1`, and then the two sizes are almost surely the constant `2`,
  hence independent.

## Section 2: the first example has independent sizes (namespace `RoundDependence`)

On the automaton `RoundDependence.A` (`0 → p → q, q̃`, one letter) the run of the counter does
not produce dependent sizes:

* `RoundDependence.counter_round_one`: after round `1`, `h(p) = 1` almost surely (all `γ`, `β`).
* `RoundDependence.round_two_independent`: for `h(p) = 1` the sizes at `q` and `q̃` of a run of
  round `2` are independent (both are almost surely `1`).
* `RoundDependence.counter_round_two_independent`: for almost every state after round `1`, the
  sizes at `q` and `q̃` of a run of round `2` are independent.

So the dependence is not universal: the sentence of the paper holds "in general", not for
every automaton.

## Deviations and modelling choices

* The sentence of the paper is general.  Section 1 is one automaton on which it holds in the
  run of the counter; Section 2 is one automaton on which it fails.  Nothing is proved about
  other automata.
* "The numbers `X^r(q)`, `X^r(q̃)` of one run" are the coordinates `v ↦ v q`, `v ↦ v q̃` of
  the size vector `v : Fin 4 → ℕ` under the size law of one generation run,
  `A.Gmodel I 2 (work 2 W)` (model) or `A.Galg I n 2 (work 2 W)` (procedure on tapes); "dependent"
  is `¬ IndepFun`.  The round law `roundLaw` is the product of `γ · β` copies of this law, so
  the statement is about each single run of round `2`.
* The weights `W` of round `2` are random (they are computed in round `1`).  The statements are
  therefore "for almost every state `s` after round `1`" with respect to `counterLaw … 1`, the
  law of the state after round `1`.  For the procedure, `algCounterLaw I n γ β` is the law
  after all `n` rounds; the state after round `1` has the law `counterLaw (A.Galg I n) γ β 1`,
  and `algCounterLaw_run_dependent` writes `algCounterLaw I 2 γ β` as the mixture over it.
* Added hypotheses: `1 ≤ γ` and `1 ≤ β` (at least one batch and one run per batch).  They are
  necessary, see `counter_round_one_trivial`; the definitions `med` and the batch mean give `0`
  for `γ = 0`, resp. `β = 0`.  For the procedure: `2 ≤ n` (the tape covers both levels; this is
  the hypothesis `∀ q, A.level q ≤ n` of `Galg_eq_Gmodel`).
* The automaton differs from the one suggested only in notation: the letters are `false`,
  `true`, and both transitions of level `2` carry the letter `a = false`.  The two letters are
  dependent (empty independence relation), which makes the two words `a`, `b` reaching `p`
  two different traces, so `C(p) = 2`.
* The event used for the dependence is `X(q) = 2` ("both nodes of `q` are retained"), not
  `X(q) ≥ 1` as in `RoundDependence.lean`: its probability is a product of coin probabilities.
* `round_two_dependent` and the probabilities `1 / h(p)²` are proved for every `h(p) > 1`, not
  only for the value `h(p) = 2` of the run.
* Section 2 reuses the general lemmas of Section 1 (`coord_ae_card`, `roundLaw_ae_all`,
  `counterLaw_one_ae`).
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

namespace CountingToSampling

namespace RoundDependenceRun

open Classical

/-! ## General lemmas -/

section General

/-- Two `ℕ`-valued functions with `Pr[f ∈ s] = Pr[g ∈ t] = Pr[f ∈ s and g ∈ t] = a` for some
`0 < a < 1` are not independent. -/
lemma not_indepFun_of_prob {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℕ}
    {a : ℝ} (s t : Set ℕ) (h1 : μ.real (f ⁻¹' s) = a) (h2 : μ.real (g ⁻¹' t) = a)
    (h12 : μ.real (f ⁻¹' s ∩ g ⁻¹' t) = a) (ha0 : 0 < a) (ha1 : a < 1) :
    ¬ IndepFun f g μ := by
  intro h
  have key := h.measure_inter_preimage_eq_mul s t MeasurableSet.of_discrete
    MeasurableSet.of_discrete
  have hreal : μ.real (f ⁻¹' s ∩ g ⁻¹' t) = μ.real (f ⁻¹' s) * μ.real (g ⁻¹' t) := by
    simp only [measureReal_def, key, ENNReal.toReal_mul]
  rw [h12, h1, h2] at hreal
  nlinarith

/-- All nodes of `S` are retained iff the number of retained nodes of `S` is `|S|`. -/
lemma count_eq_card_iff {N : Type*} [Fintype N] (T : WTree N) (S : Finset N) (ω : N → Bool) :
    T.count S ω = S.card ↔ ∀ x ∈ S, T.Retained ω x := by
  unfold WTree.count
  exact Finset.card_filter_eq_iff

/-- A node whose state has weight `1` is retained almost surely. -/
lemma retained_ae {α Q : Type*} [Finite α] [Finite Q] {B : LNFA α Q} {J : Indep α}
    (W' : LNFA.ValidW B) (x : B.Node J) (h1 : W'.h x.state = 1) :
    ∀ᵐ ξ ∂(W'.tree J).coins, (W'.tree J).Retained ξ x := by
  have hp : (W'.tree J).coins.real {ξ | (W'.tree J).Retained ξ x} = 1 := by
    rw [WTree.coins_retained]
    show W'.h B.init / W'.h x.state = 1
    rw [W'.init, h1, div_one]
  have hm : MeasurableSet {ξ | (W'.tree J).Retained ξ x} := MeasurableSet.of_discrete
  have h1' : (W'.tree J).coins {ξ | (W'.tree J).Retained ξ x} = 1 := by
    rw [measureReal_def] at hp
    exact (ENNReal.toReal_eq_one_iff _).1 hp
  rw [ae_iff]
  exact (prob_compl_eq_zero_iff hm).2 h1'

/-- If the weight of the state `q` is `1`, all nodes of `q` are retained almost surely: the set
of `q` in a generation run has exactly `C(q)` elements. -/
lemma coord_ae_card {α Q : Type*} [Finite α] [Finite Q] {B : LNFA α Q} {J : Indep α} (i : ℕ)
    (W' : LNFA.ValidW B) (q : Q) (hlev : B.level q ≤ i) (hq : W'.h q = 1) :
    ∀ᵐ v ∂(B.Gmodel J i W'), v q = B.C J q := by
  rw [LNFA.Gmodel_eq, ae_map_iff Measurable.of_discrete.aemeasurable MeasurableSet.of_discrete]
  have h : ∀ᵐ ξ ∂(W'.tree J).coins, ∀ x ∈ B.nodesAt J q, (W'.tree J).Retained ξ x := by
    rw [Filter.eventually_all_finset]
    intro x hx
    exact retained_ae W' x (by rw [LNFA.mem_nodesAt.1 hx]; exact hq)
  filter_upwards [h] with ξ hr
  unfold LNFA.sizes
  rw [ite_eq_left hlev, ← LNFA.card_nodesAt]
  exact (count_eq_card_iff _ _ _).2 hr

/-- The median of a constant family with at least one member is the constant. -/
lemma med_const {γ : ℕ} (hγ : 1 ≤ γ) (c : ℝ) : LNFA.med (fun _ : Fin γ => c) = c := by
  have hmed := LNFA.isMedian_med (fun _ : Fin γ => c)
  have hmaj : Fintype.card (Fin γ)
      < 2 * (Finset.univ.filter fun _ : Fin γ => c ≤ c ∧ c ≤ c).card := by
    rw [Finset.filter_true_of_mem (fun _ _ => ⟨le_rfl, le_rfl⟩), Finset.card_univ,
      Fintype.card_fin]
    omega
  have h := median_mem_of_majority hmaj hmed
  exact le_antisymm h.2 h.1

/-- If every run of round `i` has exactly `k` elements in the set of the state `q` of level
`i`, then the new weight of `q` is `max (g q) (g q · k)`, for `γ ≥ 1` batches of `β ≥ 1`
runs. -/
lemma update_h_of_const {α Q : Type*} [Finite Q] {B : LNFA α Q} {γ β : ℕ} (hγ : 1 ≤ γ)
    (hβ : 1 ≤ β) {i : ℕ} (hi : 0 < i) (W : LNFA.ValidW B) (runs : LNFA.Runs Q γ β) {q : Q}
    (hq : B.level q = i) {k : ℕ} (hruns : ∀ b j, runs b j q = k) :
    (LNFA.update i W runs).h q = max (W.g q) (W.g q * k) := by
  rw [LNFA.update_h_of_eq hi W runs hq]
  have hβ0 : (β : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hconst : (fun b : Fin γ => (∑ j : Fin β, (runs b j q : ℝ)) / β)
      = fun _ : Fin γ => (k : ℝ) := by
    funext b
    simp only [hruns, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ hβ0
  rw [hconst, med_const hγ]

/-- If there is no batch or no run (`γ = 0` or `β = 0`), the median of the batch means is `0`,
so the new weight of a state `q` of level `i` is `g q`. -/
lemma update_h_of_trivial {α Q : Type*} [Finite Q] {B : LNFA α Q} {γ β : ℕ}
    (h0 : γ = 0 ∨ β = 0) {i : ℕ} (hi : 0 < i) (W : LNFA.ValidW B) (runs : LNFA.Runs Q γ β)
    {q : Q} (hq : B.level q = i) : (LNFA.update i W runs).h q = W.g q := by
  rw [LNFA.update_h_of_eq hi W runs hq]
  have hmed : LNFA.med (fun b : Fin γ => (∑ j : Fin β, (runs b j q : ℝ)) / β) = 0 := by
    rcases h0 with rfl | rfl
    · unfold LNFA.med
      exact ite_eq_left rfl
    · rcases Nat.eq_zero_or_pos γ with rfl | hγ
      · unfold LNFA.med
        exact ite_eq_left rfl
      · have hconst : (fun b : Fin γ => (∑ j : Fin 0, (runs b j q : ℝ)) / ((0 : ℕ) : ℝ))
            = fun _ : Fin γ => (0 : ℝ) := by
          funext b
          simp
        rw [hconst, med_const hγ]
  rw [hmed, mul_zero]
  exact max_eq_left (W.g_pos q).le

/-- A property that holds almost surely for one run of round `i` holds almost surely for all
`γ · β` runs of the round. -/
lemma roundLaw_ae_all {α Q : Type*} [Finite Q] {B : LNFA α Q}
    (G : ℕ → LNFA.ValidW B → Measure (Q → ℕ)) [∀ i W, IsProbabilityMeasure (G i W)]
    (γ β i : ℕ) (W : LNFA.ValidW B) {p : (Q → ℕ) → Prop}
    (h : ∀ᵐ v ∂(G i (LNFA.work i W)), p v) :
    ∀ᵐ runs ∂(LNFA.roundLaw G γ β i W), ∀ b j, p (runs b j) := by
  rw [ae_all_iff]
  intro b
  rw [ae_all_iff]
  intro j
  unfold LNFA.roundLaw
  have h1 := (Measure.quasiMeasurePreserving_eval
    (μ := fun _ : Fin β => G i (LNFA.work i W)) j).ae h
  exact (Measure.quasiMeasurePreserving_eval
    (μ := fun _ : Fin γ => Measure.pi fun _ : Fin β => G i (LNFA.work i W)) b).ae h1

/-- The law of the state of the counter after round `1`: the image of the round law at the
initial weights. -/
lemma counterLaw_one {α Q : Type*} [Finite α] [Finite Q] {B : LNFA α Q}
    (G : ℕ → LNFA.ValidW B → Measure (Q → ℕ)) (γ β : ℕ) :
    LNFA.counterLaw G γ β 1
      = (LNFA.roundLaw G γ β 1 (LNFA.ValidW.ones : LNFA.ValidW B)).map
          (LNFA.stepState 1 ⟨LNFA.ValidW.ones, 0⟩) := by
  rw [LNFA.counterLaw_succ, LNFA.counterLaw_zero, Measure.dirac_bind Measurable.of_discrete]

/-- A property of the state after round `1` that holds for almost every randomness of round
`1` holds almost surely. -/
lemma counterLaw_one_ae {α Q : Type*} [Finite α] [Finite Q] {B : LNFA α Q}
    {G : ℕ → LNFA.ValidW B → Measure (Q → ℕ)} {γ β : ℕ} {P : LNFA.CState B → Prop}
    (h : ∀ᵐ runs ∂(LNFA.roundLaw G γ β 1 (LNFA.ValidW.ones : LNFA.ValidW B)),
      P (LNFA.stepState 1 ⟨LNFA.ValidW.ones, 0⟩ runs)) :
    ∀ᵐ s ∂(LNFA.counterLaw G γ β 1), P s := by
  rw [counterLaw_one, ae_map_iff Measurable.of_discrete.aemeasurable MeasurableSet.of_discrete]
  exact h

end General

/-! ## Section 1: a witness from an actual run -/

/-! ### The automaton -/

/-- The alphabet `{a, b}` is `Bool` (`a = false`, `b = true`), with the empty independence
relation: the two letters are dependent. -/
def I : Indep Bool where
  rel _ _ := False
  symm h := h
  irrefl _ h := h

/-- Trace equivalent words are equal: no two letters commute. -/
lemma eq_of_traceEq {u v : List Bool} (h : I.TraceEq u v) : u = v := by
  induction h with
  | rel x y h =>
    obtain ⟨u, v, hab⟩ := h
    exact False.elim hab
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A trace is a word. -/
lemma mk_injective : Function.Injective (Trace.mk I) :=
  fun _ _ h => eq_of_traceEq (Trace.mk_eq_mk.1 h)

/-- The rank of a transition. -/
def ordA (t : Fin 4 × Bool × Fin 4) : ℕ := t.1.val * 8 + t.2.1.toNat * 4 + t.2.2.val

lemma ordA_injective : Function.Injective ordA := by
  rintro ⟨p, x, q⟩ ⟨p', x', q'⟩ h
  unfold ordA at h
  have hp := p.isLt
  have hq := q.isLt
  have hp' := p'.isLt
  have hq' := q'.isLt
  have hx := Bool.toNat_lt x
  have hx' := Bool.toNat_lt x'
  simp only at h
  have h3 : p.val = p'.val := by omega
  have h4 : q.val = q'.val := by omega
  have h5 : x.toNat = x'.toNat := by omega
  have h6 : x = x' := by
    revert h5
    cases x <;> cases x' <;> simp
  rw [Fin.ext h3, Fin.ext h4, h6]

/-- The automaton: the initial state `0`, the state `p = 1` of level `1`, and the two states
`q = 2`, `q̃ = 3` of level `2`; transitions `0 -a→ 1`, `0 -b→ 1`, `1 -a→ 2`, `1 -a→ 3`
(`a = false`, `b = true`). -/
def A : LNFA Bool (Fin 4) where
  init := 0
  level q := min q.val 2
  δ p c q := (p = 0 ∧ q = 1) ∨ (p = 1 ∧ c = false ∧ (q = 2 ∨ q = 3))
  level_init := rfl
  level_δ := by
    intro p c q h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, -, rfl | rfl⟩ <;> rfl
  ord := ordA
  ord_inj := ordA_injective

lemma level_le_two (q : Fin 4) : A.level q ≤ 2 := min_le_right _ _

lemma δ_zero_one (c : Bool) : A.δ 0 c 1 := Or.inl ⟨rfl, rfl⟩

lemma δ_one_two : A.δ 1 false 2 := Or.inr ⟨rfl, rfl, Or.inl rfl⟩

lemma δ_one_three : A.δ 1 false 3 := Or.inr ⟨rfl, rfl, Or.inr rfl⟩

lemma δ_one {p : Fin 4} {c : Bool} (h : A.δ p c 1) : p = 0 := by
  rcases h with ⟨h, -⟩ | ⟨-, -, h | h⟩
  · exact h
  · exact absurd h (by decide)
  · exact absurd h (by decide)

lemma δ_two {p : Fin 4} {c : Bool} (h : A.δ p c 2) : p = 1 ∧ c = false := by
  rcases h with ⟨-, h⟩ | ⟨h, hc, -⟩
  · exact absurd h (by decide)
  · exact ⟨h, hc⟩

lemma δ_three {p : Fin 4} {c : Bool} (h : A.δ p c 3) : p = 1 ∧ c = false := by
  rcases h with ⟨-, h⟩ | ⟨h, hc, -⟩
  · exact absurd h (by decide)
  · exact ⟨h, hc⟩

/-! ### The seven nodes of the canonical tree -/

lemma reach_p (c : Bool) : A.Reach 1 [c] := by
  show A.Reach 1 ([] ++ [c])
  exact LNFA.Reach.snoc LNFA.Reach.nil (δ_zero_one c)

lemma reach_q (c : Bool) : A.Reach 2 [c, false] := by
  show A.Reach 2 ([c] ++ [false])
  exact LNFA.Reach.snoc (reach_p c) δ_one_two

lemma reach_q' (c : Bool) : A.Reach 3 [c, false] := by
  show A.Reach 3 ([c] ++ [false])
  exact LNFA.Reach.snoc (reach_p c) δ_one_three

/-- The node `(p, [c])` of the state `p`, for the letter `c`. -/
def xp (c : Bool) : A.Node I := LNFA.nodeOf I (reach_p c)

/-- The node `(q, [c a])` of the state `q`, for the first letter `c`. -/
def xq (c : Bool) : A.Node I := LNFA.nodeOf I (reach_q c)

/-- The node `(q̃, [c a])` of the state `q̃`, for the first letter `c`. -/
def xq' (c : Bool) : A.Node I := LNFA.nodeOf I (reach_q' c)

lemma xp_state (c : Bool) : (xp c).state = 1 := rfl
lemma xq_state (c : Bool) : (xq c).state = 2 := rfl
lemma xq'_state (c : Bool) : (xq' c).state = 3 := rfl

lemma xp_injective : Function.Injective xp := by
  intro c c' h
  have ht : Trace.mk I [c] = Trace.mk I [c'] := congrArg LNFA.Node.trace h
  simpa using mk_injective ht

lemma xq_injective : Function.Injective xq := by
  intro c c' h
  have ht : Trace.mk I [c, false] = Trace.mk I [c', false] := congrArg LNFA.Node.trace h
  simpa using mk_injective ht

lemma xq'_injective : Function.Injective xq' := by
  intro c c' h
  have ht : Trace.mk I [c, false] = Trace.mk I [c', false] := congrArg LNFA.Node.trace h
  simpa using mk_injective ht

/-- The words that reach `p` are the two letters. -/
lemma reach_one {w : List Bool} (h : A.Reach 1 w) : ∃ c, w = [c] := by
  rcases h.cases' with ⟨h0, -⟩ | ⟨p, c, w', rfl, hw', hδ⟩
  · exact absurd (h0 : (1 : Fin 4) = 0) (by decide)
  · rw [δ_one hδ] at hw'
    have hnil : w' = [] := (hw'.eq_init_of_level rfl).2
    exact ⟨c, by rw [hnil]; rfl⟩

/-- The words that reach `q` are `a a` and `b a`. -/
lemma reach_two {w : List Bool} (h : A.Reach 2 w) : ∃ c, w = [c, false] := by
  rcases h.cases' with ⟨h0, -⟩ | ⟨p, c, w', rfl, hw', hδ⟩
  · exact absurd (h0 : (2 : Fin 4) = 0) (by decide)
  · obtain ⟨hp, hc⟩ := δ_two hδ
    rw [hp] at hw'
    obtain ⟨c', rfl⟩ := reach_one hw'
    exact ⟨c', by rw [hc]; rfl⟩

/-- The words that reach `q̃` are `a a` and `b a`. -/
lemma reach_three {w : List Bool} (h : A.Reach 3 w) : ∃ c, w = [c, false] := by
  rcases h.cases' with ⟨h0, -⟩ | ⟨p, c, w', rfl, hw', hδ⟩
  · exact absurd (h0 : (3 : Fin 4) = 0) (by decide)
  · obtain ⟨hp, hc⟩ := δ_three hδ
    rw [hp] at hw'
    obtain ⟨c', rfl⟩ := reach_one hw'
    exact ⟨c', by rw [hc]; rfl⟩

lemma node_one {x : A.Node I} (h : x.state = 1) : ∃ c, x = xp c := by
  obtain ⟨w, hw, hwx⟩ := x.trace_mem
  rw [h] at hw
  obtain ⟨c, rfl⟩ := reach_one hw
  exact ⟨c, LNFA.Node.ext h hwx.symm⟩

lemma node_two {x : A.Node I} (h : x.state = 2) : ∃ c, x = xq c := by
  obtain ⟨w, hw, hwx⟩ := x.trace_mem
  rw [h] at hw
  obtain ⟨c, rfl⟩ := reach_two hw
  exact ⟨c, LNFA.Node.ext h hwx.symm⟩

lemma node_three {x : A.Node I} (h : x.state = 3) : ∃ c, x = xq' c := by
  obtain ⟨w, hw, hwx⟩ := x.trace_mem
  rw [h] at hw
  obtain ⟨c, rfl⟩ := reach_three hw
  exact ⟨c, LNFA.Node.ext h hwx.symm⟩

/-- The two nodes of the state `p`. -/
lemma nodesAt_one : A.nodesAt I 1 = {xp false, xp true} := by
  ext x
  rw [LNFA.mem_nodesAt, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    obtain ⟨c, rfl⟩ := node_one h
    cases c
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl) <;> rfl

/-- The two nodes of the state `q`. -/
lemma nodesAt_two : A.nodesAt I 2 = {xq false, xq true} := by
  ext x
  rw [LNFA.mem_nodesAt, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    obtain ⟨c, rfl⟩ := node_two h
    cases c
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl) <;> rfl

/-- The two nodes of the state `q̃`. -/
lemma nodesAt_three : A.nodesAt I 3 = {xq' false, xq' true} := by
  ext x
  rw [LNFA.mem_nodesAt, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    obtain ⟨c, rfl⟩ := node_three h
    cases c
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl) <;> rfl

lemma card_nodesAt_one : (A.nodesAt I 1).card = 2 := by
  rw [nodesAt_one]
  exact Finset.card_pair fun h => absurd (xp_injective h) (by decide)

lemma card_nodesAt_two : (A.nodesAt I 2).card = 2 := by
  rw [nodesAt_two]
  exact Finset.card_pair fun h => absurd (xq_injective h) (by decide)

lemma card_nodesAt_three : (A.nodesAt I 3).card = 2 := by
  rw [nodesAt_three]
  exact Finset.card_pair fun h => absurd (xq'_injective h) (by decide)

/-- **The state `p` is reached by two traces.** -/
theorem C_p : A.C I 1 = 2 := by rw [← LNFA.card_nodesAt, card_nodesAt_one]

/-- The state `q` is reached by two traces. -/
theorem C_q : A.C I 2 = 2 := by rw [← LNFA.card_nodesAt, card_nodesAt_two]

/-- The state `q̃` is reached by two traces. -/
theorem C_q' : A.C I 3 = 2 := by rw [← LNFA.card_nodesAt, card_nodesAt_three]

lemma ne_root_of_state {x : A.Node I} (h : x.state ≠ 0) : x ≠ A.root I := fun e => h (e ▸ rfl)

lemma par_of_state_one {x : A.Node I} (h : x.state = 1) : x.par = A.root I := by
  have hx : x ≠ A.root I := ne_root_of_state (by rw [h]; decide)
  have hδ := x.δ_par hx
  rw [h] at hδ
  exact LNFA.Node.eq_root_of_state (δ_one hδ)

lemma par_state_two {x : A.Node I} (h : x.state = 2) : x.par.state = 1 := by
  have hx : x ≠ A.root I := ne_root_of_state (by rw [h]; decide)
  have hδ := x.δ_par hx
  rw [h] at hδ
  exact (δ_two hδ).1

lemma par_state_three {x : A.Node I} (h : x.state = 3) : x.par.state = 1 := by
  have hx : x ≠ A.root I := ne_root_of_state (by rw [h]; decide)
  have hδ := x.δ_par hx
  rw [h] at hδ
  exact (δ_three hδ).1

/-- The parent of the node `(q, [c a])` is the node `(p, [c])`. -/
lemma par_xq (c : Bool) : (xq c).par = xp c := by
  have hx : xq c ≠ A.root I := ne_root_of_state (by rw [xq_state]; decide)
  have hδ : A.δ (xq c).par.state ((xq c).canonTrans hx).2 2 := (xq c).δ_par hx
  have ht : (xq c).par.trace * Trace.mk I [((xq c).canonTrans hx).2]
      = Trace.mk I [c] * Trace.mk I [false] := (xq c).par_trace_mul hx
  rw [(δ_two hδ).2] at ht
  exact LNFA.Node.ext (δ_two hδ).1 (mul_right_cancel ht)

/-- The parent of the node `(q̃, [c a])` is the node `(p, [c])`. -/
lemma par_xq' (c : Bool) : (xq' c).par = xp c := by
  have hx : xq' c ≠ A.root I := ne_root_of_state (by rw [xq'_state]; decide)
  have hδ : A.δ (xq' c).par.state ((xq' c).canonTrans hx).2 3 := (xq' c).δ_par hx
  have ht : (xq' c).par.trace * Trace.mk I [((xq' c).canonTrans hx).2]
      = Trace.mk I [c] * Trace.mk I [false] := (xq' c).par_trace_mul hx
  rw [(δ_three hδ).2] at ht
  exact LNFA.Node.ext (δ_three hδ).1 (mul_right_cancel ht)

lemma fin_four_cases (s : Fin 4) : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by
  fin_cases s <;> simp

/-! ### The coin measure of the canonical tree -/

section Weights

variable (W' : LNFA.ValidW A)

lemma xp_mem_path_xq (c : Bool) : xp c ∈ (W'.tree I).path (xq c) :=
  (W'.tree I).mem_path.2 ⟨1, par_xq c⟩

lemma xp_mem_path_xq' (c : Bool) : xp c ∈ (W'.tree I).path (xq' c) :=
  (W'.tree I).mem_path.2 ⟨1, par_xq' c⟩

/-- The retention probabilities for weights with `h(q) = h(q̃) = h(p)`: `1 / h(p)` at the two
nodes of `p`, and `1` at all other nodes. -/
lemma ρ_eq (h2 : W'.h 2 = W'.h 1) (h3 : W'.h 3 = W'.h 1) (x : A.Node I) :
    (W'.tree I).ρ x = if x.state = 1 then 1 / W'.h 1 else 1 := by
  have h0 : W'.h 0 = 1 := W'.init
  have hpos := (W'.pos 1).ne'
  rw [LNFA.canonTree_ρ]
  rcases fin_four_cases x.state with hs | hs | hs | hs
  · have hpar : x.par.state = 0 := by
      rw [LNFA.Node.eq_root_of_state hs, LNFA.Node.par_root]
      rfl
    rw [hpar, hs, h0]
    simp
  · have hpar : x.par.state = 0 := by
      rw [par_of_state_one hs]
      rfl
    rw [hpar, hs, h0]
    simp
  · rw [par_state_two hs, hs, h2, div_self hpos]
    simp
  · rw [par_state_three hs, hs, h3, div_self hpos]
    simp

/-- All coins of a set `U` of nodes that contains both nodes of `p` are `true` with probability
`1 / h(p)²`, for weights with `h(q) = h(q̃) = h(p)`. -/
lemma coins_E_of_mem (h2 : W'.h 2 = W'.h 1) (h3 : W'.h 3 = W'.h 1) {U : Finset (A.Node I)}
    (hU : ∀ c, xp c ∈ U) : (W'.tree I).coins.real ((W'.tree I).E U) = (1 / W'.h 1) ^ 2 := by
  have hfilter : U.filter (fun x => x.state = 1) = A.nodesAt I 1 := by
    ext x
    rw [Finset.mem_filter, LNFA.mem_nodesAt]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    obtain ⟨c, rfl⟩ := node_one h
    exact hU c
  rw [WTree.coins_E, Finset.prod_congr rfl fun x _ => ρ_eq W' h2 h3 x, Finset.prod_ite,
    Finset.prod_const_one, mul_one, Finset.prod_const, hfilter, card_nodesAt_one]

/-- The set of `q` has two elements iff both nodes of `q` are retained. -/
lemma count_two_iff (ω : A.Node I → Bool) :
    (W'.tree I).count (A.nodesAt I 2) ω = 2
      ↔ (W'.tree I).Retained ω (xq false) ∧ (W'.tree I).Retained ω (xq true) := by
  have h := count_eq_card_iff (W'.tree I) (A.nodesAt I 2) ω
  rw [card_nodesAt_two] at h
  rw [h, nodesAt_two]
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]

/-- The set of `q̃` has two elements iff both nodes of `q̃` are retained. -/
lemma count_three_iff (ω : A.Node I → Bool) :
    (W'.tree I).count (A.nodesAt I 3) ω = 2
      ↔ (W'.tree I).Retained ω (xq' false) ∧ (W'.tree I).Retained ω (xq' true) := by
  have h := count_eq_card_iff (W'.tree I) (A.nodesAt I 3) ω
  rw [card_nodesAt_three] at h
  rw [h, nodesAt_three]
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]

lemma full_two_eq : {ω | (W'.tree I).count (A.nodesAt I 2) ω = 2}
    = (W'.tree I).E ((W'.tree I).path (xq false) ∪ (W'.tree I).path (xq true)) := by
  rw [WTree.E_union, ← WTree.retained_eq, ← WTree.retained_eq]
  exact Set.ext fun ω => count_two_iff W' ω

lemma full_three_eq : {ω | (W'.tree I).count (A.nodesAt I 3) ω = 2}
    = (W'.tree I).E ((W'.tree I).path (xq' false) ∪ (W'.tree I).path (xq' true)) := by
  rw [WTree.E_union, ← WTree.retained_eq, ← WTree.retained_eq]
  exact Set.ext fun ω => count_three_iff W' ω

/-- `Pr[X(q) = 2] = 1 / h(p)²`, for weights with `h(q) = h(q̃) = h(p)`. -/
theorem prob_full_q (h2 : W'.h 2 = W'.h 1) (h3 : W'.h 3 = W'.h 1) :
    (W'.tree I).coins.real {ω | (W'.tree I).count (A.nodesAt I 2) ω = 2}
      = (1 / W'.h 1) ^ 2 := by
  rw [full_two_eq]
  refine coins_E_of_mem W' h2 h3 fun c => ?_
  cases c
  · exact Finset.mem_union_left _ (xp_mem_path_xq W' false)
  · exact Finset.mem_union_right _ (xp_mem_path_xq W' true)

/-- `Pr[X(q̃) = 2] = 1 / h(p)²`, for weights with `h(q) = h(q̃) = h(p)`. -/
theorem prob_full_q' (h2 : W'.h 2 = W'.h 1) (h3 : W'.h 3 = W'.h 1) :
    (W'.tree I).coins.real {ω | (W'.tree I).count (A.nodesAt I 3) ω = 2}
      = (1 / W'.h 1) ^ 2 := by
  rw [full_three_eq]
  refine coins_E_of_mem W' h2 h3 fun c => ?_
  cases c
  · exact Finset.mem_union_left _ (xp_mem_path_xq' W' false)
  · exact Finset.mem_union_right _ (xp_mem_path_xq' W' true)

/-- `Pr[X(q) = 2 and X(q̃) = 2] = 1 / h(p)²`, for weights with `h(q) = h(q̃) = h(p)`: the two
sets are full together, namely when both nodes of `p` are retained. -/
theorem prob_full_both (h2 : W'.h 2 = W'.h 1) (h3 : W'.h 3 = W'.h 1) :
    (W'.tree I).coins.real
        {ω | (W'.tree I).count (A.nodesAt I 2) ω = 2
          ∧ (W'.tree I).count (A.nodesAt I 3) ω = 2}
      = (1 / W'.h 1) ^ 2 := by
  have hset : {ω | (W'.tree I).count (A.nodesAt I 2) ω = 2
        ∧ (W'.tree I).count (A.nodesAt I 3) ω = 2}
      = (W'.tree I).E (((W'.tree I).path (xq false) ∪ (W'.tree I).path (xq true))
          ∪ ((W'.tree I).path (xq' false) ∪ (W'.tree I).path (xq' true))) := by
    rw [WTree.E_union, ← full_two_eq, ← full_three_eq]
    rfl
  rw [hset]
  refine coins_E_of_mem W' h2 h3 fun c => Finset.mem_union_left _ ?_
  cases c
  · exact Finset.mem_union_left _ (xp_mem_path_xq W' false)
  · exact Finset.mem_union_right _ (xp_mem_path_xq W' true)

/-! ### The size law -/

lemma sizes_two (ξ : A.Node I → Bool) :
    LNFA.sizes I 2 W' ξ 2 = (W'.tree I).count (A.nodesAt I 2) ξ := by
  unfold LNFA.sizes
  exact ite_eq_left (show A.level 2 ≤ 2 from le_refl 2)

lemma sizes_three (ξ : A.Node I → Bool) :
    LNFA.sizes I 2 W' ξ 3 = (W'.tree I).count (A.nodesAt I 3) ξ := by
  unfold LNFA.sizes
  exact ite_eq_left (show A.level 3 ≤ 2 from le_refl 2)

lemma gmodel_real (s : Set (Fin 4 → ℕ)) :
    (A.Gmodel I 2 W').real s = (W'.tree I).coins.real (LNFA.sizes I 2 W' ⁻¹' s) := by
  rw [LNFA.Gmodel_eq, map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete]

/-- `Pr[X(q) = 2] = 1 / h(p)²` under the size law of a run of `2` levels. -/
theorem gmodel_prob_q (h2 : W'.h 2 = W'.h 1) (h3 : W'.h 3 = W'.h 1) :
    (A.Gmodel I 2 W').real {v | v 2 = 2} = (1 / W'.h 1) ^ 2 := by
  have e : LNFA.sizes I 2 W' ⁻¹' {v : Fin 4 → ℕ | v 2 = 2}
      = {ω | (W'.tree I).count (A.nodesAt I 2) ω = 2} := by
    ext ξ
    show LNFA.sizes I 2 W' ξ 2 = 2 ↔ _
    rw [sizes_two]
    rfl
  rw [gmodel_real, e, prob_full_q W' h2 h3]

/-- `Pr[X(q̃) = 2] = 1 / h(p)²` under the size law of a run of `2` levels. -/
theorem gmodel_prob_q' (h2 : W'.h 2 = W'.h 1) (h3 : W'.h 3 = W'.h 1) :
    (A.Gmodel I 2 W').real {v | v 3 = 2} = (1 / W'.h 1) ^ 2 := by
  have e : LNFA.sizes I 2 W' ⁻¹' {v : Fin 4 → ℕ | v 3 = 2}
      = {ω | (W'.tree I).count (A.nodesAt I 3) ω = 2} := by
    ext ξ
    show LNFA.sizes I 2 W' ξ 3 = 2 ↔ _
    rw [sizes_three]
    rfl
  rw [gmodel_real, e, prob_full_q' W' h2 h3]

/-- `Pr[X(q) = 2 and X(q̃) = 2] = 1 / h(p)²` under the size law of a run of `2` levels. -/
theorem gmodel_prob_both (h2 : W'.h 2 = W'.h 1) (h3 : W'.h 3 = W'.h 1) :
    (A.Gmodel I 2 W').real {v | v 2 = 2 ∧ v 3 = 2} = (1 / W'.h 1) ^ 2 := by
  have e : LNFA.sizes I 2 W' ⁻¹' {v : Fin 4 → ℕ | v 2 = 2 ∧ v 3 = 2}
      = {ω | (W'.tree I).count (A.nodesAt I 2) ω = 2
          ∧ (W'.tree I).count (A.nodesAt I 3) ω = 2} := by
    ext ξ
    show LNFA.sizes I 2 W' ξ 2 = 2 ∧ LNFA.sizes I 2 W' ξ 3 = 2 ↔ _
    rw [sizes_two, sizes_three]
    rfl
  rw [gmodel_real, e, prob_full_both W' h2 h3]

/-- **The sizes of the sets of `q` and `q̃` in one run are not independent**, for valid weights
with `h(q) = h(q̃) = h(p) > 1`: both sets are full with probability `1 / h(p)²`, and they are
full together with the same probability. -/
theorem gmodel_not_indep (h2 : W'.h 2 = W'.h 1) (h3 : W'.h 3 = W'.h 1) (hc : 1 < W'.h 1) :
    ¬ IndepFun (fun v : Fin 4 → ℕ => v 2) (fun v : Fin 4 → ℕ => v 3) (A.Gmodel I 2 W') := by
  have hc0 : 0 < W'.h 1 := by linarith
  have hlt : 1 / W'.h 1 < 1 := by
    rw [div_lt_one hc0]
    exact hc
  refine not_indepFun_of_prob (a := (1 / W'.h 1) ^ 2) {2} {2} ?_ ?_ ?_ (by positivity) ?_
  · exact gmodel_prob_q W' h2 h3
  · exact gmodel_prob_q' W' h2 h3
  · exact gmodel_prob_both W' h2 h3
  · exact pow_lt_one₀ (by positivity) hlt two_ne_zero

end Weights

/-! ### Round `2`: the working weights and the dependence -/

lemma g_two (W : LNFA.ValidW A) (h1 : 1 ≤ W.h 1) : W.g 2 = W.h 1 :=
  le_antisymm (W.g_le h1 fun _ _ hδ => le_of_eq (by rw [(δ_two hδ).1])) (W.le_g δ_one_two)

lemma g_three (W : LNFA.ValidW A) (h1 : 1 ≤ W.h 1) : W.g 3 = W.h 1 :=
  le_antisymm (W.g_le h1 fun _ _ hδ => le_of_eq (by rw [(δ_three hδ).1])) (W.le_g δ_one_three)

/-- The working weights of round `2`: the weight `h(p)` of round `1` at `p`, and
`g(q) = g(q̃) = h(p)` at the two states of level `2`. -/
lemma work_two_h (W : LNFA.ValidW A) (h1 : 1 ≤ W.h 1) :
    (LNFA.work 2 W).h 1 = W.h 1 ∧ (LNFA.work 2 W).h 2 = W.h 1
      ∧ (LNFA.work 2 W).h 3 = W.h 1 := by
  refine ⟨LNFA.work_h_of_lt W (show A.level 1 < 2 from Nat.lt_succ_self 1), ?_, ?_⟩
  · rw [LNFA.work_h_of_eq W (show A.level 2 = 2 from rfl), g_two W h1]
  · rw [LNFA.work_h_of_eq W (show A.level 3 = 2 from rfl), g_three W h1]

/-- **In round `2` of the counter the sizes at `q` and `q̃` of one run are dependent**, for
every valid weight vector `W` with `h(p) > 1`. -/
theorem round_two_dependent (W : LNFA.ValidW A) (hW : 1 < W.h 1) :
    ¬ IndepFun (fun v : Fin 4 → ℕ => v 2) (fun v : Fin 4 → ℕ => v 3)
      (A.Gmodel I 2 (LNFA.work 2 W)) := by
  obtain ⟨h1, h2, h3⟩ := work_two_h W hW.le
  exact gmodel_not_indep (LNFA.work 2 W) (h2.trans h1.symm) (h3.trans h1.symm)
    (by rw [h1]; exact hW)

/-- **The probabilities in a run of round `2` for `h(p) = 2`**: each of the two sets is full
with probability `1/4`, and both are full with probability `1/4`, not `1/16`. -/
theorem round_two_probabilities (W : LNFA.ValidW A) (hW : W.h 1 = 2) :
    (A.Gmodel I 2 (LNFA.work 2 W)).real {v | v 2 = 2} = 1 / 4
      ∧ (A.Gmodel I 2 (LNFA.work 2 W)).real {v | v 3 = 2} = 1 / 4
      ∧ (A.Gmodel I 2 (LNFA.work 2 W)).real {v | v 2 = 2 ∧ v 3 = 2} = 1 / 4 := by
  obtain ⟨h1, h2, h3⟩ := work_two_h W (by rw [hW]; norm_num)
  have hval : (1 / (LNFA.work 2 W).h 1) ^ 2 = (1 : ℝ) / 4 := by
    rw [h1, hW]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [gmodel_prob_q _ (h2.trans h1.symm) (h3.trans h1.symm), hval]
  · rw [gmodel_prob_q' _ (h2.trans h1.symm) (h3.trans h1.symm), hval]
  · rw [gmodel_prob_both _ (h2.trans h1.symm) (h3.trans h1.symm), hval]

/-! ### Round `1` of the counter returns `h(p) = 2` -/

lemma g_one (W : LNFA.ValidW A) : W.g 1 = 1 := by
  refine le_antisymm (W.g_le le_rfl fun p a hδ => ?_) ?_
  · rw [δ_one hδ]
    exact le_of_eq W.init
  · have h := W.le_g (δ_zero_one false)
    have h0 : W.h 0 = 1 := W.init
    linarith

/-- The working weight of `p` in round `1` is `g(p) = 1`. -/
lemma work_one_h (W : LNFA.ValidW A) : (LNFA.work 1 W).h 1 = 1 := by
  rw [LNFA.work_h_of_eq W (show A.level 1 = 1 from rfl), g_one]

/-- In a run of round `1` both nodes of `p` are retained almost surely. -/
lemma round_one_sizes (W : LNFA.ValidW A) :
    ∀ᵐ v ∂(A.Gmodel I 1 (LNFA.work 1 W)), v 1 = 2 := by
  have h := coord_ae_card (J := I) 1 (LNFA.work 1 W) 1 (le_refl 1) (work_one_h W)
  rw [C_p] at h
  exact h

/-- If every run of round `1` has two elements in the set of `p`, the new weight of `p` is
`2`. -/
lemma update_one_h {γ β : ℕ} (hγ : 1 ≤ γ) (hβ : 1 ≤ β) (W : LNFA.ValidW A)
    (runs : LNFA.Runs (Fin 4) γ β) (hruns : ∀ b j, runs b j 1 = 2) :
    (LNFA.update 1 W runs).h 1 = 2 := by
  rw [update_h_of_const hγ hβ one_pos W runs (show A.level 1 = 1 from rfl) hruns, g_one]
  norm_num

/-- **After round `1` of the counter on `A`, `h(p) = 2 = C(p)` almost surely**, for `γ ≥ 1`
batches of `β ≥ 1` runs. -/
theorem counter_round_one (γ β : ℕ) (hγ : 1 ≤ γ) (hβ : 1 ≤ β) :
    ∀ᵐ s ∂(LNFA.counterLaw (A.Gmodel I) γ β 1), s.weights.h 1 = 2 := by
  refine counterLaw_one_ae ?_
  filter_upwards [roundLaw_ae_all (A.Gmodel I) γ β 1 LNFA.ValidW.ones (round_one_sizes _)]
    with runs hruns
  exact update_one_h hγ hβ _ runs hruns

/-! ### The run of the counter -/

/-- **Witness from an actual run.**  For `γ ≥ 1`, `β ≥ 1` and for almost every state `s` of the
counter after round `1`, the sizes of the sets of `q` and `q̃` in a run of round `2` (with the
working weights `work 2 s.weights` that the counter uses in round `2`) are not independent. -/
theorem counter_round_two_dependent (γ β : ℕ) (hγ : 1 ≤ γ) (hβ : 1 ≤ β) :
    ∀ᵐ s ∂(LNFA.counterLaw (A.Gmodel I) γ β 1),
      ¬ IndepFun (fun v : Fin 4 → ℕ => v 2) (fun v : Fin 4 → ℕ => v 3)
        (A.Gmodel I 2 (LNFA.work 2 s.weights)) := by
  filter_upwards [counter_round_one γ β hγ hβ] with s hs
  exact round_two_dependent s.weights (by rw [hs]; norm_num)

/-- **The probabilities in the run.**  For `γ ≥ 1`, `β ≥ 1` and for almost every state `s` of
the counter after round `1`, in a run of round `2`:
`Pr[X(q) = 2] = Pr[X(q̃) = 2] = Pr[X(q) = 2 and X(q̃) = 2] = 1/4`. -/
theorem counter_round_two_probabilities (γ β : ℕ) (hγ : 1 ≤ γ) (hβ : 1 ≤ β) :
    ∀ᵐ s ∂(LNFA.counterLaw (A.Gmodel I) γ β 1),
      (A.Gmodel I 2 (LNFA.work 2 s.weights)).real {v | v 2 = 2} = 1 / 4
        ∧ (A.Gmodel I 2 (LNFA.work 2 s.weights)).real {v | v 3 = 2} = 1 / 4
        ∧ (A.Gmodel I 2 (LNFA.work 2 s.weights)).real {v | v 2 = 2 ∧ v 3 = 2} = 1 / 4 := by
  filter_upwards [counter_round_one γ β hγ hβ] with s hs
  exact round_two_probabilities s.weights hs

/-- **The law of the state after round `1` is concentrated on states with dependent sizes in
round `2`.** -/
theorem counter_round_one_concentrated (γ β : ℕ) (hγ : 1 ≤ γ) (hβ : 1 ≤ β) :
    LNFA.counterLaw (A.Gmodel I) γ β 1
        {s | ¬ IndepFun (fun v : Fin 4 → ℕ => v 2) (fun v : Fin 4 → ℕ => v 3)
          (A.Gmodel I 2 (LNFA.work 2 s.weights))} = 1 := by
  rw [← prob_compl_eq_zero_iff MeasurableSet.of_discrete]
  exact mem_ae_iff.1 (counter_round_two_dependent γ β hγ hβ)

/-! ### The procedure on tapes -/

/-- The size law of the procedure on tapes of length `n ≥ 2` is the size law of the model. -/
lemma Galg_eq {n : ℕ} (hn : 2 ≤ n) : A.Galg I n = A.Gmodel I :=
  funext fun i => funext fun W =>
    LNFA.Galg_eq_Gmodel (fun q => (level_le_two q).trans hn) i W

/-- **Witness from an actual run of the procedure.**  The same as `counter_round_two_dependent`
for the counter run with the imperative generation procedure on tapes of length `n ≥ 2`. -/
theorem alg_counter_round_two_dependent (n γ β : ℕ) (hn : 2 ≤ n) (hγ : 1 ≤ γ) (hβ : 1 ≤ β) :
    ∀ᵐ s ∂(LNFA.counterLaw (A.Galg I n) γ β 1),
      ¬ IndepFun (fun v : Fin 4 → ℕ => v 2) (fun v : Fin 4 → ℕ => v 3)
        (A.Galg I n 2 (LNFA.work 2 s.weights)) := by
  rw [Galg_eq hn]
  exact counter_round_two_dependent γ β hγ hβ

/-- The probabilities `1/4`, `1/4`, `1/4` in a run of round `2` of the procedure. -/
theorem alg_counter_round_two_probabilities (n γ β : ℕ) (hn : 2 ≤ n) (hγ : 1 ≤ γ)
    (hβ : 1 ≤ β) :
    ∀ᵐ s ∂(LNFA.counterLaw (A.Galg I n) γ β 1),
      (A.Galg I n 2 (LNFA.work 2 s.weights)).real {v | v 2 = 2} = 1 / 4
        ∧ (A.Galg I n 2 (LNFA.work 2 s.weights)).real {v | v 3 = 2} = 1 / 4
        ∧ (A.Galg I n 2 (LNFA.work 2 s.weights)).real {v | v 2 = 2 ∧ v 3 = 2} = 1 / 4 := by
  rw [Galg_eq hn]
  exact counter_round_two_probabilities γ β hγ hβ

/-- The law of the state of the procedure after round `1` is concentrated on states with
dependent sizes in round `2`. -/
theorem alg_counter_round_one_concentrated (n γ β : ℕ) (hn : 2 ≤ n) (hγ : 1 ≤ γ)
    (hβ : 1 ≤ β) :
    LNFA.counterLaw (A.Galg I n) γ β 1
        {s | ¬ IndepFun (fun v : Fin 4 → ℕ => v 2) (fun v : Fin 4 → ℕ => v 3)
          (A.Galg I n 2 (LNFA.work 2 s.weights))} = 1 := by
  rw [Galg_eq hn]
  exact counter_round_one_concentrated γ β hγ hβ

/-- **The counter run with the procedure, `algCounterLaw`.**  On tapes of length `2` the law of
the final state is the mixture, over the state `s` after round `1`, of the images of the product
of `γ · β` copies of the size law `A.Galg I 2 2 (work 2 s.weights)` of round `2`; and for almost
every `s` the sizes at `q` and `q̃` are not independent under this size law. -/
theorem algCounterLaw_run_dependent (γ β : ℕ) (hγ : 1 ≤ γ) (hβ : 1 ≤ β) :
    A.algCounterLaw I 2 γ β
        = (LNFA.counterLaw (A.Galg I 2) γ β 1).bind (fun s =>
          (Measure.pi fun _ : Fin γ => Measure.pi fun _ : Fin β =>
            A.Galg I 2 2 (LNFA.work 2 s.weights)).map (LNFA.stepState 2 s))
      ∧ ∀ᵐ s ∂(LNFA.counterLaw (A.Galg I 2) γ β 1),
          ¬ IndepFun (fun v : Fin 4 → ℕ => v 2) (fun v : Fin 4 → ℕ => v 3)
            (A.Galg I 2 2 (LNFA.work 2 s.weights)) :=
  ⟨rfl, alg_counter_round_two_dependent 2 γ β le_rfl hγ hβ⟩

/-! ### The hypotheses `γ ≥ 1`, `β ≥ 1` are needed -/

/-- Without a batch or without a run (`γ = 0` or `β = 0`), round `1` returns `h(p) = 1`. -/
theorem counter_round_one_trivial (γ β : ℕ) (h0 : γ = 0 ∨ β = 0) :
    ∀ᵐ s ∂(LNFA.counterLaw (A.Gmodel I) γ β 1), s.weights.h 1 = 1 := by
  refine counterLaw_one_ae (ae_of_all _ fun runs => ?_)
  show (LNFA.update 1 LNFA.ValidW.ones runs).h 1 = 1
  rw [update_h_of_trivial h0 one_pos _ runs (show A.level 1 = 1 from rfl), g_one]

/-- For `h(p) = 1` the sizes at `q` and `q̃` of a run of round `2` are almost surely the
constant `2`, hence independent. -/
theorem round_two_independent_of_one (W : LNFA.ValidW A) (hW : W.h 1 = 1) :
    IndepFun (fun v : Fin 4 → ℕ => v 2) (fun v : Fin 4 → ℕ => v 3)
      (A.Gmodel I 2 (LNFA.work 2 W)) := by
  obtain ⟨-, h2, h3⟩ := work_two_h W hW.ge
  have e2 : (fun _ : Fin 4 → ℕ => (2 : ℕ)) =ᵐ[A.Gmodel I 2 (LNFA.work 2 W)] fun v => v 2 := by
    have h := coord_ae_card (J := I) 2 (LNFA.work 2 W) 2 (le_refl 2) (h2.trans hW)
    rw [C_q] at h
    filter_upwards [h] with v hv
    exact hv.symm
  have e3 : (fun _ : Fin 4 → ℕ => (2 : ℕ)) =ᵐ[A.Gmodel I 2 (LNFA.work 2 W)] fun v => v 3 := by
    have h := coord_ae_card (J := I) 2 (LNFA.work 2 W) 3 (le_refl 2) (h3.trans hW)
    rw [C_q'] at h
    filter_upwards [h] with v hv
    exact hv.symm
  exact (indepFun_const_left (2 : ℕ) (fun _ : Fin 4 → ℕ => (2 : ℕ))).congr e2 e3

/-- Without a batch or without a run (`γ = 0` or `β = 0`), the sizes at `q` and `q̃` of a run
of round `2` are independent: the hypotheses `γ ≥ 1`, `β ≥ 1` of
`counter_round_two_dependent` cannot be dropped. -/
theorem counter_round_two_independent_of_trivial (γ β : ℕ) (h0 : γ = 0 ∨ β = 0) :
    ∀ᵐ s ∂(LNFA.counterLaw (A.Gmodel I) γ β 1),
      IndepFun (fun v : Fin 4 → ℕ => v 2) (fun v : Fin 4 → ℕ => v 3)
        (A.Gmodel I 2 (LNFA.work 2 s.weights)) := by
  filter_upwards [counter_round_one_trivial γ β h0] with s hs
  exact round_two_independent_of_one s.weights hs

end RoundDependenceRun

/-! ## Section 2: on the first example the run of the counter has independent sizes

The following three theorems are about the automaton `RoundDependence.A` of
`RoundDependence.lean` (one letter, states `0 → p → q, q̃`).  There `C(p) = 1`, round `1` of
the counter returns `h(p) = 1` almost surely, and then the sizes at `q` and `q̃` in a run of
round `2` are both the constant `1`, hence independent.  So `RoundDependence.round_two_dependent`
(which needs `1 < h(p)`) does not describe a run of the counter on that automaton, and the
dependence of the set sizes is not universal: the sentence of the paper holds "in general", not
for every automaton. -/

namespace RoundDependence

open Classical

/-- If the weight of the state `q` is `1`, the set of `q` has exactly one element almost
surely. -/
lemma coord_ae_one (i : ℕ) (W' : LNFA.ValidW A) (q : Fin 4) (hlev : A.level q ≤ i)
    (hq : W'.h q = 1) : ∀ᵐ v ∂(A.Gmodel I i W'), v q = 1 := by
  have h := RoundDependenceRun.coord_ae_card (J := I) i W' q hlev hq
  rw [C_eq_one] at h
  exact h

/-- With weight `1` at `q` and `q̃`, the two coordinates are independent. -/
theorem indep_at_one (W' : LNFA.ValidW A) (h2 : W'.h 2 = 1) (h3 : W'.h 3 = 1) :
    IndepFun (fun v : Fin 4 → ℕ => v 2) (fun v : Fin 4 → ℕ => v 3) (A.Gmodel I 2 W') := by
  have e2 : (fun _ : Fin 4 → ℕ => (1 : ℕ)) =ᵐ[A.Gmodel I 2 W'] fun v => v 2 := by
    filter_upwards [coord_ae_one 2 W' 2 (le_refl 2) h2] with v hv
    exact hv.symm
  have e3 : (fun _ : Fin 4 → ℕ => (1 : ℕ)) =ᵐ[A.Gmodel I 2 W'] fun v => v 3 := by
    filter_upwards [coord_ae_one 2 W' 3 (le_refl 2) h3] with v hv
    exact hv.symm
  exact (indepFun_const_left (1 : ℕ) (fun _ : Fin 4 → ℕ => (1 : ℕ))).congr e2 e3

/-- **Round `2` at the weight that the counter produces on the first example.**  If
`h(p) = 1`, the sizes of the sets of `q` and `q̃` in a run of round `2` are independent.

On the first example the actual run has independent sizes, so dependence is not universal: the
sentence of the paper holds "in general", not for every automaton. -/
theorem round_two_independent (W : LNFA.ValidW A) (hW : W.h 1 = 1) :
    IndepFun (fun v : Fin 4 → ℕ => v 2) (fun v : Fin 4 → ℕ => v 3)
      (A.Gmodel I 2 (LNFA.work 2 W)) := by
  have h2 : (LNFA.work 2 W).h 2 = 1 := by
    rw [LNFA.work_h_of_eq W (show A.level 2 = 2 from rfl), g_two W hW.ge, hW]
  have h3 : (LNFA.work 2 W).h 3 = 1 := by
    rw [LNFA.work_h_of_eq W (show A.level 3 = 2 from rfl), g_three W hW.ge, hW]
  exact indep_at_one _ h2 h3

lemma g_one (W : LNFA.ValidW A) : W.g 1 = 1 := by
  refine le_antisymm (W.g_le le_rfl fun p a hδ => ?_) ?_
  · rw [δ_one hδ]
    exact le_of_eq W.init
  · have h := W.le_g (a := ()) (show A.δ 0 () 1 from Or.inl ⟨rfl, rfl⟩)
    have h0 : W.h 0 = 1 := W.init
    linarith

/-- A median of a constant family with value at most `1` is at most `1`. -/
lemma med_const_le_one {γ : ℕ} {c : ℝ} (hc : c ≤ 1) : LNFA.med (fun _ : Fin γ => c) ≤ 1 := by
  rcases Nat.eq_zero_or_pos γ with rfl | hγ
  · unfold LNFA.med
    rw [ite_eq_left rfl]
    exact zero_le_one
  · rw [RoundDependenceRun.med_const hγ]
    exact hc

/-- If every run of the round has exactly one element in the set of `p`, the new weight of `p`
is `1`. -/
lemma update_one_h (γ β : ℕ) (W : LNFA.ValidW A) (runs : LNFA.Runs (Fin 4) γ β)
    (hruns : ∀ b j, runs b j 1 = 1) : (LNFA.update 1 W runs).h 1 = 1 := by
  rw [LNFA.update_h_of_eq one_pos W runs (show A.level 1 = 1 from rfl), g_one, one_mul]
  have hconst : (fun b : Fin γ => (∑ j : Fin β, (runs b j 1 : ℝ)) / β)
      = fun _ : Fin γ => ((β : ℝ) / β) := by
    funext b
    simp [hruns]
  rw [hconst]
  exact max_eq_left (med_const_le_one (div_self_le_one _))

/-- **After round `1` of the counter on the first example, `h(p) = 1` almost surely**, for all
`γ`, `β`.

On the first example the actual run has independent sizes, so dependence is not universal: the
sentence of the paper holds "in general", not for every automaton. -/
theorem counter_round_one (γ β : ℕ) :
    ∀ᵐ s ∂(LNFA.counterLaw (A.Gmodel I) γ β 1), s.weights.h 1 = 1 := by
  have hw : (LNFA.work 1 (LNFA.ValidW.ones : LNFA.ValidW A)).h 1 = 1 := by
    rw [LNFA.work_h_of_eq _ (show A.level 1 = 1 from rfl), g_one]
  refine RoundDependenceRun.counterLaw_one_ae ?_
  filter_upwards [RoundDependenceRun.roundLaw_ae_all (A.Gmodel I) γ β 1 LNFA.ValidW.ones
    (coord_ae_one 1 _ 1 (le_refl 1) hw)] with runs hruns
  exact update_one_h γ β _ runs hruns

/-- The hypothesis `1 < W.h 1` of `round_two_dependent` fails almost surely for the weights with
which the counter enters round `2`. -/
theorem round_two_hypothesis_fails (γ β : ℕ) :
    ∀ᵐ s ∂(LNFA.counterLaw (A.Gmodel I) γ β 1), ¬ (1 < s.weights.h 1) := by
  filter_upwards [counter_round_one γ β] with s hs
  rw [hs]
  exact lt_irrefl 1

/-- **In the run of the counter on the first example, the two sizes of a run of round `2` are
independent** for almost every state after round `1` (all `γ`, `β`).

On the first example the actual run has independent sizes, so dependence is not universal: the
sentence of the paper holds "in general", not for every automaton. -/
theorem counter_round_two_independent (γ β : ℕ) :
    ∀ᵐ s ∂(LNFA.counterLaw (A.Gmodel I) γ β 1),
      IndepFun (fun v : Fin 4 → ℕ => v 2) (fun v : Fin 4 → ℕ => v 3)
        (A.Gmodel I 2 (LNFA.work 2 s.weights)) := by
  filter_upwards [counter_round_one γ β] with s hs
  exact round_two_independent s.weights hs

end RoundDependence

end CountingToSampling

#print axioms CountingToSampling.RoundDependenceRun.C_p
#print axioms CountingToSampling.RoundDependenceRun.gmodel_not_indep
#print axioms CountingToSampling.RoundDependenceRun.round_two_dependent
#print axioms CountingToSampling.RoundDependenceRun.round_two_probabilities
#print axioms CountingToSampling.RoundDependenceRun.counter_round_one
#print axioms CountingToSampling.RoundDependenceRun.counter_round_two_dependent
#print axioms CountingToSampling.RoundDependenceRun.counter_round_two_probabilities
#print axioms CountingToSampling.RoundDependenceRun.counter_round_one_concentrated
#print axioms CountingToSampling.RoundDependenceRun.alg_counter_round_two_dependent
#print axioms CountingToSampling.RoundDependenceRun.alg_counter_round_two_probabilities
#print axioms CountingToSampling.RoundDependenceRun.alg_counter_round_one_concentrated
#print axioms CountingToSampling.RoundDependenceRun.algCounterLaw_run_dependent
#print axioms CountingToSampling.RoundDependenceRun.counter_round_one_trivial
#print axioms CountingToSampling.RoundDependenceRun.counter_round_two_independent_of_trivial
#print axioms CountingToSampling.RoundDependence.counter_round_one
#print axioms CountingToSampling.RoundDependence.round_two_independent
#print axioms CountingToSampling.RoundDependence.counter_round_two_independent
