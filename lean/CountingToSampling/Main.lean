import CountingToSampling.Percolation
import CountingToSampling.Traces
import CountingToSampling.Sampler

/-!
# End to end: the sampler for the traces of a layered automaton

This file combines the four modules of the project.

* `Tree`, `Percolation`: percolation on a weighted rooted tree (inclusion probability, tails).
* `Traces`: the canonical tree of a layered NFA modulo trace equivalence and its spread.
* `Sampler`: the size-weighted accept–reject sampler and its repetition.

## Setting

`A` is a layered NFA over a finite alphabet with finitely many states, `I` an independence
relation, `h : Q → ℝ` the frozen count estimates (positive, monotone along transitions,
`h init = 1`, and `(1 ± ε)`-accurate), `K` a factorization bound, `n` a bound on the levels,
`qF` the final state and `M > 0` the cap.

* `T = A.canonTree I h hpos hmono` is the canonical tree and `T.coins` the generation
  randomness: one coin per node.
* `A.Tgt I qF` is the type of targets (nodes with state `qF`, i.e. the traces in `𝒯(qF)`).
* `A.termSet I h hpos hmono qF ω` is the random set of retained targets.
* `A.queries I h hpos hmono ω` is the number of membership queries of the generation run: one
  per retained node and outgoing transition of its state.
* `A.okSet I h hpos hmono qF M` is the no-abort event: at most `M` retained targets and at most
  `|δ| · M` queries.
* `A.sampleLaw I h hpos hmono qF M` is the output law of one attempt.
* `Bbar ε K n = 1 / (1 - ε) + K (1 + ε) / (1 - ε) · n`.

## Results

* `LNFA.attempt_prob_bounds`: one attempt outputs each target with probability in
  `[(1 - η) / (M h(qF)), 1 / (M h(qF))]`, where `η ≥ 4 exp (-M / (2 Bbar))`.
* `LNFA.sampler_uniform`: the output of `R` attempts is within total variation distance
  `η + f ^ R` of the uniform law on the targets, and the failure probability `f` of one attempt
  is at most `1 - (1 - η) / ((1 + ε) M)`.
* `LNFA.attempt_prob_bounds_pow`, `LNFA.sampler_uniform_pow`: the same with the proved
  factorization bound `K = (n + 1) ^ |Σ|` and no hypothesis on `K`.
* `LNFA.attempt_prob_bounds_of_reachable`, `LNFA.sampler_uniform_of_reachable`: the versions in
  which the accuracy of `h` is only assumed at the reachable states (then `0 < C(qF)` is a
  hypothesis of the second statement).

There is no `sorry` and no axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

namespace CountingToSampling

/-- The constant `B̄ = 1 / (1 - ε) + K (1 + ε) / (1 - ε) · n`: a uniform bound on the constants
`B(q) = C(q) h(init) / h(q) + Λ · level q` of the moment bound, over all states `q`. -/
def Bbar (ε : ℝ) (K n : ℕ) : ℝ := 1 / (1 - ε) + (K : ℝ) * (1 + ε) / (1 - ε) * n

lemma Bbar_pos {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (K n : ℕ) : 0 < Bbar ε K n := by
  have hε : 0 < 1 - ε := by linarith
  have h1 : 0 < 1 / (1 - ε) := by positivity
  have h2 : 0 ≤ (K : ℝ) * (1 + ε) / (1 - ε) * n := by positivity
  unfold Bbar
  linarith

namespace LNFA

section General

variable {α Q : Type*}

/-- The transitions of `A`, as a type. -/
def Trans (A : LNFA α Q) : Type _ := {τ : Q × α × Q // A.δ τ.1 τ.2.1 τ.2.2}

instance (A : LNFA α Q) [Finite α] [Finite Q] : Finite A.Trans :=
  inferInstanceAs (Finite {τ : Q × α × Q // A.δ τ.1 τ.2.1 τ.2.2})

instance (A : LNFA α Q) [Finite α] [Finite Q] : Fintype A.Trans := Fintype.ofFinite _

variable [Finite α] [Finite Q] (A : LNFA α Q) (I : Indep α)

/-- The targets of the sampler for the final state `qF`: the nodes of the canonical tree with
state `qF`.  They correspond to the traces in `𝒯(qF)`; there are `C(qF)` of them. -/
abbrev Tgt (qF : Q) : Type _ := {x : A.Node I // x ∈ A.nodesAt I qF}

/-- The number of targets is the count `C(qF)`. -/
lemma card_Tgt (qF : Q) : Fintype.card (A.Tgt I qF) = A.C I qF := by
  rw [Fintype.card_coe, card_nodesAt]

variable (h : Q → ℝ) (hpos : ∀ q, 0 < h q) (hmono : ∀ {p a q}, A.δ p a q → h p ≤ h q)

open Classical in
/-- The random terminal set of a generation run: the retained targets. -/
def termSet (qF : Q) (ω : A.Node I → Bool) : Finset (A.Tgt I qF) :=
  Finset.univ.filter fun t => (A.canonTree I h hpos hmono).Retained ω t.1

/-- The number of membership queries of a generation run: one query for every retained node
and every transition leaving the state of that node. -/
def queries (ω : A.Node I → Bool) : ℝ :=
  ∑ j : A.Trans, ((A.canonTree I h hpos hmono).count (A.nodesAt I j.1.1) ω : ℝ)

/-- The no-abort event: the run retains at most `M` targets and asks at most `|δ| · M`
membership queries. -/
def okSet (qF : Q) (M : ℕ) : Set (A.Node I → Bool) :=
  {ω | (A.canonTree I h hpos hmono).count (A.nodesAt I qF) ω ≤ M ∧
    A.queries I h hpos hmono ω ≤ (Fintype.card A.Trans : ℝ) * M}

/-- The output law of one attempt of the sampler: the generation randomness is the coin measure
of the canonical tree, the terminal set is `termSet`, the run aborts outside `okSet`, and the
index is uniform in `Fin M`. -/
abbrev sampleLaw (qF : Q) (M : ℕ) : Measure (Option (A.Tgt I qF)) :=
  attemptLaw (A.canonTree I h hpos hmono).coins (A.termSet I h hpos hmono qF)
    (A.okSet I h hpos hmono qF M) M

variable {A I h hpos hmono}

lemma mem_termSet {qF : Q} {ω : A.Node I → Bool} {t : A.Tgt I qF} :
    t ∈ A.termSet I h hpos hmono qF ω ↔ (A.canonTree I h hpos hmono).Retained ω t.1 := by
  classical
  unfold termSet
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- The size of the terminal set is the number of retained nodes with state `qF`. -/
lemma card_termSet (qF : Q) (ω : A.Node I → Bool) :
    (A.termSet I h hpos hmono qF ω).card
      = (A.canonTree I h hpos hmono).count (A.nodesAt I qF) ω := by
  classical
  unfold termSet WTree.count
  refine Finset.card_bij (fun t _ => t.1) ?_ ?_ ?_
  · intro t ht
    exact Finset.mem_filter.2 ⟨t.2, (Finset.mem_filter.1 ht).2⟩
  · intro a _ b _ hab
    exact Subtype.ext hab
  · intro x hx
    exact ⟨⟨x, (Finset.mem_filter.1 hx).1⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2⟩, rfl⟩

/-- On the no-abort event the terminal set has at most `M` elements. -/
lemma card_termSet_le_of_mem_okSet {qF : Q} {M : ℕ} {ω : A.Node I → Bool}
    (hω : ω ∈ A.okSet I h hpos hmono qF M) : (A.termSet I h hpos hmono qF ω).card ≤ M := by
  rw [card_termSet]
  exact hω.1

/-- **Inclusion probability**: every target is retained with probability `h(init) / h(qF)`. -/
lemma coins_mem_termSet {qF : Q} (t : A.Tgt I qF) :
    (A.canonTree I h hpos hmono).coins.real {ω | t ∈ A.termSet I h hpos hmono qF ω}
      = h A.init / h qF := by
  have hset : {ω | t ∈ A.termSet I h hpos hmono qF ω}
      = {ω | (A.canonTree I h hpos hmono).Retained ω t.1} := by
    ext ω
    exact mem_termSet
  have hst : t.1.state = qF := mem_nodesAt.1 t.2
  rw [hset, WTree.coins_retained, canonTree_w, canonTree_w, canonTree_root, root_state, hst]

omit [Finite Q] in
/-- The ratio `C(q) / h(q)` is at most `1 / (1 - ε)` when `h` is accurate at the reachable
states. -/
lemma C_div_le {ε : ℝ} (hε1 : ε < 1) {q : Q} (hq : 0 < h q)
    (hh : ∀ q', (A.traces I q').Nonempty →
      (1 - ε) * (A.C I q' : ℝ) ≤ h q' ∧ h q' ≤ (1 + ε) * (A.C I q' : ℝ)) :
    (A.C I q : ℝ) / h q ≤ 1 / (1 - ε) := by
  have hε : 0 < 1 - ε := by linarith
  rcases Nat.eq_zero_or_pos (A.C I q) with h0 | h0
  · rw [h0, Nat.cast_zero, zero_div]
    positivity
  · have hne : (A.traces I q).Nonempty := (Set.ncard_pos (A.traces_finite I q)).1 h0
    rw [div_le_div_iff₀ hq hε, one_mul, mul_comm]
    exact (hh q hne).1

/-- The constant of the moment bound of every state is at most `Bbar`. -/
lemma canonTree_bound_le (h_init : h A.init = 1) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hh : ∀ q', (A.traces I q').Nonempty →
      (1 - ε) * (A.C I q' : ℝ) ≤ h q' ∧ h q' ≤ (1 + ε) * (A.C I q' : ℝ))
    (K : ℕ) {n : ℕ} (hn : ∀ q, A.level q ≤ n) (q : Q) :
    (A.canonTree I h hpos hmono).bound (A.nodesAt I q) (h q) (K * (1 + ε) / (1 - ε))
      (A.level q) ≤ Bbar ε K n := by
  have hε : 0 < 1 - ε := by linarith
  have hΛ : 0 ≤ (K : ℝ) * (1 + ε) / (1 - ε) := by positivity
  have hlev : (A.level q : ℝ) ≤ n := by exact_mod_cast hn q
  rw [canonTree_bound, h_init, mul_one, Bbar]
  exact add_le_add (C_div_le hε1 (hpos q) hh) (mul_le_mul_of_nonneg_left hlev hΛ)

/-- **Conditional abort probability.**  Given that the target `t` is retained, the run aborts
with probability at most `4 exp (-M / (2 Bbar))`. -/
lemma coins_abort_le (h_init : h A.init = 1) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hh : ∀ q', (A.traces I q').Nonempty →
      (1 - ε) * (A.C I q' : ℝ) ≤ h q' ∧ h q' ≤ (1 + ε) * (A.C I q' : ℝ))
    {K : ℕ} (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t)
    {n : ℕ} (hn : ∀ q, A.level q ≤ n) (qF : Q) (M : ℕ) (t : A.Tgt I qF) :
    (A.canonTree I h hpos hmono).coins.real
        ({ω | t ∈ A.termSet I h hpos hmono qF ω} \ A.okSet I h hpos hmono qF M)
      ≤ 4 * Real.exp (-(M : ℝ) / (2 * Bbar ε K n)) * (1 / h qF) := by
  classical
  have hB : 0 < Bbar ε K n := Bbar_pos hε0 hε1 K n
  have hspread : ∀ q, (A.canonTree I h hpos hmono).Spread (A.nodesAt I q) (h q)
      (K * (1 + ε) / (1 - ε)) (A.level q) := fun q =>
    canonTree_spread h hpos hmono K ε hε0 hε1 q hh (hK q)
  have hbound : ∀ q, (A.canonTree I h hpos hmono).bound (A.nodesAt I q) (h q)
      (K * (1 + ε) / (1 - ε)) (A.level q) ≤ Bbar ε K n :=
    canonTree_bound_le h_init hε0 hε1 hh K hn
  have hset : {ω | t ∈ A.termSet I h hpos hmono qF ω}
      = {ω | (A.canonTree I h hpos hmono).Retained ω t.1} := by
    ext ω
    exact mem_termSet
  have hG : (A.canonTree I h hpos hmono).coins.real
      {ω | (A.canonTree I h hpos hmono).Retained ω t.1} = 1 / h qF := by
    rw [← hset, coins_mem_termSet, h_init]
  rw [hset]
  -- the two ways to abort
  have hsub : {ω | (A.canonTree I h hpos hmono).Retained ω t.1} \ A.okSet I h hpos hmono qF M
      ⊆ ({ω | (A.canonTree I h hpos hmono).Retained ω t.1} ∩
          {ω | (M : ℝ) ≤ ((A.canonTree I h hpos hmono).count (A.nodesAt I qF) ω : ℝ)}) ∪
        ({ω | (A.canonTree I h hpos hmono).Retained ω t.1} ∩
          {ω | (Fintype.card A.Trans : ℝ) * M < A.queries I h hpos hmono ω}) := by
    rintro ω ⟨hω, hnok⟩
    by_cases hc : (A.canonTree I h hpos hmono).count (A.nodesAt I qF) ω ≤ M
    · exact Or.inr ⟨hω, not_le.1 fun hq => hnok ⟨hc, hq⟩⟩
    · exact Or.inl ⟨hω, by exact_mod_cast (not_le.1 hc).le⟩
  -- too many retained targets
  have h1 : (A.canonTree I h hpos hmono).coins.real
      ({ω | (A.canonTree I h hpos hmono).Retained ω t.1} ∩
        {ω | (M : ℝ) ≤ ((A.canonTree I h hpos hmono).count (A.nodesAt I qF) ω : ℝ)})
      ≤ 2 * Real.exp (-(M : ℝ) / (2 * Bbar ε K n)) * (1 / h qF) := by
    have := (A.canonTree I h hpos hmono).total_tail_bound (J := Unit)
      (fun _ => A.nodesAt I qF) (fun _ => h qF) (fun _ => K * (1 + ε) / (1 - ε))
      (fun _ => (A.level qF : ℝ)) (fun _ => hspread qF) hB (fun _ => hbound qF) t.1 (M : ℝ)
    rw [hG] at this
    simpa only [Fintype.card_unit, Nat.cast_one, one_mul, Finset.univ_unique,
      Finset.sum_singleton] using this
  -- too many queries
  have h2 : (A.canonTree I h hpos hmono).coins.real
      ({ω | (A.canonTree I h hpos hmono).Retained ω t.1} ∩
        {ω | (Fintype.card A.Trans : ℝ) * M < A.queries I h hpos hmono ω})
      ≤ 2 * Real.exp (-(M : ℝ) / (2 * Bbar ε K n)) * (1 / h qF) := by
    rcases isEmpty_or_nonempty A.Trans with hJ | hJ
    · have hempty : {ω | (A.canonTree I h hpos hmono).Retained ω t.1} ∩
          {ω | (Fintype.card A.Trans : ℝ) * M < A.queries I h hpos hmono ω} = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.2 fun ω hω => ?_
        have hlt : (Fintype.card A.Trans : ℝ) * M < A.queries I h hpos hmono ω := hω.2
        rw [queries, Finset.univ_eq_empty, Finset.sum_empty, Fintype.card_eq_zero,
          Nat.cast_zero, zero_mul] at hlt
        exact lt_irrefl _ hlt
      rw [hempty, measureReal_empty]
      have := hpos qF
      positivity
    · have := (A.canonTree I h hpos hmono).total_tail_bound (J := A.Trans)
        (fun j => A.nodesAt I j.1.1) (fun j => h j.1.1) (fun _ => K * (1 + ε) / (1 - ε))
        (fun j => (A.level j.1.1 : ℝ)) (fun j => hspread j.1.1) hB (fun j => hbound j.1.1)
        t.1 (M : ℝ)
      rw [hG] at this
      refine (measureReal_mono (Set.inter_subset_inter_right _ fun ω hω => ?_)).trans this
      exact le_of_lt
        (show (Fintype.card A.Trans : ℝ) * M < A.queries I h hpos hmono ω from hω)
  calc (A.canonTree I h hpos hmono).coins.real
        ({ω | (A.canonTree I h hpos hmono).Retained ω t.1} \ A.okSet I h hpos hmono qF M)
      ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-(M : ℝ) / (2 * Bbar ε K n)) * (1 / h qF)
          + 2 * Real.exp (-(M : ℝ) / (2 * Bbar ε K n)) * (1 / h qF) := add_le_add h1 h2
    _ = 4 * Real.exp (-(M : ℝ) / (2 * Bbar ε K n)) * (1 / h qF) := by ring

/-! ## Theorem 1: one attempt is almost exactly size-unbiased -/

/-- **Output probabilities of one attempt** (accuracy assumed at the reachable states only).
Every target is output with probability between `(1 - η) / (M h(qF))` and `1 / (M h(qF))`,
where `η` is any number with `4 exp (-M / (2 Bbar)) ≤ η`. -/
theorem attempt_prob_bounds_of_reachable (h_init : h A.init = 1) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε < 1)
    (hh : ∀ q', (A.traces I q').Nonempty →
      (1 - ε) * (A.C I q' : ℝ) ≤ h q' ∧ h q' ≤ (1 + ε) * (A.C I q' : ℝ))
    {K : ℕ} (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t)
    {n : ℕ} (hn : ∀ q, A.level q ≤ n) (qF : Q) {M : ℕ} {η : ℝ}
    (hη : 4 * Real.exp (-(M : ℝ) / (2 * Bbar ε K n)) ≤ η) (t : A.Tgt I qF) :
    (1 - η) / (M * h qF) ≤ (A.sampleLaw I h hpos hmono qF M).real {some t} ∧
      (A.sampleLaw I h hpos hmono qF M).real {some t} ≤ 1 / (M * h qF) := by
  classical
  have hq : 0 < h qF := hpos qF
  have hp : 0 < 1 / h qF := one_div_pos.2 hq
  have hincl : (A.canonTree I h hpos hmono).coins.real {ω | t ∈ A.termSet I h hpos hmono qF ω}
      = 1 / h qF := by
    rw [coins_mem_termSet, h_init]
  have ha0 : 0 ≤ (A.canonTree I h hpos hmono).coins.real
      ({ω | t ∈ A.termSet I h hpos hmono qF ω} \ A.okSet I h hpos hmono qF M) / (1 / h qF) :=
    div_nonneg measureReal_nonneg hp.le
  have haη : (A.canonTree I h hpos hmono).coins.real
      ({ω | t ∈ A.termSet I h hpos hmono qF ω} \ A.okSet I h hpos hmono qF M) / (1 / h qF)
        ≤ η :=
    (div_le_iff₀ hp).2 ((coins_abort_le h_init hε0 hε1 hh hK hn qF M t).trans
      (mul_le_mul_of_nonneg_right hη hp.le))
  have hval := attempt_some_of_inclusion (A.canonTree I h hpos hmono).coins
    (A.termSet I h hpos hmono qF) (A.okSet I h hpos hmono qF M)
    (fun ω hω => card_termSet_le_of_mem_okSet hω) hp t hincl
  have hc : 1 / h qF / (M : ℝ) = 1 / (M * h qF) := by rw [div_div, mul_comm]
  have hc0 : 0 ≤ 1 / ((M : ℝ) * h qF) := by positivity
  rw [hval, hc]
  constructor
  · rw [div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) hc0
  · exact mul_le_of_le_one_right hc0 (by linarith)

/-- **Theorem 1: output probabilities of one attempt.**  Let `h` be `(1 ± ε)`-accurate count
estimates with `h init = 1`, `K` a factorization bound, `n` a bound on the levels and
`4 exp (-M / (2 Bbar)) ≤ η`.  Then one attempt of the sampler outputs every target (every trace
of `𝒯(qF)`) with probability between `(1 - η) / (M h(qF))` and `1 / (M h(qF))`. -/
theorem attempt_prob_bounds (h_init : h A.init = 1) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hh : ∀ q', (1 - ε) * (A.C I q' : ℝ) ≤ h q' ∧ h q' ≤ (1 + ε) * (A.C I q' : ℝ))
    {K : ℕ} (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t)
    {n : ℕ} (hn : ∀ q, A.level q ≤ n) (qF : Q) {M : ℕ} {η : ℝ}
    (hη : 4 * Real.exp (-(M : ℝ) / (2 * Bbar ε K n)) ≤ η) (t : A.Tgt I qF) :
    (1 - η) / (M * h qF) ≤ (A.sampleLaw I h hpos hmono qF M).real {some t} ∧
      (A.sampleLaw I h hpos hmono qF M).real {some t} ≤ 1 / (M * h qF) :=
  attempt_prob_bounds_of_reachable h_init hε0 hε1 (fun q' _ => hh q') hK hn qF hη t

/-! ## Theorem 2: the repeated sampler is almost uniform -/

/-- **The repeated sampler** (accuracy assumed at the reachable states only; `𝒯(qF)` is assumed
nonempty).  The output of `R` independent attempts (`none` if all of them fail) is within total
variation distance `η + f ^ R` of the uniform law on the targets, where `f` is the failure
probability of one attempt, and `f ≤ 1 - (1 - η) / ((1 + ε) M)`. -/
theorem sampler_uniform_of_reachable (h_init : h A.init = 1) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε < 1)
    (hh : ∀ q', (A.traces I q').Nonempty →
      (1 - ε) * (A.C I q' : ℝ) ≤ h q' ∧ h q' ≤ (1 + ε) * (A.C I q' : ℝ))
    {K : ℕ} (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t)
    {n : ℕ} (hn : ∀ q, A.level q ≤ n) (qF : Q) (hC : 0 < A.C I qF) {M : ℕ} (hM0 : 0 < M)
    {η : ℝ} (hη : 4 * Real.exp (-(M : ℝ) / (2 * Bbar ε K n)) ≤ η) (hη1 : η < 1) (R : ℕ) :
    (1 / 2) * ((Measure.pi fun _ : Fin R => A.sampleLaw I h hpos hmono qF M).real
            {x | firstSome x = none}
        + ∑ t : A.Tgt I qF, |(Measure.pi fun _ : Fin R => A.sampleLaw I h hpos hmono qF M).real
            {x | firstSome x = some t} - 1 / (A.C I qF : ℝ)|)
      ≤ η + (A.sampleLaw I h hpos hmono qF M).real {none} ^ R ∧
    (A.sampleLaw I h hpos hmono qF M).real {none} ≤ 1 - (1 - η) / ((1 + ε) * M) := by
  classical
  have hq : 0 < h qF := hpos qF
  have hp : 0 < 1 / h qF := one_div_pos.2 hq
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM0
  have hη0 : 0 ≤ η := le_trans (by positivity) hη
  have hCpos : (0 : ℝ) < A.C I qF := by exact_mod_cast hC
  have hne : Nonempty (A.Tgt I qF) := by
    have hcard : 0 < (A.nodesAt I qF).card := by rw [card_nodesAt]; exact hC
    obtain ⟨x, hx⟩ := Finset.card_pos.1 hcard
    exact ⟨⟨x, hx⟩⟩
  have hM : ∀ ω ∈ A.okSet I h hpos hmono qF M, (A.termSet I h hpos hmono qF ω).card ≤ M :=
    fun ω hω => card_termSet_le_of_mem_okSet hω
  have hincl : ∀ t : A.Tgt I qF, (A.canonTree I h hpos hmono).coins.real
      {ω | t ∈ A.termSet I h hpos hmono qF ω} = 1 / h qF := fun t => by
    rw [coins_mem_termSet, h_init]
  have habort : ∀ t : A.Tgt I qF, (A.canonTree I h hpos hmono).coins.real
      ({ω | t ∈ A.termSet I h hpos hmono qF ω} \ A.okSet I h hpos hmono qF M)
        ≤ η * (1 / h qF) := fun t =>
    (coins_abort_le h_init hε0 hε1 hh hK hn qF M t).trans (mul_le_mul_of_nonneg_right hη hp.le)
  constructor
  · have htv := sampler_tv_le (A.canonTree I h hpos hmono).coins (A.termSet I h hpos hmono qF)
      (A.okSet I h hpos hmono qF M) hM0 hM hp hη0 hη1 hincl habort R
    rwa [card_Tgt] at htv
  · have hnone := attempt_none_le (A.canonTree I h hpos hmono).coins
      (A.termSet I h hpos hmono qF) (A.okSet I h hpos hmono qF M) hM0 hM hp hincl habort
    rw [card_Tgt] at hnone
    refine hnone.trans (sub_le_sub_left ?_ 1)
    have hacc : h qF ≤ (1 + ε) * (A.C I qF : ℝ) :=
      (hh qF ((Set.ncard_pos (A.traces_finite I qF)).1 hC)).2
    have hε' : (0 : ℝ) < 1 + ε := by linarith
    have hkey : 1 / ((1 + ε) * (M : ℝ)) ≤ 1 / h qF / M * (A.C I qF : ℝ) := by
      rw [div_div, div_mul_eq_mul_div, one_mul,
        div_le_div_iff₀ (mul_pos hε' hMpos) (mul_pos hq hMpos), one_mul]
      calc h qF * (M : ℝ) ≤ (1 + ε) * (A.C I qF : ℝ) * M :=
            mul_le_mul_of_nonneg_right hacc hMpos.le
        _ = (A.C I qF : ℝ) * ((1 + ε) * M) := by ring
    calc (1 - η) / ((1 + ε) * (M : ℝ)) = 1 / ((1 + ε) * (M : ℝ)) * (1 - η) := by ring
      _ ≤ 1 / h qF / M * (A.C I qF : ℝ) * (1 - η) :=
          mul_le_mul_of_nonneg_right hkey (by linarith)

/-- **Theorem 2: the repeated sampler is almost uniform.**  Let `h` be `(1 ± ε)`-accurate count
estimates with `h init = 1`, `K` a factorization bound, `n` a bound on the levels, `0 < M`, and
`4 exp (-M / (2 Bbar)) ≤ η < 1`.  Then the output of `R` independent attempts (`none` if all of
them fail) is within total variation distance `η + f ^ R` of the uniform law on `𝒯(qF)`, where
`f` is the failure probability of one attempt, and `f ≤ 1 - (1 - η) / ((1 + ε) M)`. -/
theorem sampler_uniform (h_init : h A.init = 1) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hh : ∀ q', (1 - ε) * (A.C I q' : ℝ) ≤ h q' ∧ h q' ≤ (1 + ε) * (A.C I q' : ℝ))
    {K : ℕ} (hK : ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound K j t)
    {n : ℕ} (hn : ∀ q, A.level q ≤ n) (qF : Q) {M : ℕ} (hM0 : 0 < M)
    {η : ℝ} (hη : 4 * Real.exp (-(M : ℝ) / (2 * Bbar ε K n)) ≤ η) (hη1 : η < 1) (R : ℕ) :
    (1 / 2) * ((Measure.pi fun _ : Fin R => A.sampleLaw I h hpos hmono qF M).real
            {x | firstSome x = none}
        + ∑ t : A.Tgt I qF, |(Measure.pi fun _ : Fin R => A.sampleLaw I h hpos hmono qF M).real
            {x | firstSome x = some t} - 1 / (A.C I qF : ℝ)|)
      ≤ η + (A.sampleLaw I h hpos hmono qF M).real {none} ^ R ∧
    (A.sampleLaw I h hpos hmono qF M).real {none} ≤ 1 - (1 - η) / ((1 + ε) * M) := by
  -- accuracy and positivity of `h qF` force `𝒯(qF)` to be nonempty
  have hC : 0 < A.C I qF := by
    rcases Nat.eq_zero_or_pos (A.C I qF) with h0 | h0
    · have h1 := (hh qF).2
      have h2 := hpos qF
      rw [h0, Nat.cast_zero, mul_zero] at h1
      exact absurd h2 (not_lt.2 h1)
    · exact h0
  exact sampler_uniform_of_reachable h_init hε0 hε1 (fun q' _ => hh q') hK hn qF hC hM0 hη hη1 R

end General

/-! ## Theorem 3: the factorization bound discharged -/

section Pow

variable {α Q : Type*} [Fintype α] [Finite Q] {A : LNFA α Q} {I : Indep α} {h : Q → ℝ}
  {hpos : ∀ q, 0 < h q} {hmono : ∀ {p a q}, A.δ p a q → h p ≤ h q}

omit [Finite Q] in
/-- The proved factorization bound `K = (n + 1) ^ |Σ|` for the traces of an automaton all of
whose levels are at most `n`. -/
lemma factBound_pow_of_level_le {n : ℕ} (hn : ∀ q, A.level q ≤ n) :
    ∀ q, ∀ j ≤ A.level q, ∀ t ∈ A.traces I q, I.FactBound ((n + 1) ^ Fintype.card α) j t :=
  fun q j _ t ht => Indep.factBound_pow n j t ((length_of_mem_traces ht).le.trans (hn q))

/-- **Theorem 1 with the factorization bound discharged**: `K = (n + 1) ^ |Σ|`. -/
theorem attempt_prob_bounds_pow (h_init : h A.init = 1) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hh : ∀ q', (1 - ε) * (A.C I q' : ℝ) ≤ h q' ∧ h q' ≤ (1 + ε) * (A.C I q' : ℝ))
    {n : ℕ} (hn : ∀ q, A.level q ≤ n) (qF : Q) {M : ℕ} {η : ℝ}
    (hη : 4 * Real.exp (-(M : ℝ) / (2 * Bbar ε ((n + 1) ^ Fintype.card α) n)) ≤ η)
    (t : A.Tgt I qF) :
    (1 - η) / (M * h qF) ≤ (A.sampleLaw I h hpos hmono qF M).real {some t} ∧
      (A.sampleLaw I h hpos hmono qF M).real {some t} ≤ 1 / (M * h qF) :=
  attempt_prob_bounds h_init hε0 hε1 hh (factBound_pow_of_level_le hn) hn qF hη t

/-- **Theorem 2 with the factorization bound discharged**: `K = (n + 1) ^ |Σ|`. -/
theorem sampler_uniform_pow (h_init : h A.init = 1) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hh : ∀ q', (1 - ε) * (A.C I q' : ℝ) ≤ h q' ∧ h q' ≤ (1 + ε) * (A.C I q' : ℝ))
    {n : ℕ} (hn : ∀ q, A.level q ≤ n) (qF : Q) {M : ℕ} (hM0 : 0 < M) {η : ℝ}
    (hη : 4 * Real.exp (-(M : ℝ) / (2 * Bbar ε ((n + 1) ^ Fintype.card α) n)) ≤ η)
    (hη1 : η < 1) (R : ℕ) :
    (1 / 2) * ((Measure.pi fun _ : Fin R => A.sampleLaw I h hpos hmono qF M).real
            {x | firstSome x = none}
        + ∑ t : A.Tgt I qF, |(Measure.pi fun _ : Fin R => A.sampleLaw I h hpos hmono qF M).real
            {x | firstSome x = some t} - 1 / (A.C I qF : ℝ)|)
      ≤ η + (A.sampleLaw I h hpos hmono qF M).real {none} ^ R ∧
    (A.sampleLaw I h hpos hmono qF M).real {none} ≤ 1 - (1 - η) / ((1 + ε) * M) :=
  sampler_uniform h_init hε0 hε1 hh (factBound_pow_of_level_le hn) hn qF hM0 hη hη1 R

end Pow

end LNFA

end CountingToSampling

/-! ## Axiom audit -/

#print axioms CountingToSampling.LNFA.attempt_prob_bounds
#print axioms CountingToSampling.LNFA.sampler_uniform
#print axioms CountingToSampling.LNFA.attempt_prob_bounds_pow
#print axioms CountingToSampling.LNFA.sampler_uniform_pow
#print axioms CountingToSampling.LNFA.attempt_prob_bounds_of_reachable
#print axioms CountingToSampling.LNFA.sampler_uniform_of_reachable
