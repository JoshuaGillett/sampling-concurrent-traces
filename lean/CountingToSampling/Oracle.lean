import CountingToSampling.Algorithm

/-!
# The membership oracle

The paper counts *membership queries*: predictive membership modulo trace equivalence,
`mem∼(A, q, v)`, asks whether some word of `L(q)` is equivalent to `v`.  This file makes the
oracle a mathematical object and bounds its search space.

* `LNFA.Mem A I q v`: predictive membership.
* `LNFA.below A τ`: the automaton `A` without the transitions into the target of `τ` whose rank
  is not smaller than the rank of `τ`.  **`childTest_iff_not_mem`**: the test `ChildTest` of the
  generation procedure is the negation of one membership query on `A.below τ` (Lemma 3.3: "the
  child test is one membership query").
* `LNFA.CReach A I v p s`: reachability in the *configuration graph* of the query `v`.  A
  configuration is a pair of a state `p` and a left factor `s` of the trace `[v]`; a step
  follows a transition `(p, a, p')` to `(p', s · [a])` when `s · [a]` is again a left factor.
  **`mem_iff_creach`**: `Mem A I q v` holds iff the configuration `(q, [v])` is reachable.
* `LNFA.Configs A I v`: the configurations `(p, s)` with `|s| = level p`.  Every reachable
  configuration is of this form (`CReach.mem_configs`), and **`ncard_configs_le`**: if `K`
  bounds the factorization numbers of `[v]`, there are at most `|Q| · K` of them.  With
  `K ≤ (n/ω + 1)^(ω-1)` (Proposition 6.3(c)) a query is decided by a search over at most
  `|Q| (n/ω + 1)^(ω-1)` configurations.
* `oracle_time_unrolled`: the arithmetic of the cited time bound: `ω M |w|^ω` with
  `M ≤ (n + 1) m` states and `|w| ≤ n` is at most `2 ω m n^(ω+1)`.

The bound on the number of configurations is a bound on the search space, not a running time
in a machine model.  The running time `O(ω M |w|^ω)` of the algorithm of Bertoni, Mauri and
Sabadini (Theorem 2.5 of de Colnet–Meel–Mathur) is cited in the paper and is not formalized.
-/

open scoped BigOperators

noncomputable section

namespace CountingToSampling

namespace LNFA

variable {α Q : Type*} (A : LNFA α Q) (I : Indep α)

/-- **Predictive membership modulo trace equivalence**: some word reaching `q` is equivalent
to `v`. -/
def Mem (q : Q) (v : List α) : Prop := ∃ u, A.Reach q u ∧ I.TraceEq u v

/-! ## The child test is one membership query -/

/-- The automaton `A` in which a transition into the target of `τ` is kept only if its rank is
smaller than the rank of `τ`. -/
def below (τ : Q × α × Q) : LNFA α Q where
  init := A.init
  level := A.level
  δ p a q := A.δ p a q ∧ (q = τ.2.2 → A.ord (p, a, q) < A.ord τ)
  level_init := A.level_init
  level_δ h := A.level_δ h.1
  ord := A.ord
  ord_inj := A.ord_inj

variable {A}

lemma reach_of_reach_below {τ : Q × α × Q} {p : Q} {u : List α} (h : (A.below τ).Reach p u) :
    A.Reach p u := by
  induction h with
  | nil => exact Reach.nil
  | snoc _ hδ ih => exact ih.snoc hδ.1

lemma reach_below_of_level_lt {τ : Q × α × Q} {p : Q} {u : List α} (h : A.Reach p u)
    (hlev : A.level p < A.level τ.2.2) : (A.below τ).Reach p u := by
  induction h with
  | nil => exact Reach.nil
  | @snoc p₀ p w a _ hδ ih =>
    have h0 : A.level p₀ < A.level τ.2.2 := by
      have := A.level_δ hδ
      omega
    refine (ih h0).snoc ⟨hδ, fun hp => ?_⟩
    rw [hp] at hlev
    exact absurd hlev (lt_irrefl _)

/-- **The child test is one membership query** (Lemma 3.3): the test for the word `w` and the
transition `(p, a, q)` succeeds iff `w a` is not equivalent to a word that reaches `q` in the
automaton restricted to the transitions into `q` of smaller rank. -/
theorem childTest_iff_not_mem {w : List α} {p q : Q} {a : α} :
    A.ChildTest I w p a q ↔ ¬ (A.below (p, a, q)).Mem I q (w ++ [a]) := by
  unfold ChildTest Mem
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨p'', a'', w'', hδ, hord, hreach, heq⟩
    have hlev : A.level p'' < A.level q := by
      have := A.level_δ hδ
      omega
    exact ⟨w'' ++ [a''],
      (reach_below_of_level_lt (τ := (p, a, q)) hreach hlev).snoc ⟨hδ, fun _ => hord⟩, heq⟩
  · rintro ⟨u, hu, heq⟩
    rcases hu.cases' with ⟨_, hnil⟩ | ⟨p'', a'', w'', rfl, hreach, hδ⟩
    · rw [hnil] at heq
      have := heq.length_eq
      simp at this
    · exact ⟨p'', a'', w'', hδ.1, hδ.2 rfl, reach_of_reach_below hreach, heq⟩

/-! ## The configuration graph of a query -/

variable (A)

/-- Reachability in the configuration graph of the query `v`: a configuration is a state and a
left factor of the trace of `v`. -/
inductive CReach (v : List α) : Q → Trace I → Prop
  | nil : CReach v A.init 1
  | step {p p' : Q} {s : Trace I} {a : α} : CReach v p s → A.δ p a p' →
      (∃ r, s * Trace.mk I [a] * r = Trace.mk I v) → CReach v p' (s * Trace.mk I [a])

variable {A I}

lemma CReach.exists_word {v : List α} {p : Q} {s : Trace I} (h : A.CReach I v p s) :
    ∃ u, A.Reach p u ∧ Trace.mk I u = s := by
  induction h with
  | nil => exact ⟨[], Reach.nil, rfl⟩
  | step _ hδ _ ih =>
    obtain ⟨u, hu, rfl⟩ := ih
    exact ⟨u ++ [_], hu.snoc hδ, Trace.mk_append u [_]⟩

lemma CReach.isLeftFactor {v : List α} {p : Q} {s : Trace I} (h : A.CReach I v p s) :
    ∃ r, s * r = Trace.mk I v := by
  cases h with
  | nil => exact ⟨Trace.mk I v, one_mul _⟩
  | step _ _ hr => exact hr

lemma creach_of_reach {v : List α} {p : Q} {u : List α} (hu : A.Reach p u)
    (hr : ∃ r, Trace.mk I u * r = Trace.mk I v) : A.CReach I v p (Trace.mk I u) := by
  induction hu with
  | nil => exact CReach.nil
  | @snoc p₀ p w a _ hδ ih =>
    obtain ⟨r, hr⟩ := hr
    rw [Trace.mk_append] at hr ⊢
    have h0 : ∃ r', Trace.mk I w * r' = Trace.mk I v :=
      ⟨Trace.mk I [a] * r, by rw [← mul_assoc]; exact hr⟩
    exact CReach.step (ih h0) hδ ⟨r, hr⟩

/-- **Predictive membership is reachability in the configuration graph.** -/
theorem mem_iff_creach {q : Q} {v : List α} :
    A.Mem I q v ↔ A.CReach I v q (Trace.mk I v) := by
  constructor
  · rintro ⟨u, hu, heq⟩
    have hmk : Trace.mk I u = Trace.mk I v := Trace.mk_eq_mk.2 heq
    rw [← hmk]
    exact creach_of_reach hu ⟨1, by rw [mul_one, hmk]⟩
  · intro h
    obtain ⟨u, hu, hmk⟩ := h.exists_word
    exact ⟨u, hu, Trace.mk_eq_mk.1 hmk⟩

variable (A I)

/-- The configurations of the query `v`: pairs of a state `p` and a left factor of `[v]` of
length `level p`. -/
def Configs (v : List α) : Set (Q × Trace I) :=
  {c | (∃ r, c.2 * r = Trace.mk I v) ∧ c.2.length = A.level c.1}

variable {A I}

lemma CReach.mem_configs {v : List α} {p : Q} {s : Trace I} (h : A.CReach I v p s) :
    (p, s) ∈ A.Configs I v := by
  refine ⟨h.isLeftFactor, ?_⟩
  obtain ⟨u, hu, rfl⟩ := h.exists_word
  exact hu.length_eq

/-- The left factors of length `j` of a trace with factorization number at most `K`. -/
lemma leftFactors_finite_ncard_le {K j : ℕ} {t : Trace I} (hK : I.FactBound K j t) :
    {s : Trace I | (∃ r, s * r = t) ∧ s.length = j}.Finite ∧
      {s : Trace I | (∃ r, s * r = t) ∧ s.length = j}.ncard ≤ K := by
  obtain ⟨hfin, hcard⟩ := hK
  have himg : {s : Trace I | (∃ r, s * r = t) ∧ s.length = j}
      = Prod.fst '' {p : Trace I × Trace I | p.1.length = j ∧ p.1 * p.2 = t} := by
    ext s
    constructor
    · rintro ⟨⟨r, hr⟩, hlen⟩
      exact ⟨(s, r), ⟨hlen, hr⟩, rfl⟩
    · rintro ⟨⟨s', r⟩, ⟨hlen, hr⟩, rfl⟩
      exact ⟨⟨r, hr⟩, hlen⟩
  rw [himg]
  exact ⟨hfin.image _, (Set.ncard_image_le hfin).trans hcard⟩

/-- **The search space of a membership query.**  If `K` bounds the factorization numbers of
the trace of `v`, the query `v` has at most `|Q| · K` configurations. -/
theorem ncard_configs_le [Finite Q] {K : ℕ} {v : List α}
    (hK : ∀ j, I.FactBound K j (Trace.mk I v)) :
    (A.Configs I v).Finite ∧ (A.Configs I v).ncard ≤ Nat.card Q * K := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  have hunion : A.Configs I v
      = ⋃ p : Q, (Prod.mk p) ''
          {s : Trace I | (∃ r, s * r = Trace.mk I v) ∧ s.length = A.level p} := by
    ext ⟨p, s⟩
    simp only [Configs, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image, Prod.mk.injEq]
    constructor
    · intro h
      exact ⟨p, s, h, rfl, rfl⟩
    · rintro ⟨p', s', h, rfl, rfl⟩
      exact h
  have hfin : ∀ p : Q, ((Prod.mk p) ''
      {s : Trace I | (∃ r, s * r = Trace.mk I v) ∧ s.length = A.level p}).Finite :=
    fun p => (leftFactors_finite_ncard_le (hK (A.level p))).1.image _
  have hle : ∀ p : Q, ((Prod.mk p) ''
      {s : Trace I | (∃ r, s * r = Trace.mk I v) ∧ s.length = A.level p}).ncard ≤ K :=
    fun p => (Set.ncard_image_le (leftFactors_finite_ncard_le (hK (A.level p))).1).trans
      (leftFactors_finite_ncard_le (hK (A.level p))).2
  rw [hunion]
  refine ⟨Set.finite_iUnion hfin, (Set.ncard_iUnion_le_of_fintype _).trans ?_⟩
  calc ∑ p : Q, ((Prod.mk p) ''
        {s : Trace I | (∃ r, s * r = Trace.mk I v) ∧ s.length = A.level p}).ncard
      ≤ ∑ _p : Q, K := Finset.sum_le_sum fun p _ => hle p
    _ = Nat.card Q * K := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

end LNFA

/-- **The cited time bound on the unrolled automaton.**  The bound `ω M |w|^ω` for one query
(Theorem 2.5 of de Colnet–Meel–Mathur), with `M ≤ (n + 1) m` states and `|w| ≤ n`, `n ≥ 1`, is
at most `2 ω m n^(ω+1)`. -/
theorem oracle_time_unrolled {ω M m n len : ℕ} (hn : 1 ≤ n) (hM : M ≤ (n + 1) * m)
    (hlen : len ≤ n) : ω * M * len ^ ω ≤ 2 * ω * m * n ^ (ω + 1) := by
  have h1 : len ^ ω ≤ n ^ ω := Nat.pow_le_pow_left hlen ω
  have h2 : n + 1 ≤ 2 * n := by omega
  calc ω * M * len ^ ω ≤ ω * ((n + 1) * m) * n ^ ω :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hM) h1
    _ ≤ ω * ((2 * n) * m) * n ^ ω :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2))
    _ = 2 * ω * m * n ^ (ω + 1) := by ring

end CountingToSampling

#print axioms CountingToSampling.LNFA.childTest_iff_not_mem
#print axioms CountingToSampling.LNFA.mem_iff_creach
#print axioms CountingToSampling.LNFA.ncard_configs_le
#print axioms CountingToSampling.oracle_time_unrolled
