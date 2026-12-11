import CountingToSampling.TightCapWidth

/-!
# The remark after Corollary 7.3: the exact spread constant and the bias of a small cap

This file formalizes the paragraph after Corollary 7.3 (`cor:cap`) of the proof notes, on the
instance of Proposition 7.1: the canonical tree `tree ω n` of the automaton `aut ω n` modulo
`ind ω` with the exact weights, and the target set `S = nodesAt (Fin.last n)`.

Everything is in the namespace `CountingToSampling.Tight.Remark`.

## What is proved

### 1. The exact spread constant ("Here `B ≤ 1 + nΛ` with `Λ = max_j …`")

* `desc_le_cnt`: a node `a` at level `j` has at most `cnt ω (n - j) = C(q_{n-j})` descendants at
  the last state.
* `lam ω n j = C(j+ω-1, ω-1) · C(n-j+ω-1, ω-1) / C(n+ω-1, ω-1)` is the number `Λ_j` of the paper,
  and `Lam ω n = max_{j ≤ n} Λ_j` (a `Finset.sup'` over `range (n + 1)`).
* `w_mul_desc_le`, `m_le_lam`: `m(a) = w(a) · D(a) / C(q_n) ≤ Λ_j` for `a` at level `j`.
* `tree_spread_of_le`: `tree ω n` satisfies `WTree.Spread S (cnt ω n) Λ n` for every `Λ` with
  `Λ_j ≤ Λ` for all `j ≤ n`; `tree_spread_exact`: in particular for `Λ = Lam ω n`.
* `tree_bound_eq`: the constant of the moment bound is then `B = 1 + Λ · n`.
* `Lam_le_of_spread`: `Lam ω n` is the smallest spread constant of this instance (the nodes
  `pnode v` attain `m = Λ_{|v|}`), so it is the exact one.
* `cap_tight_exact`: Corollary 7.3 with `B = 1 + Lam ω n · n`.  The inequality
  `c_ω · B ≤ E` for this `B`, with the same constant `c_ω = (ω-1)! / ((2ω-1)! 2^(ω+1))` as in
  `TightCapWidth.lean` (so `E / B ≥ c_ω`), is `cω_mul_exact_bound_le` in
  `TightWidthExact.lean` (`n ≥ 1`) and `cω_mul_exact_bound_le_zero` in `TightOptimal.lean`
  (`n = 0`).

### 2. The other leaf

* `bot ω`: the first index `0`.  `bnode v hv`: the node whose trace is the Bool-word `v` written
  with letters of index `0`.
* `tproj_eq_of_anc`: below a node whose component of index `0` is non-empty, only that component
  grows.  `desc_le_two_pow`: such a node at level `j` has at most `2^(n-j)` descendants at the
  last state, and `m_le_of_bot`: `m ≤ C(j+ω-1, ω-1) / C(n+ω-1, ω-1)`.
* `sum_choose_hockey`, `hockey_ratio`:
  `∑_{j ≤ n} C(j+ω-1, ω-1) / C(n+ω-1, ω-1) = 1 + n/ω`.
* `setIntegral_count_le_of_bot`, `meanGiven_le_of_bot`: if the trace of `τ'` uses only letters
  of index `0`, then `E[X ; τ' ∈ R] ≤ (2 + n/ω) · Pr[τ' ∈ R]`, i.e. `E[X | τ' ∈ R] ≤ 2 + n/ω`.

### 3. Markov

* `markov_of_bot`: `Pr[X ≥ M, τ' ∈ R] ≤ (2 + n/ω) / M · Pr[τ' ∈ R]` for `M > 0`.

### 4. The comparison

* `cap_bias`: for `0 < M ≤ (ω-1)!/(4 (2ω-1)!) · n^ω` and `n ≥ 1`, with `τ = pnode u` (letters of
  the last index) and `τ' = bnode u'` (letters of the first index), both at the last state,
  `Pr[τ ∈ R, X > M] ≥ c_ω² / 8 · Pr[τ ∈ R]` and
  `Pr[τ' ∈ R, X > M] ≤ (2 + n/ω) / M · Pr[τ' ∈ R]`.
* `cap_bias_cond`: the same with conditional probabilities (quotients).
* `coins_real_retained_last`: both nodes are retained with the same probability `1 / C(q_n)`.

`cap_bias` compares two tail probabilities of the terminal size `X`.  It is not a statement
about what the sampler returns.  The consequences for the sampler are in
`AttemptTightness.lean` (abort probability of the attempt, and the comparison of return
probabilities for rejection on the terminal size alone) and in `AttemptBiasFull.lean` (the
comparison for the attempt with both tests).

## Deviations from the paper

* Indices are `0, …, ω-1`, so "index `1`" is `bot ω` and "index `ω`" is `top ω`.
* The hypothesis "the trace of `τ'` uses only letters of index `1`" is
  `∀ g, g ≠ bot ω → tproj τ'.trace g = []`.  The bound on the conditional mean and Markov's
  inequality do not need that `τ'` is at the last state, and are stated without it.
* The paper sums `m(τ'_j)` over `j = 1, …, n` and adds `μ = 1`; here the sum is extended to
  `j = 0` (a nonnegative term), which gives the same bound `2 + n/ω`.
* The paragraph is stated for `ω ≥ 2`; everything here holds for `ω ≥ 1` (`[NeZero ω]`).  For
  `ω = 1` the two nodes coincide and the two inequalities of `cap_bias` are compatible.
* In `cap_bias` the lower bound is the one of `cap_tight_M` (constant `c_ω` obtained with the
  factorization bound); `cω_mul_exact_bound_le` (`TightWidthExact.lean`) shows that the same
  constant works with the exact `B = 1 + n Λ`.

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

namespace CountingToSampling

namespace Tight

namespace Remark

/-! ## Generic lemmas -/

section Generic

variable {N : Type*} [Fintype N] (T : WTree N)

/-- Markov's inequality on an event `G`: `Pr[G, X ≥ M] · M ≤ E[X ; G]`. -/
lemma measure_mul_le_setIntegral (G : Set (N → Bool)) (X : (N → Bool) → ℝ) (hX : ∀ c, 0 ≤ X c)
    (M : ℝ) : T.coins.real (G ∩ {c | M ≤ X c}) * M ≤ ∫ c in G, X c ∂T.coins := by
  have hpt : ∀ c, (G ∩ {c | M ≤ X c}).indicator (fun _ => M) c ≤ G.indicator X c := by
    intro c
    by_cases hG : c ∈ G
    · by_cases hA : M ≤ X c
      · rw [Set.indicator_of_mem (show c ∈ G ∩ {c | M ≤ X c} from ⟨hG, hA⟩),
          Set.indicator_of_mem hG]
        exact hA
      · rw [Set.indicator_of_notMem (fun h : c ∈ G ∩ {c | M ≤ X c} => hA h.2),
          Set.indicator_of_mem hG]
        exact hX c
    · exact le_of_eq (by
        rw [Set.indicator_of_notMem (fun h : c ∈ G ∩ {c | M ≤ X c} => hG h.1),
          Set.indicator_of_notMem hG])
  have hint := integral_mono (μ := T.coins) Integrable.of_finite Integrable.of_finite hpt
  rw [integral_indicator (s := G ∩ {c | M ≤ X c}) MeasurableSet.of_discrete,
    integral_indicator (s := G) MeasurableSet.of_discrete, setIntegral_const, smul_eq_mul] at hint
  exact hint

/-- A sum over a root path of a nonnegative function of the depth is at most the sum over all
depths: the nodes of a root path have distinct depths. -/
lemma sum_path_depth_le (p : N) (n : ℕ) (hd : T.depth p ≤ n) (F : ℕ → ℝ) (hF : ∀ j, 0 ≤ F j) :
    ∑ y ∈ T.path p, F (T.depth y) ≤ ∑ j ∈ Finset.range (n + 1), F j := by
  classical
  have hinj : Set.InjOn T.depth (T.path p : Set N) := fun y hy y' hy' h =>
    TreeAux.anc_depth_inj T (T.mem_path.1 (Finset.mem_coe.1 hy)) (T.mem_path.1 (Finset.mem_coe.1 hy'))
      h
  rw [← Finset.sum_image (f := F) hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => hF j)
  intro j hj
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hj
  exact Finset.mem_range.2 (Nat.lt_succ_of_le ((T.anc_depth_le (T.mem_path.1 hy)).trans hd))

end Generic

variable {ω n : ℕ}

/-! ## Arithmetic -/

lemma choose_cast_pos (ω i : ℕ) : (0 : ℝ) < ((i + ω - 1).choose (ω - 1) : ℝ) := by
  exact_mod_cast Nat.choose_pos (show ω - 1 ≤ i + ω - 1 by omega)

lemma cnt_cast (ω i : ℕ) :
    (cnt ω i : ℝ) = 2 ^ i * ((i + ω - 1).choose (ω - 1) : ℝ) := by
  unfold cnt
  push_cast
  ring

lemma cnt_cast_pos (ω i : ℕ) : (0 : ℝ) < (cnt ω i : ℝ) := by
  rw [cnt_cast]
  exact mul_pos (pow_pos two_pos _) (choose_cast_pos ω i)

/-- The number `Λ_j = C(j+ω-1, ω-1) · C(n-j+ω-1, ω-1) / C(n+ω-1, ω-1)` of the paper. -/
def lam (ω n j : ℕ) : ℝ :=
  ((j + ω - 1).choose (ω - 1) : ℝ) * ((n - j + ω - 1).choose (ω - 1) : ℝ)
    / ((n + ω - 1).choose (ω - 1) : ℝ)

/-- `Λ_j · C(q_n) = C(q_j) · C(q_{n-j})`. -/
lemma lam_mul_cnt (ω : ℕ) {j n : ℕ} (hj : j ≤ n) :
    lam ω n j * (cnt ω n : ℝ) = (cnt ω j : ℝ) * (cnt ω (n - j) : ℝ) := by
  have hc := choose_cast_pos ω n
  have h' : (cnt ω j : ℝ) * (cnt ω (n - j) : ℝ)
      = 2 ^ n * (((j + ω - 1).choose (ω - 1) : ℝ) * ((n - j + ω - 1).choose (ω - 1) : ℝ)) := by
    exact_mod_cast cnt_mul_cnt ω hj
  rw [h', lam, cnt_cast]
  field_simp

/-- The exact spread constant `Λ = max_{j ≤ n} Λ_j` of the instance of Proposition 7.1. -/
def Lam (ω n : ℕ) : ℝ :=
  (Finset.range (n + 1)).sup' ⟨0, Finset.mem_range.2 n.succ_pos⟩ (lam ω n)

lemma lam_le_Lam (ω : ℕ) {j n : ℕ} (hj : j ≤ n) : lam ω n j ≤ Lam ω n :=
  Finset.le_sup' (lam ω n) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))

/-- The hockey-stick identity `∑_{j ≤ n} C(j+d, d) = C(n+d+1, d+1)`. -/
theorem sum_choose_hockey (d n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (j + d).choose d = (n + d + 1).choose (d + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ (n + 1 + d) d,
      show n + 1 + d = n + d + 1 by omega]
    exact Nat.add_comm _ _

/-- `∑_{j ≤ n} C(j+ω-1, ω-1) / C(n+ω-1, ω-1) = C(n+ω, ω) / C(n+ω-1, ω-1) = 1 + n/ω`. -/
theorem hockey_ratio (ω n : ℕ) (hω : 0 < ω) :
    (∑ j ∈ Finset.range (n + 1), ((j + ω - 1).choose (ω - 1) : ℝ))
        / ((n + ω - 1).choose (ω - 1) : ℝ) = 1 + (n : ℝ) / ω := by
  obtain ⟨d, rfl⟩ : ∃ d, ω = d + 1 := ⟨ω - 1, by omega⟩
  have h1 : ∀ j, j + (d + 1) - 1 = j + d := fun j => by omega
  simp only [h1, Nat.add_sub_cancel]
  have hs : (∑ j ∈ Finset.range (n + 1), ((j + d).choose d : ℝ))
      = ((n + d + 1).choose (d + 1) : ℝ) := by
    exact_mod_cast sum_choose_hockey d n
  have hm : ((n + d + 1).choose (d + 1) : ℝ) * ((d : ℝ) + 1)
      = ((n : ℝ) + d + 1) * ((n + d).choose d : ℝ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq (n + d) d).symm
  have hc : (0 : ℝ) < ((n + d).choose d : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_left _ _)
  have hd : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  rw [hs, div_eq_iff hc.ne']
  push_cast
  field_simp
  linarith

/-! ## 1. The exact spread constant -/

/-- A descendant of `a` has trace `a.trace * s`. -/
lemma exists_suffix [NeZero ω] {a x : (aut ω n).Node (ind ω)} (hax : (tree ω n).Anc a x) :
    ∃ s : Trace (ind ω), x.trace = a.trace * s := by
  obtain ⟨v, -, hv⟩ := LNFA.exists_path_of_anc hax
  exact ⟨_, hv⟩

/-- **Descendants, upper bound.**  A node `a` at level `j` has at most `C(q_{n-j})` descendants at
the last state: such a descendant `x` has `x.trace = a.trace * s` for a trace `s` of length
`n - j`, and `s` determines `x`. -/
theorem desc_le_cnt [NeZero ω] (a : (aut ω n).Node (ind ω)) :
    (tree ω n).desc ((aut ω n).nodesAt (ind ω) (Fin.last n)) a ≤ cnt ω (n - a.state.val) := by
  classical
  have hq : n - a.state.val < n + 1 := by omega
  have key : ∀ x : (aut ω n).Node (ind ω), (tree ω n).Anc a x →
      ∃ s : Trace (ind ω), x.trace = a.trace * s := fun x hx => exists_suffix hx
  choose! g hg using key
  rw [← C_eq ω n ⟨n - a.state.val, hq⟩, LNFA.C, WTree.desc, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn g ?_ ?_ ((aut ω n).traces_finite (ind ω) _)
  · intro x hx
    obtain ⟨hxS, hax⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
    have hxs : x.state = Fin.last n := LNFA.mem_nodesAt.1 hxS
    refine mem_traces_iff.2 ?_
    have h1 := state_val_eq x
    have h2 := state_val_eq a
    rw [hg x hax, Trace.length_mul, hxs, Fin.val_last] at h1
    show (g x).length = n - a.state.val
    omega
  · intro x hx x' hx' h
    obtain ⟨hxS, hax⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
    obtain ⟨hxS', hax'⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hx')
    exact LNFA.Node.ext ((LNFA.mem_nodesAt.1 hxS).trans (LNFA.mem_nodesAt.1 hxS').symm)
      (by rw [hg x hax, hg x' hax', h])

/-- `w(a) · D(a) ≤ Λ_j · C(q_n)` for a node `a` at level `j`. -/
theorem w_mul_desc_le [NeZero ω] (a : (aut ω n).Node (ind ω)) :
    (tree ω n).w a * ((tree ω n).desc ((aut ω n).nodesAt (ind ω) (Fin.last n)) a : ℝ)
      ≤ lam ω n a.state.val * (cnt ω n : ℝ) := by
  have hj : a.state.val ≤ n := Nat.lt_succ_iff.1 a.state.isLt
  have hd : ((tree ω n).desc ((aut ω n).nodesAt (ind ω) (Fin.last n)) a : ℝ)
      ≤ (cnt ω (n - a.state.val) : ℝ) := by
    exact_mod_cast desc_le_cnt a
  rw [tree_w, lam_mul_cnt ω hj]
  exact mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)

/-- `m(a) = w(a) · D(a) / C(q_n) ≤ Λ_j` for a node `a` at level `j`. -/
theorem m_le_lam [NeZero ω] (a : (aut ω n).Node (ind ω)) :
    (tree ω n).w a * ((tree ω n).desc ((aut ω n).nodesAt (ind ω) (Fin.last n)) a : ℝ)
        / (cnt ω n : ℝ) ≤ lam ω n a.state.val := by
  rw [div_le_iff₀ (cnt_cast_pos ω n)]
  exact w_mul_desc_le a

/-- **The spread hypothesis with any upper bound for the numbers `Λ_j`.** -/
theorem tree_spread_of_le (ω n : ℕ) [NeZero ω] {Λ : ℝ} (hΛ : ∀ j ≤ n, lam ω n j ≤ Λ) :
    (tree ω n).Spread ((aut ω n).nodesAt (ind ω) (Fin.last n)) (cnt ω n : ℝ) Λ n := by
  have hpos := cnt_cast_pos ω n
  refine ⟨hpos, fun x hx => ?_, fun a => ?_, fun p => ?_⟩
  · rw [tree_w, LNFA.mem_nodesAt.1 hx, Fin.val_last]
  · exact (w_mul_desc_le a).trans
      (mul_le_mul_of_nonneg_right (hΛ _ (Nat.lt_succ_iff.1 a.state.isLt)) hpos.le)
  · classical
    exact TreeAux.loss_le (tree ω n) _ n (fun y _ => tree_depth_le y) p

/-- **The exact spread constant**: the tree of Proposition 7.1 satisfies the hypothesis of the
moment bound with `Λ = max_{j ≤ n} C(j+ω-1, ω-1) C(n-j+ω-1, ω-1) / C(n+ω-1, ω-1)` and `L = n`. -/
theorem tree_spread_exact (ω n : ℕ) [NeZero ω] :
    (tree ω n).Spread ((aut ω n).nodesAt (ind ω) (Fin.last n)) (cnt ω n : ℝ) (Lam ω n) n :=
  tree_spread_of_le ω n fun _ hj => lam_le_Lam ω hj

/-- The constant of the moment bound for this instance is `B = 1 + Λ · n`. -/
theorem tree_bound_eq (ω n : ℕ) [NeZero ω] (Λ : ℝ) :
    (tree ω n).bound ((aut ω n).nodesAt (ind ω) (Fin.last n)) (cnt ω n : ℝ) Λ n
      = 1 + Λ * n := by
  rw [WTree.bound, card_nodesAt_last, tree_w_root, mul_one, div_self (cnt_cast_pos ω n).ne']

/-- `Lam ω n` is the smallest spread constant of this instance: the node `pnode v` has
`w · D = Λ_{|v|} · C(q_n)`. -/
theorem Lam_le_of_spread (ω n : ℕ) [NeZero ω] {Λ L : ℝ}
    (h : (tree ω n).Spread ((aut ω n).nodesAt (ind ω) (Fin.last n)) (cnt ω n : ℝ) Λ L) :
    Lam ω n ≤ Λ := by
  unfold Lam
  refine Finset.sup'_le _ _ fun j hj => ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hv : (List.replicate j true).length ≤ n := by rw [List.length_replicate]; exact hjn
  have h1 := h.spread (pnode (List.replicate j true) hv)
  have h2 := cnt_le_desc_pnode (ω := ω) (List.replicate j true) hv
  rw [tree_w, pnode_state_val, List.length_replicate] at h1
  rw [List.length_replicate] at h2
  have h3 : (cnt ω j : ℝ) * (cnt ω (n - j) : ℝ) ≤ Λ * (cnt ω n : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast h2) (Nat.cast_nonneg _)) h1
  rw [← lam_mul_cnt ω hjn] at h3
  exact le_of_mul_le_mul_right h3 (cnt_cast_pos ω n)

/-- **Corollary 7.3 with the exact constant** `B = 1 + n Λ` of the remark. -/
theorem cap_tight_exact (ω n : ℕ) [NeZero ω] (u : List Bool) (hu : u.length = n) :
    (tree ω n).meanGiven ((aut ω n).nodesAt (ind ω) (Fin.last n)) (pnode u hu.le) ^ 2
        / (8 * (1 + Lam ω n * n) ^ 2)
        * (tree ω n).coins.real {c | (tree ω n).Retained c (pnode u hu.le)}
      ≤ (tree ω n).coins.real ({c | (tree ω n).Retained c (pnode u hu.le)} ∩
          {c | (tree ω n).meanGiven ((aut ω n).nodesAt (ind ω) (Fin.last n)) (pnode u hu.le) / 2
            < ((tree ω n).count ((aut ω n).nodesAt (ind ω) (Fin.last n)) c : ℝ)}) := by
  have h := (tree ω n).cap_lower_bound (tree_spread_exact ω n) (pnode u hu.le)
  rwa [tree_bound_eq] at h

/-! ## 2. The other leaf -/

/-- The first index `0`. -/
def bot (ω : ℕ) [NeZero ω] : Fin ω := ⟨0, NeZero.pos ω⟩

lemma bot_lt_of_ne [NeZero ω] {g : Fin ω} (h : g ≠ bot ω) : bot ω < g := by
  have h2 : g.val ≠ 0 := fun h' => h (Fin.ext h')
  show 0 < g.val
  omega

/-- If the component of index `0` of a non-root node `y` is non-empty, then the canonical letter
of `y` has index `0`, so the other components of `y` and of its parent agree. -/
lemma tproj_par_of_bot_ne_nil [NeZero ω] {y : (aut ω n).Node (ind ω)}
    (hy : y ≠ (aut ω n).root (ind ω)) (hne : tproj y.trace (bot ω) ≠ []) {g : Fin ω}
    (hg : g ≠ bot ω) : tproj y.par.trace g = tproj y.trace g := by
  have hcan := y.isCanon_canonTrans hy
  have hmul := y.par_trace_mul hy
  generalize y.canonTrans hy = pc at hcan hmul
  obtain ⟨p, g', x⟩ := pc
  dsimp only at hcan hmul
  have hg' : g' = bot ω := by
    by_contra h
    exact hne (IsCanon_lower hcan (bot_lt_of_ne h))
  have hgb : ¬ bot ω = g := fun h => hg h.symm
  rw [← hmul, tproj_mul, tproj_mk, proj_singleton, hg']
  simp [hgb]

/-- Below a node `a` whose component of index `0` is non-empty, only that component grows
(iterated-parent form). -/
lemma tproj_eq_of_iterate [NeZero ω] {a : (aut ω n).Node (ind ω)}
    (ha : tproj a.trace (bot ω) ≠ []) :
    ∀ (i : ℕ) (x : (aut ω n).Node (ind ω)), LNFA.Node.par^[i] x = a →
      ∀ g, g ≠ bot ω → tproj x.trace g = tproj a.trace g := by
  intro i
  induction i with
  | zero =>
    intro x hx g _
    rw [show x = a from hx]
  | succ i ih =>
    intro x hx g hg
    have hx' : LNFA.Node.par^[i] x.par = a := by
      rw [← Function.iterate_succ_apply]
      exact hx
    by_cases hroot : x = (aut ω n).root (ind ω)
    · rw [hroot, LNFA.Node.par_root] at hx'
      rw [hroot]
      exact ih _ hx' g hg
    · obtain ⟨v, -, hv⟩ := LNFA.Node.exists_path_of_iterate (i + 1) a x hx
      have hne : tproj x.trace (bot ω) ≠ [] := by
        rw [hv, tproj_mul]
        exact fun h => ha (List.append_eq_nil_iff.1 h).1
      rw [← tproj_par_of_bot_ne_nil hroot hne hg]
      exact ih x.par hx' g hg

/-- Below a node `a` whose component of index `0` is non-empty, only that component grows. -/
lemma tproj_eq_of_anc [NeZero ω] {a x : (aut ω n).Node (ind ω)}
    (ha : tproj a.trace (bot ω) ≠ []) (hax : (tree ω n).Anc a x) {g : Fin ω} (hg : g ≠ bot ω) :
    tproj x.trace g = tproj a.trace g := by
  obtain ⟨i, hi⟩ := hax
  exact tproj_eq_of_iterate ha i x hi g hg

/-- The component of index `0` of an ancestor is a prefix of that of its descendants. -/
lemma tproj_prefix_of_anc [NeZero ω] {a x : (aut ω n).Node (ind ω)} (hax : (tree ω n).Anc a x)
    (g : Fin ω) : tproj a.trace g <+: tproj x.trace g := by
  obtain ⟨s, hs⟩ := exists_suffix hax
  rw [hs, tproj_mul]
  exact List.prefix_append _ _

/-- **Descendants below the first index.**  A node `a` at level `j` whose component of index `0`
is non-empty has at most `2^(n-j)` descendants at the last state: they are determined by the
Bool-word appended to that component. -/
theorem desc_le_two_pow [NeZero ω] (a : (aut ω n).Node (ind ω))
    (ha : tproj a.trace (bot ω) ≠ []) :
    (tree ω n).desc ((aut ω n).nodesAt (ind ω) (Fin.last n)) a ≤ 2 ^ (n - a.state.val) := by
  classical
  rw [← card_wordsLen (n - a.state.val), WTree.desc]
  refine Finset.card_le_card_of_injOn
    (fun x => (tproj x.trace (bot ω)).drop (tproj a.trace (bot ω)).length) ?_ ?_
  · intro x hx
    obtain ⟨hxS, hax⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
    refine Finset.mem_coe.2 (mem_wordsLen.2 ?_)
    rw [List.length_drop]
    have hxl : x.trace.length = n := by
      rw [← state_val_eq, LNFA.mem_nodesAt.1 hxS, Fin.val_last]
    have hsx := Finset.add_sum_erase Finset.univ (fun g => (tproj x.trace g).length)
      (Finset.mem_univ (bot ω))
    have hsa := Finset.add_sum_erase Finset.univ (fun g => (tproj a.trace g).length)
      (Finset.mem_univ (bot ω))
    beta_reduce at hsx hsa
    rw [sum_length_tproj] at hsx hsa
    have hrest : ∑ g ∈ Finset.univ.erase (bot ω), (tproj x.trace g).length
        = ∑ g ∈ Finset.univ.erase (bot ω), (tproj a.trace g).length :=
      Finset.sum_congr rfl fun g hg => by
        rw [tproj_eq_of_anc ha hax (Finset.ne_of_mem_erase hg)]
    have hal := state_val_eq a
    omega
  · intro x hx x' hx' h
    obtain ⟨hxS, hax⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
    obtain ⟨hxS', hax'⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hx')
    have h' : (tproj x.trace (bot ω)).drop (tproj a.trace (bot ω)).length
        = (tproj x'.trace (bot ω)).drop (tproj a.trace (bot ω)).length := h
    have e := List.prefix_iff_eq_append.1 (tproj_prefix_of_anc hax (bot ω))
    have e' := List.prefix_iff_eq_append.1 (tproj_prefix_of_anc hax' (bot ω))
    refine LNFA.Node.ext ((LNFA.mem_nodesAt.1 hxS).trans (LNFA.mem_nodesAt.1 hxS').symm)
      (tproj_injective ?_)
    funext g
    by_cases hg : g = bot ω
    · rw [hg, ← e, ← e', h']
    · rw [tproj_eq_of_anc ha hax hg, tproj_eq_of_anc ha hax' hg]

/-- `w(a) · D(a) ≤ C(j+ω-1, ω-1) / C(n+ω-1, ω-1) · C(q_n)` for a node `a` at level `j` whose
component of index `0` is non-empty. -/
theorem w_mul_desc_le_of_bot [NeZero ω] (a : (aut ω n).Node (ind ω))
    (ha : tproj a.trace (bot ω) ≠ []) :
    (tree ω n).w a * ((tree ω n).desc ((aut ω n).nodesAt (ind ω) (Fin.last n)) a : ℝ)
      ≤ ((a.state.val + ω - 1).choose (ω - 1) : ℝ) / ((n + ω - 1).choose (ω - 1) : ℝ)
          * (cnt ω n : ℝ) := by
  have hj : a.state.val ≤ n := Nat.lt_succ_iff.1 a.state.isLt
  have hd : ((tree ω n).desc ((aut ω n).nodesAt (ind ω) (Fin.last n)) a : ℝ)
      ≤ (2 : ℝ) ^ (n - a.state.val) := by
    exact_mod_cast desc_le_two_pow a ha
  have hc := choose_cast_pos ω n
  have hpow : (2 : ℝ) ^ a.state.val * 2 ^ (n - a.state.val) = 2 ^ n := by
    rw [← pow_add, Nat.add_sub_cancel' hj]
  rw [tree_w]
  refine (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)).trans (le_of_eq ?_)
  rw [cnt_cast, cnt_cast, ← hpow]
  field_simp

/-- `m(a) ≤ C(j+ω-1, ω-1) / C(n+ω-1, ω-1)` for a node `a` at level `j` whose component of index
`0` is non-empty. -/
theorem m_le_of_bot [NeZero ω] (a : (aut ω n).Node (ind ω)) (ha : tproj a.trace (bot ω) ≠ []) :
    (tree ω n).w a * ((tree ω n).desc ((aut ω n).nodesAt (ind ω) (Fin.last n)) a : ℝ)
        / (cnt ω n : ℝ)
      ≤ ((a.state.val + ω - 1).choose (ω - 1) : ℝ) / ((n + ω - 1).choose (ω - 1) : ℝ) := by
  rw [div_le_iff₀ (cnt_cast_pos ω n)]
  exact w_mul_desc_le_of_bot a ha

/-- A non-root ancestor of a node whose trace uses only letters of index `0` has a non-empty
component of index `0`. -/
lemma bot_ne_nil_of_anc [NeZero ω] {y τ' : (aut ω n).Node (ind ω)}
    (hτ : ∀ g, g ≠ bot ω → tproj τ'.trace g = []) (hy : (tree ω n).Anc y τ')
    (hroot : y ≠ (aut ω n).root (ind ω)) : tproj y.trace (bot ω) ≠ [] := by
  have hoth : ∀ g, g ≠ bot ω → tproj y.trace g = [] := fun g hg =>
    List.prefix_nil.1 (hτ g hg ▸ tproj_prefix_of_anc hy g)
  intro hbot
  apply hroot
  apply LNFA.Node.eq_root_of_level
  show y.state.val = 0
  rw [state_val_eq, ← sum_length_tproj]
  refine Finset.sum_eq_zero fun g _ => ?_
  by_cases hg : g = bot ω
  · rw [hg, hbot, List.length_nil]
  · rw [hoth g hg, List.length_nil]

/-- The term of a node `y` of the path of `τ'` in the summation by parts. -/
lemma path_term_le [NeZero ω] {τ' : (aut ω n).Node (ind ω)}
    (hτ : ∀ g, g ≠ bot ω → tproj τ'.trace g = []) {y : (aut ω n).Node (ind ω)}
    (hy : (tree ω n).Anc y τ') :
    ((tree ω n).w y - (tree ω n).w ((tree ω n).par y))
        * ((tree ω n).desc ((aut ω n).nodesAt (ind ω) (Fin.last n)) y : ℝ)
      ≤ ((y.state.val + ω - 1).choose (ω - 1) : ℝ) / ((n + ω - 1).choose (ω - 1) : ℝ)
          * (cnt ω n : ℝ) := by
  by_cases hroot : y = (aut ω n).root (ind ω)
  · have h0 : (tree ω n).par y = y := by
      rw [hroot]
      exact (tree ω n).par_root
    rw [h0, sub_self, zero_mul]
    positivity
  · have hne := bot_ne_nil_of_anc hτ hy hroot
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
      (w_mul_desc_le_of_bot y hne)
    have := (tree ω n).w_pos ((tree ω n).par y)
    linarith

/-- The attachment mass of the path of a node whose trace uses only letters of index `0`. -/
theorem attMass_le_of_bot [NeZero ω] (τ' : (aut ω n).Node (ind ω))
    (hτ : ∀ g, g ≠ bot ω → tproj τ'.trace g = []) :
    (tree ω n).attMass ((aut ω n).nodesAt (ind ω) (Fin.last n)) ((tree ω n).path τ')
      ≤ (2 + (n : ℝ) / ω) * (cnt ω n : ℝ) := by
  rw [(tree ω n).attMass_path_eq_sum, card_nodesAt_last, tree_w_root, mul_one]
  have h1 : ∑ y ∈ (tree ω n).path τ',
        ((tree ω n).w y - (tree ω n).w ((tree ω n).par y))
          * ((tree ω n).desc ((aut ω n).nodesAt (ind ω) (Fin.last n)) y : ℝ)
      ≤ ∑ y ∈ (tree ω n).path τ',
          (fun j : ℕ => ((j + ω - 1).choose (ω - 1) : ℝ) / ((n + ω - 1).choose (ω - 1) : ℝ)
            * (cnt ω n : ℝ)) ((tree ω n).depth y) :=
    Finset.sum_le_sum fun y hy => path_term_le hτ ((tree ω n).mem_path.1 hy)
  have h2 := sum_path_depth_le (tree ω n) τ' n (tree_depth_le τ')
    (fun j : ℕ => ((j + ω - 1).choose (ω - 1) : ℝ) / ((n + ω - 1).choose (ω - 1) : ℝ)
      * (cnt ω n : ℝ)) (fun j => by positivity)
  have h3 : ∑ j ∈ Finset.range (n + 1),
        ((j + ω - 1).choose (ω - 1) : ℝ) / ((n + ω - 1).choose (ω - 1) : ℝ) * (cnt ω n : ℝ)
      = (1 + (n : ℝ) / ω) * (cnt ω n : ℝ) := by
    rw [← Finset.sum_mul, ← Finset.sum_div, hockey_ratio ω n (NeZero.pos ω)]
  have h4 : ∑ y ∈ (tree ω n).path τ',
        ((tree ω n).w y - (tree ω n).w ((tree ω n).par y))
          * ((tree ω n).desc ((aut ω n).nodesAt (ind ω) (Fin.last n)) y : ℝ)
      ≤ (1 + (n : ℝ) / ω) * (cnt ω n : ℝ) := h1.trans (h2.trans (le_of_eq h3))
  linarith

/-- **The conditional mean at the other leaf, integral form.**  If the trace of `τ'` uses only
letters of index `0`, then `E[|S(q_n)| ; τ' ∈ R] ≤ (2 + n/ω) · Pr[τ' ∈ R]`. -/
theorem setIntegral_count_le_of_bot [NeZero ω] (τ' : (aut ω n).Node (ind ω))
    (hτ : ∀ g, g ≠ bot ω → tproj τ'.trace g = []) :
    ∫ c in {c | (tree ω n).Retained c τ'},
        ((tree ω n).count ((aut ω n).nodesAt (ind ω) (Fin.last n)) c : ℝ) ∂(tree ω n).coins
      ≤ (2 + (n : ℝ) / ω) * (tree ω n).coins.real {c | (tree ω n).Retained c τ'} := by
  have hw : ∀ x ∈ (aut ω n).nodesAt (ind ω) (Fin.last n), (tree ω n).w x = (cnt ω n : ℝ) := by
    intro x hx
    rw [tree_w, LNFA.mem_nodesAt.1 hx, Fin.val_last]
  rw [(tree ω n).setIntegral_count_retained hw τ', mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
  rw [div_le_iff₀ (cnt_cast_pos ω n)]
  exact attMass_le_of_bot τ' hτ

/-- **The conditional mean at the other leaf**: `E[|S(q_n)| | τ' ∈ R] ≤ 2 + n/ω`. -/
theorem meanGiven_le_of_bot [NeZero ω] (τ' : (aut ω n).Node (ind ω))
    (hτ : ∀ g, g ≠ bot ω → tproj τ'.trace g = []) :
    (tree ω n).meanGiven ((aut ω n).nodesAt (ind ω) (Fin.last n)) τ' ≤ 2 + (n : ℝ) / ω := by
  rw [WTree.meanGiven, div_le_iff₀ ((tree ω n).coins_real_retained_pos τ')]
  exact setIntegral_count_le_of_bot τ' hτ

/-! ## 3. Markov's inequality at the other leaf -/

/-- **Markov at the other leaf.**  If the trace of `τ'` uses only letters of index `0` and
`M > 0`, then `Pr[τ' ∈ R, |S(q_n)| ≥ M] ≤ (2 + n/ω) / M · Pr[τ' ∈ R]`. -/
theorem markov_of_bot [NeZero ω] (τ' : (aut ω n).Node (ind ω))
    (hτ : ∀ g, g ≠ bot ω → tproj τ'.trace g = []) {M : ℝ} (hM : 0 < M) :
    (tree ω n).coins.real ({c | (tree ω n).Retained c τ'} ∩
        {c | M ≤ ((tree ω n).count ((aut ω n).nodesAt (ind ω) (Fin.last n)) c : ℝ)})
      ≤ (2 + (n : ℝ) / ω) / M * (tree ω n).coins.real {c | (tree ω n).Retained c τ'} := by
  have h1 := measure_mul_le_setIntegral (tree ω n) {c | (tree ω n).Retained c τ'}
    (fun c => ((tree ω n).count ((aut ω n).nodesAt (ind ω) (Fin.last n)) c : ℝ))
    (fun c => Nat.cast_nonneg _) M
  have h2 := setIntegral_count_le_of_bot τ' hτ
  rw [div_mul_eq_mul_div, le_div_iff₀ hM]
  exact h1.trans h2

/-- The same with the strict event `|S(q_n)| > M` (the truncation of the sampler). -/
theorem markov_of_bot_lt [NeZero ω] (τ' : (aut ω n).Node (ind ω))
    (hτ : ∀ g, g ≠ bot ω → tproj τ'.trace g = []) {M : ℝ} (hM : 0 < M) :
    (tree ω n).coins.real ({c | (tree ω n).Retained c τ'} ∩
        {c | M < ((tree ω n).count ((aut ω n).nodesAt (ind ω) (Fin.last n)) c : ℝ)})
      ≤ (2 + (n : ℝ) / ω) / M * (tree ω n).coins.real {c | (tree ω n).Retained c τ'} := by
  refine le_trans (measureReal_mono ?_) (markov_of_bot τ' hτ hM)
  intro c hc
  have hc2 : M < ((tree ω n).count ((aut ω n).nodesAt (ind ω) (Fin.last n)) c : ℝ) := hc.2
  exact ⟨hc.1, hc2.le⟩

/-! ## 4. The comparison -/

/-- The node at level `|v|` whose trace is the Bool-word `v` written with letters of the first
index. -/
def bnode [NeZero ω] (v : List Bool) (hv : v.length ≤ n) : (aut ω n).Node (ind ω) :=
  node ⟨v.length, Nat.lt_succ_of_le hv⟩ (Trace.mk (ind ω) (v.map (Prod.mk (bot ω)))) (by simp)

lemma bnode_state_val [NeZero ω] (v : List Bool) (hv : v.length ≤ n) :
    (bnode (ω := ω) v hv).state.val = v.length := rfl

lemma bnode_trace [NeZero ω] (v : List Bool) (hv : v.length ≤ n) :
    (bnode (ω := ω) v hv).trace = Trace.mk (ind ω) (v.map (Prod.mk (bot ω))) := rfl

/-- The trace of `bnode v` uses only letters of index `0`. -/
lemma tproj_bnode [NeZero ω] (v : List Bool) (hv : v.length ≤ n) (g : Fin ω) (hg : g ≠ bot ω) :
    tproj (bnode (ω := ω) v hv).trace g = [] := by
  have hgb : ¬ bot ω = g := fun h => hg h.symm
  rw [bnode_trace, tproj_mk, proj_map_mk]
  simp [hgb]

/-- A node at the last state is retained with probability `1 / C(q_n)`. -/
theorem coins_real_retained_last [NeZero ω] {x : (aut ω n).Node (ind ω)}
    (hx : x.state = Fin.last n) :
    (tree ω n).coins.real {c | (tree ω n).Retained c x} = 1 / (cnt ω n : ℝ) := by
  rw [(tree ω n).coins_retained, tree_w_root, tree_w, hx, Fin.val_last]

/-- **The remark after Corollary 7.3: the two tail probabilities behind the bias of a small
cap.**  On the instance of Proposition 7.1 with `n ≥ 1`, let `τ = pnode u` be the node at the last state whose trace is `u`
written with letters of the last index, and `τ' = bnode u'` the one whose trace is `u'` written
with letters of the first index.  For every cap `0 < M ≤ (ω-1)! / (4 (2ω-1)!) · n^ω`:

* given `τ ∈ R`, the terminal set has more than `M` elements with probability at least
  `c_ω² / 8`;
* given `τ' ∈ R`, it has more than `M` elements with probability at most `(2 + n/ω) / M`. -/
theorem cap_bias (ω n : ℕ) [NeZero ω] (hn : 1 ≤ n) (u u' : List Bool) (hu : u.length = n)
    (hu' : u'.length = n) (M : ℝ) (hM0 : 0 < M)
    (hM : M ≤ ((ω - 1).factorial : ℝ) / (4 * ((2 * ω - 1).factorial : ℝ)) * (n : ℝ) ^ ω) :
    cω ω ^ 2 / 8 * (tree ω n).coins.real {c | (tree ω n).Retained c (pnode u hu.le)}
        ≤ (tree ω n).coins.real ({c | (tree ω n).Retained c (pnode u hu.le)} ∩
            {c | M < ((tree ω n).count ((aut ω n).nodesAt (ind ω) (Fin.last n)) c : ℝ)})
      ∧ (tree ω n).coins.real ({c | (tree ω n).Retained c (bnode u' hu'.le)} ∩
            {c | M < ((tree ω n).count ((aut ω n).nodesAt (ind ω) (Fin.last n)) c : ℝ)})
        ≤ (2 + (n : ℝ) / ω) / M
            * (tree ω n).coins.real {c | (tree ω n).Retained c (bnode u' hu'.le)} :=
  ⟨cap_tight_M ω n hn u hu M hM, markov_of_bot_lt _ (tproj_bnode u' hu'.le) hM0⟩

/-- The comparison of `cap_bias` with conditional probabilities: `Pr[X > M | τ ∈ R] ≥ c_ω² / 8`
and `Pr[X > M | τ' ∈ R] ≤ (2 + n/ω) / M`. -/
theorem cap_bias_cond (ω n : ℕ) [NeZero ω] (hn : 1 ≤ n) (u u' : List Bool) (hu : u.length = n)
    (hu' : u'.length = n) (M : ℝ) (hM0 : 0 < M)
    (hM : M ≤ ((ω - 1).factorial : ℝ) / (4 * ((2 * ω - 1).factorial : ℝ)) * (n : ℝ) ^ ω) :
    cω ω ^ 2 / 8
        ≤ (tree ω n).coins.real ({c | (tree ω n).Retained c (pnode u hu.le)} ∩
            {c | M < ((tree ω n).count ((aut ω n).nodesAt (ind ω) (Fin.last n)) c : ℝ)})
          / (tree ω n).coins.real {c | (tree ω n).Retained c (pnode u hu.le)}
      ∧ (tree ω n).coins.real ({c | (tree ω n).Retained c (bnode u' hu'.le)} ∩
            {c | M < ((tree ω n).count ((aut ω n).nodesAt (ind ω) (Fin.last n)) c : ℝ)})
          / (tree ω n).coins.real {c | (tree ω n).Retained c (bnode u' hu'.le)}
        ≤ (2 + (n : ℝ) / ω) / M := by
  obtain ⟨h1, h2⟩ := cap_bias ω n hn u u' hu hu' M hM0 hM
  exact ⟨(le_div_iff₀ ((tree ω n).coins_real_retained_pos _)).2 h1,
    (div_le_iff₀ ((tree ω n).coins_real_retained_pos _)).2 h2⟩

end Remark

end Tight

end CountingToSampling

#print axioms CountingToSampling.Tight.Remark.tree_spread_exact
#print axioms CountingToSampling.Tight.Remark.tree_bound_eq
#print axioms CountingToSampling.Tight.Remark.Lam_le_of_spread
#print axioms CountingToSampling.Tight.Remark.cap_tight_exact
#print axioms CountingToSampling.Tight.Remark.setIntegral_count_le_of_bot
#print axioms CountingToSampling.Tight.Remark.meanGiven_le_of_bot
#print axioms CountingToSampling.Tight.Remark.markov_of_bot
#print axioms CountingToSampling.Tight.Remark.cap_bias
#print axioms CountingToSampling.Tight.Remark.cap_bias_cond
#print axioms CountingToSampling.Tight.Remark.coins_real_retained_last
