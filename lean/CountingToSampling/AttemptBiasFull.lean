import CountingToSampling.AttemptTightness

/-!
# The bias of the full attempt: terminal-size test and query cap

`AttemptTightness.lean` compares the return probabilities of two nodes of the tightness family
for the attempt that rejects on the terminal size only (`sizeSampleLaw`); for the full attempt
of the sampler it proves only the upper bound for `τ` (`Tight.alg_attempt_top_le`).  This file
proves the missing lower bound for `τ'` for the FULL attempt (both truncation tests: more than
`M` words in the terminal set, or more than `|T| · M` membership queries), and hence the
comparison "the sampler returns `τ` less often than `τ'`" for the real sampler, in the coin
model (`sampleLaw`, `okSet` of `Main.lean`) and for the procedure (`algAttemptLaw`, `algOk` of
`EndToEnd.lean`).

Setting: `Tight.tree ω n` is the canonical tree of `Tight.aut ω n` modulo `Tight.ind ω` with the
exact weights `hC ω n`; `τ = pnode u` is a node at the last state written with letters of the
last index, `τ' = Remark.bnode u'` one written with letters of the first index;
`E = E[X | τ ∈ R]` (`WTree.meanGiven`) with `X = |S(q_n)|`; `c_ω = Tight.cω ω`;
`h(q_n) = hC ω n (Fin.last n)`; `|T| = Fintype.card (aut ω n).Trans`.

## 1. The number of retained nodes at every state, given `τ' ∈ R`

* `Tight.desc_le_two_pow_at`, `Tight.desc_eq_zero_of_lt`: a node at level `j` whose component
  of index `0` is non-empty has at most `2^(i-j)` descendants at the state `q_i`, and none if
  `j > i`.
* `Tight.attMass_le_of_bot_at`, `Tight.setIntegral_count_le_of_bot_at`: if the trace of `τ'`
  uses only letters of index `0`, then for EVERY state `q_i`
  `E[|S(q_i)| ; τ' ∈ R] ≤ (2 + i/ω) · Pr[τ' ∈ R]`
  (`Remark.setIntegral_count_le_of_bot` is the case of the last state);
  `Tight.setIntegral_count_le_of_bot_unif`: hence `≤ (2 + n/ω) · Pr[τ' ∈ R]` for every state.

## 2. The query cap, given `τ' ∈ R`

* `Tight.setIntegral_queries_le_of_bot`:
  `E[queries ; τ' ∈ R] ≤ |T| · (2 + n/ω) · Pr[τ' ∈ R]`.
* `Tight.queries_abort_le_of_bot` (Markov): for `M ≥ 1`,
  `Pr[τ' ∈ R, queries > |T| · M] ≤ (2 + n/ω) / M · Pr[τ' ∈ R]`.

## 3. The abort probability of the full attempt, given `τ' ∈ R`

* `Tight.coins_abort_le_of_bot` (union bound with the terminal-size test):
  `Pr[τ' ∈ R, abort] ≤ 2 (2 + n/ω) / M · Pr[τ' ∈ R]`;
* `Tight.coinAbortProb_bot_le`, `Tight.algAbortProb_bot_le`: `a_{τ'} ≤ 2 (2 + n/ω) / M`, in
  the coin model and for the procedure (`M ≥ 1`).

## 4. The return probabilities of the full attempt

* `Tight.sample_top_le`: `Pr[return τ] ≤ (1 - c_ω²/8) / (M h(q_n))` for `M < E/2`, `n ≥ 1`, in
  the coin model (the procedure is `Tight.alg_attempt_top_le` of `AttemptTightness.lean`);
* `Tight.sample_bot_ge`, `Tight.alg_attempt_bot_ge`:
  `Pr[return τ'] ≥ (1 - 2 (2 + n/ω)/M) / (M h(q_n))` for every cap `M`.

## 5. The comparison for the full attempt

For `M < E/2` and `n ≥ 1`, in the coin model (`sample_…`) and for the procedure
(`alg_attempt_…`):

* `Tight.sample_compare`, `Tight.alg_attempt_compare`:
  `Pr[return τ] · (1 - 2 (2 + n/ω)/M) ≤ (1 - c_ω²/8) · Pr[return τ']`;
* `Tight.sample_top_lt_bot`, `Tight.alg_attempt_top_lt_bot`: if `M ≥ 1` and
  `2 (2 + n/ω)/M < c_ω²/8`, then `Pr[return τ] < Pr[return τ']`;
* `Tight.sample_top_le_factor`, `Tight.alg_attempt_top_le_factor`: if
  `2 (2 + n/ω)/M ≤ c_ω²/16`, then `Pr[return τ] ≤ κ_ω · Pr[return τ']` with
  `κ_ω = Tight.biasFactor ω = (1 - c_ω²/8) / (1 - c_ω²/16) < 1`.

## 6. The regime is not empty

* `Tight.exists_cap_in_regime_full`: for `ω ≥ 2` and `n > 41 / c_ω³` there is a cap `M ≥ 1`
  with `M < E/2` and `2 (2 + n/ω)/M ≤ c_ω²/16`;
* `Tight.rejection_biased`: for such `ω`, `n` there is a cap `M ≥ 1`, `M < E/2`, for which one
  attempt with both truncation tests returns `τ` less often than `τ'` by the factor `κ_ω < 1`,
  in the coin model and for the procedure (the same cap for both).

## 7. Complements

* `Tight.transEquiv`, `Tight.card_trans`: `|T| = 2ωn`;
* `Tight.queries_eq_sum_sources`: `queries = 2ω · ∑_{i<n} |S(q_i)|`.

## Deviations from the wording of the paper, and hypotheses

* Indices are `0, …, ω-1`: "index `ω`" is `top ω` and "index `1`" is `Remark.bot ω`.  As
  targets of the sampler the two nodes are `Tight.ptgt u hu` and `Tight.btgt u' hu'`
  (`u`, `u'` Bool-words of length `n`); `LNFA.canWordOf` turns them into outputs of the
  procedure.  The weights are the exact ones, `Tight.exactW ω n`, and the tape has length `n`.
  `ω ≥ 1` is the instance `[NeZero ω]`.
* In Sections 1–3 the hypothesis on `τ'` is `∀ g, g ≠ Remark.bot ω → tproj τ'.trace g = []`
  (all components of its trace other than index `0` are empty); `τ'` need not be at the last
  state.  The terminal-size test is the one of the last state `Fin.last n`.
* The constants are those of the proof sketch: `(2 + n/ω)/M` for each of the two tests and
  `2 (2 + n/ω)/M` for their union.  Per state the proof gives the sharper `2 + i/ω`; for the
  queries the uniform bound `2 + n/ω` is used for every source, although the sources are only
  `q_0, …, q_{n-1}`, so the constant of the query cap is not optimized.
* `LNFA.queries` is by definition the sum, over the transitions, of the number of retained nodes
  at the source.  The bound `E[queries ; τ' ∈ R] ≤ |T| · (2 + n/ω) · Pr[τ' ∈ R]` is proved from
  this definition, one term per transition; the identities `|T| = 2ωn` and
  `queries = 2ω ∑_{i<n} |S(q_i)|` are proved in Section 7 but not used.  For `n = 0` there is
  no transition and the query cap never rejects.
* `M ≥ 1` (`0 < M`) is a hypothesis of the abort bounds of Sections 2–3 and of the strict
  comparison.  The bounds `sample_bot_ge`, `alg_attempt_bot_ge` and the product and
  constant-factor comparisons are stated for every `M : ℕ` (for `M = 0` every return
  probability is `0` and `x / 0 = 0` in Lean).
* `n ≥ 1` and `M < E/2` are used only for the upper bound for `τ` (the constant `c_ω`, as in
  `AttemptTightness.lean`); the lower bound for `τ'` needs neither.
* The regime: the cap is `M = ⌈32 (2 + n/ω) / c_ω²⌉` (twice the one of
  `Tight.exists_cap_in_regime`), `ω ≥ 2` as there, and the threshold is the same
  `n > 41 / c_ω³`: the proof needs `81 < 2 c_ω³ n`, which follows from `41 < c_ω³ n`.
* The statements for the procedure follow from `LNFA.alg_attempt_eq` and
  `LNFA.algAbortProb_canWordOf` (the conditional abort probability of the procedure, with the
  query count `genQueries` of the run, is the one of the coin model).

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable section

namespace CountingToSampling

namespace Tight

variable {ω n : ℕ}

/-! ## 1. The number of retained nodes at every state, given `τ' ∈ R` -/

/-- A node whose level is larger than the level of the state `q` has no descendant at `q`. -/
lemma desc_eq_zero_of_lt [NeZero ω] (q : Fin (n + 1)) (a : (aut ω n).Node (ind ω))
    (h : q.val < a.state.val) :
    (tree ω n).desc ((aut ω n).nodesAt (ind ω) q) a = 0 := by
  classical
  rw [WTree.desc, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx hax
  have h1 := (tree ω n).anc_depth_le hax
  rw [tree_depth, tree_depth, LNFA.mem_nodesAt.1 hx] at h1
  omega

/-- **Descendants below the first index, at any state.**  A node `a` at level `j` whose
component of index `0` is non-empty has at most `2^(i-j)` descendants at the state `q_i`: they
are determined by the Bool-word appended to that component. -/
theorem desc_le_two_pow_at [NeZero ω] (q : Fin (n + 1)) (a : (aut ω n).Node (ind ω))
    (ha : tproj a.trace (Remark.bot ω) ≠ []) :
    (tree ω n).desc ((aut ω n).nodesAt (ind ω) q) a ≤ 2 ^ (q.val - a.state.val) := by
  classical
  rw [← card_wordsLen (q.val - a.state.val), WTree.desc]
  refine Finset.card_le_card_of_injOn
    (fun x => (tproj x.trace (Remark.bot ω)).drop (tproj a.trace (Remark.bot ω)).length) ?_ ?_
  · intro x hx
    obtain ⟨hxS, hax⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
    refine Finset.mem_coe.2 (mem_wordsLen.2 ?_)
    rw [List.length_drop]
    have hxl : x.trace.length = q.val := by
      rw [← state_val_eq, LNFA.mem_nodesAt.1 hxS]
    have hsx := Finset.add_sum_erase Finset.univ (fun g => (tproj x.trace g).length)
      (Finset.mem_univ (Remark.bot ω))
    have hsa := Finset.add_sum_erase Finset.univ (fun g => (tproj a.trace g).length)
      (Finset.mem_univ (Remark.bot ω))
    beta_reduce at hsx hsa
    rw [sum_length_tproj] at hsx hsa
    have hrest : ∑ g ∈ Finset.univ.erase (Remark.bot ω), (tproj x.trace g).length
        = ∑ g ∈ Finset.univ.erase (Remark.bot ω), (tproj a.trace g).length :=
      Finset.sum_congr rfl fun g hg => by
        rw [Remark.tproj_eq_of_anc ha hax (Finset.ne_of_mem_erase hg)]
    have hal := state_val_eq a
    omega
  · intro x hx x' hx' h
    obtain ⟨hxS, hax⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
    obtain ⟨hxS', hax'⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hx')
    have h' : (tproj x.trace (Remark.bot ω)).drop (tproj a.trace (Remark.bot ω)).length
        = (tproj x'.trace (Remark.bot ω)).drop (tproj a.trace (Remark.bot ω)).length := h
    have e := List.prefix_iff_eq_append.1 (Remark.tproj_prefix_of_anc hax (Remark.bot ω))
    have e' := List.prefix_iff_eq_append.1 (Remark.tproj_prefix_of_anc hax' (Remark.bot ω))
    refine LNFA.Node.ext ((LNFA.mem_nodesAt.1 hxS).trans (LNFA.mem_nodesAt.1 hxS').symm)
      (tproj_injective ?_)
    funext g
    by_cases hg : g = Remark.bot ω
    · rw [hg, ← e, ← e', h']
    · rw [Remark.tproj_eq_of_anc ha hax hg, Remark.tproj_eq_of_anc ha hax' hg]

/-- The bound for the term of a node of level `j` in the summation by parts for the state
`q_i`: `C(j+ω-1, ω-1) / C(i+ω-1, ω-1) · C(q_i)` if `j ≤ i`, and `0` otherwise. -/
def botTerm (ω i j : ℕ) : ℝ :=
  if j ≤ i then
    ((j + ω - 1).choose (ω - 1) : ℝ) / ((i + ω - 1).choose (ω - 1) : ℝ) * (cnt ω i : ℝ)
  else 0

lemma botTerm_nonneg (ω i j : ℕ) : 0 ≤ botTerm ω i j := by
  unfold botTerm
  split_ifs
  · positivity
  · exact le_rfl

/-- `∑_{j ≤ n} botTerm ω i j = (1 + i/ω) · C(q_i)` for `i ≤ n` (hockey stick). -/
lemma sum_botTerm (ω : ℕ) (hω : 0 < ω) {i n : ℕ} (hi : i ≤ n) :
    ∑ j ∈ Finset.range (n + 1), botTerm ω i j = (1 + (i : ℝ) / ω) * (cnt ω i : ℝ) := by
  unfold botTerm
  rw [← Finset.sum_filter]
  have hf : (Finset.range (n + 1)).filter (fun j => j ≤ i) = Finset.range (i + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hf, ← Finset.sum_mul, ← Finset.sum_div, Remark.hockey_ratio ω i hω]

/-- `w(a) · D_i(a) ≤ botTerm ω i j` for a node `a` at level `j` whose component of index `0` is
non-empty, where `D_i(a)` is the number of descendants of `a` at the state `q_i`. -/
theorem w_mul_desc_le_botTerm [NeZero ω] (q : Fin (n + 1)) (a : (aut ω n).Node (ind ω))
    (ha : tproj a.trace (Remark.bot ω) ≠ []) :
    (tree ω n).w a * ((tree ω n).desc ((aut ω n).nodesAt (ind ω) q) a : ℝ)
      ≤ botTerm ω q.val a.state.val := by
  unfold botTerm
  split_ifs with hj
  · have hd : ((tree ω n).desc ((aut ω n).nodesAt (ind ω) q) a : ℝ)
        ≤ (2 : ℝ) ^ (q.val - a.state.val) := by
      exact_mod_cast desc_le_two_pow_at q a ha
    have hc := Remark.choose_cast_pos ω q.val
    have hpow : (2 : ℝ) ^ a.state.val * 2 ^ (q.val - a.state.val) = 2 ^ q.val := by
      rw [← pow_add, Nat.add_sub_cancel' hj]
    rw [tree_w]
    refine (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)).trans (le_of_eq ?_)
    rw [Remark.cnt_cast, Remark.cnt_cast, ← hpow]
    field_simp
  · rw [desc_eq_zero_of_lt q a (not_le.1 hj), Nat.cast_zero, mul_zero]

/-- The term of a node `y` of the path of `τ'` in the summation by parts for the state `q`. -/
lemma path_term_le_botTerm [NeZero ω] (q : Fin (n + 1)) {τ' : (aut ω n).Node (ind ω)}
    (hτ : ∀ g, g ≠ Remark.bot ω → tproj τ'.trace g = []) {y : (aut ω n).Node (ind ω)}
    (hy : (tree ω n).Anc y τ') :
    ((tree ω n).w y - (tree ω n).w ((tree ω n).par y))
        * ((tree ω n).desc ((aut ω n).nodesAt (ind ω) q) y : ℝ)
      ≤ botTerm ω q.val y.state.val := by
  by_cases hroot : y = (aut ω n).root (ind ω)
  · have h0 : (tree ω n).par y = y := by
      rw [hroot]
      exact (tree ω n).par_root
    rw [h0, sub_self, zero_mul]
    exact botTerm_nonneg _ _ _
  · have hne := Remark.bot_ne_nil_of_anc hτ hy hroot
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
      (w_mul_desc_le_botTerm q y hne)
    have := (tree ω n).w_pos ((tree ω n).par y)
    linarith

/-- The attachment mass, for the nodes of the state `q_i`, of the path of a node whose trace
uses only letters of index `0`: at most `(2 + i/ω) · C(q_i)`. -/
theorem attMass_le_of_bot_at [NeZero ω] (q : Fin (n + 1)) (τ' : (aut ω n).Node (ind ω))
    (hτ : ∀ g, g ≠ Remark.bot ω → tproj τ'.trace g = []) :
    (tree ω n).attMass ((aut ω n).nodesAt (ind ω) q) ((tree ω n).path τ')
      ≤ (2 + (q.val : ℝ) / ω) * (cnt ω q.val : ℝ) := by
  rw [(tree ω n).attMass_path_eq_sum, LNFA.card_nodesAt, C_eq, tree_w_root, mul_one]
  have h1 : ∑ y ∈ (tree ω n).path τ',
        ((tree ω n).w y - (tree ω n).w ((tree ω n).par y))
          * ((tree ω n).desc ((aut ω n).nodesAt (ind ω) q) y : ℝ)
      ≤ ∑ y ∈ (tree ω n).path τ', botTerm ω q.val ((tree ω n).depth y) :=
    Finset.sum_le_sum fun y hy => path_term_le_botTerm q hτ ((tree ω n).mem_path.1 hy)
  have h2 := Remark.sum_path_depth_le (tree ω n) τ' n (tree_depth_le τ')
    (botTerm ω q.val) (botTerm_nonneg ω q.val)
  have h3 := sum_botTerm ω (NeZero.pos ω) (Nat.lt_succ_iff.1 q.isLt)
  linarith

/-- **The count at every state, integral form.**  If the trace of `τ'` uses only letters of
index `0`, then for every state `q_i`: `E[|S(q_i)| ; τ' ∈ R] ≤ (2 + i/ω) · Pr[τ' ∈ R]`. -/
theorem setIntegral_count_le_of_bot_at [NeZero ω] (q : Fin (n + 1))
    (τ' : (aut ω n).Node (ind ω)) (hτ : ∀ g, g ≠ Remark.bot ω → tproj τ'.trace g = []) :
    ∫ c in {c | (tree ω n).Retained c τ'},
        ((tree ω n).count ((aut ω n).nodesAt (ind ω) q) c : ℝ) ∂(tree ω n).coins
      ≤ (2 + (q.val : ℝ) / ω) * (tree ω n).coins.real {c | (tree ω n).Retained c τ'} := by
  have hw : ∀ x ∈ (aut ω n).nodesAt (ind ω) q, (tree ω n).w x = (cnt ω q.val : ℝ) := by
    intro x hx
    rw [tree_w, LNFA.mem_nodesAt.1 hx]
  rw [(tree ω n).setIntegral_count_retained hw τ', mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
  rw [div_le_iff₀ (Remark.cnt_cast_pos ω q.val)]
  exact attMass_le_of_bot_at q τ' hτ

/-- The same with the bound `2 + n/ω`, uniform in the state. -/
theorem setIntegral_count_le_of_bot_unif [NeZero ω] (q : Fin (n + 1))
    (τ' : (aut ω n).Node (ind ω)) (hτ : ∀ g, g ≠ Remark.bot ω → tproj τ'.trace g = []) :
    ∫ c in {c | (tree ω n).Retained c τ'},
        ((tree ω n).count ((aut ω n).nodesAt (ind ω) q) c : ℝ) ∂(tree ω n).coins
      ≤ (2 + (n : ℝ) / ω) * (tree ω n).coins.real {c | (tree ω n).Retained c τ'} := by
  refine (setIntegral_count_le_of_bot_at q τ' hτ).trans
    (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
  have hq : (q.val : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 q.isLt
  have := div_le_div_of_nonneg_right hq (Nat.cast_nonneg ω)
  linarith

/-! ## 2. The number of queries, given `τ' ∈ R` -/

/-- The number of queries of the coin model on `aut ω n`, written with `tree ω n`: the sum, over
the transitions, of the number of retained nodes at the source. -/
lemma queries_eq [NeZero ω] (c : (aut ω n).Node (ind ω) → Bool) :
    (aut ω n).queries (ind ω) (hC ω n) (hC_pos ω n) (fun h => hC_mono h) c
      = ∑ j : (aut ω n).Trans, ((tree ω n).count ((aut ω n).nodesAt (ind ω) j.1.1) c : ℝ) :=
  rfl

/-- **The expected number of queries at the other leaf.**  If the trace of `τ'` uses only
letters of index `0`, then `E[queries ; τ' ∈ R] ≤ |T| · (2 + n/ω) · Pr[τ' ∈ R]`. -/
theorem setIntegral_queries_le_of_bot [NeZero ω] (τ' : (aut ω n).Node (ind ω))
    (hτ : ∀ g, g ≠ Remark.bot ω → tproj τ'.trace g = []) :
    ∫ c in {c | (tree ω n).Retained c τ'},
        (aut ω n).queries (ind ω) (hC ω n) (hC_pos ω n) (fun h => hC_mono h) c ∂(tree ω n).coins
      ≤ (Fintype.card (aut ω n).Trans : ℝ) * (2 + (n : ℝ) / ω)
          * (tree ω n).coins.real {c | (tree ω n).Retained c τ'} := by
  have hsum : ∫ c in {c | (tree ω n).Retained c τ'},
        (aut ω n).queries (ind ω) (hC ω n) (hC_pos ω n) (fun h => hC_mono h) c ∂(tree ω n).coins
      = ∑ j : (aut ω n).Trans, ∫ c in {c | (tree ω n).Retained c τ'},
          ((tree ω n).count ((aut ω n).nodesAt (ind ω) j.1.1) c : ℝ) ∂(tree ω n).coins :=
    integral_finsetSum Finset.univ fun j _ => Integrable.of_finite
  rw [hsum]
  calc ∑ j : (aut ω n).Trans, ∫ c in {c | (tree ω n).Retained c τ'},
          ((tree ω n).count ((aut ω n).nodesAt (ind ω) j.1.1) c : ℝ) ∂(tree ω n).coins
      ≤ ∑ _j : (aut ω n).Trans,
          (2 + (n : ℝ) / ω) * (tree ω n).coins.real {c | (tree ω n).Retained c τ'} :=
        Finset.sum_le_sum fun j _ => setIntegral_count_le_of_bot_unif j.1.1 τ' hτ
    _ = (Fintype.card (aut ω n).Trans : ℝ) * (2 + (n : ℝ) / ω)
          * (tree ω n).coins.real {c | (tree ω n).Retained c τ'} := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- **The query cap at the other leaf.**  If the trace of `τ'` uses only letters of index `0`
and `M ≥ 1`, then `Pr[τ' ∈ R, queries > |T| · M] ≤ (2 + n/ω) / M · Pr[τ' ∈ R]` (Markov's
inequality for the number of queries on the event `τ' ∈ R`). -/
theorem queries_abort_le_of_bot [NeZero ω] (τ' : (aut ω n).Node (ind ω))
    (hτ : ∀ g, g ≠ Remark.bot ω → tproj τ'.trace g = []) {M : ℕ} (hM0 : 0 < M) :
    (tree ω n).coins.real ({c | (tree ω n).Retained c τ'} ∩
        {c | (Fintype.card (aut ω n).Trans : ℝ) * M
          < (aut ω n).queries (ind ω) (hC ω n) (hC_pos ω n) (fun h => hC_mono h) c})
      ≤ (2 + (n : ℝ) / ω) / M * (tree ω n).coins.real {c | (tree ω n).Retained c τ'} := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM0
  have hK : (0 : ℝ) ≤ 2 + (n : ℝ) / ω := by positivity
  rcases Nat.eq_zero_or_pos (Fintype.card (aut ω n).Trans) with hT | hT
  · -- no transition, no query
    have hE : IsEmpty (aut ω n).Trans := Fintype.card_eq_zero_iff.1 hT
    have hempty : {c | (tree ω n).Retained c τ'} ∩
        {c | (Fintype.card (aut ω n).Trans : ℝ) * M
          < (aut ω n).queries (ind ω) (hC ω n) (hC_pos ω n) (fun h => hC_mono h) c} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun c hc => ?_
      have hlt : (Fintype.card (aut ω n).Trans : ℝ) * M
          < (aut ω n).queries (ind ω) (hC ω n) (hC_pos ω n) (fun h => hC_mono h) c := hc.2
      rw [queries_eq, Finset.univ_eq_empty, Finset.sum_empty, hT, Nat.cast_zero, zero_mul]
        at hlt
      exact lt_irrefl _ hlt
    rw [hempty, measureReal_empty]
    exact mul_nonneg (div_nonneg hK hMpos.le) measureReal_nonneg
  · have hTpos : (0 : ℝ) < (Fintype.card (aut ω n).Trans : ℝ) := by exact_mod_cast hT
    have h1 := Remark.measure_mul_le_setIntegral (tree ω n) {c | (tree ω n).Retained c τ'}
      (fun c => (aut ω n).queries (ind ω) (hC ω n) (hC_pos ω n) (fun h => hC_mono h) c)
      (fun c => Finset.sum_nonneg fun j _ => Nat.cast_nonneg _)
      ((Fintype.card (aut ω n).Trans : ℝ) * M)
    have h2 := setIntegral_queries_le_of_bot τ' hτ
    have h3 : (tree ω n).coins.real ({c | (tree ω n).Retained c τ'} ∩
          {c | (Fintype.card (aut ω n).Trans : ℝ) * M
            < (aut ω n).queries (ind ω) (hC ω n) (hC_pos ω n) (fun h => hC_mono h) c})
        ≤ (tree ω n).coins.real ({c | (tree ω n).Retained c τ'} ∩
          {c | (Fintype.card (aut ω n).Trans : ℝ) * M
            ≤ (aut ω n).queries (ind ω) (hC ω n) (hC_pos ω n) (fun h => hC_mono h) c}) := by
      refine measureReal_mono fun c hc => ⟨hc.1, ?_⟩
      have hlt : (Fintype.card (aut ω n).Trans : ℝ) * M
          < (aut ω n).queries (ind ω) (hC ω n) (hC_pos ω n) (fun h => hC_mono h) c := hc.2
      exact hlt.le
    rw [div_mul_eq_mul_div, le_div_iff₀ hMpos]
    refine le_of_mul_le_mul_left ?_ hTpos
    calc (Fintype.card (aut ω n).Trans : ℝ)
          * ((tree ω n).coins.real ({c | (tree ω n).Retained c τ'} ∩
            {c | (Fintype.card (aut ω n).Trans : ℝ) * M
              < (aut ω n).queries (ind ω) (hC ω n) (hC_pos ω n) (fun h => hC_mono h) c}) * M)
        ≤ (Fintype.card (aut ω n).Trans : ℝ)
          * ((tree ω n).coins.real ({c | (tree ω n).Retained c τ'} ∩
            {c | (Fintype.card (aut ω n).Trans : ℝ) * M
              ≤ (aut ω n).queries (ind ω) (hC ω n) (hC_pos ω n) (fun h => hC_mono h) c}) * M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hMpos.le) hTpos.le
      _ = (tree ω n).coins.real ({c | (tree ω n).Retained c τ'} ∩
            {c | (Fintype.card (aut ω n).Trans : ℝ) * M
              ≤ (aut ω n).queries (ind ω) (hC ω n) (hC_pos ω n) (fun h => hC_mono h) c})
          * ((Fintype.card (aut ω n).Trans : ℝ) * M) := by ring
      _ ≤ (Fintype.card (aut ω n).Trans : ℝ) * (2 + (n : ℝ) / ω)
          * (tree ω n).coins.real {c | (tree ω n).Retained c τ'} := h1.trans h2
      _ = (Fintype.card (aut ω n).Trans : ℝ)
          * ((2 + (n : ℝ) / ω) * (tree ω n).coins.real {c | (tree ω n).Retained c τ'}) := by
          ring

/-! ## 3. The abort probability of the full attempt, given `τ' ∈ R` -/

/-- **Both tests at the other leaf.**  If the trace of `τ'` uses only letters of index `0` and
`M ≥ 1`, the abort event of the sampler (the complement of `okSet … M`: more than `M` retained
nodes at the last state, or more than `|T| · M` queries) has probability at most
`2 (2 + n/ω) / M · Pr[τ' ∈ R]` on the event `τ' ∈ R`. -/
theorem coins_abort_le_of_bot [NeZero ω] (τ' : (aut ω n).Node (ind ω))
    (hτ : ∀ g, g ≠ Remark.bot ω → tproj τ'.trace g = []) {M : ℕ} (hM0 : 0 < M) :
    (tree ω n).coins.real ({c | (tree ω n).Retained c τ'} \
        (aut ω n).okSet (ind ω) (hC ω n) (hC_pos ω n) (fun h => hC_mono h) (Fin.last n) M)
      ≤ 2 * (2 + (n : ℝ) / ω) / M
          * (tree ω n).coins.real {c | (tree ω n).Retained c τ'} := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM0
  have hsub : {c | (tree ω n).Retained c τ'} \
        (aut ω n).okSet (ind ω) (hC ω n) (hC_pos ω n) (fun h => hC_mono h) (Fin.last n) M
      ⊆ ({c | (tree ω n).Retained c τ'} ∩
          {c | (M : ℝ) < ((tree ω n).count ((aut ω n).nodesAt (ind ω) (Fin.last n)) c : ℝ)}) ∪
        ({c | (tree ω n).Retained c τ'} ∩
          {c | (Fintype.card (aut ω n).Trans : ℝ) * M
            < (aut ω n).queries (ind ω) (hC ω n) (hC_pos ω n) (fun h => hC_mono h) c}) := by
    rintro c ⟨hc, hnok⟩
    by_cases hcnt : (tree ω n).count ((aut ω n).nodesAt (ind ω) (Fin.last n)) c ≤ M
    · exact Or.inr ⟨hc, not_le.1 fun hq => hnok ⟨hcnt, hq⟩⟩
    · exact Or.inl ⟨hc, by exact_mod_cast not_le.1 hcnt⟩
  calc (tree ω n).coins.real ({c | (tree ω n).Retained c τ'} \
          (aut ω n).okSet (ind ω) (hC ω n) (hC_pos ω n) (fun h => hC_mono h) (Fin.last n) M)
      ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ (2 + (n : ℝ) / ω) / M * (tree ω n).coins.real {c | (tree ω n).Retained c τ'}
          + (2 + (n : ℝ) / ω) / M * (tree ω n).coins.real {c | (tree ω n).Retained c τ'} :=
        add_le_add (Remark.markov_of_bot_lt τ' hτ hMpos) (queries_abort_le_of_bot τ' hτ hM0)
    _ = 2 * (2 + (n : ℝ) / ω) / M
          * (tree ω n).coins.real {c | (tree ω n).Retained c τ'} := by ring

/-- **The conditional abort probability at the other leaf, coin model**: for every cap
`M ≥ 1`, `Pr[abort | τ' ∈ R] ≤ 2 (2 + n/ω) / M`. -/
theorem coinAbortProb_bot_le (ω n : ℕ) [NeZero ω] (u' : List Bool) (hu' : u'.length = n)
    {M : ℕ} (hM0 : 0 < M) :
    (aut ω n).coinAbortProb (ind ω) (hC ω n) (hC_pos ω n) (fun h => hC_mono h) (Fin.last n)
        M (btgt u' hu') ≤ 2 * (2 + (n : ℝ) / ω) / M := by
  have hset : {c | btgt u' hu' ∈ (aut ω n).termSet (ind ω) (hC ω n) (hC_pos ω n)
        (fun h => hC_mono h) (Fin.last n) c}
      = {c | (tree ω n).Retained c (Remark.bnode u' hu'.le)} := by
    ext c
    exact LNFA.mem_termSet
  rw [LNFA.coinAbortProb, hset]
  exact (div_le_iff₀ ((tree ω n).coins_real_retained_pos _)).2
    (coins_abort_le_of_bot _ (Remark.tproj_bnode u' hu'.le) hM0)

/-- **The conditional abort probability at the other leaf, procedure**: for the generation
procedure with the exact weights of `aut ω n` and every cap `M ≥ 1`, given that the canonical
word of `τ'` is in the sample set `S(q_n)`, one of the two truncation tests of `Attempt` rejects
with probability `a_{τ'} ≤ 2 (2 + n/ω) / M`. -/
theorem algAbortProb_bot_le (ω n : ℕ) [NeZero ω] (u' : List Bool) (hu' : u'.length = n)
    {M : ℕ} (hM0 : 0 < M) :
    LNFA.algAbortProb (ind ω) n (exactW ω n) (Fin.last n) M (LNFA.canWordOf (btgt u' hu'))
      ≤ 2 * (2 + (n : ℝ) / ω) / M := by
  rw [LNFA.algAbortProb_canWordOf (level_le_n ω n)]
  exact coinAbortProb_bot_le ω n u' hu' hM0

/-! ## 4. The return probabilities of the full attempt -/

/-- **Return probability of `τ`, coin model, full attempt**: for `M < E / 2` and `n ≥ 1`,
`Pr[return τ] ≤ (1 - c_ω²/8) / (M · h(q_n))`. -/
theorem sample_top_le (ω n : ℕ) [NeZero ω] (hn : 1 ≤ n) (u : List Bool) (hu : u.length = n)
    (M : ℕ)
    (hM : (M : ℝ)
      < (tree ω n).meanGiven ((aut ω n).nodesAt (ind ω) (Fin.last n)) (pnode u hu.le) / 2) :
    ((aut ω n).sampleLaw (ind ω) (hC ω n) (hC_pos ω n) (fun h => hC_mono h) (Fin.last n)
        M).real {some (ptgt u hu)}
      ≤ (1 - cω ω ^ 2 / 8) / (M * hC ω n (Fin.last n)) := by
  rw [LNFA.sample_attempt_eq (hC_init ω n)]
  exact div_le_div_of_nonneg_right
    (by linarith [coinAbortProb_ge_of_cap_lt ω n hn u hu M hM])
    (mul_nonneg (Nat.cast_nonneg M) (hC_pos ω n _).le)

/-- **Return probability of `τ'`, coin model, full attempt**: for every cap `M`,
`Pr[return τ'] ≥ (1 - 2 (2 + n/ω)/M) / (M · h(q_n))`. -/
theorem sample_bot_ge (ω n : ℕ) [NeZero ω] (u' : List Bool) (hu' : u'.length = n) (M : ℕ) :
    (1 - 2 * (2 + (n : ℝ) / ω) / M) / (M * hC ω n (Fin.last n))
      ≤ ((aut ω n).sampleLaw (ind ω) (hC ω n) (hC_pos ω n) (fun h => hC_mono h) (Fin.last n)
          M).real {some (btgt u' hu')} := by
  rcases Nat.eq_zero_or_pos M with rfl | hM0
  · simp only [Nat.cast_zero, zero_mul, div_zero]
    exact measureReal_nonneg
  · rw [LNFA.sample_attempt_eq (hC_init ω n)]
    exact div_le_div_of_nonneg_right
      (by linarith [coinAbortProb_bot_le ω n u' hu' hM0])
      (mul_nonneg (Nat.cast_nonneg M) (hC_pos ω n _).le)

/-- **Return probability of `τ'`, procedure, full attempt**: for every cap `M`, the sampler
with the exact weights returns the canonical word of `τ'` with probability at least
`(1 - 2 (2 + n/ω)/M) / (M · h(q_n))`. -/
theorem alg_attempt_bot_ge (ω n : ℕ) [NeZero ω] (u' : List Bool) (hu' : u'.length = n)
    (M : ℕ) :
    (1 - 2 * (2 + (n : ℝ) / ω) / M) / (M * hC ω n (Fin.last n))
      ≤ (LNFA.algAttemptLaw (ind ω) n (exactW ω n) (Fin.last n) M).real
          {some (LNFA.canWordOf (btgt u' hu'))} := by
  rcases Nat.eq_zero_or_pos M with rfl | hM0
  · simp only [Nat.cast_zero, zero_mul, div_zero]
    exact measureReal_nonneg
  · rw [LNFA.alg_attempt_eq (level_le_n ω n)]
    exact div_le_div_of_nonneg_right
      (by linarith [algAbortProb_bot_le ω n u' hu' hM0])
      (mul_nonneg (Nat.cast_nonneg M) (hC_pos ω n _).le)

/-! ## 5. The comparison for the full attempt -/

/-- Product form of a comparison: `p ≤ a / D` and `b / D ≤ p'` give `p · b ≤ a · p'`. -/
private lemma compare_of_bounds {p p' a b D : ℝ} (hp : 0 ≤ p) (hp' : 0 ≤ p') (ha : 0 ≤ a)
    (h1 : p ≤ a / D) (h2 : b / D ≤ p') : p * b ≤ a * p' := by
  rcases le_or_gt b 0 with hb | hb
  · exact (mul_nonpos_of_nonneg_of_nonpos hp hb).trans (mul_nonneg ha hp')
  · calc p * b ≤ a / D * b := mul_le_mul_of_nonneg_right h1 hb.le
      _ = a * (b / D) := by ring
      _ ≤ a * p' := mul_le_mul_of_nonneg_left h2 ha

/-- Strict form: `p ≤ a / D`, `b / D ≤ p'`, `a < b` and `0 < D` give `p < p'`. -/
private lemma lt_of_bounds {p p' a b D : ℝ} (hD : 0 < D) (hab : a < b) (h1 : p ≤ a / D)
    (h2 : b / D ≤ p') : p < p' :=
  h1.trans_lt ((div_lt_div_of_pos_right hab hD).trans_le h2)

/-- Constant factor: `p (1 - x) ≤ (1 - c/8) p'` and `x ≤ c/16 ≤ 1/16` give
`p ≤ (1 - c/8) / (1 - c/16) · p'`. -/
private lemma factor_of_compare {p p' c x : ℝ} (hp : 0 ≤ p) (hc : c ≤ 1) (hx : x ≤ c / 16)
    (hcmp : p * (1 - x) ≤ (1 - c / 8) * p') : p ≤ (1 - c / 8) / (1 - c / 16) * p' := by
  have hb0 : 0 < 1 - c / 16 := by linarith
  have h1 : p * (1 - c / 16) ≤ p * (1 - x) := mul_le_mul_of_nonneg_left (by linarith) hp
  rw [div_mul_eq_mul_div, le_div_iff₀ hb0]
  exact h1.trans hcmp

/-- **The comparison for the full attempt, coin model, product form.**  With both truncation
tests and a cap `M < E / 2` (`n ≥ 1`):
`Pr[return τ] · (1 - 2 (2 + n/ω)/M) ≤ (1 - c_ω²/8) · Pr[return τ']`. -/
theorem sample_compare (ω n : ℕ) [NeZero ω] (hn : 1 ≤ n) (u u' : List Bool)
    (hu : u.length = n) (hu' : u'.length = n) (M : ℕ)
    (hM : (M : ℝ)
      < (tree ω n).meanGiven ((aut ω n).nodesAt (ind ω) (Fin.last n)) (pnode u hu.le) / 2) :
    ((aut ω n).sampleLaw (ind ω) (hC ω n) (hC_pos ω n) (fun h => hC_mono h) (Fin.last n)
          M).real {some (ptgt u hu)} * (1 - 2 * (2 + (n : ℝ) / ω) / M)
      ≤ (1 - cω ω ^ 2 / 8)
        * ((aut ω n).sampleLaw (ind ω) (hC ω n) (hC_pos ω n) (fun h => hC_mono h) (Fin.last n)
            M).real {some (btgt u' hu')} := by
  have ha : 0 ≤ 1 - cω ω ^ 2 / 8 := by linarith [cω_sq_le_one ω]
  exact compare_of_bounds measureReal_nonneg measureReal_nonneg ha
    (sample_top_le ω n hn u hu M hM) (sample_bot_ge ω n u' hu' M)

/-- **The comparison for the full attempt, procedure, product form.**  For the sampler with
the exact weights of `aut ω n`, both truncation tests and a cap `M < E / 2` (`n ≥ 1`):
`Pr[Attempt returns τ] · (1 - 2 (2 + n/ω)/M) ≤ (1 - c_ω²/8) · Pr[Attempt returns τ']`. -/
theorem alg_attempt_compare (ω n : ℕ) [NeZero ω] (hn : 1 ≤ n) (u u' : List Bool)
    (hu : u.length = n) (hu' : u'.length = n) (M : ℕ)
    (hM : (M : ℝ)
      < (tree ω n).meanGiven ((aut ω n).nodesAt (ind ω) (Fin.last n)) (pnode u hu.le) / 2) :
    (LNFA.algAttemptLaw (ind ω) n (exactW ω n) (Fin.last n) M).real
          {some (LNFA.canWordOf (ptgt u hu))} * (1 - 2 * (2 + (n : ℝ) / ω) / M)
      ≤ (1 - cω ω ^ 2 / 8)
        * (LNFA.algAttemptLaw (ind ω) n (exactW ω n) (Fin.last n) M).real
            {some (LNFA.canWordOf (btgt u' hu'))} := by
  have ha : 0 ≤ 1 - cω ω ^ 2 / 8 := by linarith [cω_sq_le_one ω]
  exact compare_of_bounds measureReal_nonneg measureReal_nonneg ha
    (alg_attempt_top_le ω n hn u hu M hM) (alg_attempt_bot_ge ω n u' hu' M)

/-- **The comparison for the full attempt, coin model, strict form.**  If `1 ≤ M < E / 2` and
`2 (2 + n/ω)/M < c_ω²/8` (`n ≥ 1`), the attempt returns `τ` with smaller probability than
`τ'`. -/
theorem sample_top_lt_bot (ω n : ℕ) [NeZero ω] (hn : 1 ≤ n) (u u' : List Bool)
    (hu : u.length = n) (hu' : u'.length = n) {M : ℕ} (hM0 : 0 < M)
    (hM : (M : ℝ)
      < (tree ω n).meanGiven ((aut ω n).nodesAt (ind ω) (Fin.last n)) (pnode u hu.le) / 2)
    (hreg : 2 * (2 + (n : ℝ) / ω) / M < cω ω ^ 2 / 8) :
    ((aut ω n).sampleLaw (ind ω) (hC ω n) (hC_pos ω n) (fun h => hC_mono h) (Fin.last n)
          M).real {some (ptgt u hu)}
      < ((aut ω n).sampleLaw (ind ω) (hC ω n) (hC_pos ω n) (fun h => hC_mono h) (Fin.last n)
          M).real {some (btgt u' hu')} := by
  have hD : 0 < (M : ℝ) * hC ω n (Fin.last n) :=
    mul_pos (by exact_mod_cast hM0) (hC_pos ω n _)
  have hab : 1 - cω ω ^ 2 / 8 < 1 - 2 * (2 + (n : ℝ) / ω) / M := by linarith
  exact lt_of_bounds hD hab (sample_top_le ω n hn u hu M hM) (sample_bot_ge ω n u' hu' M)

/-- **The sampler returns `τ` less often than `τ'`.**  For the sampler with the exact weights
of `aut ω n` and both truncation tests: if `1 ≤ M < E / 2` and `2 (2 + n/ω)/M < c_ω²/8`
(`n ≥ 1`), then `Pr[Attempt returns τ] < Pr[Attempt returns τ']`. -/
theorem alg_attempt_top_lt_bot (ω n : ℕ) [NeZero ω] (hn : 1 ≤ n) (u u' : List Bool)
    (hu : u.length = n) (hu' : u'.length = n) {M : ℕ} (hM0 : 0 < M)
    (hM : (M : ℝ)
      < (tree ω n).meanGiven ((aut ω n).nodesAt (ind ω) (Fin.last n)) (pnode u hu.le) / 2)
    (hreg : 2 * (2 + (n : ℝ) / ω) / M < cω ω ^ 2 / 8) :
    (LNFA.algAttemptLaw (ind ω) n (exactW ω n) (Fin.last n) M).real
        {some (LNFA.canWordOf (ptgt u hu))}
      < (LNFA.algAttemptLaw (ind ω) n (exactW ω n) (Fin.last n) M).real
          {some (LNFA.canWordOf (btgt u' hu'))} := by
  have hD : 0 < (M : ℝ) * hC ω n (Fin.last n) :=
    mul_pos (by exact_mod_cast hM0) (hC_pos ω n _)
  have hab : 1 - cω ω ^ 2 / 8 < 1 - 2 * (2 + (n : ℝ) / ω) / M := by linarith
  exact lt_of_bounds hD hab (alg_attempt_top_le ω n hn u hu M hM)
    (alg_attempt_bot_ge ω n u' hu' M)

/-- **The comparison for the full attempt, coin model, constant factor.**  If `M < E / 2` and
`2 (2 + n/ω)/M ≤ c_ω²/16` (`n ≥ 1`), the attempt returns `τ` less often than `τ'` by the
constant factor `κ_ω = (1 - c_ω²/8) / (1 - c_ω²/16) < 1`. -/
theorem sample_top_le_factor (ω n : ℕ) [NeZero ω] (hn : 1 ≤ n) (u u' : List Bool)
    (hu : u.length = n) (hu' : u'.length = n) (M : ℕ)
    (hM : (M : ℝ)
      < (tree ω n).meanGiven ((aut ω n).nodesAt (ind ω) (Fin.last n)) (pnode u hu.le) / 2)
    (hreg : 2 * (2 + (n : ℝ) / ω) / M ≤ cω ω ^ 2 / 16) :
    ((aut ω n).sampleLaw (ind ω) (hC ω n) (hC_pos ω n) (fun h => hC_mono h) (Fin.last n)
          M).real {some (ptgt u hu)}
      ≤ biasFactor ω
        * ((aut ω n).sampleLaw (ind ω) (hC ω n) (hC_pos ω n) (fun h => hC_mono h) (Fin.last n)
            M).real {some (btgt u' hu')} := by
  rw [biasFactor]
  exact factor_of_compare measureReal_nonneg (cω_sq_le_one ω) hreg
    (sample_compare ω n hn u u' hu hu' M hM)

/-- **The sampler returns `τ` less often than `τ'` by a constant factor.**  For the sampler
with the exact weights of `aut ω n` and both truncation tests: if `M < E / 2` and
`2 (2 + n/ω)/M ≤ c_ω²/16` (`n ≥ 1`), then
`Pr[Attempt returns τ] ≤ κ_ω · Pr[Attempt returns τ']` with
`κ_ω = (1 - c_ω²/8) / (1 - c_ω²/16) < 1`. -/
theorem alg_attempt_top_le_factor (ω n : ℕ) [NeZero ω] (hn : 1 ≤ n) (u u' : List Bool)
    (hu : u.length = n) (hu' : u'.length = n) (M : ℕ)
    (hM : (M : ℝ)
      < (tree ω n).meanGiven ((aut ω n).nodesAt (ind ω) (Fin.last n)) (pnode u hu.le) / 2)
    (hreg : 2 * (2 + (n : ℝ) / ω) / M ≤ cω ω ^ 2 / 16) :
    (LNFA.algAttemptLaw (ind ω) n (exactW ω n) (Fin.last n) M).real
        {some (LNFA.canWordOf (ptgt u hu))}
      ≤ biasFactor ω
        * (LNFA.algAttemptLaw (ind ω) n (exactW ω n) (Fin.last n) M).real
            {some (LNFA.canWordOf (btgt u' hu'))} := by
  rw [biasFactor]
  exact factor_of_compare measureReal_nonneg (cω_sq_le_one ω) hreg
    (alg_attempt_compare ω n hn u u' hu hu' M hM)

/-! ## 6. The regime is not empty -/

/-- **The regime `n ≪ M < E/2` of the full attempt is not empty.**  For `ω ≥ 2` and
`n > 41 / c_ω³` there is a cap `M ≥ 1` with `M < E / 2` and `2 (2 + n/ω)/M ≤ c_ω²/16`. -/
theorem exists_cap_in_regime_full (ω n : ℕ) [NeZero ω] (hω : 2 ≤ ω) (hn : 41 / cω ω ^ 3 < n)
    (u : List Bool) (hu : u.length = n) :
    ∃ M : ℕ, 0 < M ∧
      (M : ℝ)
        < (tree ω n).meanGiven ((aut ω n).nodesAt (ind ω) (Fin.last n)) (pnode u hu.le) / 2 ∧
      2 * (2 + (n : ℝ) / ω) / M ≤ cω ω ^ 2 / 16 := by
  have hc := cω_pos ω
  have hc1 := cω_le_one ω
  have hc2 : 0 < cω ω ^ 2 := pow_pos hc 2
  have hc3 : 0 < cω ω ^ 3 := pow_pos hc 3
  have hc2le : cω ω ^ 2 ≤ 1 := cω_sq_le_one ω
  -- `n` is large
  have hn3 : 41 < cω ω ^ 3 * n := by
    rw [div_lt_iff₀ hc3] at hn
    linarith
  have hn1 : (1 : ℝ) ≤ n := by
    have : cω ω ^ 3 * (n : ℝ) ≤ 1 * n :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ hc.le hc1) (Nat.cast_nonneg n)
    linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hω2 : (2 : ℝ) ≤ ω := by exact_mod_cast hω
  have hωpos : (0 : ℝ) < ω := by linarith
  -- the cap
  set x : ℝ := 32 * (2 + (n : ℝ) / ω) / cω ω ^ 2 with hx
  have hnω : (n : ℝ) / ω ≤ n / 2 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hω2
  have hx0 : 0 < x := by positivity
  have hxle : x ≤ 80 * n / cω ω ^ 2 := by
    rw [hx]
    exact div_le_div_of_nonneg_right (by linarith) hc2.le
  have hceil1 : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
  have hceil2 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0.le
  refine ⟨⌈x⌉₊, Nat.ceil_pos.2 hx0, ?_, ?_⟩
  · -- `⌈x⌉ < x + 1 ≤ 81 n / c² < 2 c n² ≤ E / 2`
    have h1 : x + 1 ≤ 81 * n / cω ω ^ 2 := by
      have h2 : (1 : ℝ) ≤ n / cω ω ^ 2 := by
        rw [le_div_iff₀ hc2]
        linarith
      have h3 : 81 * (n : ℝ) / cω ω ^ 2 = 80 * n / cω ω ^ 2 + n / cω ω ^ 2 := by ring
      linarith
    have h4 : 81 * (n : ℝ) / cω ω ^ 2 < 2 * cω ω * (n : ℝ) ^ 2 := by
      rw [div_lt_iff₀ hc2]
      have h5 : 41 * (n : ℝ) < cω ω ^ 3 * n * n := mul_lt_mul_of_pos_right hn3 hn0
      have h5' : 2 * cω ω * (n : ℝ) ^ 2 * cω ω ^ 2 = 2 * (cω ω ^ 3 * n * n) := by ring
      rw [h5']
      linarith
    have h6 : 2 * cω ω * (n : ℝ) ^ 2
        ≤ (tree ω n).meanGiven ((aut ω n).nodesAt (ind ω) (Fin.last n)) (pnode u hu.le) / 2 := by
      have h7 := meanGiven_ge_pow ω n u hu
      have hfact : ((ω - 1).factorial : ℝ) / ((2 * ω - 1).factorial : ℝ)
          = cω ω * 2 ^ (ω + 1) := by
        unfold cω
        field_simp
      have hpow2 : (8 : ℝ) ≤ 2 ^ (ω + 1) := by
        have : (2 : ℝ) ^ 3 ≤ 2 ^ (ω + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      have hpown : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ ω := pow_le_pow_right₀ hn1 hω
      have hn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
      rw [hfact] at h7
      have h8 : cω ω * 8 * (n : ℝ) ^ 2 ≤ cω ω * 2 ^ (ω + 1) * (n : ℝ) ^ ω :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow2 hc.le) hpown hn2 (by positivity)
      linarith
    linarith
  · rw [div_le_iff₀ (hx0.trans_le hceil1)]
    have h1 : 2 * (2 + (n : ℝ) / ω) = cω ω ^ 2 / 16 * x := by
      rw [hx]
      field_simp
      ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left hceil1 (by positivity)

/-- **The rejection rule of the sampler is a bias.**  For `ω ≥ 2` and `n > 41 / c_ω³` there is
a cap `M ≥ 1` with `M < E / 2` for which one attempt, with both truncation tests, returns `τ`
less often than `τ'` by the constant factor `κ_ω < 1`: in the coin model, and for the sampler
with the exact weights of `aut ω n`. -/
theorem rejection_biased (ω n : ℕ) [NeZero ω] (hω : 2 ≤ ω) (hn : 41 / cω ω ^ 3 < n)
    (u u' : List Bool) (hu : u.length = n) (hu' : u'.length = n) :
    ∃ M : ℕ, 0 < M ∧
      (M : ℝ)
        < (tree ω n).meanGiven ((aut ω n).nodesAt (ind ω) (Fin.last n)) (pnode u hu.le) / 2 ∧
      ((aut ω n).sampleLaw (ind ω) (hC ω n) (hC_pos ω n) (fun h => hC_mono h) (Fin.last n)
            M).real {some (ptgt u hu)}
        ≤ biasFactor ω
          * ((aut ω n).sampleLaw (ind ω) (hC ω n) (hC_pos ω n) (fun h => hC_mono h)
              (Fin.last n) M).real {some (btgt u' hu')} ∧
      (LNFA.algAttemptLaw (ind ω) n (exactW ω n) (Fin.last n) M).real
          {some (LNFA.canWordOf (ptgt u hu))}
        ≤ biasFactor ω
          * (LNFA.algAttemptLaw (ind ω) n (exactW ω n) (Fin.last n) M).real
              {some (LNFA.canWordOf (btgt u' hu'))} ∧
      biasFactor ω < 1 := by
  obtain ⟨M, hM0, hM, hreg⟩ := exists_cap_in_regime_full ω n hω hn u hu
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0, Nat.cast_zero] at hn
      exact absurd hn (not_lt.2 (div_nonneg (by norm_num) (pow_pos (cω_pos ω) 3).le))
    · exact h0
  exact ⟨M, hM0, hM, sample_top_le_factor ω n hn1 u u' hu hu' M hM hreg,
    alg_attempt_top_le_factor ω n hn1 u u' hu hu' M hM hreg, biasFactor_lt_one ω⟩

/-! ## 7. Complements: the transitions of `aut ω n` and the query count -/

/-- The transitions of `aut ω n` are the pairs of a source `q_i`, `i < n`, and a letter. -/
def transEquiv (ω n : ℕ) : (aut ω n).Trans ≃ Fin n × Sig ω where
  toFun j := (⟨j.1.1.val, by
    have h : j.1.2.2.val = j.1.1.val + 1 := j.2
    have := j.1.2.2.isLt
    omega⟩, j.1.2.1)
  invFun p := ⟨(p.1.castSucc, p.2, p.1.succ), rfl⟩
  left_inv j := by
    have h : j.1.2.2.val = j.1.1.val + 1 := j.2
    exact Subtype.ext (Prod.ext (Fin.ext rfl) (Prod.ext rfl (Fin.ext h.symm)))
  right_inv p := Prod.ext (Fin.ext rfl) rfl

/-- The source of the transition that corresponds to `(i, a)` is `q_i`. -/
lemma transEquiv_source (j : (aut ω n).Trans) : (transEquiv ω n j).1.castSucc = j.1.1 :=
  Fin.ext rfl

/-- `|T| = 2ωn`: the automaton `aut ω n` has `2ω` transitions out of each of the `n` states
`q_0, …, q_{n-1}`. -/
theorem card_trans (ω n : ℕ) : Fintype.card (aut ω n).Trans = 2 * ω * n := by
  rw [Fintype.card_congr (transEquiv ω n), Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_bool]
  ring

/-- **The number of queries on `aut ω n`**: `queries = 2ω · ∑_{i<n} |S(q_i)|`, the number of
retained nodes at the states `q_0, …, q_{n-1}`, each counted once per outgoing transition. -/
theorem queries_eq_sum_sources [NeZero ω] (c : (aut ω n).Node (ind ω) → Bool) :
    (aut ω n).queries (ind ω) (hC ω n) (hC_pos ω n) (fun h => hC_mono h) c
      = 2 * (ω : ℝ) * ∑ i : Fin n,
          ((tree ω n).count ((aut ω n).nodesAt (ind ω) i.castSucc) c : ℝ) := by
  have h1 : (aut ω n).queries (ind ω) (hC ω n) (hC_pos ω n) (fun h => hC_mono h) c
      = ∑ p : Fin n × Sig ω,
          ((tree ω n).count ((aut ω n).nodesAt (ind ω) p.1.castSucc) c : ℝ) :=
    Fintype.sum_equiv (transEquiv ω n) _ _ fun j => by
      rw [transEquiv_source]
      rfl
  rw [h1, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  push_cast
  ring

end Tight

end CountingToSampling

/-! ## Axiom audit -/

#print axioms CountingToSampling.Tight.setIntegral_count_le_of_bot_at
#print axioms CountingToSampling.Tight.setIntegral_queries_le_of_bot
#print axioms CountingToSampling.Tight.queries_abort_le_of_bot
#print axioms CountingToSampling.Tight.coins_abort_le_of_bot
#print axioms CountingToSampling.Tight.coinAbortProb_bot_le
#print axioms CountingToSampling.Tight.algAbortProb_bot_le
#print axioms CountingToSampling.Tight.sample_top_le
#print axioms CountingToSampling.Tight.sample_bot_ge
#print axioms CountingToSampling.Tight.alg_attempt_bot_ge
#print axioms CountingToSampling.Tight.sample_compare
#print axioms CountingToSampling.Tight.alg_attempt_compare
#print axioms CountingToSampling.Tight.sample_top_lt_bot
#print axioms CountingToSampling.Tight.alg_attempt_top_lt_bot
#print axioms CountingToSampling.Tight.sample_top_le_factor
#print axioms CountingToSampling.Tight.alg_attempt_top_le_factor
#print axioms CountingToSampling.Tight.exists_cap_in_regime_full
#print axioms CountingToSampling.Tight.rejection_biased
#print axioms CountingToSampling.Tight.card_trans
#print axioms CountingToSampling.Tight.queries_eq_sum_sources
