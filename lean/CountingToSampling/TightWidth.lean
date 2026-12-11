import CountingToSampling.TightTrace
import CountingToSampling.TightCap

/-!
# Proposition 7.1: the conditional mean can be of order `n^ω`

The instance of Proposition 7.1 (`prop:tight`) of the proof notes, for the actual canonical tree.

* Alphabet `Sig ω = Fin ω × Bool` and independence `ind ω` (letters of different indices
  commute), from `TightTrace.lean`.
* `aut ω n`: one state per level (`Fin (n + 1)`, initial state `0`), all transitions between
  consecutive levels.  The rank `ord (p, c, q) = pair (pair p q) (2 · index c + bit c)` is
  injective and, among the transitions into one state, puts letters of smaller index first.
* `tree ω n` (for `ω ≥ 1`, written `[NeZero ω]`): the canonical tree with the exact weights
  `h q = C(q)`.
* `top ω`: the last index `ω - 1`.  `pnode v hv`: the node at level `|v|` whose trace is the
  Bool-word `v` written with letters of index `top ω`.

## What is proved

* `reach_iff`, `mem_traces_iff`: every word of length `i` reaches the state `i`;
  `C_eq`: `C(q_i) = cnt ω i = 2^i · C(i+ω-1, ω-1)`.
* `IsCanon_lower`: all components of index smaller than the index of the canonical letter are
  empty.  `prefix_par`: if `v` is a prefix of the last component of a node at level `> |v|`, it
  is a prefix of the last component of its parent.  `anc_pnode`: hence `pnode v` is an ancestor
  of every such node.  `cnt_le_desc_pnode`: `D(pnode v) ≥ C(q_{n-|v|})` (only this direction is
  needed).
* `sum_choose_mul_choose`, `sum_cnt_mul`: the convolution identity
  `∑_{j ≤ n} C(j+ω-1, ω-1) C(n-j+ω-1, ω-1) = C(n+2ω-1, 2ω-1)`.
* `meanGiven_pnode_ge`, `prop_tight_pnode`, **`prop_tight`** (Proposition 7.1): for a node `τ` at
  the last state whose trace uses only letters of index `top ω`,
  `E[|S(q_n)| ; τ ∈ R] ≥ (1/2) · C(n+2ω-1, 2ω-1) / C(n+ω-1, ω-1) · Pr[τ ∈ R]`.
  `prop_tight` is stated for `LNFA.canonTree` with the weights `fun q => (C q : ℝ)` and arbitrary
  proofs of their positivity and monotonicity.
* `choose_ratio_ge`: `C(n+2ω-1, 2ω-1) / C(n+ω-1, ω-1) ≥ (ω-1)!/(2ω-1)! · n^ω`, and
  `prop_tight_pow`: the resulting bound `(ω-1)!/(2 (2ω-1)!) · n^ω`.

## Deviations from the paper statement

None in content for the inequality.  The clause "so that the width is `ω`" is not in this file:
`widthLE` gives width at most `ω`, and `Tight.widthLE_iff` in `TightWidthExact.lean` gives width
exactly `ω`.  The indices are `0, …, ω-1` instead of `1, …, ω`, the hypothesis `ω ≥ 1` is the
instance `[NeZero ω]`, and "the trace of `τ` uses only letters of index `ω`" is the hypothesis
`τ.trace = Trace.mk (ind ω) (u.map fun b => (top ω, b))` for a Bool-word `u`.  The statement is
in the unnormalized form `∫_{τ ∈ R} X ≥ … · Pr[τ ∈ R]`; `meanGiven_pnode_ge` is the normalized
form.

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

namespace CountingToSampling

namespace Tight

/-! ## The automaton -/

/-- One state per level, all transitions between consecutive levels.  The rank of a transition
orders the transitions into a state by the index of the letter first. -/
def aut (ω n : ℕ) : LNFA (Sig ω) (Fin (n + 1)) where
  init := ⟨0, n.succ_pos⟩
  level q := q.val
  δ p _ q := q.val = p.val + 1
  level_init := rfl
  level_δ h := h
  ord x := Nat.pair (Nat.pair x.1.val x.2.2.val) (2 * x.2.1.1.val + x.2.1.2.toNat)
  ord_inj := by
    rintro ⟨p, ⟨g, b⟩, q⟩ ⟨p', ⟨g', b'⟩, q'⟩ h
    simp only [Nat.pair_eq_pair] at h
    obtain ⟨⟨hp, hq⟩, hc⟩ := h
    have hb := Bool.toNat_lt b
    have hb' := Bool.toNat_lt b'
    have hg : g.val = g'.val := by omega
    have hbb : b.toNat = b'.toNat := by omega
    have hbb' : b = b' := by
      cases b <;> cases b' <;> simp_all
    obtain rfl : p = p' := Fin.ext hp
    obtain rfl : q = q' := Fin.ext hq
    obtain rfl : g = g' := Fin.ext hg
    rw [hbb']

variable {ω n : ℕ}

lemma root_state_val : ((aut ω n).root (ind ω)).state.val = 0 := rfl

/-- Every word of length `i` reaches the state `i`. -/
lemma reach_iff {q : Fin (n + 1)} {w : List (Sig ω)} :
    (aut ω n).Reach q w ↔ w.length = q.val := by
  constructor
  · exact fun h => h.length_eq
  · intro h
    induction w using List.reverseRecOn generalizing q with
    | nil =>
      have hq : q = (aut ω n).init := Fin.ext (show q.val = 0 from h.symm)
      rw [hq]
      exact LNFA.Reach.nil
    | append_singleton w a ih =>
      have hlen : w.length + 1 = q.val := by simpa using h
      have hq := q.isLt
      exact LNFA.Reach.snoc (ih (q := ⟨w.length, by omega⟩) rfl) hlen.symm

lemma mem_traces_iff {q : Fin (n + 1)} {t : Trace (ind ω)} :
    t ∈ (aut ω n).traces (ind ω) q ↔ t.length = q.val := by
  constructor
  · exact fun h => LNFA.length_of_mem_traces h
  · intro h
    obtain ⟨w, rfl⟩ := t.exists_rep
    exact ⟨w, reach_iff.2 h, rfl⟩

/-- `C(q_i) = 2^i · C(i+ω-1, ω-1)`. -/
theorem C_eq (ω n : ℕ) [NeZero ω] (q : Fin (n + 1)) :
    (aut ω n).C (ind ω) q = cnt ω q.val := by
  rw [LNFA.C, ← ncard_traces_length' ω q.val (NeZero.pos ω)]
  congr 1
  ext t
  exact mem_traces_iff

/-! ## Arithmetic of the counts -/

lemma cnt_pos (ω i : ℕ) (hω : 0 < ω) : 0 < cnt ω i :=
  Nat.mul_pos (pow_pos two_pos _) (Nat.choose_pos (by omega))

lemma cnt_zero (ω : ℕ) : cnt ω 0 = 1 := by simp [cnt]

lemma two_mul_cnt_le (ω i : ℕ) : 2 * cnt ω i ≤ cnt ω (i + 1) := by
  unfold cnt
  have h := Nat.choose_le_choose (ω - 1) (show i + ω - 1 ≤ i + 1 + ω - 1 by omega)
  calc 2 * (2 ^ i * (i + ω - 1).choose (ω - 1)) = 2 ^ (i + 1) * (i + ω - 1).choose (ω - 1) := by
        ring
    _ ≤ 2 ^ (i + 1) * (i + 1 + ω - 1).choose (ω - 1) := Nat.mul_le_mul_left _ h

lemma cnt_mul_cnt (ω : ℕ) {j n : ℕ} (h : j ≤ n) :
    cnt ω j * cnt ω (n - j)
      = 2 ^ n * ((j + ω - 1).choose (ω - 1) * (n - j + ω - 1).choose (ω - 1)) := by
  unfold cnt
  calc 2 ^ j * (j + ω - 1).choose (ω - 1) * (2 ^ (n - j) * (n - j + ω - 1).choose (ω - 1))
      = 2 ^ (j + (n - j)) * ((j + ω - 1).choose (ω - 1) * (n - j + ω - 1).choose (ω - 1)) := by
        rw [pow_add]; ring
    _ = _ := by rw [Nat.add_sub_cancel' h]

/-- The convolution identity for the coefficients of `(1 - x)^{-(d+1)}`. -/
theorem sum_choose_mul_choose (d n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (d + j).choose d * (d + (n - j)).choose d
      = (2 * d + 1 + n).choose (2 * d + 1) := by
  have h := congrArg (PowerSeries.coeff n)
    (show (PowerSeries.mk 1 : PowerSeries ℤ) ^ (d + 1) * (PowerSeries.mk 1) ^ (d + 1)
        = (PowerSeries.mk 1) ^ (2 * d + 1 + 1) by
      rw [← pow_add]
      congr 1
      ring)
  rw [PowerSeries.mk_one_pow_eq_mk_choose_add, PowerSeries.mk_one_pow_eq_mk_choose_add,
    PowerSeries.coeff_mul] at h
  simp only [PowerSeries.coeff_mk] at h
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => ((d + i).choose d : ℤ) * ((d + j).choose d : ℤ))] at h
  exact_mod_cast h

/-- `∑_{j ≤ n} C(q_j) C(q_{n-j}) = 2^n · C(n+2ω-1, 2ω-1)`. -/
theorem sum_cnt_mul (ω n : ℕ) (hω : 0 < ω) :
    ∑ j ∈ Finset.range (n + 1), cnt ω j * cnt ω (n - j)
      = 2 ^ n * (n + 2 * ω - 1).choose (2 * ω - 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, ω = d + 1 := ⟨ω - 1, by omega⟩
  rw [Finset.sum_congr rfl fun j hj =>
    cnt_mul_cnt (d + 1) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)), ← Finset.mul_sum]
  congr 1
  rw [show n + 2 * (d + 1) - 1 = 2 * d + 1 + n by omega,
    show 2 * (d + 1) - 1 = 2 * d + 1 by omega, ← sum_choose_mul_choose d n]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show j + (d + 1) - 1 = d + j by omega, show n - j + (d + 1) - 1 = d + (n - j) by omega,
    Nat.add_sub_cancel]

/-- If `t 0 = 1` and `t` at least doubles at each step, then
`(1/2) ∑_{j ≤ n} t_j t_{n-j} ≤ t_n + ∑_{j < n} (t_{j+1} - t_j) t_{n-j-1}`. -/
lemma half_sum_le (t : ℕ → ℝ) (h0 : t 0 = 1) (ht : ∀ j, 0 ≤ t j)
    (h2 : ∀ j, 2 * t j ≤ t (j + 1)) (n : ℕ) :
    (1 / 2 : ℝ) * ∑ j ∈ Finset.range (n + 1), t j * t (n - j)
      ≤ t n + ∑ j ∈ Finset.range n, (t (j + 1) - t j) * t (n - (j + 1)) := by
  rw [Finset.sum_range_succ', h0, one_mul, Nat.sub_zero, mul_add, Finset.mul_sum]
  have hterm : ∀ j ∈ Finset.range n, 1 / 2 * (t (j + 1) * t (n - (j + 1)))
      ≤ (t (j + 1) - t j) * t (n - (j + 1)) := by
    intro j _
    have h3 := h2 j
    have h4 := ht (n - (j + 1))
    nlinarith
  have h5 := Finset.sum_le_sum hterm
  have h6 := ht n
  linarith

lemma factorial_mul_pow_le (m n : ℕ) (h : n ≤ m) (k : ℕ) :
    m.factorial * n ^ k ≤ (m + k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, Nat.factorial_succ, pow_succ]
    calc m.factorial * (n ^ k * n) = n * (m.factorial * n ^ k) := by ring
      _ ≤ (m + k + 1) * (m + k).factorial := Nat.mul_le_mul (by omega) ih

/-- The second inequality of Proposition 7.1:
`C(n+2ω-1, 2ω-1) / C(n+ω-1, ω-1) ≥ (ω-1)!/(2ω-1)! · n^ω`. -/
theorem choose_ratio_ge (ω n : ℕ) (hω : 0 < ω) :
    ((ω - 1).factorial : ℝ) / ((2 * ω - 1).factorial : ℝ) * (n : ℝ) ^ ω
      ≤ ((n + 2 * ω - 1).choose (2 * ω - 1) : ℝ) / ((n + ω - 1).choose (ω - 1) : ℝ) := by
  obtain ⟨d, rfl⟩ : ∃ d, ω = d + 1 := ⟨ω - 1, by omega⟩
  rw [show n + 2 * (d + 1) - 1 = n + (2 * d + 1) by omega,
    show 2 * (d + 1) - 1 = 2 * d + 1 by omega, show n + (d + 1) - 1 = n + d by omega,
    Nat.add_sub_cancel]
  have h1 : (n + (2 * d + 1)).choose (2 * d + 1) * n.factorial * (2 * d + 1).factorial
      = (n + (2 * d + 1)).factorial := Nat.add_choose_mul_factorial_mul_factorial n (2 * d + 1)
  have h2 : (n + d).choose d * n.factorial * d.factorial = (n + d).factorial :=
    Nat.add_choose_mul_factorial_mul_factorial n d
  have h3 : (n + d).factorial * n ^ (d + 1) ≤ (n + (2 * d + 1)).factorial := by
    have := factorial_mul_pow_le (n + d) n (Nat.le_add_right _ _) (d + 1)
    rwa [show n + d + (d + 1) = n + (2 * d + 1) by omega] at this
  have key : d.factorial * n ^ (d + 1) * (n + d).choose d
      ≤ (n + (2 * d + 1)).choose (2 * d + 1) * (2 * d + 1).factorial := by
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.factorial_pos n)
    calc d.factorial * n ^ (d + 1) * (n + d).choose d * n.factorial
        = (n + d).choose d * n.factorial * d.factorial * n ^ (d + 1) := by ring
      _ = (n + d).factorial * n ^ (d + 1) := by rw [h2]
      _ ≤ (n + (2 * d + 1)).factorial := h3
      _ = (n + (2 * d + 1)).choose (2 * d + 1) * (2 * d + 1).factorial * n.factorial := by
          rw [← h1]; ring
  have hc : (0 : ℝ) < ((n + d).choose d : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_left _ _)
  have hf : (0 : ℝ) < ((2 * d + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos _
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hf hc]
  exact_mod_cast key

/-! ## The canonical tree with exact weights -/

/-- The exact weights `h q = C(q)`. -/
def hC (ω n : ℕ) (q : Fin (n + 1)) : ℝ := ((aut ω n).C (ind ω) q : ℝ)

lemma hC_eq [NeZero ω] (q : Fin (n + 1)) : hC ω n q = (cnt ω q.val : ℝ) := by
  rw [hC, C_eq]

lemma hC_pos (ω n : ℕ) [NeZero ω] (q : Fin (n + 1)) : 0 < hC ω n q := by
  rw [hC_eq]
  exact_mod_cast cnt_pos ω q.val (NeZero.pos ω)

lemma hC_mono {p q : Fin (n + 1)} {a : Sig ω} (h : (aut ω n).δ p a q) : hC ω n p ≤ hC ω n q := by
  unfold hC
  exact_mod_cast LNFA.C_mono h

lemma hC_init (ω n : ℕ) [NeZero ω] : hC ω n (aut ω n).init = 1 := by
  rw [hC_eq]
  show ((cnt ω 0 : ℕ) : ℝ) = 1
  rw [cnt_zero, Nat.cast_one]

/-- The canonical tree of `aut ω n` modulo `ind ω` with the exact weights. -/
def tree (ω n : ℕ) [NeZero ω] : WTree ((aut ω n).Node (ind ω)) :=
  (aut ω n).canonTree (ind ω) (hC ω n) (hC_pos ω n) (fun h => hC_mono h)

lemma tree_root [NeZero ω] : (tree ω n).root = (aut ω n).root (ind ω) := rfl

lemma tree_par [NeZero ω] (x : (aut ω n).Node (ind ω)) : (tree ω n).par x = x.par := rfl

lemma tree_depth [NeZero ω] (x : (aut ω n).Node (ind ω)) : (tree ω n).depth x = x.state.val := rfl

lemma tree_w [NeZero ω] (x : (aut ω n).Node (ind ω)) :
    (tree ω n).w x = (cnt ω x.state.val : ℝ) := by
  show hC ω n x.state = _
  rw [hC_eq]

lemma state_val_eq (y : (aut ω n).Node (ind ω)) : y.state.val = y.trace.length :=
  y.length_trace.symm

lemma ne_root_of_state_val {x : (aut ω n).Node (ind ω)} {i : ℕ} (hi : x.state.val = i + 1) :
    x ≠ (aut ω n).root (ind ω) := by
  intro h
  rw [h, root_state_val] at hi
  exact Nat.succ_ne_zero i hi.symm

lemma par_state_val {x : (aut ω n).Node (ind ω)} {i : ℕ} (hi : x.state.val = i + 1) :
    x.par.state.val = i := by
  have h1 : x.state.val = x.par.state.val + 1 := x.level_par (ne_root_of_state_val hi)
  omega

lemma tree_w_par [NeZero ω] {x : (aut ω n).Node (ind ω)} {i : ℕ} (hi : x.state.val = i + 1) :
    (tree ω n).w ((tree ω n).par x) = (cnt ω i : ℝ) := by
  rw [tree_w, tree_par, par_state_val hi]

/-- The node `(q, t)` for a trace `t` of length `q`. -/
def node (q : Fin (n + 1)) (t : Trace (ind ω)) (h : t.length = q.val) :
    (aut ω n).Node (ind ω) :=
  ⟨(q, t), mem_traces_iff.2 h⟩

@[simp] lemma node_state (q : Fin (n + 1)) (t : Trace (ind ω)) (h : t.length = q.val) :
    (node q t h).state = q := rfl

@[simp] lemma node_trace (q : Fin (n + 1)) (t : Trace (ind ω)) (h : t.length = q.val) :
    (node q t h).trace = t := rfl

/-! ## Candidates and the canonical transition -/

/-- If the component of index `g` of the trace of `y` ends with `x`, then `(g, x)` is the letter
of a candidate transition of `y`. -/
lemma cand_of_tproj {y : (aut ω n).Node (ind ω)} {p : Fin (n + 1)} {g : Fin ω} {x : Bool}
    {r : List Bool} (hp : y.state.val = p.val + 1) (h : tproj y.trace g = r ++ [x]) :
    y.Cand p (g, x) := by
  classical
  obtain ⟨t', ht'⟩ := tproj_surjective (Function.update (tproj y.trace) g r)
  have hmul : t' * Trace.mk (ind ω) [(g, x)] = y.trace := by
    apply tproj_injective
    funext g'
    rw [tproj_mul, ht', tproj_mk, proj_singleton]
    by_cases hg : g' = g
    · subst hg
      simp [h]
    · have hg' : ¬ g = g' := fun h' => hg h'.symm
      simp [Function.update_of_ne hg, hg']
  obtain ⟨w, rfl⟩ := t'.exists_rep
  have hlen : w.length = p.val := by
    have h1 := state_val_eq y
    rw [← hmul, Trace.length_mul, Trace.length_mk, Trace.length_mk] at h1
    simp only [List.length_cons, List.length_nil] at h1
    omega
  exact ⟨hp, w, reach_iff.2 hlen, hmul⟩

/-- All components of index smaller than the index of the canonical letter are empty. -/
lemma IsCanon_lower {y : (aut ω n).Node (ind ω)} {p : Fin (n + 1)} {g : Fin ω} {x : Bool}
    (h : y.IsCanon p (g, x)) {g' : Fin ω} (hg : g' < g) : tproj y.trace g' = [] := by
  rcases List.eq_nil_or_concat' (tproj y.trace g') with h0 | ⟨r, x', hr⟩
  · exact h0
  · exfalso
    have hc : y.Cand p (g', x') := cand_of_tproj h.1.1 hr
    have hle := h.2 p (g', x') hc
    have hlt : (aut ω n).ord (p, (g', x'), y.state) < (aut ω n).ord (p, (g, x), y.state) := by
      refine Nat.pair_lt_pair_right _ ?_
      have h1 := Bool.toNat_le x'
      have h2 : g'.val < g.val := hg
      show 2 * g'.val + x'.toNat < 2 * g.val + x.toNat
      omega
    exact absurd hle (not_le.2 hlt)

/-- The last index `ω - 1`. -/
def top (ω : ℕ) [NeZero ω] : Fin ω := ⟨ω - 1, Nat.sub_one_lt (NeZero.ne ω)⟩

lemma lt_top_of_ne [NeZero ω] {g : Fin ω} (h : g ≠ top ω) : g < top ω := by
  have h1 := g.isLt
  have h2 : g.val ≠ ω - 1 := fun h' => h (Fin.ext h')
  show g.val < ω - 1
  omega

/-- If `v` is a prefix of the last component of a node at a level larger than `|v|`, then `v` is
a prefix of the last component of its parent. -/
lemma prefix_par [NeZero ω] {y : (aut ω n).Node (ind ω)} (hy : y ≠ (aut ω n).root (ind ω))
    {v : List Bool} (hv : v <+: tproj y.trace (top ω)) (hlen : v.length < y.state.val) :
    v <+: tproj y.par.trace (top ω) := by
  have hcan := y.isCanon_canonTrans hy
  have hmul := y.par_trace_mul hy
  generalize y.canonTrans hy = pc at hcan hmul
  obtain ⟨p, g, x⟩ := pc
  dsimp only at hcan hmul
  have key : tproj y.trace (top ω) = tproj y.par.trace (top ω) ++ proj [(g, x)] (top ω) := by
    rw [← hmul, tproj_mul, tproj_mk]
  rw [proj_singleton] at key
  by_cases hg : g = top ω
  · simp only [hg, ↓reduceIte] at key
    have hlow : ∀ g', g' ≠ top ω → tproj y.trace g' = [] := fun g' hg' =>
      IsCanon_lower hcan (hg ▸ lt_top_of_ne hg')
    have hsum : (tproj y.trace (top ω)).length = y.state.val := by
      rw [state_val_eq, ← sum_length_tproj]
      symm
      refine Finset.sum_eq_single (top ω) (fun g' _ hg' => ?_)
        (fun h => absurd (Finset.mem_univ _) h)
      rw [hlow g' hg', List.length_nil]
    rw [key] at hv hsum
    rw [List.length_append, List.length_singleton] at hsum
    exact List.prefix_of_prefix_length_le hv (List.prefix_append _ _) (by omega)
  · simp only [hg, ↓reduceIte, List.append_nil] at key
    rwa [← key]

/-- The node at level `|v|` whose trace is the Bool-word `v` written with letters of the last
index. -/
def pnode [NeZero ω] (v : List Bool) (hv : v.length ≤ n) : (aut ω n).Node (ind ω) :=
  node ⟨v.length, Nat.lt_succ_of_le hv⟩ (Trace.mk (ind ω) (v.map (Prod.mk (top ω)))) (by simp)

lemma pnode_state_val [NeZero ω] (v : List Bool) (hv : v.length ≤ n) :
    (pnode (ω := ω) v hv).state.val = v.length := rfl

lemma pnode_trace [NeZero ω] (v : List Bool) (hv : v.length ≤ n) :
    (pnode (ω := ω) v hv).trace = Trace.mk (ind ω) (v.map (Prod.mk (top ω))) := rfl

lemma tproj_pnode_top [NeZero ω] (v : List Bool) (hv : v.length ≤ n) :
    tproj (pnode (ω := ω) v hv).trace (top ω) = v := by
  rw [pnode_trace, tproj_mk, proj_map_mk]
  simp

/-- A node at level `|v|` whose last component has the prefix `v` is `pnode v`. -/
lemma eq_pnode [NeZero ω] {y : (aut ω n).Node (ind ω)} {v : List Bool} (hv : v.length ≤ n)
    (hlev : y.state.val = v.length) (hpre : v <+: tproj y.trace (top ω)) : y = pnode v hv := by
  have hsum : ∑ g, (tproj y.trace g).length = v.length := by
    rw [sum_length_tproj, ← state_val_eq, hlev]
  have hle := hpre.length_le
  have hsplit := Finset.add_sum_erase Finset.univ (fun g => (tproj y.trace g).length)
    (Finset.mem_univ (top ω))
  beta_reduce at hsplit
  have hrest : ∑ g ∈ Finset.univ.erase (top ω), (tproj y.trace g).length = 0 := by omega
  have htop : tproj y.trace (top ω) = v := (hpre.eq_of_length (by omega)).symm
  have hoth : ∀ g, g ≠ top ω → tproj y.trace g = [] := fun g hg =>
    List.length_eq_zero_iff.1
      (Finset.sum_eq_zero_iff.1 hrest g (Finset.mem_erase.2 ⟨hg, Finset.mem_univ g⟩))
  refine LNFA.Node.ext (Fin.ext hlev) (tproj_injective ?_)
  funext g
  rw [pnode_trace, tproj_mk, proj_map_mk]
  by_cases hg : g = top ω
  · subst hg
    simp [htop]
  · have hg' : ¬ top ω = g := fun h => hg h.symm
    simp [hg', hoth g hg]

/-- **Ancestors.**  `pnode v` is an ancestor of every node at a level `≥ |v|` whose last
component has the prefix `v`. -/
theorem anc_pnode [NeZero ω] (v : List Bool) (hv : v.length ≤ n) (y : (aut ω n).Node (ind ω)) :
    v.length ≤ y.state.val → v <+: tproj y.trace (top ω) → (tree ω n).Anc (pnode v hv) y := by
  induction y using LNFA.Node.induction with
  | hroot =>
    intro h1 h2
    have h0 : ((aut ω n).root (ind ω)).state.val = v.length := by
      rw [root_state_val] at h1 ⊢
      omega
    rw [← eq_pnode hv h0 h2]
    exact (tree ω n).anc_refl _
  | hstep y hy ih =>
    intro h1 h2
    by_cases hlev : y.state.val = v.length
    · rw [← eq_pnode hv hlev h2]
      exact (tree ω n).anc_refl _
    · have hlt : v.length < y.state.val := lt_of_le_of_ne h1 (Ne.symm hlev)
      have hpar : y.state.val = y.par.state.val + 1 := y.level_par hy
      exact (tree ω n).anc_par (ih (by omega) (prefix_par hy h2 hlt))

/-- **Descendants.**  `pnode v` has at least `C(q_{n-|v|})` descendants at the last state: one
for each trace of length `n - |v|`. -/
theorem cnt_le_desc_pnode [NeZero ω] (v : List Bool) (hv : v.length ≤ n) :
    cnt ω (n - v.length)
      ≤ (tree ω n).desc ((aut ω n).nodesAt (ind ω) (Fin.last n)) (pnode v hv) := by
  classical
  have hq : n - v.length < n + 1 := by omega
  rw [← C_eq ω n ⟨n - v.length, hq⟩, ← LNFA.card_nodesAt, WTree.desc]
  refine le_trans ?_ (Finset.card_image_le (f := LNFA.Node.trace))
  refine Finset.card_le_card_of_injOn
    (fun x => Trace.mk (ind ω) (v.map (Prod.mk (top ω))) * x.trace) ?_ ?_
  · intro x hx
    have hxs : x.state = ⟨n - v.length, hq⟩ := LNFA.mem_nodesAt.1 hx
    have hxl : x.trace.length = n - v.length := by rw [← state_val_eq, hxs]
    have hlen : (Trace.mk (ind ω) (v.map (Prod.mk (top ω))) * x.trace).length
        = (Fin.last n).val := by
      rw [Trace.length_mul, hxl, Trace.length_mk, List.length_map, Fin.val_last]
      omega
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨node (Fin.last n) _ hlen,
      Finset.mem_filter.2 ⟨LNFA.mem_nodesAt.2 rfl, ?_⟩, rfl⟩)
    refine anc_pnode v hv _ ?_ ?_
    · rw [node_state, Fin.val_last]
      exact hv
    · rw [node_trace, tproj_mul, tproj_mk, proj_map_mk]
      simp
  · intro x hx x' hx' h
    have hxs : x.state = _ := LNFA.mem_nodesAt.1 hx
    have hxs' : x'.state = _ := LNFA.mem_nodesAt.1 hx'
    exact LNFA.Node.ext (hxs.trans hxs'.symm) (mul_left_cancel h)

/-! ## The conditional mean -/

section Main

variable [NeZero ω] (u : List Bool) (hu : u.length = n)

lemma length_take_le_n (hu : u.length = n) (j : ℕ) : (u.take j).length ≤ n := by
  rw [List.length_take]
  omega

/-- The prefixes of `u` give ancestors of `pnode u`. -/
lemma anc_take (j : ℕ) :
    (tree ω n).Anc (pnode (u.take j) (length_take_le_n u hu j)) (pnode u hu.le) := by
  refine anc_pnode _ _ _ ?_ ?_
  · rw [pnode_state_val]
    exact List.length_take_le' j u
  · rw [tproj_pnode_top]
    exact List.take_prefix j u

/-- The attachment mass of the path of `pnode u`, bounded below by the terms of the prefixes. -/
theorem attMass_pnode_ge :
    (cnt ω n : ℝ) + ∑ j ∈ Finset.range n,
        ((cnt ω (j + 1) : ℝ) - (cnt ω j : ℝ)) * (cnt ω (n - (j + 1)) : ℝ)
      ≤ (tree ω n).attMass ((aut ω n).nodesAt (ind ω) (Fin.last n))
          ((tree ω n).path (pnode u hu.le)) := by
  have hlen : ∀ j ∈ Finset.range n, (u.take (j + 1)).length = j + 1 := by
    intro j hj
    have := Finset.mem_range.1 hj
    rw [List.length_take]
    omega
  have hinj : Set.InjOn (fun j => pnode (ω := ω) (u.take (j + 1)) (length_take_le_n u hu (j + 1)))
      (Finset.range n : Finset ℕ) := by
    intro j hj j' hj' h
    have h1 := congrArg (fun x : (aut ω n).Node (ind ω) => x.state.val) h
    simp only [pnode_state_val] at h1
    rw [hlen j hj, hlen j' hj'] at h1
    omega
  have h := (tree ω n).le_attMass_path ((aut ω n).nodesAt (ind ω) (Fin.last n))
    (pnode u hu.le) (Finset.range n)
    (fun j => pnode (u.take (j + 1)) (length_take_le_n u hu (j + 1))) hinj
    (fun j _ => anc_take u hu (j + 1))
  refine le_trans (add_le_add (le_of_eq ?_) (Finset.sum_le_sum fun j hj => ?_)) h
  · rw [LNFA.card_nodesAt, C_eq, Fin.val_last, tree_root, tree_w, root_state_val, cnt_zero,
      Nat.cast_one, mul_one]
  · have hs : (pnode (ω := ω) (u.take (j + 1)) (length_take_le_n u hu (j + 1))).state.val = j + 1 :=
      hlen j hj
    have hd := cnt_le_desc_pnode (ω := ω) (u.take (j + 1)) (length_take_le_n u hu (j + 1))
    rw [hlen j hj] at hd
    rw [tree_w, tree_w_par hs, hs]
    have h2 : (cnt ω j : ℝ) ≤ (cnt ω (j + 1) : ℝ) := by
      have := two_mul_cnt_le ω j
      exact_mod_cast (by omega : cnt ω j ≤ cnt ω (j + 1))
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hd) (sub_nonneg.2 h2)

/-- **Proposition 7.1, normalized form**: the conditional mean of `|S(q_n)|` given that the node
`pnode u` is retained is at least `(1/2) · C(n+2ω-1, 2ω-1) / C(n+ω-1, ω-1)`. -/
theorem meanGiven_pnode_ge :
    (1 / 2 : ℝ) * (((n + 2 * ω - 1).choose (2 * ω - 1) : ℝ) / ((n + ω - 1).choose (ω - 1) : ℝ))
      ≤ (tree ω n).meanGiven ((aut ω n).nodesAt (ind ω) (Fin.last n)) (pnode u hu.le) := by
  have hw : ∀ x ∈ (aut ω n).nodesAt (ind ω) (Fin.last n), (tree ω n).w x = (cnt ω n : ℝ) := by
    intro x hx
    rw [tree_w, LNFA.mem_nodesAt.1 hx, Fin.val_last]
  rw [(tree ω n).meanGiven_eq hw]
  have hpos : (0 : ℝ) < (cnt ω n : ℝ) := by exact_mod_cast cnt_pos ω n (NeZero.pos ω)
  rw [le_div_iff₀ hpos]
  refine le_trans ?_ (attMass_pnode_ge u hu)
  have hhalf := half_sum_le (fun j => (cnt ω j : ℝ)) (by simp [cnt_zero])
    (fun j => Nat.cast_nonneg _) (fun j => by exact_mod_cast two_mul_cnt_le ω j) n
  refine le_trans (le_of_eq ?_) hhalf
  have hsum : ∑ j ∈ Finset.range (n + 1), (cnt ω j : ℝ) * (cnt ω (n - j) : ℝ)
      = (2 : ℝ) ^ n * ((n + 2 * ω - 1).choose (2 * ω - 1) : ℝ) := by
    exact_mod_cast sum_cnt_mul ω n (NeZero.pos ω)
  have hc : (0 : ℝ) < ((n + ω - 1).choose (ω - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by have := NeZero.pos ω; omega)
  have hcn : (cnt ω n : ℝ) = (2 : ℝ) ^ n * ((n + ω - 1).choose (ω - 1) : ℝ) := by
    unfold cnt
    push_cast
    ring
  rw [hsum, hcn]
  field_simp

/-- **Proposition 7.1** for the node `pnode u`, in the form
`E[|S(q_n)| ; τ ∈ R] ≥ (1/2) · C(n+2ω-1, 2ω-1) / C(n+ω-1, ω-1) · Pr[τ ∈ R]`. -/
theorem prop_tight_pnode :
    (1 / 2 : ℝ) * (((n + 2 * ω - 1).choose (2 * ω - 1) : ℝ) / ((n + ω - 1).choose (ω - 1) : ℝ))
        * (tree ω n).coins.real {c | (tree ω n).Retained c (pnode u hu.le)}
      ≤ ∫ c in {c | (tree ω n).Retained c (pnode u hu.le)},
          ((tree ω n).count ((aut ω n).nodesAt (ind ω) (Fin.last n)) c : ℝ) ∂(tree ω n).coins := by
  rw [← (tree ω n).meanGiven_mul]
  exact mul_le_mul_of_nonneg_right (meanGiven_pnode_ge u hu) measureReal_nonneg

end Main

/-- **Proposition 7.1** (`prop:tight`).  Let `ω ≥ 1`, let `T` be the canonical tree of the
automaton `aut ω n` modulo `ind ω` with the exact weights `h = C`, and let `τ` be a node at the
last state whose trace uses only letters of the last index.  Then
`E[|S(q_n)| ; τ ∈ R] ≥ (1/2) · C(n+2ω-1, 2ω-1) / C(n+ω-1, ω-1) · Pr[τ ∈ R]`. -/
theorem prop_tight (ω n : ℕ) [NeZero ω]
    (hpos : ∀ q, 0 < ((aut ω n).C (ind ω) q : ℝ))
    (hmono : ∀ {p a q}, (aut ω n).δ p a q →
      ((aut ω n).C (ind ω) p : ℝ) ≤ ((aut ω n).C (ind ω) q : ℝ))
    (τ : (aut ω n).Node (ind ω)) (hτs : τ.state = Fin.last n) (u : List Bool)
    (hτ : τ.trace = Trace.mk (ind ω) (u.map fun b => (top ω, b))) :
    (1 / 2 : ℝ) * (((n + 2 * ω - 1).choose (2 * ω - 1) : ℝ) / ((n + ω - 1).choose (ω - 1) : ℝ))
        * ((aut ω n).canonTree (ind ω) (fun q => ((aut ω n).C (ind ω) q : ℝ)) hpos hmono).coins.real
            {c | ((aut ω n).canonTree (ind ω) (fun q => ((aut ω n).C (ind ω) q : ℝ))
              hpos hmono).Retained c τ}
      ≤ ∫ c in {c | ((aut ω n).canonTree (ind ω) (fun q => ((aut ω n).C (ind ω) q : ℝ))
              hpos hmono).Retained c τ},
          (((aut ω n).canonTree (ind ω) (fun q => ((aut ω n).C (ind ω) q : ℝ)) hpos hmono).count
            ((aut ω n).nodesAt (ind ω) (Fin.last n)) c : ℝ)
          ∂((aut ω n).canonTree (ind ω) (fun q => ((aut ω n).C (ind ω) q : ℝ)) hpos hmono).coins := by
  have hu : u.length = n := by
    have h1 := state_val_eq τ
    rw [hτs, hτ, Trace.length_mk, List.length_map, Fin.val_last] at h1
    exact h1.symm
  have hτ' : τ = pnode u hu.le :=
    LNFA.Node.ext (by rw [hτs]; exact Fin.ext (by rw [Fin.val_last]; exact hu.symm)) hτ
  rw [hτ']
  exact prop_tight_pnode u hu

/-- Proposition 7.1 with the explicit polynomial lower bound
`(ω-1)! / (2 · (2ω-1)!) · n^ω`. -/
theorem prop_tight_pow (ω n : ℕ) [NeZero ω]
    (hpos : ∀ q, 0 < ((aut ω n).C (ind ω) q : ℝ))
    (hmono : ∀ {p a q}, (aut ω n).δ p a q →
      ((aut ω n).C (ind ω) p : ℝ) ≤ ((aut ω n).C (ind ω) q : ℝ))
    (τ : (aut ω n).Node (ind ω)) (hτs : τ.state = Fin.last n) (u : List Bool)
    (hτ : τ.trace = Trace.mk (ind ω) (u.map fun b => (top ω, b))) :
    ((ω - 1).factorial : ℝ) / (2 * ((2 * ω - 1).factorial : ℝ)) * (n : ℝ) ^ ω
        * ((aut ω n).canonTree (ind ω) (fun q => ((aut ω n).C (ind ω) q : ℝ)) hpos hmono).coins.real
            {c | ((aut ω n).canonTree (ind ω) (fun q => ((aut ω n).C (ind ω) q : ℝ))
              hpos hmono).Retained c τ}
      ≤ ∫ c in {c | ((aut ω n).canonTree (ind ω) (fun q => ((aut ω n).C (ind ω) q : ℝ))
              hpos hmono).Retained c τ},
          (((aut ω n).canonTree (ind ω) (fun q => ((aut ω n).C (ind ω) q : ℝ)) hpos hmono).count
            ((aut ω n).nodesAt (ind ω) (Fin.last n)) c : ℝ)
          ∂((aut ω n).canonTree (ind ω) (fun q => ((aut ω n).C (ind ω) q : ℝ)) hpos hmono).coins := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
    (prop_tight ω n hpos hmono τ hτs u hτ)
  have h := choose_ratio_ge ω n (NeZero.pos ω)
  calc ((ω - 1).factorial : ℝ) / (2 * ((2 * ω - 1).factorial : ℝ)) * (n : ℝ) ^ ω
      = 1 / 2 * (((ω - 1).factorial : ℝ) / ((2 * ω - 1).factorial : ℝ) * (n : ℝ) ^ ω) := by
        rw [div_mul_eq_div_mul_one_div]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by norm_num)

/-! ## Complements: the tree, its depth, and the node of `a^n` -/

/-- `tree ω n` is the canonical tree with the weights `fun q => (C q : ℝ)`, whatever the proofs of
positivity and monotonicity. -/
lemma canonTree_eq_tree (ω n : ℕ) [NeZero ω]
    (hpos : ∀ q, 0 < ((aut ω n).C (ind ω) q : ℝ))
    (hmono : ∀ {p a q}, (aut ω n).δ p a q →
      ((aut ω n).C (ind ω) p : ℝ) ≤ ((aut ω n).C (ind ω) q : ℝ)) :
    (aut ω n).canonTree (ind ω) (fun q => ((aut ω n).C (ind ω) q : ℝ)) hpos hmono = tree ω n :=
  rfl

lemma tree_w_root [NeZero ω] : (tree ω n).w (tree ω n).root = 1 := by
  rw [tree_root, tree_w, root_state_val, cnt_zero, Nat.cast_one]

/-- The nodes at the last state are exactly the nodes of depth `n`. -/
theorem mem_nodesAt_last_iff [NeZero ω] (x : (aut ω n).Node (ind ω)) :
    x ∈ (aut ω n).nodesAt (ind ω) (Fin.last n) ↔ (tree ω n).depth x = n := by
  rw [LNFA.mem_nodesAt, tree_depth]
  exact ⟨fun h => by rw [h, Fin.val_last], fun h => Fin.ext (by rw [Fin.val_last]; exact h)⟩

theorem nodesAt_last_eq [NeZero ω]
    [DecidablePred fun x : (aut ω n).Node (ind ω) => (tree ω n).depth x = n] :
    (aut ω n).nodesAt (ind ω) (Fin.last n)
      = Finset.univ.filter fun x : (aut ω n).Node (ind ω) => (tree ω n).depth x = n := by
  ext x
  rw [mem_nodesAt_last_iff, Finset.mem_filter]
  exact ⟨fun h => ⟨Finset.mem_univ _, h⟩, fun h => h.2⟩

/-- Every node has depth at most `n`. -/
theorem tree_depth_le [NeZero ω] (x : (aut ω n).Node (ind ω)) : (tree ω n).depth x ≤ n := by
  rw [tree_depth]
  exact Nat.lt_succ_iff.1 x.state.isLt

theorem card_nodesAt_last [NeZero ω] :
    ((aut ω n).nodesAt (ind ω) (Fin.last n)).card = cnt ω n := by
  rw [LNFA.card_nodesAt, C_eq, Fin.val_last]

/-- The node at the last state whose trace is `a^n`, with `a = (top ω, true)`. -/
def tau (ω n : ℕ) [NeZero ω] : (aut ω n).Node (ind ω) :=
  pnode (List.replicate n true) (by simp)

lemma tau_state [NeZero ω] : (tau ω n).state = Fin.last n :=
  Fin.ext (by rw [tau, pnode_state_val, List.length_replicate, Fin.val_last])

lemma tau_trace [NeZero ω] :
    (tau ω n).trace = Trace.mk (ind ω) (List.replicate n (top ω, true)) := by
  rw [tau, pnode_trace, List.map_replicate]

/-- Proposition 7.1 for the node of `a^n`. -/
theorem prop_tight_tau (ω n : ℕ) [NeZero ω] :
    (1 / 2 : ℝ) * (((n + 2 * ω - 1).choose (2 * ω - 1) : ℝ) / ((n + ω - 1).choose (ω - 1) : ℝ))
        * (tree ω n).coins.real {c | (tree ω n).Retained c (tau ω n)}
      ≤ ∫ c in {c | (tree ω n).Retained c (tau ω n)},
          ((tree ω n).count ((aut ω n).nodesAt (ind ω) (Fin.last n)) c : ℝ) ∂(tree ω n).coins :=
  prop_tight_pnode (List.replicate n true) (by simp)

end Tight

end CountingToSampling

/-! ## Axiom audit -/

section AxiomAudit

open CountingToSampling

#print axioms Tight.C_eq
#print axioms Tight.sum_choose_mul_choose
#print axioms Tight.choose_ratio_ge
#print axioms Tight.anc_pnode
#print axioms Tight.cnt_le_desc_pnode
#print axioms Tight.attMass_pnode_ge
#print axioms Tight.meanGiven_pnode_ge
#print axioms Tight.prop_tight_pnode
#print axioms Tight.prop_tight
#print axioms Tight.prop_tight_pow
#print axioms Tight.prop_tight_tau
#print axioms Tight.mem_nodesAt_last_iff
#print axioms Tight.tree_depth_le

end AxiomAudit
