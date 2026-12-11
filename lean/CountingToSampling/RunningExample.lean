import CountingToSampling.Traces
import CountingToSampling.CondMean

/-!
# The running example

The alphabet is `{a, b}` with `a` and `b` independent (`a = false`, `b = true` in `Bool`).  The
automaton has one state `q_i` per level `i = 0, 1, 2` (the states are `Fin 3`), all four
transitions `q_i → q_{i+1}`, and the transition with the letter `a` is ordered before the one
with the letter `b`.  The weights are exact, `h = C`.

* `C_zero`, `C_one`, `C_two`: `C(q_0), C(q_1), C(q_2) = 1, 2, 3`.
* The six nodes of the canonical tree are `root`, `xa = ([a], q_1)`, `xb = ([b], q_1)`,
  `xaa = ([aa], q_2)`, `xab = ([ab], q_2)`, `xbb = ([bb], q_2)`.
  `par_xa`, `par_xb`, `par_xaa`, `par_xab`, `par_xbb`: the parents are `root, root, xa, xb, xb`.
* `can_xab`: the canonical word of the node `([ab], q_2)` is `ba`; `can_xaa`, `can_xbb`,
  `can_xa`, `can_xb`: the other canonical words are `aa`, `bb`, `a`, `b`.
* `retained_leaf`: each node of `q_2` is retained with probability `1/3`.
* `mean_count`: `E|S(q_2)| = 1`.
* `condMean_xbb`: the conditional mean of `|S(q_2)|` given that `([bb], q_2)` is retained is `2`.
* `condMean_xaa`: given that `([aa], q_2)` is retained it is `5/3`.
* `condMean_xab`: given that `([ab], q_2)` is retained it is `2`.

`WTree.condMean S τ` is `E[X ; τ retained] / Pr[τ retained]` (see `CondMean.lean`).
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

namespace CountingToSampling

namespace RunningExample

open Classical

/-! ## The automaton -/

/-- The letters `a = false` and `b = true` are independent. -/
def I : Indep Bool where
  rel x y := x ≠ y
  symm h := Ne.symm h
  irrefl _ h := h rfl

/-- The rank of a transition: the letter `a` comes before the letter `b`. -/
def ordEx (t : Fin 3 × Bool × Fin 3) : ℕ :=
  (t.1.val * 3 + t.2.2.val) * 2 + if t.2.1 = true then 1 else 0

lemma ordEx_injective : Function.Injective ordEx := by
  rintro ⟨p, x, q⟩ ⟨p', x', q'⟩ h
  unfold ordEx at h
  have hp := p.isLt
  have hq := q.isLt
  have hp' := p'.isLt
  have hq' := q'.isLt
  simp only at h
  have hx : x = x' := by
    cases x <;> cases x' <;> simp at h ⊢ <;> omega
  subst hx
  have h2 : p.val * 3 + q.val = p'.val * 3 + q'.val := by omega
  have h3 : p.val = p'.val := by omega
  have h4 : q.val = q'.val := by omega
  rw [Fin.ext h3, Fin.ext h4]

/-- The automaton: states `q_0, q_1, q_2`, all transitions between consecutive levels. -/
def A : LNFA Bool (Fin 3) where
  init := 0
  level q := q.val
  δ p _ q := q.val = p.val + 1
  level_init := rfl
  level_δ h := h
  ord := ordEx
  ord_inj := ordEx_injective

/-- A word reaches the state `q_i` iff its length is `i`. -/
lemma reach_iff {q : Fin 3} {w : List Bool} : A.Reach q w ↔ w.length = q.val := by
  constructor
  · exact fun h => h.length_eq
  · intro h
    induction w using List.reverseRecOn generalizing q with
    | nil =>
      have hq : q = 0 := Fin.ext h.symm
      rw [hq]
      exact LNFA.Reach.nil
    | append_singleton w x ih =>
      rw [List.length_append, List.length_singleton] at h
      have hq : q.val - 1 < 3 := by omega
      have hp : A.Reach ⟨q.val - 1, hq⟩ w := ih (by show w.length = q.val - 1; omega)
      exact LNFA.Reach.snoc hp (by show q.val = q.val - 1 + 1; omega)

/-! ## Traces and counts -/

lemma mk_ba : Trace.mk I [true, false] = Trace.mk I [false, true] :=
  Trace.mk_eq_mk.2 (Indep.TraceEq.of_step
    (Indep.Step.swap [] [] (show I.rel true false from fun h => Bool.noConfusion h)))

lemma mk_ne_of_count {u v : List Bool} (c : Bool) (h : u.count c ≠ v.count c) :
    Trace.mk I u ≠ Trace.mk I v := fun e => h ((Trace.mk_eq_mk.1 e).perm.count_eq c)

lemma traces_zero : A.traces I 0 = {Trace.mk I []} := by
  ext t
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [reach_iff] at hw
    rw [List.length_eq_zero_iff.1 hw]
    rfl
  · intro ht
    rw [Set.mem_singleton_iff] at ht
    rw [ht]
    exact ⟨[], reach_iff.2 rfl, rfl⟩

lemma traces_one : A.traces I 1 = {Trace.mk I [false], Trace.mk I [true]} := by
  ext t
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [reach_iff] at hw
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hw
    cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (ht | ht)
    · rw [ht]
      exact ⟨[false], reach_iff.2 rfl, rfl⟩
    · rw [Set.mem_singleton_iff] at ht
      rw [ht]
      exact ⟨[true], reach_iff.2 rfl, rfl⟩

lemma traces_two : A.traces I 2
    = {Trace.mk I [false, false], Trace.mk I [false, true], Trace.mk I [true, true]} := by
  ext t
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [reach_iff] at hw
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 hw
    cases x <;> cases y
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inl mk_ba)
    · exact Or.inr (Or.inr rfl)
  · rintro (ht | ht | ht)
    · rw [ht]
      exact ⟨[false, false], reach_iff.2 rfl, rfl⟩
    · rw [ht]
      exact ⟨[false, true], reach_iff.2 rfl, rfl⟩
    · rw [Set.mem_singleton_iff] at ht
      rw [ht]
      exact ⟨[true, true], reach_iff.2 rfl, rfl⟩

/-- `C(q_0) = 1`. -/
theorem C_zero : A.C I 0 = 1 := by
  unfold LNFA.C
  rw [traces_zero, Set.ncard_singleton]

/-- `C(q_1) = 2`. -/
theorem C_one : A.C I 1 = 2 := by
  unfold LNFA.C
  rw [traces_one, Set.ncard_pair (mk_ne_of_count true (by decide))]

/-- `C(q_2) = 3`. -/
theorem C_two : A.C I 2 = 3 := by
  unfold LNFA.C
  rw [traces_two, Set.ncard_eq_three]
  exact ⟨_, _, _, mk_ne_of_count true (by decide), mk_ne_of_count true (by decide),
    mk_ne_of_count true (by decide), rfl⟩

lemma C_eq : ∀ q : Fin 3, A.C I q = q.val + 1
  | ⟨0, _⟩ => C_zero
  | ⟨1, _⟩ => C_one
  | ⟨2, _⟩ => C_two

/-! ## The weights and the canonical tree -/

/-- The exact weights `h = C`. -/
def h (q : Fin 3) : ℝ := (A.C I q : ℝ)

lemma h_eq (q : Fin 3) : h q = (q.val : ℝ) + 1 := by
  unfold h
  rw [C_eq]
  push_cast
  rfl

lemma h_pos (q : Fin 3) : 0 < h q := by
  rw [h_eq]
  positivity

lemma h_mono {p : Fin 3} {a : Bool} {q : Fin 3} (hδ : A.δ p a q) : h p ≤ h q := by
  have hq : q.val = p.val + 1 := hδ
  rw [h_eq, h_eq, hq]
  push_cast
  linarith

/-- The canonical tree of the example with the exact weights. -/
def T : WTree (A.Node I) := A.canonTree I h h_pos (fun hδ => h_mono hδ)

lemma T_root : T.root = A.root I := rfl

lemma T_par (x : A.Node I) : T.par x = x.par := rfl

lemma T_w (x : A.Node I) : T.w x = h x.state := rfl

/-! ## The nodes -/

/-- The node `([a], q_1)`. -/
def xa : A.Node I := LNFA.nodeOf I (reach_iff.2 rfl : A.Reach 1 [false])

/-- The node `([b], q_1)`. -/
def xb : A.Node I := LNFA.nodeOf I (reach_iff.2 rfl : A.Reach 1 [true])

/-- The node `([aa], q_2)`. -/
def xaa : A.Node I := LNFA.nodeOf I (reach_iff.2 rfl : A.Reach 2 [false, false])

/-- The node `([ab], q_2)`. -/
def xab : A.Node I := LNFA.nodeOf I (reach_iff.2 rfl : A.Reach 2 [false, true])

/-- The node `([bb], q_2)`. -/
def xbb : A.Node I := LNFA.nodeOf I (reach_iff.2 rfl : A.Reach 2 [true, true])

/-- A code that separates the six nodes: the level and the number of letters `b`. -/
def code (x : A.Node I) : ℕ × ℕ := (x.state.val, x.trace.count true)

lemma code_root : code (A.root I) = (0, 0) := rfl
lemma code_xa : code xa = (1, 0) := rfl
lemma code_xb : code xb = (1, 1) := rfl
lemma code_xaa : code xaa = (2, 0) := rfl
lemma code_xab : code xab = (2, 1) := rfl
lemma code_xbb : code xbb = (2, 2) := rfl

lemma ne_of_code {x y : A.Node I} (hxy : code x ≠ code y) : x ≠ y := fun e => hxy (e ▸ rfl)

/-! ### Canonical transitions and parents -/

lemma cand_state {x : A.Node I} {p : Fin 3} {a : Bool} (hc : x.Cand p a) :
    x.state.val = p.val + 1 := hc.1

lemma cand_mem {x : A.Node I} {p : Fin 3} {a : Bool} (hc : x.Cand p a) {u : List Bool}
    (hu : x.trace = Trace.mk I u) : a ∈ u := by
  obtain ⟨-, w, -, hw⟩ := hc
  rw [hu] at hw
  exact (Trace.mk_eq_mk.1 hw).perm.subset (by simp)

/-- A candidate with the letter `a` is canonical: `a` is ordered first. -/
lemma isCanon_of_cand_false {x : A.Node I} {p : Fin 3} (hc : x.Cand p false) :
    x.IsCanon p false := by
  refine ⟨hc, fun p' a' hc' => ?_⟩
  have hp : p' = p := Fin.ext (by have := cand_state hc; have := cand_state hc'; omega)
  rw [hp]
  show ordEx (p, false, x.state) ≤ ordEx (p, a', x.state)
  unfold ordEx
  simp

/-- A candidate is canonical if its letter is the only letter of the trace. -/
lemma isCanon_of_cand_of_forall {x : A.Node I} {p : Fin 3} {a : Bool} (hc : x.Cand p a)
    {u : List Bool} (hu : x.trace = Trace.mk I u) (hall : ∀ c ∈ u, c = a) : x.IsCanon p a := by
  refine ⟨hc, fun p' a' hc' => ?_⟩
  have hp : p' = p := Fin.ext (by have := cand_state hc; have := cand_state hc'; omega)
  rw [hp, hall a' (cand_mem hc' hu)]

lemma isCanon_xa : xa.IsCanon 0 false :=
  isCanon_of_cand_false ⟨rfl, [], LNFA.Reach.nil, rfl⟩

lemma isCanon_xb : xb.IsCanon 0 true :=
  isCanon_of_cand_of_forall (u := [true]) ⟨rfl, [], LNFA.Reach.nil, rfl⟩ rfl (by simp)

lemma isCanon_xaa : xaa.IsCanon 1 false :=
  isCanon_of_cand_false ⟨rfl, [false], reach_iff.2 rfl, rfl⟩

lemma isCanon_xab : xab.IsCanon 1 false :=
  isCanon_of_cand_false ⟨rfl, [true], reach_iff.2 rfl, mk_ba⟩

lemma isCanon_xbb : xbb.IsCanon 1 true :=
  isCanon_of_cand_of_forall (u := [true, true]) ⟨rfl, [true], reach_iff.2 rfl, rfl⟩ rfl
    (by simp)

lemma par_xa : xa.par = A.root I := isCanon_xa.par_eq LNFA.Reach.nil rfl

lemma par_xb : xb.par = A.root I := isCanon_xb.par_eq LNFA.Reach.nil rfl

lemma par_xaa : xaa.par = xa := isCanon_xaa.par_eq (reach_iff.2 rfl) rfl

lemma par_xab : xab.par = xb := isCanon_xab.par_eq (reach_iff.2 rfl) mk_ba

lemma par_xbb : xbb.par = xb := isCanon_xbb.par_eq (reach_iff.2 rfl) rfl

lemma can_of_isCanon {x : A.Node I} {p : Fin 3} {a : Bool} (hc : x.IsCanon p a) :
    x.can = x.par.can ++ [a] := by
  rw [x.can_of_ne_root hc.1.ne_root, hc.canonTrans_eq]

/-- The canonical word of `([a], q_1)` is `a`. -/
theorem can_xa : xa.can = [false] := by
  rw [can_of_isCanon isCanon_xa, par_xa, LNFA.Node.can_root]
  rfl

/-- The canonical word of `([b], q_1)` is `b`. -/
theorem can_xb : xb.can = [true] := by
  rw [can_of_isCanon isCanon_xb, par_xb, LNFA.Node.can_root]
  rfl

/-- The canonical word of `([aa], q_2)` is `aa`. -/
theorem can_xaa : xaa.can = [false, false] := by
  rw [can_of_isCanon isCanon_xaa, par_xaa, can_xa]
  rfl

/-- **The canonical word of `([ab], q_2)` is `ba`**: the transition with the letter `a` is
ordered first, so the canonical last letter is `a` and the parent is `([b], q_1)`. -/
theorem can_xab : xab.can = [true, false] := by
  rw [can_of_isCanon isCanon_xab, par_xab, can_xb]
  rfl

/-- The canonical word of `([bb], q_2)` is `bb`. -/
theorem can_xbb : xbb.can = [true, true] := by
  rw [can_of_isCanon isCanon_xbb, par_xbb, can_xb]
  rfl

/-! ## Retention probabilities and the mean -/

/-- **Each node of `q_2` is retained with probability `1/3`.** -/
theorem retained_leaf (x : A.Node I) (hx : x.state = 2) :
    T.coins.real {ω | T.Retained ω x} = 1 / 3 := by
  rw [T.coins_retained, T_w, T_w, hx, T_root, h_eq, h_eq]
  norm_num [LNFA.root_state]
  rfl

lemma weight_nodesAt : ∀ x ∈ A.nodesAt I 2, T.w x = h 2 := by
  intro x hx
  rw [T_w, LNFA.mem_nodesAt.1 hx]

/-- **`E|S(q_2)| = 1`.** -/
theorem mean_count : ∫ ω, (T.count (A.nodesAt I 2) ω : ℝ) ∂T.coins = 1 := by
  rw [T.integral_count weight_nodesAt, LNFA.card_nodesAt, C_two, T_w, T_root]
  rw [show (A.root I).state = 0 from rfl, h_eq, h_eq]
  norm_num

/-! ## Conditional means -/

/-- The nodes of `q_2` are `([aa], q_2)`, `([ab], q_2)` and `([bb], q_2)`. -/
lemma nodesAt_two : A.nodesAt I 2 = {xaa, xab, xbb} := by
  ext x
  rw [LNFA.mem_nodesAt]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    have ht := x.trace_mem
    rw [hx, traces_two] at ht
    rcases ht with ht | ht | ht
    · exact Or.inl (LNFA.Node.ext hx ht)
    · exact Or.inr (Or.inl (LNFA.Node.ext hx ht))
    · exact Or.inr (Or.inr (LNFA.Node.ext hx ht))
  · rintro (rfl | rfl | rfl) <;> rfl

lemma path_root' : T.path (A.root I) = {A.root I} := T.path_root

lemma path_xa : T.path xa = {xa, A.root I} := by
  rw [T.path_eq_insert xa, T_par, par_xa, path_root']

lemma path_xb : T.path xb = {xb, A.root I} := by
  rw [T.path_eq_insert xb, T_par, par_xb, path_root']

lemma path_xaa : T.path xaa = {xaa, xa, A.root I} := by
  rw [T.path_eq_insert xaa, T_par, par_xaa, path_xa]

lemma path_xab : T.path xab = {xab, xb, A.root I} := by
  rw [T.path_eq_insert xab, T_par, par_xab, path_xb]

lemma path_xbb : T.path xbb = {xbb, xb, A.root I} := by
  rw [T.path_eq_insert xbb, T_par, par_xbb, path_xb]

lemma att_step {U : Finset (A.Node I)} {x y : A.Node I} (hx : x ≠ A.root I) (hxU : x ∉ U)
    (hpar : x.par = y) : T.att U x = T.att U y := by
  rw [T.att_of_not_mem hx hxU, T_par, hpar]

lemma att_root' (U : Finset (A.Node I)) : T.att U (A.root I) = A.root I := T.att_root U

lemma h_zero : h 0 = 1 := by rw [h_eq]; norm_num
lemma h_one : h 1 = 2 := by rw [h_eq]; norm_num
lemma h_two : h 2 = 3 := by rw [h_eq]; norm_num

lemma w_root : T.w (A.root I) = 1 := h_zero
lemma w_xa : T.w xa = 2 := h_one
lemma w_xb : T.w xb = 2 := h_one
lemma w_xaa : T.w xaa = 3 := h_two
lemma w_xab : T.w xab = 3 := h_two
lemma w_xbb : T.w xbb = 3 := h_two

lemma attMass_eq (U : Finset (A.Node I)) :
    T.attMass (A.nodesAt I 2) U
      = T.w (T.att U xaa) + (T.w (T.att U xab) + T.w (T.att U xbb)) := by
  unfold WTree.attMass
  rw [nodesAt_two, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · rw [Finset.mem_singleton]
    exact ne_of_code (by rw [code_xab, code_xbb]; decide)
  · rw [Finset.mem_insert, Finset.mem_singleton]
    rintro (e | e)
    · exact ne_of_code (by rw [code_xaa, code_xab]; decide) e
    · exact ne_of_code (by rw [code_xaa, code_xbb]; decide) e

/-- **Given that `([bb], q_2)` is retained, the mean of `|S(q_2)|` is `2`**: `([bb], q_2)`
itself, `([ab], q_2)` with probability `2/3` and `([aa], q_2)` with probability `1/3`. -/
theorem condMean_xbb : T.condMean (A.nodesAt I 2) xbb = 2 := by
  have hU := path_xbb
  have hxbb : T.att (T.path xbb) xbb = xbb := T.att_of_mem (T.mem_path.2 (T.anc_refl _))
  have hxb : T.att (T.path xbb) xb = xb := T.att_of_mem (by rw [hU]; simp)
  have hxab : T.att (T.path xbb) xab = xb := by
    refine (att_step (ne_of_code (by rw [code_xab, code_root]; decide)) ?_ par_xab).trans hxb
    rw [hU]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (e | e | e)
    · exact ne_of_code (by rw [code_xab, code_xbb]; decide) e
    · exact ne_of_code (by rw [code_xab, code_xb]; decide) e
    · exact ne_of_code (by rw [code_xab, code_root]; decide) e
  have hxa : T.att (T.path xbb) xa = A.root I := by
    refine (att_step (ne_of_code (by rw [code_xa, code_root]; decide)) ?_ par_xa).trans
      (att_root' _)
    rw [hU]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (e | e | e)
    · exact ne_of_code (by rw [code_xa, code_xbb]; decide) e
    · exact ne_of_code (by rw [code_xa, code_xb]; decide) e
    · exact ne_of_code (by rw [code_xa, code_root]; decide) e
  have hxaa : T.att (T.path xbb) xaa = A.root I := by
    refine (att_step (ne_of_code (by rw [code_xaa, code_root]; decide)) ?_ par_xaa).trans hxa
    rw [hU]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (e | e | e)
    · exact ne_of_code (by rw [code_xaa, code_xbb]; decide) e
    · exact ne_of_code (by rw [code_xaa, code_xb]; decide) e
    · exact ne_of_code (by rw [code_xaa, code_root]; decide) e
  rw [T.condMean_eq_attMass weight_nodesAt, attMass_eq, hxaa, hxab, hxbb, w_root, w_xb, w_xbb,
    h_two]
  norm_num

/-- **Given that `([aa], q_2)` is retained, the mean of `|S(q_2)|` is `5/3`**: `([aa], q_2)`
itself, and the two other nodes with probability `1/3` each. -/
theorem condMean_xaa : T.condMean (A.nodesAt I 2) xaa = 5 / 3 := by
  have hU := path_xaa
  have hxaa : T.att (T.path xaa) xaa = xaa := T.att_of_mem (T.mem_path.2 (T.anc_refl _))
  have hxb : T.att (T.path xaa) xb = A.root I := by
    refine (att_step (ne_of_code (by rw [code_xb, code_root]; decide)) ?_ par_xb).trans
      (att_root' _)
    rw [hU]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (e | e | e)
    · exact ne_of_code (by rw [code_xb, code_xaa]; decide) e
    · exact ne_of_code (by rw [code_xb, code_xa]; decide) e
    · exact ne_of_code (by rw [code_xb, code_root]; decide) e
  have hxab : T.att (T.path xaa) xab = A.root I := by
    refine (att_step (ne_of_code (by rw [code_xab, code_root]; decide)) ?_ par_xab).trans hxb
    rw [hU]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (e | e | e)
    · exact ne_of_code (by rw [code_xab, code_xaa]; decide) e
    · exact ne_of_code (by rw [code_xab, code_xa]; decide) e
    · exact ne_of_code (by rw [code_xab, code_root]; decide) e
  have hxbb : T.att (T.path xaa) xbb = A.root I := by
    refine (att_step (ne_of_code (by rw [code_xbb, code_root]; decide)) ?_ par_xbb).trans hxb
    rw [hU]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (e | e | e)
    · exact ne_of_code (by rw [code_xbb, code_xaa]; decide) e
    · exact ne_of_code (by rw [code_xbb, code_xa]; decide) e
    · exact ne_of_code (by rw [code_xbb, code_root]; decide) e
  rw [T.condMean_eq_attMass weight_nodesAt, attMass_eq, hxaa, hxab, hxbb, w_root, w_xaa, h_two]
  norm_num

/-- Given that `([ab], q_2)` is retained, the mean of `|S(q_2)|` is `2`. -/
theorem condMean_xab : T.condMean (A.nodesAt I 2) xab = 2 := by
  have hU := path_xab
  have hxab : T.att (T.path xab) xab = xab := T.att_of_mem (T.mem_path.2 (T.anc_refl _))
  have hxb : T.att (T.path xab) xb = xb := T.att_of_mem (by rw [hU]; simp)
  have hxbb : T.att (T.path xab) xbb = xb := by
    refine (att_step (ne_of_code (by rw [code_xbb, code_root]; decide)) ?_ par_xbb).trans hxb
    rw [hU]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (e | e | e)
    · exact ne_of_code (by rw [code_xbb, code_xab]; decide) e
    · exact ne_of_code (by rw [code_xbb, code_xb]; decide) e
    · exact ne_of_code (by rw [code_xbb, code_root]; decide) e
  have hxa : T.att (T.path xab) xa = A.root I := by
    refine (att_step (ne_of_code (by rw [code_xa, code_root]; decide)) ?_ par_xa).trans
      (att_root' _)
    rw [hU]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (e | e | e)
    · exact ne_of_code (by rw [code_xa, code_xab]; decide) e
    · exact ne_of_code (by rw [code_xa, code_xb]; decide) e
    · exact ne_of_code (by rw [code_xa, code_root]; decide) e
  have hxaa : T.att (T.path xab) xaa = A.root I := by
    refine (att_step (ne_of_code (by rw [code_xaa, code_root]; decide)) ?_ par_xaa).trans hxa
    rw [hU]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (e | e | e)
    · exact ne_of_code (by rw [code_xaa, code_xab]; decide) e
    · exact ne_of_code (by rw [code_xaa, code_xb]; decide) e
    · exact ne_of_code (by rw [code_xaa, code_root]; decide) e
  rw [T.condMean_eq_attMass weight_nodesAt, attMass_eq, hxaa, hxab, hxbb, w_root, w_xab, w_xb,
    h_two]
  norm_num

end RunningExample

end CountingToSampling

#print axioms CountingToSampling.RunningExample.C_zero
#print axioms CountingToSampling.RunningExample.C_one
#print axioms CountingToSampling.RunningExample.C_two
#print axioms CountingToSampling.RunningExample.can_xab
#print axioms CountingToSampling.RunningExample.retained_leaf
#print axioms CountingToSampling.RunningExample.mean_count
#print axioms CountingToSampling.RunningExample.condMean_xbb
#print axioms CountingToSampling.RunningExample.condMean_xaa
#print axioms CountingToSampling.RunningExample.condMean_xab
