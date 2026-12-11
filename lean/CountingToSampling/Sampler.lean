import Mathlib

/-!
# The size-weighted accept–reject sampler

One *attempt* of the sampler draws the generation randomness `ω ~ P` (which produces a random
terminal set `S ω : Finset T`, or aborts when `ω ∉ ok`) and, independently, a uniform index
`i : Fin M`.  It outputs the `i`-th element of `S ω` if the run did not abort and
`i < (S ω).card`, and `none` otherwise.  This is "accept with probability `|S| / M`, then output
a uniform element of `S`", implemented with a single uniform index.

* `attemptOut`, `attemptLaw`: the attempt and its output law on `Option T`.
* `attempt_some` (C-1): `Pr[output = some t] = (1 / M) * P (ok ∩ {t ∈ S})` — exactly.
* `attempt_some_of_inclusion`: if `t` is included with probability `p > 0`, the output probability
  is `(p / M) * (1 - a t)` where `a t` is the conditional abort probability given `t ∈ S`.
* `tv_le` (C-2): a law proportional to `c * (1 - a t)` with `0 ≤ a t ≤ η < 1` is within total
  variation distance `η` of the uniform law.
* `firstSome`, `repeat_none`, `repeat_some`, `repeat_some_geom`, `repeat_tv_le` (C-3): `R`
  independent attempts, output the first success; the output is within total variation distance
  `η + f ^ R` of uniform, `f` being the failure probability of one attempt.
* `sampler_tv_le`, `attempt_none_le`: the three steps combined for `attemptLaw`.

The laws live on `Option T` with the discrete σ-algebra (a scoped instance of this namespace).
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable section

namespace CountingToSampling

/-- Inside this project `Option T` carries the discrete σ-algebra. -/
scoped instance instMeasurableSpaceOption {T : Type*} : MeasurableSpace (Option T) := ⊤

/-! ## C-1: one attempt is exactly size-unbiased -/

section Attempt

variable {Ω : Type*} {T : Type*}

open Classical in
/-- The output of one sampling attempt with generation randomness `ω` and index `i : Fin M`:
if the run did not abort (`ω ∈ ok`) and `i < |S ω|`, output the `i`-th element of `S ω` in the
fixed enumeration `(S ω).equivFin`; otherwise output `none`. -/
def attemptOut (S : Ω → Finset T) (ok : Set Ω) {M : ℕ} (ω : Ω) (i : Fin M) : Option T :=
  if h : ω ∈ ok ∧ (i : ℕ) < (S ω).card then some ((S ω).equivFin.symm ⟨i, h.2⟩ : T) else none

/-- The uniform probability measure on `Fin M` (the zero measure if `M = 0`). -/
abbrev uniformFin (M : ℕ) : Measure (Fin M) := uniformOn (Set.univ : Set (Fin M))

/-- The output law of one attempt: `ω ~ P` and, independently, `i` uniform in `Fin M`. -/
def attemptLaw [MeasurableSpace Ω] (P : Measure Ω) (S : Ω → Finset T) (ok : Set Ω) (M : ℕ) :
    Measure (Option T) :=
  (P.prod (uniformFin M)).map (fun p => attemptOut S ok p.1 p.2)

/-- For fixed generation randomness `ω`, the index hits a given `t` with probability `1 / M` if
the run did not abort and `t ∈ S ω`, and with probability `0` otherwise. -/
theorem uniformFin_attemptOut_some (S : Ω → Finset T) (ok : Set Ω) {M : ℕ}
    (hM : ∀ ω ∈ ok, (S ω).card ≤ M) (ω : Ω) (t : T) :
    uniformFin M {i | attemptOut S ok ω i = some t}
      = (ok ∩ {ω | t ∈ S ω}).indicator (fun _ => (M : ℝ≥0∞)⁻¹) ω := by
  by_cases hω : ω ∈ ok ∩ {ω | t ∈ S ω}
  · obtain ⟨hok, ht⟩ := hω
    have ht' : t ∈ S ω := ht
    -- the unique index producing `t`
    let j : Fin M := ⟨(S ω).equivFin ⟨t, ht'⟩, lt_of_lt_of_le (Fin.is_lt _) (hM ω hok)⟩
    have hset : {i : Fin M | attemptOut S ok ω i = some t} = {j} := by
      ext i
      change attemptOut S ok ω i = some t ↔ i = j
      constructor
      · intro h
        unfold attemptOut at h
        split_ifs at h with hi
        have h1 : (S ω).equivFin.symm ⟨i, hi.2⟩ = ⟨t, ht'⟩ := Subtype.ext (Option.some.inj h)
        have h2 : (⟨i, hi.2⟩ : Fin (S ω).card) = (S ω).equivFin ⟨t, ht'⟩ := by
          rw [← h1, Equiv.apply_symm_apply]
        exact Fin.ext (by simpa using congrArg Fin.val h2)
      · rintro rfl
        have hi : ω ∈ ok ∧ ((j : Fin M) : ℕ) < (S ω).card :=
          ⟨hok, ((S ω).equivFin ⟨t, ht'⟩).is_lt⟩
        unfold attemptOut
        rw [dite_eq_left hi]
        have : (⟨(j : ℕ), hi.2⟩ : Fin (S ω).card) = (S ω).equivFin ⟨t, ht'⟩ := Fin.ext rfl
        rw [this, Equiv.symm_apply_apply]
    rw [hset, Set.indicator_of_mem (show ω ∈ ok ∩ {ω | t ∈ S ω} from ⟨hok, ht⟩), uniformOn_univ,
      Measure.count_singleton, Fintype.card_fin, one_div]
  · have hset : {i : Fin M | attemptOut S ok ω i = some t} = ∅ := by
      ext i
      change attemptOut S ok ω i = some t ↔ False
      rw [iff_false]
      intro h
      unfold attemptOut at h
      split_ifs at h with hi
      have h1 : ((S ω).equivFin.symm ⟨i, hi.2⟩ : T) = t := Option.some.inj h
      exact hω ⟨hi.1, h1 ▸ ((S ω).equivFin.symm ⟨i, hi.2⟩).2⟩
    rw [hset, measure_empty, Set.indicator_of_notMem hω]

variable [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- **C-1.** One attempt outputs each `t` with probability exactly
`(1 / M) * P (ok ∩ {ω | t ∈ S ω})`: the sampler is exactly size-unbiased. -/
theorem attempt_some (P : Measure Ω) (S : Ω → Finset T) (ok : Set Ω) {M : ℕ}
    (hM : ∀ ω ∈ ok, (S ω).card ≤ M) (t : T) :
    (attemptLaw P S ok M).real {some t} = (1 / M) * P.real (ok ∩ {ω | t ∈ S ω}) := by
  have hmeas : Measurable (fun p : Ω × Fin M => attemptOut S ok p.1 p.2) := Measurable.of_discrete
  have hfib : ∀ ω, uniformFin M
      (Prod.mk ω ⁻¹' ((fun p : Ω × Fin M => attemptOut S ok p.1 p.2) ⁻¹' {some t}))
        = (ok ∩ {ω | t ∈ S ω}).indicator (fun _ => (M : ℝ≥0∞)⁻¹) ω :=
    fun ω => uniformFin_attemptOut_some S ok hM ω t
  rw [attemptLaw, map_measureReal_apply hmeas MeasurableSet.of_discrete, measureReal_def,
    Measure.prod_apply MeasurableSet.of_discrete]
  simp_rw [hfib]
  rw [lintegral_indicator_const MeasurableSet.of_discrete, ENNReal.toReal_mul, measureReal_def]
  simp

/-- If every run is good (`ok = univ`), the output probability of `t` is the inclusion
probability of `t` divided by `M`. -/
theorem attempt_some_of_ok_univ (P : Measure Ω) (S : Ω → Finset T) {M : ℕ}
    (hM : ∀ ω, (S ω).card ≤ M) (t : T) :
    (attemptLaw P S Set.univ M).real {some t} = P.real {ω | t ∈ S ω} / M := by
  rw [attempt_some P S Set.univ (fun ω _ => hM ω) t, Set.univ_inter]
  ring

/-- **C-1, corollary.** If `t` is included with probability `p > 0`, one attempt outputs `t`
with probability `(p / M) * (1 - a t)`, where `a t = P ({t ∈ S} \ ok) / p` is the conditional
abort probability given `t ∈ S`. -/
theorem attempt_some_of_inclusion (P : Measure Ω) [IsFiniteMeasure P] (S : Ω → Finset T)
    (ok : Set Ω) {M : ℕ} (hM : ∀ ω ∈ ok, (S ω).card ≤ M) {p : ℝ} (hp : 0 < p) (t : T)
    (hincl : P.real {ω | t ∈ S ω} = p) :
    (attemptLaw P S ok M).real {some t}
      = (p / M) * (1 - P.real ({ω | t ∈ S ω} \ ok) / p) := by
  have hsplit : P.real ({ω | t ∈ S ω} ∩ ok) + P.real ({ω | t ∈ S ω} \ ok) = p := by
    rw [measureReal_inter_add_sdiff MeasurableSet.of_discrete, hincl]
  have hinter : P.real ({ω | t ∈ S ω} ∩ ok) = p - P.real ({ω | t ∈ S ω} \ ok) := by linarith
  rw [attempt_some P S ok hM t, Set.inter_comm ok, hinter]
  have hp' : p ≠ 0 := hp.ne'
  field_simp

/-- **C-1, corollary.** If no run aborts and `t` is included with probability `p`, one attempt
outputs `t` with probability exactly `p / M`.  In particular, all `t` with the same inclusion
probability are output with the same probability: conditional on success the output is exactly
uniform on such a target set. -/
theorem attempt_some_of_inclusion_of_ok_univ (P : Measure Ω) (S : Ω → Finset T) {M : ℕ}
    (hM : ∀ ω, (S ω).card ≤ M) {p : ℝ} (t : T) (hincl : P.real {ω | t ∈ S ω} = p) :
    (attemptLaw P S Set.univ M).real {some t} = p / M := by
  rw [attempt_some_of_ok_univ P S hM t, hincl]

/-- The output law of one attempt is a probability measure (for `0 < M`). -/
theorem isProbabilityMeasure_attemptLaw (P : Measure Ω) [IsProbabilityMeasure P]
    (S : Ω → Finset T) (ok : Set Ω) {M : ℕ} (hM0 : 0 < M) :
    IsProbabilityMeasure (attemptLaw P S ok M) := by
  have : Nonempty (Fin M) := ⟨⟨0, hM0⟩⟩
  have hmeas : Measurable (fun p : Ω × Fin M => attemptOut S ok p.1 p.2) := Measurable.of_discrete
  exact (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 inferInstance

end Attempt

/-! ## C-2: the total-variation consequence -/

section TV

variable {T : Type*} [Fintype T]

/-- Lower bound on the normalising constant. -/
theorem sum_out_ge {c η : ℝ} (hc : 0 < c) (a : T → ℝ) (haη : ∀ t, a t ≤ η) :
    c * Fintype.card T * (1 - η) ≤ ∑ t, c * (1 - a t) := by
  have h : ∑ _t : T, c * (1 - η) ≤ ∑ t, c * (1 - a t) :=
    Finset.sum_le_sum fun t _ => by
      have := haη t
      exact mul_le_mul_of_nonneg_left (by linarith) hc.le
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  linarith

/-- Upper bound on the normalising constant. -/
theorem sum_out_le {c : ℝ} (hc : 0 < c) (a : T → ℝ) (ha0 : ∀ t, 0 ≤ a t) :
    ∑ t, c * (1 - a t) ≤ c * Fintype.card T := by
  have h : ∑ t, c * (1 - a t) ≤ ∑ _t : T, c :=
    Finset.sum_le_sum fun t _ => by
      have := ha0 t
      nlinarith
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  linarith

/-- The lower bound on the normalising constant is positive. -/
theorem sum_out_lower_pos [Nonempty T] {c η : ℝ} (hc : 0 < c) (hη1 : η < 1) :
    0 < c * Fintype.card T * (1 - η) := by
  have hn : (0 : ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
  have : 0 < 1 - η := by linarith
  positivity

/-- The normalising constant is positive. -/
theorem sum_out_pos [Nonempty T] {c η : ℝ} (hc : 0 < c) (hη1 : η < 1) (a : T → ℝ)
    (haη : ∀ t, a t ≤ η) : 0 < ∑ t, c * (1 - a t) :=
  lt_of_lt_of_le (sum_out_lower_pos hc hη1) (sum_out_ge hc a haη)

/-- Each normalised output probability is at least `(1 - η) / |T|`. -/
theorem out_div_ge [Nonempty T] {c η : ℝ} (hc : 0 < c) (hη1 : η < 1) (a : T → ℝ)
    (ha0 : ∀ t, 0 ≤ a t) (haη : ∀ t, a t ≤ η) (t : T) :
    (1 - η) / Fintype.card T ≤ c * (1 - a t) / ∑ s, c * (1 - a s) := by
  have hn : (0 : ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
  have hZ := sum_out_pos hc hη1 a haη
  have hZle := sum_out_le hc a ha0
  rw [div_le_div_iff₀ hn hZ]
  have h1 : (1 - η) * ∑ s, c * (1 - a s) ≤ (1 - η) * (c * Fintype.card T) :=
    mul_le_mul_of_nonneg_left hZle (by linarith)
  have h2 : (1 - η) * (c * Fintype.card T) ≤ c * (1 - a t) * Fintype.card T := by
    have := haη t
    have hcn : 0 < c * Fintype.card T := by positivity
    nlinarith
  linarith

/-- **C-2.** If the output probabilities are `c * (1 - a t)` with `0 ≤ a t ≤ η < 1`, then the
output law conditioned on success is within total variation distance `η` of uniform. -/
theorem tv_le [Nonempty T] {c η : ℝ} (hc : 0 < c) (hη0 : 0 ≤ η) (hη1 : η < 1) (a : T → ℝ)
    (ha0 : ∀ t, 0 ≤ a t) (haη : ∀ t, a t ≤ η) :
    (1 / 2) * ∑ t, |c * (1 - a t) / (∑ s, c * (1 - a s)) - 1 / Fintype.card T| ≤ η := by
  have hn : (0 : ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
  have hZ := sum_out_pos hc hη1 a haη
  set Z := ∑ s, c * (1 - a s) with hZdef
  -- pointwise: `|x| ≤ x + 2η/n` because `x ≥ -η/n`
  have hpt : ∀ t, |c * (1 - a t) / Z - 1 / Fintype.card T|
      ≤ (c * (1 - a t) / Z - 1 / Fintype.card T) + 2 * η / Fintype.card T := by
    intro t
    have hlow := out_div_ge hc hη1 a ha0 haη t
    rw [← hZdef] at hlow
    have hηn : 0 ≤ 2 * η / Fintype.card T := by positivity
    have e1 : (1 - η) / (Fintype.card T : ℝ) = 1 / Fintype.card T - η / Fintype.card T := by ring
    have e2 : 2 * η / (Fintype.card T : ℝ) = 2 * (η / Fintype.card T) := by ring
    rw [abs_le]
    constructor <;> linarith
  have hsum : ∑ t, ((c * (1 - a t) / Z - 1 / Fintype.card T) + 2 * η / Fintype.card T)
      = 2 * η := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, ← hZdef]
    field_simp
    ring
  have := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hpt t
  rw [hsum] at this
  linarith

/-- **C-2**, all three claims in one statement. -/
theorem tv_bound [Nonempty T] {c η : ℝ} (hc : 0 < c) (hη0 : 0 ≤ η) (hη1 : η < 1) (a : T → ℝ)
    (ha0 : ∀ t, 0 ≤ a t) (haη : ∀ t, a t ≤ η) :
    c * Fintype.card T * (1 - η) ≤ ∑ t, c * (1 - a t) ∧
      0 < c * Fintype.card T * (1 - η) ∧
      (1 / 2) * ∑ t, |c * (1 - a t) / (∑ s, c * (1 - a s)) - 1 / Fintype.card T| ≤ η :=
  ⟨sum_out_ge hc a haη, sum_out_lower_pos hc hη1, tv_le hc hη0 hη1 a ha0 haη⟩

end TV

/-! ## C-3: repetition until the first success -/

section Repetition

variable {T : Type*}

/-- The output of `R` attempts: the first `some`, or `none` if every attempt fails. -/
def firstSome : {R : ℕ} → (Fin R → Option T) → Option T
  | 0, _ => none
  | _ + 1, x =>
    match x 0 with
    | some t => some t
    | none => firstSome fun i => x i.succ

theorem firstSome_zero (x : Fin 0 → Option T) : firstSome x = none := rfl

theorem firstSome_succ_of_some {R : ℕ} (x : Fin (R + 1) → Option T) {t : T} (h : x 0 = some t) :
    firstSome x = some t := by
  rw [firstSome, h]

theorem firstSome_succ_of_none {R : ℕ} (x : Fin (R + 1) → Option T) (h : x 0 = none) :
    firstSome x = firstSome fun i => x i.succ := by
  rw [firstSome, h]

/-- `firstSome x = none` iff every attempt fails. -/
theorem firstSome_eq_none_iff {R : ℕ} (x : Fin R → Option T) :
    firstSome x = none ↔ ∀ k, x k = none := by
  induction R with
  | zero => exact ⟨fun _ k => k.elim0, fun _ => rfl⟩
  | succ R ih =>
    cases h : x 0 with
    | some u =>
      rw [firstSome_succ_of_some x h]
      constructor
      · intro hu
        exact absurd hu (Option.some_ne_none u)
      · intro hall
        rw [hall 0] at h
        exact absurd h.symm (Option.some_ne_none u)
    | none =>
      rw [firstSome_succ_of_none x h, ih]
      constructor
      · intro hall k
        rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
        · exact h
        · exact hall k'
      · intro hall k
        exact hall k.succ

/-- `firstSome x = some t` iff some attempt outputs `t` and all earlier attempts fail. -/
theorem firstSome_eq_some_iff {R : ℕ} (x : Fin R → Option T) (t : T) :
    firstSome x = some t ↔ ∃ k, x k = some t ∧ ∀ j, j < k → x j = none := by
  induction R with
  | zero =>
    rw [firstSome_zero]
    constructor
    · intro h
      exact absurd h.symm (Option.some_ne_none t)
    · rintro ⟨k, -⟩
      exact k.elim0
  | succ R ih =>
    cases h : x 0 with
    | some u =>
      rw [firstSome_succ_of_some x h]
      constructor
      · intro hu
        exact ⟨0, h.trans hu, fun j hj => absurd hj (Fin.not_lt_zero j)⟩
      · rintro ⟨k, hk, hmin⟩
        rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
        · rw [h] at hk
          exact hk
        · have h0 := hmin 0 (Fin.succ_pos k')
          rw [h] at h0
          exact absurd h0 (Option.some_ne_none u)
    | none =>
      rw [firstSome_succ_of_none x h, ih]
      constructor
      · rintro ⟨k, hk, hmin⟩
        refine ⟨k.succ, hk, fun j hj => ?_⟩
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · exact h
        · exact hmin j' (Fin.succ_lt_succ_iff.1 hj)
      · rintro ⟨k, hk, hmin⟩
        rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
        · rw [h] at hk
          exact absurd hk.symm (Option.some_ne_none t)
        · exact ⟨k', hk, fun j hj => hmin j.succ (Fin.succ_lt_succ_iff.2 hj)⟩

/-- The event "the attempts before `k` fail and attempt `k` outputs `t`", as a box. -/
def firstAt {R : ℕ} (k : Fin R) (t : T) : Set (Fin R → Option T) :=
  Set.univ.pi fun j => if j < k then {none} else if j = k then {some t} else Set.univ

theorem mem_firstAt {R : ℕ} (k : Fin R) (t : T) (x : Fin R → Option T) :
    x ∈ firstAt k t ↔ x k = some t ∧ ∀ j, j < k → x j = none := by
  constructor
  · intro hx
    refine ⟨?_, fun j hj => ?_⟩
    · have := hx k (Set.mem_univ k)
      simpa using this
    · have := hx j (Set.mem_univ j)
      simpa [hj] using this
  · rintro ⟨hk, hmin⟩ j -
    by_cases h1 : j < k
    · simpa [h1] using hmin j h1
    · by_cases h2 : j = k
      · subst h2
        simpa using hk
      · simp [h1, h2]

variable (μ : Measure (Option T)) [IsProbabilityMeasure μ]

/-- The probability of a box under the product measure, in real form. -/
theorem measureReal_pi_univ_pi {R : ℕ} (s : Fin R → Set (Option T)) :
    (Measure.pi fun _ : Fin R => μ).real (Set.univ.pi s) = ∏ i, μ.real (s i) := by
  rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

/-- **C-3.** All `R` attempts fail with probability `f ^ R`, `f = μ {none}`. -/
theorem repeat_none (R : ℕ) :
    (Measure.pi fun _ : Fin R => μ).real {x | firstSome x = none} = μ.real {none} ^ R := by
  have hset : {x : Fin R → Option T | firstSome x = none} = Set.univ.pi fun _ => {none} := by
    ext x
    change firstSome x = none ↔ _
    rw [firstSome_eq_none_iff]
    exact ⟨fun h k _ => h k, fun h k => h k (Set.mem_univ k)⟩
  rw [hset, measureReal_pi_univ_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem measureReal_firstAt {R : ℕ} (k : Fin R) (t : T) :
    (Measure.pi fun _ : Fin R => μ).real (firstAt k t)
      = μ.real {none} ^ (k : ℕ) * μ.real {some t} := by
  have hfun : ∀ j : Fin R,
      μ.real (if j < k then {none} else if j = k then {some t} else Set.univ)
        = (if j < k then μ.real {none} else 1) * (if j = k then μ.real {some t} else 1) := by
    intro j
    by_cases h1 : j < k
    · simp [h1, h1.ne]
    · by_cases h2 : j = k
      · simp [h2]
      · simp [h1, h2]
  rw [firstAt, measureReal_pi_univ_pi]
  simp_rw [hfun]
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite, Finset.prod_const,
    Finset.prod_const_one, mul_one, Finset.filter_gt_eq_Iio, Fin.card_Iio]
  simp

/-- **C-3.** The output is `some t` with probability `μ {some t} * (1 + f + ⋯ + f ^ (R-1))`. -/
theorem repeat_some (R : ℕ) (t : T) :
    (Measure.pi fun _ : Fin R => μ).real {x | firstSome x = some t}
      = μ.real {some t} * ∑ k ∈ Finset.range R, μ.real {none} ^ k := by
  have hset : {x : Fin R → Option T | firstSome x = some t} = ⋃ k, firstAt k t := by
    ext x
    change firstSome x = some t ↔ _
    rw [firstSome_eq_some_iff, Set.mem_iUnion]
    exact exists_congr fun k => (mem_firstAt k t x).symm
  have hdisj : Pairwise (Function.onFun Disjoint fun k : Fin R => firstAt k t) := by
    intro k k' hkk'
    change Disjoint (firstAt k t) (firstAt k' t)
    rw [Set.disjoint_left]
    intro x hx hx'
    rw [mem_firstAt] at hx hx'
    rcases lt_or_gt_of_ne hkk' with h | h
    · have := hx'.2 k h
      rw [hx.1] at this
      exact Option.some_ne_none t this
    · have := hx.2 k' h
      rw [hx'.1] at this
      exact Option.some_ne_none t this
  have hmeas : ∀ k : Fin R, MeasurableSet (firstAt k t) := fun k =>
    MeasurableSet.univ_pi fun _ => MeasurableSet.of_discrete
  rw [hset, measureReal_iUnion_fintype hdisj hmeas]
  simp_rw [measureReal_firstAt]
  rw [← Finset.sum_mul, mul_comm, Fin.sum_univ_eq_sum_range (fun k => μ.real {none} ^ k) R]

/-- **C-3**, closed form: `Pr[output = some t] = μ {some t} * (1 - f ^ R) / (1 - f)`. -/
theorem repeat_some_geom (R : ℕ) (t : T) (hf : μ.real {none} < 1) :
    (Measure.pi fun _ : Fin R => μ).real {x | firstSome x = some t}
      = μ.real {some t} * ((1 - μ.real {none} ^ R) / (1 - μ.real {none})) := by
  have h1f : 1 - μ.real {none} ≠ 0 := by linarith
  rw [repeat_some, ← geom_sum_mul_neg (μ.real {none}) R, mul_div_assoc, div_self h1f, mul_one]

/-- **C-3**, total-variation consequence.  If one attempt outputs `t` with probability
`c * (1 - a t)`, `0 ≤ a t ≤ η < 1`, then the output of `R` attempts (`none` if all fail) is
within total variation distance `η + f ^ R` of the uniform law on `T`, where `f = μ {none}`. -/
theorem repeat_tv_le [Fintype T] [Nonempty T] {c η : ℝ} (hc : 0 < c) (hη0 : 0 ≤ η)
    (hη1 : η < 1) (a : T → ℝ) (ha0 : ∀ t, 0 ≤ a t) (haη : ∀ t, a t ≤ η)
    (hμ : ∀ t, μ.real {some t} = c * (1 - a t)) (R : ℕ) :
    (1 / 2) * ((Measure.pi fun _ : Fin R => μ).real {x | firstSome x = none}
        + ∑ t, |(Measure.pi fun _ : Fin R => μ).real {x | firstSome x = some t}
            - 1 / Fintype.card T|)
      ≤ η + μ.real {none} ^ R := by
  have hf0 : 0 ≤ μ.real {none} := measureReal_nonneg
  have hZpos : 0 < ∑ t, c * (1 - a t) := sum_out_pos hc hη1 a haη
  have htot : μ.real {none} + ∑ t, c * (1 - a t) = 1 := by
    have h := sum_measureReal_singleton (μ := μ) (Finset.univ : Finset (Option T))
    rw [Fintype.sum_option, Finset.coe_univ, probReal_univ] at h
    simp_rw [hμ] at h
    exact h
  have hfR : 0 ≤ μ.real {none} ^ R := pow_nonneg hf0 R
  have hG : (∑ k ∈ Finset.range R, μ.real {none} ^ k) * (∑ t, c * (1 - a t))
      = 1 - μ.real {none} ^ R := by
    have h := geom_sum_mul_neg (μ.real {none}) R
    rwa [show 1 - μ.real {none} = ∑ t, c * (1 - a t) by linarith] at h
  have hsome : ∀ t, (Measure.pi fun _ : Fin R => μ).real {x | firstSome x = some t}
      = c * (1 - a t) / (∑ s, c * (1 - a s)) * (1 - μ.real {none} ^ R) := by
    intro t
    rw [repeat_some, hμ, ← hG]
    field_simp
  rw [repeat_none]
  simp_rw [hsome]
  have hpt : ∀ t, |c * (1 - a t) / (∑ s, c * (1 - a s)) * (1 - μ.real {none} ^ R)
        - 1 / Fintype.card T|
      ≤ |c * (1 - a t) / (∑ s, c * (1 - a s)) - 1 / Fintype.card T|
        + c * (1 - a t) / (∑ s, c * (1 - a s)) * μ.real {none} ^ R := by
    intro t
    have hq : 0 ≤ c * (1 - a t) / (∑ s, c * (1 - a s)) := by
      have := haη t
      exact div_nonneg (mul_nonneg hc.le (by linarith)) hZpos.le
    have hsplit : c * (1 - a t) / (∑ s, c * (1 - a s)) * (1 - μ.real {none} ^ R)
          - 1 / Fintype.card T
        = (c * (1 - a t) / (∑ s, c * (1 - a s)) - 1 / Fintype.card T)
          - c * (1 - a t) / (∑ s, c * (1 - a s)) * μ.real {none} ^ R := by ring
    rw [hsplit]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (mul_nonneg hq hfR)]
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hpt t
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, div_self hZpos.ne', one_mul]
    at hsum
  have htv := tv_le hc hη0 hη1 a ha0 haη
  linarith

end Repetition

/-! ## End to end: `R` attempts of the size-weighted sampler -/

section EndToEnd

variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
variable {T : Type*} [Fintype T] [Nonempty T]

/-- **C-1 + C-2 + C-3 combined.**  Suppose every `t : T` is included in the random terminal set
with the same probability `p > 0`, that runs which do not abort produce at most `M` terminals,
and that conditional on `t ∈ S` the run aborts with probability at most `η < 1`
(`P ({t ∈ S} \ ok) ≤ η * p`).  Then the output of `R` independent attempts (`none` if all of
them fail) is within total variation distance `η + f ^ R` of the uniform law on `T`, where `f`
is the failure probability of a single attempt. -/
theorem sampler_tv_le (P : Measure Ω) [IsProbabilityMeasure P] (S : Ω → Finset T) (ok : Set Ω)
    {M : ℕ} (hM0 : 0 < M) (hM : ∀ ω ∈ ok, (S ω).card ≤ M) {p η : ℝ} (hp : 0 < p)
    (hη0 : 0 ≤ η) (hη1 : η < 1) (hincl : ∀ t, P.real {ω | t ∈ S ω} = p)
    (habort : ∀ t, P.real ({ω | t ∈ S ω} \ ok) ≤ η * p) (R : ℕ) :
    (1 / 2) * ((Measure.pi fun _ : Fin R => attemptLaw P S ok M).real {x | firstSome x = none}
        + ∑ t, |(Measure.pi fun _ : Fin R => attemptLaw P S ok M).real
              {x | firstSome x = some t} - 1 / Fintype.card T|)
      ≤ η + (attemptLaw P S ok M).real {none} ^ R := by
  have hprob : IsProbabilityMeasure (attemptLaw P S ok M) :=
    isProbabilityMeasure_attemptLaw P S ok hM0
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM0
  refine repeat_tv_le (attemptLaw P S ok M) (c := p / M) (div_pos hp hMpos) hη0 hη1
    (fun t => P.real ({ω | t ∈ S ω} \ ok) / p) (fun t => div_nonneg measureReal_nonneg hp.le)
    (fun t => (div_le_iff₀ hp).2 (habort t))
    (fun t => attempt_some_of_inclusion P S ok hM hp t (hincl t)) R

omit [Nonempty T] in
/-- In the setting of `sampler_tv_le`, a single attempt fails with probability at most
`1 - (p / M) * |T| * (1 - η)`. -/
theorem attempt_none_le (P : Measure Ω) [IsProbabilityMeasure P] (S : Ω → Finset T) (ok : Set Ω)
    {M : ℕ} (hM0 : 0 < M) (hM : ∀ ω ∈ ok, (S ω).card ≤ M) {p η : ℝ} (hp : 0 < p)
    (hincl : ∀ t, P.real {ω | t ∈ S ω} = p)
    (habort : ∀ t, P.real ({ω | t ∈ S ω} \ ok) ≤ η * p) :
    (attemptLaw P S ok M).real {none} ≤ 1 - p / M * Fintype.card T * (1 - η) := by
  have hprob : IsProbabilityMeasure (attemptLaw P S ok M) :=
    isProbabilityMeasure_attemptLaw P S ok hM0
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM0
  have htot : (attemptLaw P S ok M).real {none}
      + ∑ t, p / M * (1 - P.real ({ω | t ∈ S ω} \ ok) / p) = 1 := by
    have h := sum_measureReal_singleton (μ := attemptLaw P S ok M)
      (Finset.univ : Finset (Option T))
    rw [Fintype.sum_option, Finset.coe_univ, probReal_univ] at h
    simp_rw [fun t => attempt_some_of_inclusion P S ok hM hp t (hincl t)] at h
    exact h
  have hge := sum_out_ge (c := p / M) (η := η) (div_pos hp hMpos)
    (fun t => P.real ({ω | t ∈ S ω} \ ok) / p) (fun t => (div_le_iff₀ hp).2 (habort t))
  linarith

end EndToEnd

end CountingToSampling

#print axioms CountingToSampling.attempt_some
#print axioms CountingToSampling.attempt_some_of_inclusion
#print axioms CountingToSampling.attempt_some_of_inclusion_of_ok_univ
#print axioms CountingToSampling.isProbabilityMeasure_attemptLaw
#print axioms CountingToSampling.tv_bound
#print axioms CountingToSampling.repeat_none
#print axioms CountingToSampling.repeat_some
#print axioms CountingToSampling.repeat_some_geom
#print axioms CountingToSampling.repeat_tv_le
#print axioms CountingToSampling.sampler_tv_le
#print axioms CountingToSampling.attempt_none_le
