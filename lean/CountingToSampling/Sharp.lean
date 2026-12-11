import CountingToSampling.SeriesOrder
import CountingToSampling.Subtree

/-!
# The sharp moment bound (Theorem 5.11 and Corollary 5.12)

For percolation on a weighted rooted tree `T`, a target set `S` of nodes of common weight `hq`
and `X` the number of retained nodes of `S`:

* `WTree.subMean S hq a = w(a) D(a) / hq`, the mean `m(a)` of the subtree count `X_a`;
  `WTree.wloss S hq a x`, the weighted loss `∑ (1 - ρ(v)) m(v)` over the nodes `v` of the path
  from `a` (excluded) to `x` (included).
* `Φ_le`: `E e^{s X_a} ≼ exp (m(a) s / (1 - s y / 2))` whenever `y` bounds the weighted loss of
  every path from `a` to a node of `S` (the unconditional induction of the notes, with
  `y / 2 = ζ(a)`).
* `Ψ_le`: on the event that the path from `a` to `τ` is forced,
  `E e^{s X_a} ≼ exp (m(a) s / (1 - s y / 2)) / (1 - s y / 2)²` (the conditional bound).
* **`sharp_moment_bound`** (Theorem 5.11): if `Lm` bounds the weighted loss of every root path
  to a node of `S`, then for every node `τ` and every `k`
  `E[X^k ; τ retained] ≤ (k + 1)! (B* / 2)^k Pr[τ retained]`, `B* = μ + Lm`.
* `sharp_moment_bound_uncond`: `E[X^k] ≤ k! [s^k] exp (μ s / (1 - s Lm / 2))`.
* `sharp_mgf_bound`: `E[e^{sX} ; τ retained] ≤ (1 - s B* / 2)⁻² Pr[τ retained]` for
  `0 ≤ s < 2 / B*`.
* Corollary 5.12: `sharp_tail_bound_theta` (`e^{-2θM/B*} / (1 - θ)²`), `sharp_tail_bound`
  (`4 e^{-M/B*}`), `sharp_tail_bound_large` (`(e M / B*)² e^{-2M/B*}` for `M ≥ B*`) and
  `sharp_total_tail_bound` (`4 e^{-M/B̄}` for the total size of a family of target sets).

The target set need not lie at one depth.  The step of the unconditional induction is
`PS.coin_step`, which is derived from Lemma 5.10 (`PS.tel`); Lemma 5.9 of the notes is not
used (it is proved as `PS.one_coin` in `SeriesExplicit.lean`).
-/

open MeasureTheory ProbabilityTheory PowerSeries
open scoped BigOperators unitInterval

noncomputable section

namespace CountingToSampling

variable {N : Type*}

namespace WTree

open Classical PS

variable (T : WTree N) [Fintype N]

/-! ## Subtree means and weighted losses -/

/-- The subtree mean `m(a) = w(a) D(a) / hq`. -/
def subMean (S : Finset N) (hq : ℝ) (a : N) : ℝ := T.w a * (T.desc S a : ℝ) / hq

/-- The weighted loss of the path from `a` (excluded) down to `x` (included). -/
def wloss (S : Finset N) (hq : ℝ) (a x : N) : ℝ :=
  ∑ v ∈ (T.path x).filter (fun v => T.Anc a v ∧ v ≠ a), (1 - T.ρ v) * T.subMean S hq v

variable {S : Finset N} {hq : ℝ}

omit [Fintype N] in
lemma subMean_nonneg (hq0 : 0 < hq) (a : N) : 0 ≤ T.subMean S hq a :=
  div_nonneg (mul_nonneg (T.w_pos a).le (Nat.cast_nonneg _)) hq0.le

lemma wloss_nonneg (hq0 : 0 < hq) (a x : N) : 0 ≤ T.wloss S hq a x :=
  Finset.sum_nonneg fun v _ =>
    mul_nonneg (sub_nonneg.2 (T.ρ_mem v).2) (T.subMean_nonneg hq0 v)

lemma wloss_child {a c x : N} (hc : c ∈ T.children a) (hx : T.Anc c x) :
    T.wloss S hq a x = (1 - T.ρ c) * T.subMean S hq c + T.wloss S hq c x := by
  rw [wloss, T.path_filter_child hc hx, Finset.sum_insert (T.not_mem_path_filter_self c x),
    wloss]

lemma wloss_root (x : N) :
    T.wloss S hq T.root x
      = ∑ v ∈ (T.path x).erase T.root, (1 - T.ρ v) * T.subMean S hq v := by
  rw [wloss]
  congr 1
  rw [← Finset.filter_ne']
  exact Finset.filter_congr fun v _ => ⟨fun h => h.2, fun h => ⟨T.anc_root v, h⟩⟩

omit [Fintype N] in
lemma subMean_root : T.subMean S hq T.root = (S.card : ℝ) * T.w T.root / hq := by
  have hd : T.desc S T.root = S.card := by
    unfold desc
    rw [Finset.filter_true_of_mem fun x _ => T.anc_root x]
  rw [subMean, hd, mul_comm]

/-- `m(a) = 1[a ∈ S] + ∑_{c child of a} ρ(c) m(c)`. -/
lemma subMean_rec (hq0 : 0 < hq) (hw : ∀ x ∈ S, T.w x = hq) (a : N) :
    T.subMean S hq a = (if a ∈ S then (1 : ℝ) else 0)
      + ∑ c ∈ T.children a, T.ρ c * T.subMean S hq c := by
  have hterm : ∀ c ∈ T.children a, T.ρ c * T.subMean S hq c = T.w a * (T.desc S c : ℝ) / hq := by
    intro c hc
    have hwc := (T.w_pos c).ne'
    unfold ρ subMean
    rw [(T.mem_children.1 hc).1]
    field_simp
  rw [Finset.sum_congr rfl hterm, subMean, T.desc_rec S a, ← Finset.sum_div, ← Finset.mul_sum]
  by_cases ha : a ∈ S
  · simp only [ha, ↓reduceIte]
    rw [mul_add, add_div, mul_one, hw a ha, div_self hq0.ne']
  · simp only [ha, ↓reduceIte, zero_add]

/-- The budget of a child: if `y` bounds the weighted losses below `a`, then
`y - (1 - ρ(c)) m(c)` is nonnegative and bounds the weighted losses below the child `c`. -/
lemma child_budget (hq0 : 0 < hq) {a c : N} (hc : c ∈ T.children a) {y : ℝ} (hy : 0 ≤ y)
    (hloss : ∀ x ∈ S, T.Anc a x → T.wloss S hq a x ≤ y) :
    0 ≤ y - (1 - T.ρ c) * T.subMean S hq c ∧
      ∀ x ∈ S, T.Anc c x → T.wloss S hq c x ≤ y - (1 - T.ρ c) * T.subMean S hq c := by
  have hall : ∀ x ∈ S, T.Anc c x → T.wloss S hq c x ≤ y - (1 - T.ρ c) * T.subMean S hq c := by
    intro x hx hcx
    have h := hloss x hx (T.anc_trans (T.anc_of_mem_children hc) hcx)
    rw [T.wloss_child hc hcx] at h
    linarith
  refine ⟨?_, hall⟩
  by_cases hd : T.desc S c = 0
  · rw [subMean, hd, Nat.cast_zero, mul_zero, zero_div, mul_zero, sub_zero]
    exact hy
  · have hne : (S.filter fun x => T.Anc c x).Nonempty := by
      rw [← Finset.card_pos]
      exact Nat.pos_of_ne_zero hd
    obtain ⟨x, hx⟩ := hne
    obtain ⟨hxS, hcx⟩ := Finset.mem_filter.1 hx
    exact (T.wloss_nonneg hq0 c x).trans (hall x hxS hcx)

/-! ## The two inductions -/

omit [Fintype N] in
lemma K_nonneg (a : N) : (0 : ℝ⟦X⟧) ≼ (if a ∈ S then exp ℝ else 1) := by
  by_cases ha : a ∈ S
  · simp only [ha, ↓reduceIte]
    rw [nonneg_iff]
    intro k
    rw [coeff_exp]
    simp only [one_div, eq_ratCast, Rat.cast_inv, Rat.cast_natCast]
    positivity
  · simp only [ha, ↓reduceIte]
    exact nonneg_one

omit [Fintype N] in
lemma K_le (a : N) {y : ℝ} (hy : 0 ≤ y) :
    (if a ∈ S then exp ℝ else 1) ≼ PS.E (if a ∈ S then (1 : ℝ) else 0) (y / 2) := by
  by_cases ha : a ∈ S
  · simp only [ha, ↓reduceIte]
    exact exp_le_E hy
  · simp only [ha, ↓reduceIte]
    rw [E_zero]
    exact Le.rfl' 1

lemma factor_nonneg (c : N) : (0 : ℝ⟦X⟧) ≼ C (1 - T.ρ c) + C (T.ρ c) * T.Φ S c :=
  nonneg_add (nonneg_C (sub_nonneg.2 (T.ρ_mem c).2))
    (nonneg_mul (nonneg_C (T.ρ_mem c).1) (nonneg_iff.2 (T.coeff_Φ_nonneg S c)))

/-- The factor of a child, given the bound for the child. -/
lemma child_factor_le (hq0 : 0 < hq) {a c : N} (hc : c ∈ T.children a) {y : ℝ} (hy : 0 ≤ y)
    (hloss : ∀ x ∈ S, T.Anc a x → T.wloss S hq a x ≤ y)
    (ih : ∀ y' : ℝ, 0 ≤ y' → (∀ x ∈ S, T.Anc c x → T.wloss S hq c x ≤ y') →
      T.Φ S c ≼ PS.E (T.subMean S hq c) (y' / 2)) :
    C (1 - T.ρ c) + C (T.ρ c) * T.Φ S c ≼ PS.E (T.ρ c * T.subMean S hq c) (y / 2) := by
  obtain ⟨hy', hloss'⟩ := T.child_budget hq0 hc hy hloss
  have h := coin_step (T.ρ_mem c).1 (T.ρ_mem c).2 (T.subMean_nonneg hq0 c) hy'
    (ih _ hy' hloss')
  have e : y - (1 - T.ρ c) * T.subMean S hq c + (1 - T.ρ c) * T.subMean S hq c = y := by ring
  rwa [e] at h

/-- **The unconditional bound**: `E e^{s X_a} ≼ exp (m(a) s / (1 - s y / 2))` if `y` bounds
the weighted loss of every path from `a` to a node of `S`. -/
theorem Φ_le (hq0 : 0 < hq) (hw : ∀ x ∈ S, T.w x = hq) (a : N) :
    ∀ y : ℝ, 0 ≤ y → (∀ x ∈ S, T.Anc a x → T.wloss S hq a x ≤ y) →
      T.Φ S a ≼ PS.E (T.subMean S hq a) (y / 2) := by
  refine T.children_induction (P := fun a => ∀ y : ℝ, 0 ≤ y →
    (∀ x ∈ S, T.Anc a x → T.wloss S hq a x ≤ y) → T.Φ S a ≼ PS.E (T.subMean S hq a) (y / 2)) ?_ a
  intro a ih y hy hloss
  rw [T.Φ_rec S a, T.subMean_rec hq0 hw a, E_add, E_sum]
  exact Le.mul (K_nonneg (S := S) a) (nonneg_prod _ _ fun c _ => T.factor_nonneg c) (K_le (S := S) a hy)
    (Le.prod _ _ _ (fun c _ => T.factor_nonneg c)
      fun c hc => T.child_factor_le hq0 hc hy hloss (ih c hc))

/-- The probability that the coins of the path of `τ` strictly below `a` are all `true`. -/
def pp (a τ : N) : ℝ := ∏ v ∈ (T.path τ).filter (fun v => T.Anc a v ∧ v ≠ a), T.ρ v

lemma pp_nonneg (a τ : N) : 0 ≤ T.pp a τ := Finset.prod_nonneg fun v _ => (T.ρ_mem v).1

lemma pp_self (τ : N) : T.pp τ τ = 1 := by
  rw [pp, T.path_filter_self, Finset.prod_empty]

lemma pp_child {a c τ : N} (hc : c ∈ T.children a) (hcτ : T.Anc c τ) :
    T.pp a τ = T.ρ c * T.pp c τ := by
  rw [pp, T.path_filter_child hc hcτ, Finset.prod_insert (T.not_mem_path_filter_self c τ), pp]

/-- `pp root τ` is the probability that `τ` is retained. -/
lemma pp_root (τ : N) : T.pp T.root τ = T.coins.real {ω | T.Retained ω τ} := by
  have hset : (T.path τ).filter (fun v => T.Anc T.root v ∧ v ≠ T.root)
      = (T.path τ).erase T.root := by
    rw [← Finset.filter_ne']
    exact Finset.filter_congr fun v _ => ⟨fun h => h.2, fun h => ⟨T.anc_root v, h⟩⟩
  rw [T.retained_eq, T.coins_E, pp, hset, Finset.prod_erase _ T.ρ_root]

/-- **The conditional bound**: on the event that the path from `a = par^[i] τ` down to `τ` is
forced, `E e^{s X_a} ≼ Pr[forced] · exp (m(a) s / (1 - s y / 2)) / (1 - s y / 2)²`. -/
theorem Ψ_le (hq0 : 0 < hq) (hw : ∀ x ∈ S, T.w x = hq) (τ : N) (i : ℕ) :
    ∀ y : ℝ, 0 ≤ y → (∀ x ∈ S, T.Anc (T.par^[i] τ) x → T.wloss S hq (T.par^[i] τ) x ≤ y) →
      T.Ψ S (T.par^[i] τ) τ
        ≼ C (T.pp (T.par^[i] τ) τ) * G (T.subMean S hq (T.par^[i] τ)) y := by
  induction i with
  | zero =>
    intro y hy hloss
    rw [Function.iterate_zero, id] at hloss ⊢
    rw [T.Ψ_self, T.pp_self, map_one, one_mul]
    exact (T.Φ_le hq0 hw τ y hy hloss).trans (E_le_G (T.subMean_nonneg hq0 τ) hy)
  | succ i ih =>
    intro y hy hloss
    by_cases hroot : T.par^[i] τ = T.root
    · have e : T.par^[i + 1] τ = T.par^[i] τ := by
        rw [Function.iterate_succ_apply', hroot, T.par_root]
      rw [e] at hloss ⊢
      exact ih y hy hloss
    · have e : T.par^[i + 1] τ = T.par (T.par^[i] τ) := Function.iterate_succ_apply' _ _ _
      rw [e] at hloss ⊢
      generalize hc₀ : T.par^[i] τ = c₀ at hroot hloss ih ⊢
      have hτ : T.Anc c₀ τ := ⟨i, hc₀⟩
      have hmem : c₀ ∈ T.children (T.par c₀) := T.mem_children.2 ⟨rfl, hroot⟩
      obtain ⟨hy', hloss'⟩ := T.child_budget hq0 hmem hy hloss
      have hIH := ih _ hy' hloss'
      set a := T.par c₀ with ha
      set m₀ := T.subMean S hq c₀ with hm₀
      set ρ₀ := T.ρ c₀ with hρ₀
      set b := ∑ c ∈ (T.children a).erase c₀, T.ρ c * T.subMean S hq c with hb
      set κ : ℝ := if a ∈ S then 1 else 0 with hκ
      have hb0 : 0 ≤ b := Finset.sum_nonneg fun c _ =>
        mul_nonneg (T.ρ_mem c).1 (T.subMean_nonneg hq0 c)
      have hκ0 : 0 ≤ κ := by
        rw [hκ]
        split_ifs <;> norm_num
      have hρ := T.ρ_mem c₀
      have hm0 : 0 ≤ m₀ := T.subMean_nonneg hq0 c₀
      -- the off-path children
      have hprod : ∏ c ∈ (T.children a).erase c₀, (C (1 - T.ρ c) + C (T.ρ c) * T.Φ S c)
          ≼ PS.E b (y / 2) := by
        rw [hb, E_sum]
        exact Le.prod _ _ _ (fun c _ => T.factor_nonneg c) fun c hc =>
          T.child_factor_le hq0 (Finset.mem_of_mem_erase hc) hy hloss (T.Φ_le hq0 hw c)
      have hprod0 : (0 : ℝ⟦X⟧) ≼ ∏ c ∈ (T.children a).erase c₀,
          (C (1 - T.ρ c) + C (T.ρ c) * T.Φ S c) :=
        nonneg_prod _ _ fun c _ => T.factor_nonneg c
      -- the child on the path
      have hlast : C ρ₀ * T.Ψ S c₀ τ ≼ C ρ₀ * (C (T.pp c₀ τ) * G m₀ (y - (1 - ρ₀) * m₀)) :=
        Le.mul (nonneg_C hρ.1) (nonneg_iff.2 (T.coeff_Ψ_nonneg S c₀ τ)) (Le.rfl' _) hIH
      have hlast0 : (0 : ℝ⟦X⟧) ≼ C ρ₀ * T.Ψ S c₀ τ :=
        nonneg_mul (nonneg_C hρ.1) (nonneg_iff.2 (T.coeff_Ψ_nonneg S c₀ τ))
      have h1 : T.Ψ S a τ
          ≼ PS.E κ (y / 2) * (PS.E b (y / 2) * (C ρ₀ * (C (T.pp c₀ τ) * G m₀ (y - (1 - ρ₀) * m₀)))) := by
        rw [T.Ψ_rec S hmem hτ]
        exact Le.mul (K_nonneg (S := S) a) (nonneg_mul hprod0 hlast0) (K_le (S := S) a hy)
          (Le.mul hprod0 hlast0 hprod hlast)
      -- the telescoping step
      have hstep := G_step (b := κ + b) hρ.1 hρ.2 hm0 hy' (add_nonneg hκ0 hb0)
      have e1 : y - (1 - ρ₀) * m₀ + (1 - ρ₀) * m₀ = y := by ring
      rw [e1] at hstep
      have h2 : PS.E κ (y / 2) * (PS.E b (y / 2) * (C ρ₀ * (C (T.pp c₀ τ) * G m₀ (y - (1 - ρ₀) * m₀))))
          = C (ρ₀ * T.pp c₀ τ) * (PS.E (κ + b) (y / 2) * G m₀ (y - (1 - ρ₀) * m₀)) := by
        rw [E_add, map_mul]
        ring
      have h3 : C (ρ₀ * T.pp c₀ τ) * (PS.E (κ + b) (y / 2) * G m₀ (y - (1 - ρ₀) * m₀))
          ≼ C (ρ₀ * T.pp c₀ τ) * G (κ + b + ρ₀ * m₀) y :=
        Le.mul (nonneg_C (mul_nonneg hρ.1 (T.pp_nonneg c₀ τ)))
          (nonneg_mul (E_nonneg (add_nonneg hκ0 hb0) (by positivity)) (G_nonneg hm0 hy'))
          (Le.rfl' _) hstep
      have hm : T.subMean S hq a = κ + b + ρ₀ * m₀ := by
        rw [T.subMean_rec hq0 hw a, ← Finset.add_sum_erase _ _ hmem]
        ring
      rw [T.pp_child hmem hτ, hm]
      exact (h1.trans (Le.of_eq h2)).trans h3

/-! ## Theorem 5.11 -/

/-- **Theorem 5.11 (sharp moment bound).**  Let all nodes of `S` have weight `hq`, let
`μ = |S| w(root) / hq` be the mean of the number `X` of retained nodes of `S`, and let `Lm`
bound the weighted path loss `∑_{v ≠ root on the path of x} (1 - ρ(v)) m(v)`,
`m(v) = w(v) D(v) / hq`, of every `x ∈ S`.  Then for every node `τ` and every `k`,
`E[X^k ; τ retained] ≤ (k + 1)! (B* / 2)^k Pr[τ retained]` with `B* = μ + Lm`. -/
theorem sharp_moment_bound {S : Finset N} {hq Lm : ℝ} (hq0 : 0 < hq)
    (hw : ∀ x ∈ S, T.w x = hq) (hLm0 : 0 ≤ Lm)
    (hLm : ∀ x ∈ S, ∑ v ∈ (T.path x).erase T.root,
      (1 - T.ρ v) * (T.w v * (T.desc S v : ℝ) / hq) ≤ Lm) (τ : N) (k : ℕ) :
    ∫ ω in {ω | T.Retained ω τ}, (T.count S ω : ℝ) ^ k ∂T.coins
      ≤ ((k + 1).factorial : ℝ) * (((S.card : ℝ) * T.w T.root / hq + Lm) / 2) ^ k
        * T.coins.real {ω | T.Retained ω τ} := by
  obtain ⟨i, hi⟩ := T.anc_root τ
  have hΨ := T.Ψ_le hq0 hw τ i Lm hLm0 (by
    intro x hx _
    rw [hi, T.wloss_root]
    exact hLm x hx)
  rw [hi, T.pp_root, T.subMean_root] at hΨ
  have hμ : 0 ≤ (S.card : ℝ) * T.w T.root / hq :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (T.w_pos _).le) hq0.le
  have hk := hΨ k
  rw [coeff_C_mul] at hk
  have hG := coeff_G_le hμ hLm0 k
  have hP : 0 ≤ T.coins.real {ω | T.Retained ω τ} := measureReal_nonneg
  have hfact : (0 : ℝ) < k.factorial := Nat.cast_pos.2 (Nat.factorial_pos k)
  rw [T.integral_retained_count_pow, Nat.factorial_succ]
  push_cast
  calc (k.factorial : ℝ) * coeff k (T.Ψ S T.root τ)
      ≤ (k.factorial : ℝ) * (T.coins.real {ω | T.Retained ω τ}
          * (((k : ℝ) + 1) * (((S.card : ℝ) * T.w T.root / hq + Lm) / 2) ^ k)) :=
        mul_le_mul_of_nonneg_left (hk.trans (mul_le_mul_of_nonneg_left hG hP)) hfact.le
    _ = ((k : ℝ) + 1) * (k.factorial : ℝ) * (((S.card : ℝ) * T.w T.root / hq + Lm) / 2) ^ k
          * T.coins.real {ω | T.Retained ω τ} := by ring

/-- **Theorem 5.11, unconditional form**: `E[X^k] ≤ k! [s^k] exp (μ s / (1 - s Lm / 2))`. -/
theorem sharp_moment_bound_uncond {S : Finset N} {hq Lm : ℝ} (hq0 : 0 < hq)
    (hw : ∀ x ∈ S, T.w x = hq) (hLm0 : 0 ≤ Lm)
    (hLm : ∀ x ∈ S, ∑ v ∈ (T.path x).erase T.root,
      (1 - T.ρ v) * (T.w v * (T.desc S v : ℝ) / hq) ≤ Lm) (k : ℕ) :
    ∫ ω, (T.count S ω : ℝ) ^ k ∂T.coins
      ≤ (k.factorial : ℝ) * coeff k (PS.E ((S.card : ℝ) * T.w T.root / hq) (Lm / 2)) := by
  have hΦ := T.Φ_le hq0 hw T.root Lm hLm0 (by
    intro x hx _
    rw [T.wloss_root]
    exact hLm x hx)
  rw [T.subMean_root] at hΦ
  have hk := hΦ k
  rw [Φ, coeff_ms] at hk
  have hfact : (0 : ℝ) < k.factorial := Nat.cast_pos.2 (Nat.factorial_pos k)
  have hint : ∫ ω, (T.count S ω : ℝ) ^ k ∂T.coins
      = ∫ ω, 1 * (T.sub S T.root ω : ℝ) ^ k ∂T.coins :=
    integral_congr_ae (ae_of_all _ fun ω => by
      show (T.count S ω : ℝ) ^ k = 1 * (T.sub S T.root ω : ℝ) ^ k
      rw [T.count_eq_sub_root, one_mul])
  rw [hint]
  have := mul_le_mul_of_nonneg_left hk hfact.le
  rwa [mul_div_cancel₀ _ hfact.ne'] at this

/-! ## Corollary 5.12: the generating function and the tails -/

/-- **The conditional generating function**: for `0 ≤ s` and `s B* / 2 < 1`,
`E[e^{sX} ; τ retained] ≤ (1 - s B* / 2)⁻² Pr[τ retained]`. -/
theorem sharp_mgf_bound {S : Finset N} {hq Lm : ℝ} (hq0 : 0 < hq)
    (hw : ∀ x ∈ S, T.w x = hq) (hLm0 : 0 ≤ Lm)
    (hLm : ∀ x ∈ S, ∑ v ∈ (T.path x).erase T.root,
      (1 - T.ρ v) * (T.w v * (T.desc S v : ℝ) / hq) ≤ Lm) (τ : N) {s : ℝ} (hs : 0 ≤ s)
    (hsB : s * (((S.card : ℝ) * T.w T.root / hq + Lm) / 2) < 1) :
    ∫ ω in {ω | T.Retained ω τ}, Real.exp (s * (T.count S ω : ℝ)) ∂T.coins
      ≤ ((1 - s * (((S.card : ℝ) * T.w T.root / hq + Lm) / 2)) ^ 2)⁻¹
        * T.coins.real {ω | T.Retained ω τ} := by
  set b := ((S.card : ℝ) * T.w T.root / hq + Lm) / 2 with hb
  set P := T.coins.real {ω | T.Retained ω τ} with hP
  have hb0 : 0 ≤ b :=
    div_nonneg (add_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (T.w_pos _).le) hq0.le)
      hLm0) (by norm_num)
  have hr0 : 0 ≤ s * b := mul_nonneg hs hb0
  have hF_nonneg : ∀ (k : ℕ) (ω : N → Bool),
      0 ≤ (s * (T.count S ω : ℝ)) ^ k / (k.factorial : ℝ) := fun k ω =>
    div_nonneg (pow_nonneg (mul_nonneg hs (Nat.cast_nonneg _)) _) (Nat.cast_nonneg _)
  have hF_int : ∀ k : ℕ,
      ∫ ω in {ω | T.Retained ω τ}, (s * (T.count S ω : ℝ)) ^ k / (k.factorial : ℝ) ∂T.coins
        ≤ ((k : ℝ) * (s * b) ^ k + (s * b) ^ k) * P := by
    intro k
    have hmom : ∫ ω in {ω | T.Retained ω τ}, (T.count S ω : ℝ) ^ k ∂T.coins
        ≤ ((k + 1).factorial : ℝ) * b ^ k * P := T.sharp_moment_bound hq0 hw hLm0 hLm τ k
    have hfk : (0 : ℝ) < k.factorial := Nat.cast_pos.2 (Nat.factorial_pos k)
    have heq : ∀ ω : N → Bool, (s * (T.count S ω : ℝ)) ^ k / (k.factorial : ℝ)
        = s ^ k / (k.factorial : ℝ) * (T.count S ω : ℝ) ^ k := fun ω => by
      rw [mul_pow]; ring
    simp_rw [heq]
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hmom (div_nonneg (pow_nonneg hs _) hfk.le)).trans
      (le_of_eq ?_)
    rw [Nat.factorial_succ, mul_pow]
    push_cast
    rw [div_mul_eq_mul_div, div_eq_iff hfk.ne']
    ring
  have hgeo : HasSum (fun k : ℕ => ((k : ℝ) * (s * b) ^ k + (s * b) ^ k) * P)
      (((1 - s * b) ^ 2)⁻¹ * P) := by
    have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := s * b)
      (by rw [Real.norm_of_nonneg hr0]; exact hsB)
    have h2 := hasSum_geometric_of_lt_one hr0 hsB
    have h3 := (h1.add h2).mul_right P
    have hne : (1 - s * b) ≠ 0 := by linarith
    have e : (s * b / (1 - s * b) ^ 2 + (1 - s * b)⁻¹) = ((1 - s * b) ^ 2)⁻¹ := by
      field_simp
      ring
    rwa [e] at h3
  have hsum : Summable fun k : ℕ =>
      ∫ ω in {ω | T.Retained ω τ}, ‖(s * (T.count S ω : ℝ)) ^ k / (k.factorial : ℝ)‖ ∂T.coins := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun ω => norm_nonneg _)
      (fun k => ?_) hgeo.summable
    simp_rw [Real.norm_of_nonneg (hF_nonneg k _)]
    exact hF_int k
  have hhas := hasSum_integral_of_summable_integral_norm
    (μ := T.coins.restrict {ω | T.Retained ω τ})
    (F := fun (k : ℕ) (ω : N → Bool) => (s * (T.count S ω : ℝ)) ^ k / (k.factorial : ℝ))
    (fun k => Integrable.of_finite) hsum
  have hexp : ∀ ω : N → Bool,
      ∑' k : ℕ, (s * (T.count S ω : ℝ)) ^ k / (k.factorial : ℝ)
        = Real.exp (s * (T.count S ω : ℝ)) := fun ω => by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (s * (T.count S ω : ℝ))).tsum_eq
  simp_rw [hexp] at hhas
  exact hasSum_le hF_int hhas hgeo

/-- Markov's inequality for `e^{sX}` on an event `G`. -/
lemma tail_of_mgf {G : Set (N → Bool)} {X : (N → Bool) → ℝ} {s c : ℝ} (hs : 0 ≤ s)
    (hmgf : ∫ ω in G, Real.exp (s * X ω) ∂T.coins ≤ c * T.coins.real G) (M : ℝ) :
    T.coins.real (G ∩ {ω | M ≤ X ω}) ≤ c * Real.exp (-(s * M)) * T.coins.real G := by
  have h1 : Real.exp (s * M) * T.coins.real (G ∩ {ω | M ≤ X ω})
      ≤ ∫ ω in G, Real.exp (s * X ω) ∂T.coins := by
    have hle : (G ∩ {ω | M ≤ X ω}).indicator (fun _ => Real.exp (s * M))
        ≤ G.indicator (fun ω => Real.exp (s * X ω)) := by
      intro ω
      by_cases hω : ω ∈ G ∩ {ω | M ≤ X ω}
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω.1]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hω.2 hs)
      · rw [Set.indicator_of_notMem hω]
        exact Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) ω
    have := integral_mono (μ := T.coins) Integrable.of_finite Integrable.of_finite hle
    rwa [integral_indicator_const _ MeasurableSet.of_discrete,
      integral_indicator MeasurableSet.of_discrete, smul_eq_mul, mul_comm] at this
  have h2 : T.coins.real (G ∩ {ω | M ≤ X ω})
      = Real.exp (-(s * M)) * (Real.exp (s * M) * T.coins.real (G ∩ {ω | M ≤ X ω})) := by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  calc T.coins.real (G ∩ {ω | M ≤ X ω})
      = Real.exp (-(s * M)) * (Real.exp (s * M) * T.coins.real (G ∩ {ω | M ≤ X ω})) := h2
    _ ≤ Real.exp (-(s * M)) * (c * T.coins.real G) :=
        mul_le_mul_of_nonneg_left (h1.trans hmgf) (Real.exp_pos _).le
    _ = c * Real.exp (-(s * M)) * T.coins.real G := by ring

/-- **Corollary 5.12, first tail.**  For `0 ≤ θ < 1` and `B* > 0`:
`Pr[X ≥ M, τ retained] ≤ e^{-2θM/B*} / (1 - θ)² · Pr[τ retained]`. -/
theorem sharp_tail_bound_theta {S : Finset N} {hq Lm : ℝ} (hq0 : 0 < hq)
    (hw : ∀ x ∈ S, T.w x = hq) (hLm0 : 0 ≤ Lm)
    (hLm : ∀ x ∈ S, ∑ v ∈ (T.path x).erase T.root,
      (1 - T.ρ v) * (T.w v * (T.desc S v : ℝ) / hq) ≤ Lm)
    (hB : 0 < (S.card : ℝ) * T.w T.root / hq + Lm) (τ : N) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) (M : ℝ) :
    T.coins.real ({ω | T.Retained ω τ} ∩ {ω | M ≤ (T.count S ω : ℝ)})
      ≤ Real.exp (-(2 * θ * M / ((S.card : ℝ) * T.w T.root / hq + Lm))) / (1 - θ) ^ 2
        * T.coins.real {ω | T.Retained ω τ} := by
  set B := (S.card : ℝ) * T.w T.root / hq + Lm with hBdef
  have hs : 0 ≤ 2 * θ / B := by positivity
  have hsB : 2 * θ / B * (B / 2) = θ := by field_simp
  have hmgf := T.sharp_mgf_bound hq0 hw hLm0 hLm τ hs (by rw [← hBdef, hsB]; exact hθ1)
  rw [← hBdef, hsB] at hmgf
  have h := T.tail_of_mgf hs hmgf M
  refine h.trans (le_of_eq ?_)
  have e : 2 * θ / B * M = 2 * θ * M / B := by ring
  rw [e]
  ring

/-- **Corollary 5.12, with `θ = 1/2`**: `Pr[X ≥ M, τ retained] ≤ 4 e^{-M/B*} Pr[τ retained]`. -/
theorem sharp_tail_bound {S : Finset N} {hq Lm : ℝ} (hq0 : 0 < hq)
    (hw : ∀ x ∈ S, T.w x = hq) (hLm0 : 0 ≤ Lm)
    (hLm : ∀ x ∈ S, ∑ v ∈ (T.path x).erase T.root,
      (1 - T.ρ v) * (T.w v * (T.desc S v : ℝ) / hq) ≤ Lm) (τ : N) (M : ℝ) :
    T.coins.real ({ω | T.Retained ω τ} ∩ {ω | M ≤ (T.count S ω : ℝ)})
      ≤ 4 * Real.exp (-M / ((S.card : ℝ) * T.w T.root / hq + Lm))
        * T.coins.real {ω | T.Retained ω τ} := by
  have hB0 : 0 ≤ (S.card : ℝ) * T.w T.root / hq + Lm :=
    add_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (T.w_pos _).le) hq0.le) hLm0
  rcases hB0.eq_or_lt with hB | hB
  · rw [← hB, div_zero, Real.exp_zero, mul_one]
    have h1 : T.coins.real ({ω | T.Retained ω τ} ∩ {ω | M ≤ (T.count S ω : ℝ)})
        ≤ T.coins.real {ω | T.Retained ω τ} := measureReal_mono Set.inter_subset_left
    have h2 : 0 ≤ T.coins.real {ω | T.Retained ω τ} := measureReal_nonneg
    linarith
  · have h := T.sharp_tail_bound_theta hq0 hw hLm0 hLm hB τ (θ := 1 / 2) (by norm_num)
      (by norm_num) M
    refine h.trans (le_of_eq ?_)
    have e : -(2 * (1 / 2) * M / ((S.card : ℝ) * T.w T.root / hq + Lm))
        = -M / ((S.card : ℝ) * T.w T.root / hq + Lm) := by ring
    have e' : ((1 : ℝ) - 1 / 2) ^ 2 = 1 / 4 := by norm_num
    rw [e, e']
    ring

/-- **Corollary 5.12, second tail.**  For `M ≥ B* > 0`:
`Pr[X ≥ M, τ retained] ≤ (e M / B*)² e^{-2M/B*} Pr[τ retained]`. -/
theorem sharp_tail_bound_large {S : Finset N} {hq Lm : ℝ} (hq0 : 0 < hq)
    (hw : ∀ x ∈ S, T.w x = hq) (hLm0 : 0 ≤ Lm)
    (hLm : ∀ x ∈ S, ∑ v ∈ (T.path x).erase T.root,
      (1 - T.ρ v) * (T.w v * (T.desc S v : ℝ) / hq) ≤ Lm)
    (hB : 0 < (S.card : ℝ) * T.w T.root / hq + Lm) (τ : N) {M : ℝ}
    (hM : (S.card : ℝ) * T.w T.root / hq + Lm ≤ M) :
    T.coins.real ({ω | T.Retained ω τ} ∩ {ω | M ≤ (T.count S ω : ℝ)})
      ≤ (Real.exp 1 * M / ((S.card : ℝ) * T.w T.root / hq + Lm)) ^ 2
        * Real.exp (-(2 * M / ((S.card : ℝ) * T.w T.root / hq + Lm)))
        * T.coins.real {ω | T.Retained ω τ} := by
  set B := (S.card : ℝ) * T.w T.root / hq + Lm with hBdef
  have hM0 : 0 < M := hB.trans_le hM
  have hs : 0 ≤ 2 / B - 2 / M := by
    rw [sub_nonneg]
    exact div_le_div_of_nonneg_left (by norm_num) hB hM
  have hsB : (2 / B - 2 / M) * (B / 2) = 1 - B / M := by
    field_simp
  have hBM : 0 < B / M := div_pos hB hM0
  have hmgf := T.sharp_mgf_bound hq0 hw hLm0 hLm τ hs (by rw [← hBdef, hsB]; linarith)
  rw [← hBdef, hsB] at hmgf
  have h := T.tail_of_mgf hs hmgf M
  refine h.trans (le_of_eq ?_)
  have e1 : (1 - (1 - B / M)) = B / M := by ring
  have e2 : -((2 / B - 2 / M) * M) = 2 + -(2 * M / B) := by
    field_simp
    ring
  have he : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  rw [e1, e2, Real.exp_add, he, ← inv_pow, inv_div]
  ring

/-- **Corollary 5.12, total size.**  For a finite family of target sets with `B*_j ≤ B̄`, the
sum of the numbers of retained nodes satisfies
`Pr[∑_j X_j ≥ |J| M, τ retained] ≤ 4 e^{-M/B̄} Pr[τ retained]`. -/
theorem sharp_total_tail_bound {J : Type*} [Fintype J] [Nonempty J] (S : J → Finset N)
    (hq Lm : J → ℝ) (hq0 : ∀ j, 0 < hq j) (hw : ∀ j, ∀ x ∈ S j, T.w x = hq j)
    (hLm0 : ∀ j, 0 ≤ Lm j)
    (hLm : ∀ j, ∀ x ∈ S j, ∑ v ∈ (T.path x).erase T.root,
      (1 - T.ρ v) * (T.w v * (T.desc (S j) v : ℝ) / hq j) ≤ Lm j)
    {B : ℝ} (hB : 0 < B)
    (hBj : ∀ j, ((S j).card : ℝ) * T.w T.root / hq j + Lm j ≤ B) (τ : N) (M : ℝ) :
    T.coins.real ({ω | T.Retained ω τ} ∩
        {ω | (Fintype.card J : ℝ) * M ≤ ∑ j, (T.count (S j) ω : ℝ)})
      ≤ 4 * Real.exp (-M / B) * T.coins.real {ω | T.Retained ω τ} := by
  have hc : (0 : ℝ) < Fintype.card J := Nat.cast_pos.2 Fintype.card_pos
  have hs : 0 < 1 / B := by positivity
  -- each moment generating function is at most `4 Pr[τ retained]`
  have hj : ∀ j, ∫ ω in {ω | T.Retained ω τ},
      Real.exp (1 / B * (T.count (S j) ω : ℝ)) ∂T.coins
        ≤ 4 * T.coins.real {ω | T.Retained ω τ} := by
    intro j
    have hBj0 : 0 ≤ ((S j).card : ℝ) * T.w T.root / hq j + Lm j :=
      add_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (T.w_pos _).le) (hq0 j).le)
        (hLm0 j)
    have hsBj : 1 / B * ((((S j).card : ℝ) * T.w T.root / hq j + Lm j) / 2) ≤ 1 / 2 := by
      have h1 := mul_le_mul_of_nonneg_left (hBj j) hs.le
      rw [show 1 / B * B = 1 by field_simp] at h1
      linarith
    have hsBj0 : 0 ≤ 1 / B * ((((S j).card : ℝ) * T.w T.root / hq j + Lm j) / 2) := by
      positivity
    have hmgf := T.sharp_mgf_bound (hq0 j) (hw j) (hLm0 j) (hLm j) τ hs.le (by linarith)
    refine hmgf.trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
    rw [show (4 : ℝ) = ((1 / 2) ^ 2)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) (by linarith) 2)
  -- Jensen
  have hJ : ∀ ω : N → Bool,
      Real.exp (1 / B * (1 / (Fintype.card J : ℝ) * ∑ j, (T.count (S j) ω : ℝ)))
        ≤ ∑ j, 1 / (Fintype.card J : ℝ) * Real.exp (1 / B * (T.count (S j) ω : ℝ)) := by
    intro ω
    have hconv := convexOn_exp.map_sum_le (t := Finset.univ)
      (w := fun _ : J => 1 / (Fintype.card J : ℝ))
      (p := fun j => 1 / B * (T.count (S j) ω : ℝ)) (fun _ _ => by positivity)
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp)
      (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at hconv
    refine le_of_eq_of_le (congrArg Real.exp ?_) hconv
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hmgf : ∫ ω in {ω | T.Retained ω τ},
      Real.exp (1 / B * (1 / (Fintype.card J : ℝ) * ∑ j, (T.count (S j) ω : ℝ))) ∂T.coins
        ≤ 4 * T.coins.real {ω | T.Retained ω τ} := by
    refine (integral_mono Integrable.of_finite Integrable.of_finite hJ).trans ?_
    rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
    simp_rw [integral_const_mul]
    refine (Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hj j) (by positivity)).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have hset : {ω : N → Bool | (Fintype.card J : ℝ) * M ≤ ∑ j, (T.count (S j) ω : ℝ)}
      = {ω | M ≤ 1 / (Fintype.card J : ℝ) * ∑ j, (T.count (S j) ω : ℝ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [one_div, inv_mul_eq_div, le_div_iff₀' hc]
  rw [hset]
  have h := T.tail_of_mgf hs.le hmgf M
  refine h.trans (le_of_eq ?_)
  have e : -(1 / B * M) = -M / B := by ring
  rw [e]

end WTree

end CountingToSampling

#print axioms CountingToSampling.WTree.Φ_le
#print axioms CountingToSampling.WTree.Ψ_le
#print axioms CountingToSampling.WTree.sharp_moment_bound
#print axioms CountingToSampling.WTree.sharp_moment_bound_uncond
#print axioms CountingToSampling.WTree.sharp_mgf_bound
#print axioms CountingToSampling.WTree.sharp_tail_bound_theta
#print axioms CountingToSampling.WTree.sharp_tail_bound
#print axioms CountingToSampling.WTree.sharp_tail_bound_large
#print axioms CountingToSampling.WTree.sharp_total_tail_bound
