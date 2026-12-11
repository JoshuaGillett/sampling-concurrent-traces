import CountingToSampling.Width
import CountingToSampling.TightWidth

/-!
# Corollary 7.3 on the instance of Proposition 7.1: the cap cannot be of smaller order

`TightCap.lean` proves Corollary 7.3 (`cor:cap`) for an abstract tree.  Here it is instantiated
for the canonical tree `tree ω n` of Proposition 7.1 and combined with the lower bound on the
conditional mean.

## What is proved

* `widthLE`: the independence relation `ind ω` has width at most `ω`.
* `tree_spread`: the hypothesis `WTree.Spread` of the moment bound for `tree ω n` and the last
  state, with `Λ = Kfact ω n = ⌊(n/ω + 1)^(ω-1)⌋` (the Dilworth bound of Proposition 6.3(c),
  `LNFA.canonTree_spread_width`, with `ε = 0`) and `L = n`.  `tree_bound`: the constant of the
  moment bound is then `B = 1 + Kfact ω n · n`.
* `cap_tight` (**Corollary 7.3** in the setting of Proposition 7.1): with
  `E = E[X | τ ∈ R]`, `Pr[τ ∈ R, X > E/2] ≥ E² / (8 B²) · Pr[τ ∈ R]`.
* `bound_le`: `B ≤ 2^ω n^ω` for `n ≥ 1`, and `cap_tight_const`: hence
  `Pr[τ ∈ R, X > E/2] ≥ c_ω² / 8 · Pr[τ ∈ R]` with the constant
  `c_ω = (ω-1)! / ((2ω-1)! · 2^(ω+1))`, which depends only on `ω`.
* `cap_tight_M`: for every cap `M ≤ (ω-1)! / (4 (2ω-1)!) · n^ω`,
  `Pr[τ ∈ R, X > M] ≥ c_ω² / 8 · Pr[τ ∈ R]`.

## Deviation from the paper

The remark after Corollary 7.3 bounds `B` with the exact spread
`Λ = max_j C(j+ω-1, ω-1) C(n-j+ω-1, ω-1) / C(n+ω-1, ω-1)` of this instance.  Here `B` is the
constant obtained from the general factorization bound `⌊(n/ω+1)^(ω-1)⌋`, which is also
`O(n^ω)`, so the conclusion (`E / B` is bounded below by a constant depending only on `ω`) is the
same, with a different constant.  The node `τ` is `pnode u hu.le`, the node at the last state
whose trace is the Bool-word `u` written with letters of the last index.

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

namespace CountingToSampling

namespace Tight

variable {ω n : ℕ}

/-- The independence relation of the construction has width at most `ω`. -/
theorem widthLE (ω : ℕ) : (ind ω).WidthLE ω := by
  intro s hs
  have hinj : Set.InjOn (Prod.fst : Sig ω → Fin ω) s := by
    intro a ha b hb hab
    by_contra hne
    have h : a.1 ≠ b.1 := hs a ha b hb hne
    exact h hab
  calc s.card ≤ (Finset.univ : Finset (Fin ω)).card :=
        Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) hinj
    _ = ω := by rw [Finset.card_univ, Fintype.card_fin]

/-- The factorization bound `⌊(n/ω + 1)^(ω-1)⌋` of Proposition 6.3(c). -/
def Kfact (ω n : ℕ) : ℕ := ⌊((n : ℝ) / ω + 1) ^ (ω - 1)⌋₊

/-- The hypothesis of the moment bound for the tree of Proposition 7.1 and its last state. -/
theorem tree_spread (ω n : ℕ) [NeZero ω] :
    (tree ω n).Spread ((aut ω n).nodesAt (ind ω) (Fin.last n)) (cnt ω n : ℝ) (Kfact ω n) n := by
  have h := LNFA.canonTree_spread_width (A := aut ω n) (I := ind ω) (hC ω n) (hC_pos ω n)
    (fun h => hC_mono h) 0 le_rfl zero_lt_one (Fin.last n) (fun q' _ => by simp [hC])
    (NeZero.pos ω) (widthLE ω)
  have h' : (tree ω n).Spread ((aut ω n).nodesAt (ind ω) (Fin.last n)) (hC ω n (Fin.last n))
      ((Kfact ω n : ℝ) * (1 + 0) / (1 - 0)) (n : ℝ) := h
  have e : (Kfact ω n : ℝ) * (1 + 0) / (1 - 0) = Kfact ω n := by simp
  rwa [e, hC_eq, Fin.val_last] at h'

/-- The constant of the moment bound for this instance is `B = 1 + Kfact ω n · n`. -/
theorem tree_bound (ω n : ℕ) [NeZero ω] :
    (tree ω n).bound ((aut ω n).nodesAt (ind ω) (Fin.last n)) (cnt ω n : ℝ) (Kfact ω n) n
      = 1 + (Kfact ω n : ℝ) * n := by
  have hpos : (0 : ℝ) < (cnt ω n : ℝ) := by exact_mod_cast cnt_pos ω n (NeZero.pos ω)
  rw [WTree.bound, card_nodesAt_last, tree_w_root, mul_one, div_self hpos.ne']

/-- **Corollary 7.3 in the setting of Proposition 7.1.**  With `E = E[X | τ ∈ R]` and
`B = 1 + ⌊(n/ω+1)^(ω-1)⌋ · n`, `Pr[τ ∈ R, X > E/2] ≥ E² / (8 B²) · Pr[τ ∈ R]`. -/
theorem cap_tight (ω n : ℕ) [NeZero ω] (u : List Bool) (hu : u.length = n) :
    (tree ω n).meanGiven ((aut ω n).nodesAt (ind ω) (Fin.last n)) (pnode u hu.le) ^ 2
        / (8 * (1 + (Kfact ω n : ℝ) * n) ^ 2)
        * (tree ω n).coins.real {c | (tree ω n).Retained c (pnode u hu.le)}
      ≤ (tree ω n).coins.real ({c | (tree ω n).Retained c (pnode u hu.le)} ∩
          {c | (tree ω n).meanGiven ((aut ω n).nodesAt (ind ω) (Fin.last n)) (pnode u hu.le) / 2
            < ((tree ω n).count ((aut ω n).nodesAt (ind ω) (Fin.last n)) c : ℝ)}) := by
  have h := (tree ω n).cap_lower_bound (tree_spread ω n) (pnode u hu.le)
  rwa [tree_bound] at h

/-- `B = 1 + ⌊(n/ω+1)^(ω-1)⌋ · n ≤ 2^ω n^ω` for `n ≥ 1`. -/
lemma bound_le (ω n : ℕ) (hω : 0 < ω) (hn : 1 ≤ n) :
    1 + (Kfact ω n : ℝ) * n ≤ 2 ^ ω * (n : ℝ) ^ ω := by
  obtain ⟨d, rfl⟩ : ∃ d, ω = d + 1 := ⟨ω - 1, by omega⟩
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hK : (Kfact (d + 1) n : ℝ) ≤ ((n : ℝ) + 1) ^ d := by
    unfold Kfact
    rw [Nat.add_sub_cancel]
    have hd1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos d
    have hdiv : (n : ℝ) / ((d + 1 : ℕ) : ℝ) ≤ n := div_le_self hn0 hd1
    have hnn : (0 : ℝ) ≤ (n : ℝ) / ((d + 1 : ℕ) : ℝ) + 1 := by positivity
    exact (Nat.floor_le (pow_nonneg hnn d)).trans (pow_le_pow_left₀ hnn (by linarith) d)
  have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ d := one_le_pow₀ (by linarith)
  calc 1 + (Kfact (d + 1) n : ℝ) * n ≤ ((n : ℝ) + 1) ^ d + ((n : ℝ) + 1) ^ d * n :=
        add_le_add h1 (mul_le_mul_of_nonneg_right hK hn0)
    _ = ((n : ℝ) + 1) ^ (d + 1) := by ring
    _ ≤ (2 * (n : ℝ)) ^ (d + 1) := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ = 2 ^ (d + 1) * (n : ℝ) ^ (d + 1) := mul_pow _ _ _

/-- The constant `c_ω = (ω-1)! / ((2ω-1)! · 2^(ω+1))`. -/
def cω (ω : ℕ) : ℝ := ((ω - 1).factorial : ℝ) / ((2 * ω - 1).factorial : ℝ) / 2 ^ (ω + 1)

lemma cω_pos (ω : ℕ) : 0 < cω ω := by
  unfold cω
  have h1 : (0 : ℝ) < ((ω - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h2 : (0 : ℝ) < ((2 * ω - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  positivity

/-- The conditional mean is at least `(ω-1)! / (2 (2ω-1)!) · n^ω`. -/
lemma meanGiven_ge_pow (ω n : ℕ) [NeZero ω] (u : List Bool) (hu : u.length = n) :
    ((ω - 1).factorial : ℝ) / ((2 * ω - 1).factorial : ℝ) * (n : ℝ) ^ ω / 2
      ≤ (tree ω n).meanGiven ((aut ω n).nodesAt (ind ω) (Fin.last n)) (pnode u hu.le) := by
  have h1 := meanGiven_pnode_ge (ω := ω) u hu
  have h2 := choose_ratio_ge ω n (NeZero.pos ω)
  linarith

/-- `c_ω · B ≤ E`: the conditional mean and the constant of the moment bound have the same
order. -/
lemma cω_mul_bound_le (ω n : ℕ) [NeZero ω] (hn : 1 ≤ n) (u : List Bool) (hu : u.length = n) :
    cω ω * (1 + (Kfact ω n : ℝ) * n)
      ≤ (tree ω n).meanGiven ((aut ω n).nodesAt (ind ω) (Fin.last n)) (pnode u hu.le) := by
  refine le_trans ?_ (meanGiven_ge_pow ω n u hu)
  refine (mul_le_mul_of_nonneg_left (bound_le ω n (NeZero.pos ω) hn) (cω_pos ω).le).trans
    (le_of_eq ?_)
  unfold cω
  have h2 : ((2 * ω - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  rw [pow_succ]
  field_simp

/-- **The cap cannot be smaller**: on the instance of Proposition 7.1, given that `τ` is
retained, the size of the terminal set exceeds half its conditional mean with probability at
least `c_ω² / 8`, a constant depending only on `ω`. -/
theorem cap_tight_const (ω n : ℕ) [NeZero ω] (hn : 1 ≤ n) (u : List Bool) (hu : u.length = n) :
    cω ω ^ 2 / 8 * (tree ω n).coins.real {c | (tree ω n).Retained c (pnode u hu.le)}
      ≤ (tree ω n).coins.real ({c | (tree ω n).Retained c (pnode u hu.le)} ∩
          {c | (tree ω n).meanGiven ((aut ω n).nodesAt (ind ω) (Fin.last n)) (pnode u hu.le) / 2
            < ((tree ω n).count ((aut ω n).nodesAt (ind ω) (Fin.last n)) c : ℝ)}) := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg) (cap_tight ω n u hu)
  have hB : (0 : ℝ) < 1 + (Kfact ω n : ℝ) * n := by positivity
  have hcB := cω_mul_bound_le ω n hn u hu
  have hsq := pow_le_pow_left₀ (mul_nonneg (cω_pos ω).le hB.le) hcB 2
  rw [mul_pow] at hsq
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith

/-- **The cap cannot be smaller, explicit form**: for every `M ≤ (ω-1)! / (4 (2ω-1)!) · n^ω`,
given that `τ` is retained, the terminal set has more than `M` elements with probability at
least `c_ω² / 8`. -/
theorem cap_tight_M (ω n : ℕ) [NeZero ω] (hn : 1 ≤ n) (u : List Bool) (hu : u.length = n)
    (M : ℝ) (hM : M ≤ ((ω - 1).factorial : ℝ) / (4 * ((2 * ω - 1).factorial : ℝ)) * (n : ℝ) ^ ω) :
    cω ω ^ 2 / 8 * (tree ω n).coins.real {c | (tree ω n).Retained c (pnode u hu.le)}
      ≤ (tree ω n).coins.real ({c | (tree ω n).Retained c (pnode u hu.le)} ∩
          {c | M < ((tree ω n).count ((aut ω n).nodesAt (ind ω) (Fin.last n)) c : ℝ)}) := by
  refine le_trans (cap_tight_const ω n hn u hu) (measureReal_mono ?_)
  intro c hc
  have hc2 : (tree ω n).meanGiven ((aut ω n).nodesAt (ind ω) (Fin.last n)) (pnode u hu.le) / 2
      < ((tree ω n).count ((aut ω n).nodesAt (ind ω) (Fin.last n)) c : ℝ) := hc.2
  refine ⟨hc.1, ?_⟩
  show M < ((tree ω n).count ((aut ω n).nodesAt (ind ω) (Fin.last n)) c : ℝ)
  have h1 := meanGiven_ge_pow ω n u hu
  have h2 : ((ω - 1).factorial : ℝ) / (4 * ((2 * ω - 1).factorial : ℝ)) * (n : ℝ) ^ ω
      = ((ω - 1).factorial : ℝ) / ((2 * ω - 1).factorial : ℝ) * (n : ℝ) ^ ω / 2 / 2 := by
    have h3 : ((2 * ω - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    field_simp
    ring
  rw [h2] at hM
  linarith

end Tight

end CountingToSampling

/-! ## Axiom audit -/

section AxiomAudit

open CountingToSampling

#print axioms Tight.widthLE
#print axioms Tight.tree_spread
#print axioms Tight.cap_tight
#print axioms Tight.cap_tight_const
#print axioms Tight.cap_tight_M

end AxiomAudit
