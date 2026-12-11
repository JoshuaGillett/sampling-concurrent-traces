import CountingToSampling.CorBLevel
import CountingToSampling.CostSizes
import CountingToSampling.Basics
import CountingToSampling.ChildUnique
import CountingToSampling.FactB
import CountingToSampling.Width
import CountingToSampling.LevelCounter

/-!
# Exact counts are valid weights; the order of `B` in Corollary `cor:B`

Three statements of the paper that the earlier files prove only through their ingredients.

* **`LNFA.exactValidW`**: "exact counts are valid by Lemma `lem:mono`".  For a layered
  automaton in which every state is reachable, `h = C` is positive, equals `1` at the initial
  state and is nondecreasing along transitions.
* **`LNFA.cor_B_half_width`**, **`LNFA.cor_B_half_antichain`**: the last sentence of Corollary
  `cor:B`.  For `ε = 1/2` the constant `B` of a reachable state `q` of level at most `n` is at
  most `5 · 2^(ω-1) · n^ω` with the factorization bound (c) of Proposition `prop:fact`
  ("`O(n^ω)` for fixed `ω`"), and at most `5 ω n^(ω+1)` with bound (b).  Here `ω ≥ 1` is any
  upper bound of the width and `n ≥ 1`.
* `LNFA.Node.trans_unique_of_trace`: the last sentence of Lemma `lem:child` in a stronger form:
  the transition leaving the state of `x'` that produces a given node is unique, even without
  asking that it passes the child test.

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

noncomputable section

namespace CountingToSampling.LNFA

variable {α Q : Type*} [Finite α] [Finite Q] {A : LNFA α Q} {I : Indep α}

/-- "Exact counts are valid by Lemma `lem:mono`", for an automaton in which every state is
reachable. -/
def exactValidW (hreach : ∀ q : Q, ∃ w, A.Reach q w) : ValidW A where
  h q := (A.C I q : ℝ)
  pos q := by
    have h1 : 1 ≤ A.C I q := Basics.one_le_C (hreach q)
    exact_mod_cast h1
  mono hδ := by exact_mod_cast C_mono hδ
  init := by rw [C_init]; norm_num

/-- Corollary `cor:B`, last sentence, with bound (c): for `ε = 1/2` and
`K = ⌊(n/ω+1)^(ω-1)⌋`, `B ≤ 5 · 2^(ω-1) · n^ω`. -/
theorem cor_B_half_width (h : Q → ℝ) (hpos : ∀ q, 0 < h q)
    (hmono : ∀ {p a q}, A.δ p a q → h p ≤ h q) (h_init : h A.init = 1)
    (hh : ∀ q', (A.traces I q').Nonempty →
      (1 - 1 / 2) * (A.C I q' : ℝ) ≤ h q' ∧ h q' ≤ (1 + 1 / 2) * (A.C I q' : ℝ))
    (q : Q) (hq : ∃ w, A.Reach q w) {ω n : ℕ} (hω : 1 ≤ ω) (hI : I.WidthLE ω)
    (hn : A.level q ≤ n) (hn1 : 1 ≤ n) :
    (A.canonTree I h hpos hmono).Spread (A.nodesAt I q) (h q)
        (3 * (⌊((n : ℝ) / ω + 1) ^ (ω - 1)⌋₊ : ℕ)) (min (A.level q : ℝ) (Real.log (h q))) ∧
      (A.canonTree I h hpos hmono).bound (A.nodesAt I q) (h q)
          (3 * (⌊((n : ℝ) / ω + 1) ^ (ω - 1)⌋₊ : ℕ)) (min (A.level q : ℝ) (Real.log (h q)))
        ≤ 5 * 2 ^ (ω - 1) * (n : ℝ) ^ ω := by
  obtain ⟨hs, hb⟩ := cor_B_half h hpos hmono h_init ⌊((n : ℝ) / ω + 1) ^ (ω - 1)⌋₊ hh q hq
    (fun j _ t ht => Indep.factBound_width hω hI n j t ((length_of_mem_traces ht).le.trans hn)) hn
  refine ⟨hs, hb.trans ?_⟩
  have h3 := Bbar_half_le_width hn1 hω
  rw [Bbar_half] at h3
  refine le_trans ?_ h3
  have hK0 : (0 : ℝ) ≤ 3 * (⌊((n : ℝ) / ω + 1) ^ (ω - 1)⌋₊ : ℕ) := by positivity
  have := mul_le_mul_of_nonneg_left (min_le_left (n : ℝ) (Real.log (h q))) hK0
  linarith

/-- Corollary `cor:B`, last sentence, with bound (b): for `ε = 1/2` and `K = ω n^ω`,
`B ≤ 5 ω n^(ω+1)`. -/
theorem cor_B_half_antichain (h : Q → ℝ) (hpos : ∀ q, 0 < h q)
    (hmono : ∀ {p a q}, A.δ p a q → h p ≤ h q) (h_init : h A.init = 1)
    (hh : ∀ q', (A.traces I q').Nonempty →
      (1 - 1 / 2) * (A.C I q' : ℝ) ≤ h q' ∧ h q' ≤ (1 + 1 / 2) * (A.C I q' : ℝ))
    (q : Q) (hq : ∃ w, A.Reach q w) {ω n : ℕ} (hω : 1 ≤ ω) (hI : I.WidthLE ω)
    (hn : A.level q ≤ n) (hn1 : 1 ≤ n) :
    (A.canonTree I h hpos hmono).Spread (A.nodesAt I q) (h q)
        (3 * ((ω * n ^ ω : ℕ) : ℝ)) (min (A.level q : ℝ) (Real.log (h q))) ∧
      (A.canonTree I h hpos hmono).bound (A.nodesAt I q) (h q)
          (3 * ((ω * n ^ ω : ℕ) : ℝ)) (min (A.level q : ℝ) (Real.log (h q)))
        ≤ 5 * ω * (n : ℝ) ^ (ω + 1) := by
  obtain ⟨hs, hb⟩ := cor_B_half h hpos hmono h_init (ω * n ^ ω) hh q hq
    (fun j _ t ht =>
      Indep.factBound_omega_pow hω hI hn1 j t ((length_of_mem_traces ht).le.trans hn)) hn
  refine ⟨hs, hb.trans ?_⟩
  have h3 := Bbar_half_le_antichain hn1 hω
  rw [Bbar_half] at h3
  refine le_trans ?_ h3
  have hK0 : (0 : ℝ) ≤ 3 * ((ω * n ^ ω : ℕ) : ℝ) := by positivity
  have := mul_le_mul_of_nonneg_left (min_le_left (n : ℝ) (Real.log (h q))) hK0
  linarith

namespace Node

omit [Finite α] [Finite Q] in
/-- Lemma `lem:child`, last sentence, in a stronger form: the transition leaving `st x'` that
produces a given node from a word `w` is unique even without asking that it passes the child
test. -/
theorem trans_unique_of_trace {x' x : A.Node I} {w : List α}
    {τ τ' : A.Trans} (hs : τ.src = x'.state)
    (hs' : τ'.src = x'.state) (h1 : x.state = τ.tgt) (h1' : x.state = τ'.tgt)
    (h2 : x.trace = Trace.mk I (w ++ [τ.letter])) (h2' : x.trace = Trace.mk I (w ++ [τ'.letter])) :
    τ = τ' := by
  have hl : τ.letter = τ'.letter := by
    have e : Trace.mk I (w ++ [τ.letter]) = Trace.mk I (w ++ [τ'.letter]) := h2.symm.trans h2'
    rw [Trace.mk_append, Trace.mk_append] at e
    have e' := mul_left_cancel e
    have hp := (Trace.mk_eq_mk.1 e').perm
    simpa using hp
  have hsrc : τ.src = τ'.src := hs.trans hs'.symm
  have htgt : τ.tgt = τ'.tgt := h1.symm.trans h1'
  obtain ⟨⟨p, a, q⟩, hδ⟩ := τ
  obtain ⟨⟨p', a', q'⟩, hδ'⟩ := τ'
  have e1 : p = p' := hsrc
  have e2 : a = a' := hl
  have e3 : q = q' := htgt
  subst e1 e2 e3
  rfl

end Node

end CountingToSampling.LNFA

#print axioms CountingToSampling.LNFA.exactValidW
#print axioms CountingToSampling.LNFA.cor_B_half_width
#print axioms CountingToSampling.LNFA.Node.trans_unique_of_trace

#print axioms CountingToSampling.LNFA.cor_B_half_antichain
