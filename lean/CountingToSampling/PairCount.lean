import CountingToSampling.EndToEnd
import CountingToSampling.FreshCoinsQueries

/-!
# The statistic of the counter is a number of successful pairs

Algorithm 3 defines `X^r(q)` as the number of pairs `(e, w)`, `e` a transition into `q` and
`w ∈ S^r(src e)`, that pass the child test and a fresh coin.  The counter in
`LevelCounter.lean` and `EndToEnd.lean` uses the size of the sample set `S(q)` (`Galg` is the
law of `q ↦ |generate I ω i q|`).  The two numbers agree, because two successful pairs never
produce the same word.

* **`LNFA.card_succPairs`**: for a state `q` of level `i + 1`, the number of pairs `(τ, w)`
  with `τ` a transition into `q`, `w ∈ S(src τ)`, the child test passed and the coin `true`
  equals `|S(q)|`.

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

namespace CountingToSampling.LNFA

variable {α Q : Type*} [Finite α] [Finite Q] {A : LNFA α Q} {I : Indep α}

open Classical in
/-- The number of pairs `(τ, w)`, `τ` a transition into `q` and `w ∈ S(src τ)`, that pass the
child test and whose coin is `true`, is the size of the sample set `S(q)`. -/
theorem card_succPairs {N i : ℕ} (ω : A.Tape N) {q : Q} (hq : A.level q = i + 1) :
    (Finset.univ.filter fun x : A.Trans × WordsLE α N =>
        x.1.tgt = q ∧ x.2.1 ∈ A.generate I ω i x.1.src ∧
          A.ChildTest I x.2.1 x.1.src x.1.letter q ∧ ω x = true).card
      = (A.generate I ω (i + 1) q).card := by
  classical
  refine Finset.card_bij (fun x _ => x.2.1 ++ [x.1.letter]) ?_ ?_ ?_
  · intro x hx
    obtain ⟨-, h1, h2, h3, h4⟩ := Finset.mem_filter.1 hx
    refine (mem_generate_succ hq).2 ⟨x.1, h1, x.2.1, h2, h3, ?_, rfl⟩
    rw [Tape.coin_of_le ω x.1 x.2.2]
    exact h4
  · intro x hx y hy hxy
    obtain ⟨-, hx1, hx2, hx3, -⟩ := Finset.mem_filter.1 hx
    obtain ⟨-, hy1, hy2, hy3, -⟩ := Finset.mem_filter.1 hy
    have hxy' : x.2.1 ++ [x.1.letter] = y.2.1 ++ [y.1.letter] := hxy
    have hinj := List.append_inj' hxy' rfl
    have hw : x.2.1 = y.2.1 := hinj.1
    have hl : x.1.letter = y.1.letter := by simpa using hinj.2
    have hrx : A.Reach x.1.src x.2.1 := (reach_of_mem_generate ω hx2).1
    have hry : A.Reach y.1.src y.2.1 := (reach_of_mem_generate ω hy2).1
    have hδx : A.δ x.1.src x.1.letter q := hx1 ▸ x.1.δ
    have hδy : A.δ y.1.src y.1.letter q := hy1 ▸ y.1.δ
    have hsrc : x.1.src = y.1.src := by
      rcases lt_trichotomy (A.ord (x.1.src, x.1.letter, q)) (A.ord (y.1.src, y.1.letter, q))
        with hlt | heq | hgt
      · exact absurd ⟨x.1.src, x.1.letter, x.2.1, hδx, hlt, hrx, Indep.TraceEq.of_eq hxy'⟩ hy3
      · exact (Prod.ext_iff.1 (A.ord_inj heq)).1
      · exact absurd ⟨y.1.src, y.1.letter, y.2.1, hδy, hgt, hry,
          Indep.TraceEq.of_eq hxy'.symm⟩ hx3
    have hT : x.1 = y.1 :=
      Subtype.ext (Prod.ext hsrc (Prod.ext hl (hx1.trans hy1.symm)))
    exact Prod.ext hT (Subtype.ext hw)
  · intro w hw
    obtain ⟨τ, hτ, w', hw', hct, hcoin, rfl⟩ := (mem_generate_succ hq).1 hw
    have hlen : w'.length ≤ N := by
      by_contra hlen
      rw [Tape.coin_of_not_le ω τ hlen] at hcoin
      exact Bool.false_ne_true hcoin
    refine ⟨(τ, ⟨w', hlen⟩), Finset.mem_filter.2 ⟨Finset.mem_univ _, hτ, hw', hct, ?_⟩, rfl⟩
    rw [← Tape.coin_of_le ω τ hlen]
    exact hcoin

end CountingToSampling.LNFA

#print axioms CountingToSampling.LNFA.card_succPairs
