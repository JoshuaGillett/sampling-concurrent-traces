import CountingToSampling.Main

/-!
# The imperative generation procedure

Definitions only.  This file states the generation procedure `Generate` of the proof notes as
a program over words that calls a membership oracle and reads a random tape, and the sample
sets of the abstract percolation model.  The equivalence of the two is proved in
`CountingToSampling.AlgorithmEquiv`.

* `LNFA.ChildTest`: the membership query (the test of `union` in de Colnet–Meel–Mathur).
* `LNFA.Tape`, `LNFA.tapeMeasure`: the random tape, one independent coin for every pair of a
  transition and a word; the coin of `(τ, w)` is `true` with probability `h (src τ) / h (tgt τ)`.
  The procedure tests each pair at most once, so reading the coin of the pair is the same as
  flipping a fresh coin when the pair is tested; this is proved in
  `CountingToSampling.FreshCoins` (`LNFA.algLaw_eq_map_generate`).
* `LNFA.generate`: the procedure, run for `i` levels on a tape; it returns a set of words for
  every state.
* `LNFA.genQueries`: the number of membership queries of a run.
* `LNFA.modelFamily`: the canonical words of the retained nodes of the canonical tree.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

namespace CountingToSampling

/-- Words of length at most `N`. -/
abbrev WordsLE (α : Type*) (N : ℕ) : Type _ := {w : List α // w.length ≤ N}

instance {α : Type*} [Finite α] (N : ℕ) : Finite (WordsLE α N) :=
  (List.finite_length_le α N).to_subtype

instance {α : Type*} [Finite α] (N : ℕ) : Fintype (WordsLE α N) := Fintype.ofFinite _

/-- Sets of words carry the discrete σ-algebra. -/
scoped instance instMeasurableSpaceFinsetList {α : Type*} : MeasurableSpace (Finset (List α)) := ⊤

namespace LNFA

namespace Trans

variable {α Q : Type*} {A : LNFA α Q}

/-- The source state of a transition. -/
def src (τ : A.Trans) : Q := τ.1.1

/-- The letter of a transition. -/
def letter (τ : A.Trans) : α := τ.1.2.1

/-- The target state of a transition. -/
def tgt (τ : A.Trans) : Q := τ.1.2.2

lemma δ (τ : A.Trans) : A.δ τ.src τ.letter τ.tgt := τ.2

end Trans

section Defs

variable {α Q : Type*} (A : LNFA α Q) (I : Indep α)

/-- **The membership query.**  `A.ChildTest I w p a q` holds when `w a` is not equivalent to a
word that reaches `q` through a transition of smaller rank than `(p, a, q)`.  The procedure asks
this for a word `w` in the sample set of `p` and a transition `(p, a, q)`. -/
def ChildTest (w : List α) (p : Q) (a : α) (q : Q) : Prop :=
  ¬ ∃ p'' a'' w'', A.δ p'' a'' q ∧ A.ord (p'', a'', q) < A.ord (p, a, q) ∧
    A.Reach p'' w'' ∧ I.TraceEq (w'' ++ [a'']) (w ++ [a])

end Defs

variable {α Q : Type*} [Finite α] [Finite Q] (A : LNFA α Q) (I : Indep α)

/-- A random tape: one coin for every pair of a transition and a word of length at most `N`. -/
abbrev Tape (N : ℕ) : Type _ := A.Trans × WordsLE α N → Bool

variable {A}

/-- The coin of the pair `(τ, w)` on the tape (`false` if `w` is too long to be on the tape). -/
def Tape.coin {N : ℕ} (ω : A.Tape N) (τ : A.Trans) (w : List α) : Bool :=
  if hw : w.length ≤ N then ω (τ, ⟨w, hw⟩) else false

variable (A)

open Classical in
/-- **The generation procedure**, run on the tape `ω` for `i` levels.  `generate I ω i q` is the
sample set `S(q)` of words after the levels `1, …, i` have been processed.

Level `0`: `S(init) = {λ}`.  Level `i + 1`: for every state `q` of that level, every transition
`τ = (p, a, q)` and every word `w ∈ S(p)`, the word `w a` is put in `S(q)` if the membership
query `ChildTest` succeeds and the coin of `(τ, w)` is `true`. -/
def generate {N : ℕ} (ω : A.Tape N) : ℕ → Q → Finset (List α)
  | 0 => fun q => if q = A.init then {[]} else ∅
  | i + 1 => fun q =>
      if A.level q = i + 1 then
        (Finset.univ : Finset A.Trans).biUnion fun τ =>
          if τ.tgt = q then
            ((generate ω i τ.src).filter fun w =>
              A.ChildTest I w τ.src τ.letter q ∧ ω.coin τ w = true).image
                fun w => w ++ [τ.letter]
          else ∅
      else generate ω i q

/-- The number of membership queries of a run of `i` levels: one for every transition into a
level at most `i` and every word in the sample set of its source. -/
def genQueries {N : ℕ} (ω : A.Tape N) (i : ℕ) : ℕ :=
  ∑ τ : A.Trans, if A.level τ.tgt ≤ i then (A.generate I ω i τ.src).card else 0

omit [Finite α] [Finite Q] in
variable {A} in
lemma ratio_mem {h : Q → ℝ} (hpos : ∀ q, 0 < h q) (hmono : ∀ {p a q}, A.δ p a q → h p ≤ h q)
    (τ : A.Trans) : h τ.src / h τ.tgt ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (hpos _).le (hpos _).le, (div_le_one (hpos _)).2 (hmono τ.δ)⟩

/-- **The law of the tape**: the coins are independent and the coin of `(τ, w)` is `true` with
probability `h (src τ) / h (tgt τ)`. -/
def tapeMeasure (h : Q → ℝ) (hpos : ∀ q, 0 < h q) (hmono : ∀ {p a q}, A.δ p a q → h p ≤ h q)
    (N : ℕ) : Measure (A.Tape N) :=
  Measure.pi fun pr =>
    bernoulliMeasure true false (⟨h pr.1.src / h pr.1.tgt, ratio_mem hpos hmono pr.1⟩ : unitInterval)

open Classical in
/-- **The sample sets of the percolation model**: for the coin assignment `ξ` of the canonical
tree, the canonical words of the retained nodes with state `q`. -/
def modelFamily (h : Q → ℝ) (hpos : ∀ q, 0 < h q) (hmono : ∀ {p a q}, A.δ p a q → h p ≤ h q)
    (ξ : A.Node I → Bool) (q : Q) : Finset (List α) :=
  ((A.nodesAt I q).filter fun x => (A.canonTree I h hpos hmono).Retained ξ x).image Node.can

end LNFA

end CountingToSampling
