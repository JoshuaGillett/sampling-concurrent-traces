import CountingToSampling.RunningExampleConst
import CountingToSampling.Algorithm

/-!
# The running example: conditional inclusion probabilities, the child test, and the four words

Three claims about the two-letter example (`RunningExample.lean`: letters `a = false`,
`b = true` independent, states `q_0, q_1, q_2`, exact weights) that were only docstrings or
steps inside other proofs.

## What is proved

### 1. Conditional inclusion probabilities ("Running example, continued")

"Conditioning on `([bb], q_2) ∈ R` … the leaf `([ab], q_2)` shares the first edge, so its
conditional inclusion probability is `2/3`; for `([aa], q_2)` it remains `1/3`.  …
Conditioning instead on `([aa], q_2) ∈ R` gives `1 + 1/3 + 1/3`."

* `retained_inter`: for any weighted tree and nodes `τ`, `x`:
  `Pr[τ ∈ R, x ∈ R] = Pr[τ ∈ R] · w(att(x; path τ)) / w(x)` (the second formula of Lemma
  `lem:prod` for `U = path τ`).
* `retained_xab_given_xbb`: `Pr[xbb ∈ R, xab ∈ R] = Pr[xbb ∈ R] · 2/3`;
  `retained_xaa_given_xbb`: `Pr[xbb ∈ R, xaa ∈ R] = Pr[xbb ∈ R] · 1/3`;
  `retained_xab_given_xaa`, `retained_xbb_given_xaa`: `… = Pr[xaa ∈ R] · 1/3`.
* `condProb_xab_given_xbb`, `condProb_xaa_given_xbb`, `condProb_xab_given_xaa`,
  `condProb_xbb_given_xaa`: the same as quotients `Pr[both] / Pr[τ ∈ R]`.

### 2. The child test ("extending `a` by `b` fails the child test")

* `not_childTest_a_b`: `¬ A.ChildTest I [a] q_1 b q_2`.
* `childTest_b_a`: `A.ChildTest I [b] q_1 a q_2` (the canonical word of `[ab]` is `ba`).
* `childTest_nil_a`, `childTest_nil_b`, `childTest_a_a`, `childTest_b_b`: the other four edges
  of the tree of the figure pass the test.

### 3. The introduction's example

"If the executions `aa, ab, ba, bb` are possible, they describe three traces.  Uniformly
sampling the four words visits the middle trace with probability `1/2` and each of the others
with probability `1/4`."

* `words2`: the finset of the four words; `mem_words2_iff_length` (they are the words of length
  two, i.e. the words reaching `q_2`); `card_words2`.
* `image_words2`, `card_image_words2`: their traces are `[aa]`, `[ab] = [ba]`, `[bb]`: three.
* `wordLaw`: the uniform law on the four words (`Measure.uniformOfFinset`), a probability
  measure (`wordLaw_univ`).
* `prob_trace_ab`: the trace of a uniform word is `[ab]` with probability `1/2`;
  `prob_trace_aa`, `prob_trace_bb`: `[aa]` and `[bb]` with probability `1/4` each.

## Deviations from the paper

* Conditional probabilities are stated as `Pr[both] = Pr[τ ∈ R] · p` and as the quotient
  `Pr[both] / Pr[τ ∈ R] = p` (here `Pr[τ ∈ R] = 1/3 > 0`).
* `List Bool` carries the discrete σ-algebra `⊤` (a local instance of this file), needed to
  speak of a measure on words; every set of words is measurable.

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

namespace CountingToSampling

namespace RunningExample

open Classical

/-! ## 1. Conditional inclusion probabilities -/

/-- **Joint retention of two nodes** (Lemma `lem:prod`, second formula, for `U = path τ`):
`Pr[τ ∈ R, x ∈ R] = Pr[τ ∈ R] · w(att(x; path τ)) / w(x)`. -/
theorem retained_inter {N : Type*} [Fintype N] (T : WTree N) (τ x : N) :
    T.coins.real ({ω | T.Retained ω τ} ∩ {ω | T.Retained ω x})
      = T.coins.real {ω | T.Retained ω τ} * (T.w (T.att (T.path τ) x) / T.w x) := by
  rw [T.retained_eq τ, T.retained_eq x, ← T.E_union]
  exact (T.ancClosed_path τ).coins_E_union_path x

/-! ### Attachment points -/

lemma att_path_xbb_xb : T.att (T.path xbb) xb = xb :=
  T.att_of_mem (by rw [path_xbb]; simp)

/-- The attachment point of `([ab], q_2)` to the path of `([bb], q_2)` is `([b], q_1)`. -/
lemma att_path_xbb_xab : T.att (T.path xbb) xab = xb := by
  refine (att_step xab_ne_root ?_ par_xab).trans att_path_xbb_xb
  rw [path_xbb]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rintro (e | e | e)
  · exact xab_ne_xbb e
  · exact xab_ne_xb e
  · exact xab_ne_root e

/-- The attachment point of `([aa], q_2)` to the path of `([bb], q_2)` is the root. -/
lemma att_path_xbb_xaa : T.att (T.path xbb) xaa = A.root I := by
  have hxa : T.att (T.path xbb) xa = A.root I := by
    refine (att_step xa_ne_root ?_ par_xa).trans (att_root' _)
    rw [path_xbb]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (e | e | e)
    · exact xa_ne_xbb e
    · exact xa_ne_xb e
    · exact xa_ne_root e
  refine (att_step xaa_ne_root ?_ par_xaa).trans hxa
  rw [path_xbb]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rintro (e | e | e)
  · exact xaa_ne_xbb e
  · exact xaa_ne_xb e
  · exact xaa_ne_root e

lemma att_path_xaa_xb : T.att (T.path xaa) xb = A.root I := by
  refine (att_step xb_ne_root ?_ par_xb).trans (att_root' _)
  rw [path_xaa]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rintro (e | e | e)
  · exact xb_ne_xaa e
  · exact xb_ne_xa e
  · exact xb_ne_root e

/-- The attachment point of `([ab], q_2)` to the path of `([aa], q_2)` is the root. -/
lemma att_path_xaa_xab : T.att (T.path xaa) xab = A.root I := by
  refine (att_step xab_ne_root ?_ par_xab).trans att_path_xaa_xb
  rw [path_xaa]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rintro (e | e | e)
  · exact xab_ne_xaa e
  · exact xab_ne_xa e
  · exact xab_ne_root e

/-- The attachment point of `([bb], q_2)` to the path of `([aa], q_2)` is the root. -/
lemma att_path_xaa_xbb : T.att (T.path xaa) xbb = A.root I := by
  refine (att_step xbb_ne_root ?_ par_xbb).trans att_path_xaa_xb
  rw [path_xaa]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rintro (e | e | e)
  · exact xbb_ne_xaa e
  · exact xbb_ne_xa e
  · exact xbb_ne_root e

/-! ### The four conditional inclusion probabilities -/

/-- **Given that `([bb], q_2)` is retained, `([ab], q_2)` is retained with probability `2/3`**:
`Pr[xbb ∈ R, xab ∈ R] = Pr[xbb ∈ R] · 2/3`. -/
theorem retained_xab_given_xbb :
    T.coins.real ({ω | T.Retained ω xbb} ∩ {ω | T.Retained ω xab})
      = T.coins.real {ω | T.Retained ω xbb} * (2 / 3) := by
  rw [retained_inter, att_path_xbb_xab, w_xb, w_xab]

/-- **Given that `([bb], q_2)` is retained, `([aa], q_2)` is retained with probability `1/3`**:
`Pr[xbb ∈ R, xaa ∈ R] = Pr[xbb ∈ R] · 1/3`. -/
theorem retained_xaa_given_xbb :
    T.coins.real ({ω | T.Retained ω xbb} ∩ {ω | T.Retained ω xaa})
      = T.coins.real {ω | T.Retained ω xbb} * (1 / 3) := by
  rw [retained_inter, att_path_xbb_xaa, w_root, w_xaa]

/-- **Given that `([aa], q_2)` is retained, `([ab], q_2)` is retained with probability `1/3`**:
`Pr[xaa ∈ R, xab ∈ R] = Pr[xaa ∈ R] · 1/3`. -/
theorem retained_xab_given_xaa :
    T.coins.real ({ω | T.Retained ω xaa} ∩ {ω | T.Retained ω xab})
      = T.coins.real {ω | T.Retained ω xaa} * (1 / 3) := by
  rw [retained_inter, att_path_xaa_xab, w_root, w_xab]

/-- **Given that `([aa], q_2)` is retained, `([bb], q_2)` is retained with probability `1/3`**:
`Pr[xaa ∈ R, xbb ∈ R] = Pr[xaa ∈ R] · 1/3`. -/
theorem retained_xbb_given_xaa :
    T.coins.real ({ω | T.Retained ω xaa} ∩ {ω | T.Retained ω xbb})
      = T.coins.real {ω | T.Retained ω xaa} * (1 / 3) := by
  rw [retained_inter, att_path_xaa_xbb, w_root, w_xbb]

lemma retained_xbb : T.coins.real {ω | T.Retained ω xbb} = 1 / 3 := retained_leaf xbb rfl

lemma retained_xaa : T.coins.real {ω | T.Retained ω xaa} = 1 / 3 := retained_leaf xaa rfl

/-- The conditional probability that `([ab], q_2)` is retained given that `([bb], q_2)` is
retained is `2/3`. -/
theorem condProb_xab_given_xbb :
    T.coins.real ({ω | T.Retained ω xbb} ∩ {ω | T.Retained ω xab})
      / T.coins.real {ω | T.Retained ω xbb} = 2 / 3 := by
  rw [retained_xab_given_xbb, retained_xbb]
  norm_num

/-- The conditional probability that `([aa], q_2)` is retained given that `([bb], q_2)` is
retained is `1/3`. -/
theorem condProb_xaa_given_xbb :
    T.coins.real ({ω | T.Retained ω xbb} ∩ {ω | T.Retained ω xaa})
      / T.coins.real {ω | T.Retained ω xbb} = 1 / 3 := by
  rw [retained_xaa_given_xbb, retained_xbb]
  norm_num

/-- The conditional probability that `([ab], q_2)` is retained given that `([aa], q_2)` is
retained is `1/3`. -/
theorem condProb_xab_given_xaa :
    T.coins.real ({ω | T.Retained ω xaa} ∩ {ω | T.Retained ω xab})
      / T.coins.real {ω | T.Retained ω xaa} = 1 / 3 := by
  rw [retained_xab_given_xaa, retained_xaa]
  norm_num

/-- The conditional probability that `([bb], q_2)` is retained given that `([aa], q_2)` is
retained is `1/3`. -/
theorem condProb_xbb_given_xaa :
    T.coins.real ({ω | T.Retained ω xaa} ∩ {ω | T.Retained ω xbb})
      / T.coins.real {ω | T.Retained ω xaa} = 1 / 3 := by
  rw [retained_xbb_given_xaa, retained_xaa]
  norm_num

/-! ## 2. The child test -/

/-- The child test succeeds for `(w, (p, a, q))` when `(p, a)` is the canonical transition of the
node of `w a`. -/
lemma childTest_of_isCanon {p q : Fin 3} {a : Bool} {w : List Bool} (hw : A.Reach p w)
    (hδ : A.δ p a q) (hc : (LNFA.nodeOf I (hw.snoc hδ)).IsCanon p a) : A.ChildTest I w p a q :=
  (LNFA.isCanon_nodeOf_iff hw hδ).1 hc

/-- **Extending `a` by `b` fails the child test**: the word `ab` is equivalent to `ba`, which
reaches `q_2` through the earlier transition with the letter `a`. -/
theorem not_childTest_a_b : ¬ A.ChildTest I [false] 1 true 2 := by
  intro h
  have hord : A.ord (1, false, 2) < A.ord (1, true, 2) := by
    show ordEx (1, false, 2) < ordEx (1, true, 2)
    unfold ordEx
    simp
  exact h ⟨1, false, [true], rfl, hord, reach_iff.2 rfl, Trace.mk_eq_mk.1 mk_ba⟩

/-- Extending `b` by `a` passes the child test: `ba` is the canonical word of `[ab]`. -/
theorem childTest_b_a : A.ChildTest I [true] 1 false 2 :=
  childTest_of_isCanon (reach_iff.2 rfl) rfl
    (isCanon_of_cand_false ⟨rfl, [true], reach_iff.2 rfl, rfl⟩)

/-- Extending `a` by `a` passes the child test. -/
theorem childTest_a_a : A.ChildTest I [false] 1 false 2 :=
  childTest_of_isCanon (reach_iff.2 rfl) rfl
    (isCanon_of_cand_false ⟨rfl, [false], reach_iff.2 rfl, rfl⟩)

/-- Extending `b` by `b` passes the child test. -/
theorem childTest_b_b : A.ChildTest I [true] 1 true 2 :=
  childTest_of_isCanon (reach_iff.2 rfl) rfl
    (isCanon_of_cand_of_forall (u := [true, true]) ⟨rfl, [true], reach_iff.2 rfl, rfl⟩ rfl
      (by simp))

/-- Extending the empty word by `a` passes the child test. -/
theorem childTest_nil_a : A.ChildTest I [] 0 false 1 :=
  childTest_of_isCanon LNFA.Reach.nil rfl
    (isCanon_of_cand_false ⟨rfl, [], LNFA.Reach.nil, rfl⟩)

/-- Extending the empty word by `b` passes the child test. -/
theorem childTest_nil_b : A.ChildTest I [] 0 true 1 :=
  childTest_of_isCanon LNFA.Reach.nil rfl
    (isCanon_of_cand_of_forall (u := [true]) ⟨rfl, [], LNFA.Reach.nil, rfl⟩ rfl (by simp))

/-! ## 3. The four words of the introduction -/

/-- The four words `aa, ab, ba, bb`. -/
def words2 : Finset (List Bool) :=
  {[false, false], [false, true], [true, false], [true, true]}

lemma mem_words2 {w : List Bool} :
    w ∈ words2 ↔ w = [false, false] ∨ w = [false, true] ∨ w = [true, false] ∨ w = [true, true] := by
  simp only [words2, Finset.mem_insert, Finset.mem_singleton]

/-- The four words are the words of length two, i.e. the words reaching `q_2`. -/
lemma mem_words2_iff_length {w : List Bool} : w ∈ words2 ↔ w.length = 2 := by
  rw [mem_words2]
  constructor
  · rintro (rfl | rfl | rfl | rfl) <;> rfl
  · intro h
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 h
    cases x <;> cases y <;> simp

lemma mem_words2_iff_reach {w : List Bool} : w ∈ words2 ↔ A.Reach 2 w := by
  rw [mem_words2_iff_length, reach_iff]
  rfl

lemma card_words2 : words2.card = 4 := by
  unfold words2
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
    Finset.card_insert_of_notMem (by simp), Finset.card_singleton]

/-- **The four words describe three traces**: `[aa]`, `[ab] = [ba]` and `[bb]`. -/
theorem image_words2 :
    words2.image (Trace.mk I)
      = {Trace.mk I [false, false], Trace.mk I [false, true], Trace.mk I [true, true]} := by
  ext t
  simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases mem_words2.1 hw with h | h | h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (Or.inl (by rw [h]))
    · exact Or.inr (Or.inl (by rw [h]; exact mk_ba))
    · exact Or.inr (Or.inr (by rw [h]))
  · rintro (h | h | h)
    · exact ⟨_, mem_words2.2 (Or.inl rfl), h.symm⟩
    · exact ⟨_, mem_words2.2 (Or.inr (Or.inl rfl)), h.symm⟩
    · exact ⟨_, mem_words2.2 (Or.inr (Or.inr (Or.inr rfl))), h.symm⟩

/-- The four words have three traces. -/
theorem card_image_words2 : (words2.image (Trace.mk I)).card = 3 := by
  rw [image_words2]
  exact Finset.card_eq_three.2 ⟨_, _, _, mk_ne_of_count true (by decide),
    mk_ne_of_count true (by decide), mk_ne_of_count true (by decide), rfl⟩

/-- The discrete σ-algebra on words. -/
local instance instMeasurableSpaceWords : MeasurableSpace (List Bool) := ⊤

local instance instMeasurableSingletonClassWords : MeasurableSingletonClass (List Bool) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- **The uniform law on the four words** `aa, ab, ba, bb`. -/
def wordLaw : Measure (List Bool) := Measure.uniformOfFinset words2

/-- The probability of a set of words under the uniform law on the four words is the proportion
of the four words that lie in it. -/
lemma wordLaw_real (E : Set (List Bool)) :
    wordLaw.real E = ((words2.filter fun w => w ∈ E).card : ℝ) / words2.card := by
  rw [measureReal_def, wordLaw, Measure.uniformOfFinset_apply, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- The uniform law on the four words has total mass `1`. -/
theorem wordLaw_univ : wordLaw.real Set.univ = 1 := by
  have hf : ∀ inst : DecidablePred fun w : List Bool => w ∈ (Set.univ : Set (List Bool)),
      @Finset.filter _ (fun w => w ∈ (Set.univ : Set (List Bool))) inst words2 = words2 :=
    fun _ => Finset.filter_true_of_mem fun _ _ => Set.mem_univ _
  rw [wordLaw_real, hf, card_words2]
  norm_num

lemma filter_trace_ab :
    (words2.filter fun w => w ∈ {w : List Bool | Trace.mk I w = Trace.mk I [false, true]})
      = {[false, true], [true, false]} := by
  ext w
  rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hw, ht⟩
    have ht' : Trace.mk I w = Trace.mk I [false, true] := ht
    rcases mem_words2.1 hw with h | h | h | h
    · rw [h] at ht'
      exact absurd ht' (mk_ne_of_count true (by decide))
    · exact Or.inl h
    · exact Or.inr h
    · rw [h] at ht'
      exact absurd ht' (mk_ne_of_count true (by decide))
  · rintro (h | h)
    · rw [h]
      exact ⟨mem_words2.2 (Or.inr (Or.inl rfl)), rfl⟩
    · rw [h]
      exact ⟨mem_words2.2 (Or.inr (Or.inr (Or.inl rfl))), mk_ba⟩

lemma filter_trace_aa :
    (words2.filter fun w => w ∈ {w : List Bool | Trace.mk I w = Trace.mk I [false, false]})
      = {[false, false]} := by
  ext w
  rw [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hw, ht⟩
    have ht' : Trace.mk I w = Trace.mk I [false, false] := ht
    rcases mem_words2.1 hw with h | h | h | h
    · exact h
    · rw [h] at ht'
      exact absurd ht' (mk_ne_of_count true (by decide))
    · rw [h] at ht'
      exact absurd ht' (mk_ne_of_count true (by decide))
    · rw [h] at ht'
      exact absurd ht' (mk_ne_of_count true (by decide))
  · intro h
    rw [h]
    exact ⟨mem_words2.2 (Or.inl rfl), rfl⟩

lemma filter_trace_bb :
    (words2.filter fun w => w ∈ {w : List Bool | Trace.mk I w = Trace.mk I [true, true]})
      = {[true, true]} := by
  ext w
  rw [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hw, ht⟩
    have ht' : Trace.mk I w = Trace.mk I [true, true] := ht
    rcases mem_words2.1 hw with h | h | h | h
    · rw [h] at ht'
      exact absurd ht' (mk_ne_of_count true (by decide))
    · rw [h] at ht'
      exact absurd ht' (mk_ne_of_count true (by decide))
    · rw [h] at ht'
      exact absurd ht' (mk_ne_of_count true (by decide))
    · exact h
  · intro h
    rw [h]
    exact ⟨mem_words2.2 (Or.inr (Or.inr (Or.inr rfl))), rfl⟩

/-- **Uniformly sampling the four words gives the middle trace `[ab] = [ba]` with probability
`1/2`.** -/
theorem prob_trace_ab :
    wordLaw.real {w : List Bool | Trace.mk I w = Trace.mk I [false, true]} = 1 / 2 := by
  rw [wordLaw_real, filter_trace_ab, Finset.card_pair (by decide), card_words2]
  norm_num

/-- **Uniformly sampling the four words gives the trace `[aa]` with probability `1/4`.** -/
theorem prob_trace_aa :
    wordLaw.real {w : List Bool | Trace.mk I w = Trace.mk I [false, false]} = 1 / 4 := by
  rw [wordLaw_real, filter_trace_aa, Finset.card_singleton, card_words2]
  norm_num

/-- **Uniformly sampling the four words gives the trace `[bb]` with probability `1/4`.** -/
theorem prob_trace_bb :
    wordLaw.real {w : List Bool | Trace.mk I w = Trace.mk I [true, true]} = 1 / 4 := by
  rw [wordLaw_real, filter_trace_bb, Finset.card_singleton, card_words2]
  norm_num

end RunningExample

end CountingToSampling

/-! ## Axiom audit -/

section AxiomAudit

open CountingToSampling

#print axioms RunningExample.retained_inter
#print axioms RunningExample.retained_xab_given_xbb
#print axioms RunningExample.retained_xaa_given_xbb
#print axioms RunningExample.retained_xab_given_xaa
#print axioms RunningExample.retained_xbb_given_xaa
#print axioms RunningExample.condProb_xab_given_xbb
#print axioms RunningExample.condProb_xaa_given_xbb
#print axioms RunningExample.condProb_xab_given_xaa
#print axioms RunningExample.condProb_xbb_given_xaa
#print axioms RunningExample.not_childTest_a_b
#print axioms RunningExample.childTest_b_a
#print axioms RunningExample.childTest_a_a
#print axioms RunningExample.childTest_b_b
#print axioms RunningExample.childTest_nil_a
#print axioms RunningExample.childTest_nil_b
#print axioms RunningExample.card_image_words2
#print axioms RunningExample.wordLaw_univ
#print axioms RunningExample.prob_trace_ab
#print axioms RunningExample.prob_trace_aa
#print axioms RunningExample.prob_trace_bb

end AxiomAudit
