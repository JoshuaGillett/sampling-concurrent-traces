import CountingToSampling.Tree
import CountingToSampling.Percolation
import CountingToSampling.Traces
import CountingToSampling.Width
import CountingToSampling.Sampler
import CountingToSampling.Median
import CountingToSampling.Counter
import CountingToSampling.Main
import CountingToSampling.Algorithm
import CountingToSampling.AlgorithmEquiv
import CountingToSampling.LevelCounter
import CountingToSampling.EndToEnd
import CountingToSampling.Basics
import CountingToSampling.EraseLast
import CountingToSampling.ChildUnique
import CountingToSampling.Oracle
import CountingToSampling.FreshCoins
import CountingToSampling.FreshCoinsQueries
import CountingToSampling.PairCount
import CountingToSampling.ProdFormula
import CountingToSampling.TailExtra
import CountingToSampling.CondMean
import CountingToSampling.SeriesOrder
import CountingToSampling.SeriesExplicit
import CountingToSampling.SeriesSubst
import CountingToSampling.Subtree
import CountingToSampling.SubtreeMean
import CountingToSampling.Sharp
import CountingToSampling.SharpCanon
import CountingToSampling.ZetaLoss
import CountingToSampling.PaperForms
import CountingToSampling.GammaMoments
import CountingToSampling.FactB
import CountingToSampling.FactNumber
import CountingToSampling.CorBLevel
import CountingToSampling.CorBOrders
import CountingToSampling.TightTrace
import CountingToSampling.TightCap
import CountingToSampling.TightWidth
import CountingToSampling.TightWidthExact
import CountingToSampling.TightCapWidth
import CountingToSampling.TightRemark
import CountingToSampling.TightBinary
import CountingToSampling.Binary
import CountingToSampling.TightBinaryMoments
import CountingToSampling.BinaryAsymptotic
import CountingToSampling.BinaryOffspring
import CountingToSampling.BinarySymmetry
import CountingToSampling.TightOptimal
import CountingToSampling.RunningExample
import CountingToSampling.RunningExampleConst
import CountingToSampling.RunningExampleMore
import CountingToSampling.SmallExamples
import CountingToSampling.RepeatCost
import CountingToSampling.AttemptExact
import CountingToSampling.AttemptLiteral
import CountingToSampling.AttemptLiteralMore
import CountingToSampling.AttemptTightness
import CountingToSampling.AttemptBiasFull
import CountingToSampling.MajorityIndep
import CountingToSampling.GapRemark
import CountingToSampling.GapRemarkMore
import CountingToSampling.GapRemarkRange
import CountingToSampling.RoundDependence
import CountingToSampling.RoundDependenceRun
import CountingToSampling.BudgetCounter
import CountingToSampling.BudgetStop
import CountingToSampling.BudgetStopFine
import CountingToSampling.PreGeneral
import CountingToSampling.FprasCost
import CountingToSampling.BudgetSampler
import CountingToSampling.BudgetPipeline
import CountingToSampling.FreshPipeline
import CountingToSampling.SamplerStop
import CountingToSampling.Algorithm4Stop
import CountingToSampling.AdaptiveBound
import CountingToSampling.AdaptivePipeline
import CountingToSampling.AdaptiveCost
import CountingToSampling.CostSizes
import CountingToSampling.CostExponents
import CountingToSampling.CostFurther
import CountingToSampling.EndMarker
import CountingToSampling.FinalPrune
import CountingToSampling.FinalReuse
import CountingToSampling.FinalTheorem
import CountingToSampling.Unroll
import CountingToSampling.Alg4RealK
import CountingToSampling.Alg4RealKMore
import CountingToSampling.FinalCost
import CountingToSampling.Comparison
import CountingToSampling.ComparisonMore
import CountingToSampling.ComparisonBridge
import CountingToSampling.SpecFoundations
import CountingToSampling.SpecMoments
import CountingToSampling.SpecSampling
import CountingToSampling.SpecCounter
import CountingToSampling.SpecEndToEnd
import CountingToSampling.SpecCost

/-!
# Sampling concurrent traces from frozen counts

Root module of the Lean development.  `README.md` at the root of the repository maps the
results of the paper to the files and declarations that prove them.

## Core

* `Tree`: weighted rooted trees and the coin measure (definitions).
* `Percolation`: inclusion probability, the conditional moment bound, MGF and tail bounds.
* `Traces`: trace equivalence, layered automata, the canonical tree, the spread inequality.
* `Width`: width-based factorization bounds, with Dilworth's theorem.
* `Sampler`: one attempt of the size-weighted sampler, total variation, repetition.
* `Median`: medians, majority amplification, coordinatewise medians.
* `Counter`: exact mean, variance bound, median-of-means estimate for one level.
* `Main`: the sampler theorems for the percolation model on the canonical tree.
* `Algorithm`: the generation procedure on a random tape (definitions).
* `AlgorithmEquiv`: the procedure has the law of the percolation model.
* `LevelCounter`: the level-restart counter as a round-by-round process; accuracy and cost.
* `EndToEnd`: the composed theorem for one counter run plus sampler, run with the procedure.

## Preliminaries and generation

* `Basics`: reachable states have `C ≥ 1` and a predecessor; total variation of finite laws.
* `EraseLast`, `ChildUnique`: Lemma `lem:erase` for the last occurrence; the last sentence of
  Lemma `lem:child`.
* `Oracle`: the child test as a membership question; the configuration space of the oracle.
* `FreshCoins`, `FreshCoinsQueries`, `PairCount`: Algorithm 1 with a fresh coin at each test has
  the law of the procedure on a random tape, also jointly with the number of queries; the
  number of successful pairs is the size of the sample set.
* `ProdFormula`: Lemma `lem:prod` with the event `U ⊆ R`; the path loss `min(ℓ, ln h(q))`.

## Moments

* `TailExtra`: the second tail and the unconditional generating function of Corollary 5.5.
* `CondMean`, `SubtreeMean`: Lemma 5.8, the conditional mean and its maximum `B*`; `B* ≤ B`;
  `E X_a = μ_a`.
* `SeriesOrder`, `SeriesExplicit`, `SeriesSubst`: coefficientwise comparison of power series;
  Lemmas 5.9, 5.10; monotonicity of substitution.
* `Subtree`: independence of coin blocks; the moment series of subtree counts (equation (5.3)).
* `Sharp`, `SharpCanon`, `ZetaLoss`: Theorem 5.11 and Corollary 5.12, abstractly, on the
  canonical tree, and with the function `ζ(a)` of the paper.
* `PaperForms`: the bounds as conditional expectations and probabilities; conditioning leaves
  the other coins independent; Theorem 5.4 on the canonical tree.
* `GammaMoments`: the moments of the Gamma laws that the bounds are compared with.

## The constant and tightness

* `FactB`, `FactNumber`, `CorBLevel`, `CorBOrders`: Proposition 6.3(b); the factorization number
  `K_{j,ℓ}` of Definition 6.1; Corollary 6.4 in the paper's form and the orders of `B`.
* `TightTrace`, `TightWidth`, `TightWidthExact`, `TightCap`, `TightCapWidth`, `TightRemark`:
  Proposition 7.1, Corollary 7.3 and the remark after it.
* `TightBinary`, `Binary`, `TightBinaryMoments`, `BinaryAsymptotic`, `BinaryOffspring`,
  `BinarySymmetry`: Proposition 7.2, the branching description, the symmetry for `ω = 1`.
* `TightOptimal`: the order of `B` and the factor `(k+1)!` cannot be improved.
* `RunningExample`, `RunningExampleConst`, `RunningExampleMore`, `SmallExamples`: the running
  example and the two small examples of the paper.

## Sampling

* `RepeatCost`: expected number of queries of repeated attempts (Lemma 8.3).
* `AttemptExact`: Lemma 8.1 as an identity, Theorem 8.2, Lemma 8.3.
* `AttemptLiteral`, `AttemptLiteralMore`: Algorithm 2 as written (truncation at the query
  budget, insertion order), with the same law; the sampler theorems for it.
* `AttemptTightness`, `AttemptBiasFull`: the consequences of the tightness results for the
  sampler.

## Counting

* `MajorityIndep`: Lemmas 9.2 and 9.3 for independent trials that need not be identically
  distributed.
* `GapRemark`, `GapRemarkMore`, `GapRemarkRange`: the arithmetic of Remark 9.1.
* `RoundDependence`, `RoundDependenceRun`: sample-set sizes of two states in one run can be
  dependent, in an actual run of the counter, and need not be.
* `BudgetCounter`, `BudgetStop`, `BudgetStopFine`, `PreGeneral`, `FprasCost`: Lemmas 9.7, 9.8,
  Proposition 9.9; the budgeted run as a process that stops, before a round and before a
  single query; the cost of the FPRAS.

## End to end

* `BudgetSampler`, `BudgetPipeline`, `FreshPipeline`: Theorem 8.2(iii), the budgeted sampling
  phase, Theorem 10.1 with the cap `2 + 3 K n`; the pipeline with fresh coins.
* `SamplerStop`, `Algorithm4Stop`: the sampling phase and Algorithm 4 as processes that stop
  before the first query that would exceed a budget; same output law, and at most
  `κ b + 4 r |T|` queries almost surely.
* `AdaptiveBound`, `AdaptivePipeline`, `AdaptiveCost`, `CostSizes`, `CostExponents`,
  `CostFurther`: Corollary 6.4 with `min(ℓ, ln h(q))`, Theorem 10.1 with the parameters of
  Algorithm 4, the halved cap, costs.
* `EndMarker`, `FinalPrune`, `FinalReuse`, `FinalTheorem`, `Unroll`, `Alg4RealK`,
  `Alg4RealKMore`, `FinalCost`: step 1 of Algorithm 4, reuse of the weights, Theorem 10.1 for a
  language and for an NFA, with the real constant `K` and with the empty case, and its cost in
  the parameters of the input.
* `Comparison`, `ComparisonMore`, `ComparisonBridge`: the arithmetic of the comparison of
  Section 10.

## The paper's statements

* `SpecFoundations`, `SpecMoments`, `SpecSampling`, `SpecCounter`, `SpecEndToEnd`, `SpecCost`:
  each numbered result of the paper, stated in the paper's form and numbering (Sections 2-3
  and 5; Sections 3.1, 4 and A.8-A.13; Section 6 and the tightness results; Section 7; Section
  8; the costs and the comparison).
-/
