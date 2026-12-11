# Key prompts to Claude

The prompts below are key prompts given to Claude (through Claude Code) during the project. 
Claude wrote the briefs for its own subagents. Those are not listed.

> [Attached: `COMPSCI_2242_Project_Proposal.pdf`, `1906.09226v4.pdf`, `2506.23561v1.pdf`,
> `2512.00314v1.pdf`, `proof_sketches.md` ]
>
> You are a theoretical computer science researcher working on the fundamental proofs for a new
> project you are working on. Your task is to formalize the core definitions, helper lemmas, and 
main theorems from my proof sketches in Lean 4 (using Mathlib). First, establish clean, faithful 
Lean 4 definitions and theorem statements that match the mathematical intent of the sketches. 
Every final file must compile with zero sorrys, zero admits, and zero custom axioms. Check all
main theorems with #print axioms. Maintain a brief mapping note in a .md file to link each
sketch to a corresponding Lean delcaration so I can audit easily. 
>
> Here is the project description. Use it only to guide a very basic understanding of what the
> outcome ought to be (DO NOT use it to generate certain types of files like the paper, I will do
> the paper later). [Attached: the course project description]
>
> You are free to spin up up to 6 subagents at once, but should not exceed this cap (as I only
> have a $100 subscription). In general, you should be maximizing the work you can do in the 5
> hour reset window if you can. Work diligently, I know that you can complete this in high
> quality. I believe in you.

**Result.** The base layer of this repository in `lean/CountingToSampling/`.

> Once the referee report has been incorporated, I would like one targeted strengthening of
> the Lean development.
>
> Prioritize the following, in order:
>
> 1. Mechanize the full level-restart counter theorem, including the induction over levels,
>    overall accuracy guarantee, and cost bound.
> 2. Mechanize the equivalence between the imperative algorithm and the abstract percolation
>    model.
> 3. Strengthen the factorization bound to obtain the actual width-based result.
> 4. Compose the mechanized results into a single end-to-end sampling correctness theorem.
>
> Do not prioritize sharp constants unless they are necessary for the principal results.
>
> Ensure that the computational complexity comparison with de Colnet–Meel–Mathur is explicit,
> both with their published parameters and with the corrected parameters required by their
> proof.
>
> Independently scrutinize the level-restart counter's use of randomness, conditioning, adaptive
> estimates, and restart events. Check that any required independence assumptions genuinely hold.
>
> Do not unnecessarily expand the research scope. Do not write the paper. Prioritize correctness,
> completeness, and making the existing mathematics easy for me to understand and reproduce.

**Result.** All four items were proved in Lean.

> When you finish this, run an adversarial agent over all of the Lean formulations. I have attached
> an initial draft of my paper to review the Lean against. 

**Result.** Nine adversarial LLM-based reviewers attacked the Lean formulations and the paper proofs 
with compiled tests. They found no vacuous hypothesis and no theorem that is true by definition. They 
found two remarks that were not true as written. Both were corrected and proved.

> I have written a draft of the paper. Please run multiple adversarial agents to report back on where any proofs are wrong, mismatch with the Lean formalization, and anything else that seems wrong with the paper in large. 
> Do not provide an edited version of the paper. Simply point me in the directions that are wrong and offer the way to fix it.

**Result.** Eight reviewers went through the draft and found no false theorem and no failing proof. I had accidentally deleted a section so I fixed that.

# Key prompts to ChatGPT

The prompts below are key prompts given to ChatGPT (through Codex) during the project.

> Provide a very simple LateX template for a one-column TCS paper with the following sections:
> Abstract
> Introduction
> Preliminaries
> Canonical Trees and Frozen Weights
> Conditional Moments and Exponential Tails
> The Scale of the Bounds and Tightness
> Sampling from Frozen Counts
> Counting with Fresh Randomness
> End-to-End Sampler and Cost
> Validation, Related Work, and Conclusion
> Related Works
> Conclusion
> References
> Appendices
> Include any necessary packages for writing about sampling concurrent traces in TCS as written about
> in the POPL paper by de Colnet, Meel and Mathur. Add whatever else is absolutely necessary to the
> LateX template.

**Result.** The template by which I wrote the paper.

> Produce a cleaned up references.bib according to this markdown file of the papers that I have used/read in the project.

**Result.** The bibliography used in the paper.

> 
