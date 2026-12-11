# Sampling Concurrent Traces from Frozen Approximate Counts

Results of the paper and the Lean files (in `lean/CountingToSampling/`) that prove them.

| Paper | Lean file | Declarations |
|---|---|---|
| Definition 3.1 | `Traces.lean` | `Node`, `Node.IsCanon`, `Node.par`, `Node.can`, `canonTree` |
| Definition 3.2 | `LevelCounter.lean`, `BudgetCounter.lean` | `ValidW`, `Accurate` |
| Lemma 3.3 | `SpecMoments.lean` | `paper_lemma_3_3_prod`, `paper_lemma_3_3_cond`, `paper_lemma_3_3_marginal`, `paper_lemma_3_3_mean` |
| Definition 4.1 | `SpecMoments.lean` | `ValidW.AdmissibleSpreadLoss`, `ValidW.admissible_min_log` |
| Lemma 4.2 | `SpecMoments.lean` | `paper_lemma_4_2` |
| Lemma 4.3 | `SpecMoments.lean` | `paper_lemma_4_3` |
| Theorem 4.4 | `SpecMoments.lean` | `paper_theorem_4_4_cond`, `paper_theorem_4_4_uncond`, `paper_equation_1` |
| Corollary 4.5 | `SpecMoments.lean` | `paper_corollary_4_5_mgf_cond`, `paper_corollary_4_5_mgf_uncond`, `paper_corollary_4_5_tail`, `paper_corollary_4_5_tail_second` |
| Corollary 4.6 | `SpecMoments.lean` | `paper_corollary_4_6`, `paper_corollary_4_6_queries` |
| Definition 5.1 | `FactNumber.lean`, `SpecFoundations.lean` | `factNumber`, `factNumber_def_spec` |
| Lemma 5.2 | `FactNumber.lean`, `SpecFoundations.lean` | `card_mul_desc_le_factNumber`, `card_mul_desc_le_of_factNumber_le` |
| Proposition 5.3 | `SpecFoundations.lean` | `prop_fact_exactWidth`, `factNum_le_prod_count`, `factNum_le_omega_pow`, `factNum_le_width_real` |
| Section 5.1 | `SpecSampling.lean` | `paper_binary_cond_mean`, `paper_binary_moment_factor`, `paper_binary_lit_success_le` |
| Lemma 6.1 | `SpecSampling.lean` | `paper_lemma_6_1` |
| Theorem 6.2 | `SpecSampling.lean` | `paper_thm_6_2` |
| Remark 7.1 | `SpecCounter.lean` | `hoeffding_gamma_iff`, `gammaPub_lt_hoeffding_requirement` |
| Theorem 7.2 | `SpecCounter.lean` | `count_theorem`, `count_theorem_fresh` |
| Theorem 8.1 | `SpecEndToEnd.lean`, `SpecFoundations.lean`, `Alg4RealK.lean` | `nfa_sample_process_spec`, `nfa_sample_process_queries_le_bigO`, `nfa_sample_uniform_display`, `nfa_sample_uniform_tv_exactWidth`, `nfa_sample_empty` |
| Section 8, sharp cap | `SpecEndToEnd.lean` | `nfa_sample_sharp_uniform_tv` |
| Section 8, Cost | `SpecEndToEnd.lean`, `SpecCost.lean` | `nfa_expected_sampling_queries_le`, `nfa_reuse_uniform_realK`, `final_first_sample`, `final_further_sample` |
| Algorithm 1 | `Algorithm.lean`, `FreshCoins.lean` | `generate`, `algLaw` |
| Algorithm 2 | `AttemptLiteral.lean` | `litAttemptLaw` |
| Algorithm 3 | `LevelCounter.lean`, `FreshPipeline.lean`, `SpecCounter.lean` | `counterLaw`, `freshCounterLaw`, `count_update_spec`, `roundLaw_eq_map_consecBatches` |
| Algorithm 4 | `SpecEndToEnd.lean` | `nfaSampleProcess` |
| Figure 1 | `RunningExample.lean`, `RunningExampleConst.lean`, `RunningExampleMore.lean` | `can_xab`, `bstar_eq` |
| Abstract, Table 1 | `SpecCost.lean`, `AdaptiveCost.lean`, `Comparison.lean` | `nfa_abstract_first_sample`, `nfa_abstract_further_sample`, `κ_le`, `calls_le` |
| Table 2 | `SpecCost.lean` | `table2_count_row`, `table2_sample_first`, `table2_sample_further`, `table2_sampler_published`, `table2_sampler_corrected`, `table2_sampler_published_validator`, `table2_sampler_corrected_validator` |
| Lemma A.1 | `EraseLast.lean` | `lem_erase` |
| Lemma A.2 | `SpecFoundations.lean` | `traceEq_cancellation` |
| Lemma A.3 | `SpecFoundations.lean` | `TraceEq.of_append_of_count_eq` |
| Lemma A.4 | `Traces.lean`, `SpecFoundations.lean` | `C_mono`, `mul_letter_mapsTo_injOn` |
| Lemma A.5 | `Traces.lean`, `SpecFoundations.lean` | `card_nodesAt`, `reach_can`, `par_unique_spec`, `iterate_par_level` |
| Lemma A.6 | `ChildUnique.lean`, `Oracle.lean`, `SpecFoundations.lean` | `child_test_childOf`, `existsUnique_trans_of_isChild`, `childTest_iff_not_mem`, `Node.child_iff_not_mem_below` |
| Lemma A.7 | `FreshCoins.lean`, `AlgorithmEquiv.lean` | `algLaw_eq_model`, `generate_law` |
| Definition A.8 | `SpecMoments.lean` | `ValidW.weightedPathLoss`, `ValidW.bstar`, `paper_bstar_le_bound` |
| Lemma A.9 | `SpecMoments.lean` | `paper_lemma_A_9`, `paper_lemma_A_9_max` |
| Lemma A.10 | `SeriesExplicit.lean` | `one_coin` |
| Lemma A.11 | `PaperForms.lean` | `tel_paper` |
| Theorem A.12 | `SpecMoments.lean` | `paper_theorem_A_12`, `paper_equation_2` |
| Corollary A.13 | `SpecMoments.lean` | `paper_corollary_A_13_theta`, `paper_corollary_A_13_large`, `paper_corollary_A_13_half`, `paper_corollary_A_13_total` |
| Corollary A.14 | `SpecFoundations.lean`, `CorBOrders.lean` | `cor_A14_validW`, `cor_A14_half_validW`, `cor_B_half_width_real`, `cor_B_half_antichain` |
| Proposition A.15 | `SpecSampling.lean` | `paper_prop_A15` |
| Proposition A.16 | `SpecSampling.lean`, `TightBinaryMoments.lean` | `paper_prop_A16`, `prop_binary_survival` |
| Corollary A.17 | `SpecSampling.lean` | `paper_cor_A17` |
| Appendix A.18 | `SpecSampling.lean`, `AttemptBiasFull.lean` | `paper_A18_bound_le`, `paper_A18_mean_ge`, `paper_A18_abort_ge`, `paper_A18_mu_le`, `paper_A18_mean_bot_le`, `paper_A18_abort_bot_le`, `paper_A18_lit_factor`, `paper_A18_lit_asymmetric`, `rejection_biased` |
| Lemma A.18 | `SpecSampling.lean` | `paper_lemma_A18` |
| Lemma A.19 | `SpecCounter.lean` | `majority_lemma` |
| Lemma A.20 | `SpecCounter.lean`, `Median.lean` | `med_mem_of_majority`, `median_mem_of_majority` |
| Appendix A.20 | `SpecCounter.lean`, `GapRemarkRange.lean` | `gap_example`, `printed_bound_fails_small_p`, `printed_bound_fails_at_quarter` |
| Corollary A.21 | `SpecCounter.lean` | `count_corollary`, `count_cost_bigO` |
| Lemma A.22 | `SpecCounter.lean` | `count_budgeted_run` |
| Lemma A.23 | `SpecCounter.lean` | `monotone_weights_lemma` |
| Proposition A.24 | `SpecCounter.lean` | `preprocessing_proposition`, `preprocessing_proposition_zero` |
| Remark A.25 | `SpecCounter.lean`, `RoundDependenceRun.lean` | `runs_iid`, `histLaw_cond`, `counter_round_two_dependent`, `counter_round_two_independent` |
| Remark B.1 | `EndMarker.lean`, `SpecFoundations.lean` | `bijOn_addMarker`, `withMarker_widthLE_iff`, `exactWidth_withMarker`, `nfa_accepts_iff_final_reachable` |
| Appendix B | `SpecCost.lean`, `Comparison.lean`, `ComparisonMore.lean` | `count_le_published_bound`, `count_le_corrected_bound`, `improved_baseline_vs_sample_realK` |
