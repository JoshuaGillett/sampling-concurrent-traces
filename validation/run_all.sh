#!/usr/bin/env bash
# Re-run every validation job (same seeds / limits as the runs reported in RESULTS.md).
# Jobs are time-limited by wall clock, so the NUMBER of random instances depends on the machine;
# the instance sequence for a given seed is deterministic (own xorshift RNG, no std::rand).
# Uses up to ~16 processes at a time; total wall time ~35 minutes.
set -e
cd "$(dirname "$0")"
./build.sh
mkdir -p runs

# 1. exhaustive: normal form, F1, S2a/S2b/S2c  (~2 min)
./s2_factor.exe 10 8 > out_s2.txt
# 2. tightness family (LB) + moment tables       (~1 min)
./lb.exe > out_lb.txt
# 3. PRE numerical part
./pre_check.exe > out_pre.txt

# 4. main checker: F2, F3, S1, A1, A2, SH, A3 (+ PRE.mono, S1 corollary)
./main_check.exe 1000 1 130 45 13 100 > runs/main_structured.txt &          # structured families only
for s in 1 2 3 4 5 6 7 8 9 10; do ./main_check.exe $s 840 80 40 13 -2 > runs/main_rand_$s.txt & done
for s in 101 102; do ./main_check.exe $s 840 220 40 13 -2 > runs/main_large_$s.txt & done
wait
./main_check.exe 2000 1 130 45 13 100 > runs/main2_structured.txt &
for s in 201 202 203 204 205; do ./main_check.exe $s 400 80 40 13 -2 > runs/main2_rand_$s.txt & done

# 5. sampler exactness: F4, SM, TV
./sampler.exe 11 420 14 > runs/sampler_11.txt &
./sampler.exe 12 420 16 > runs/sampler_12.txt &
./sampler.exe 13 420 18 > runs/sampler_13.txt &
./sampler.exe 31 300 13 > runs/sampler2_31.txt &
./sampler.exe 32 300 15 > runs/sampler2_32.txt &
./sampler.exe 33 300 17 > runs/sampler2_33.txt &
wait

# 6. targeted attacks at larger n: SH / A1
./sh_search.exe 21 600 8 80   > runs/sh_21.txt &
./sh_search.exe 22 600 16 80  > runs/sh_22.txt &
./sh_search.exe 23 600 30 100 > runs/sh_23.txt &
./sh_search.exe 24 600 60 100 > runs/sh_24.txt &
./sh_search.exe 25 500 12 150 > runs/sh_25.txt &
./sh_search.exe 26 500 20 150 > runs/sh_26.txt &
./sh_search.exe 27 500 40 150 > runs/sh_27.txt &
./lb_weights.exe 41 300 1 60 100 > runs/lbw_1.txt &
./lb_weights.exe 42 300 2 40 100 > runs/lbw_2.txt &
./lb_weights.exe 43 300 3 30 100 > runs/lbw_3.txt &
./lb_weights.exe 44 300 2 14 100 > runs/lbw_2b.txt &
./lb_weights.exe 45 300 3 12 100 > runs/lbw_3b.txt &
wait

# 7. merge
perl merge_stats.pl --worst runs/main_structured.txt runs/main_rand_*.txt runs/main_large_*.txt > merged_main_batch1.txt
perl merge_stats.pl --worst runs/main2_structured.txt runs/main2_rand_*.txt > merged_main_batch2.txt
perl merge_stats.pl runs/sampler_*.txt runs/sampler2_*.txt > merged_sampler.txt
grep -h "^SEED\|^SHS\|VIOLATION\|FAILED" runs/sh_*.txt > merged_sh.txt
grep -h "^SEED\|^LBW\|VIOLATION\|FAILED" runs/lbw_*.txt > merged_lbw.txt
echo done
