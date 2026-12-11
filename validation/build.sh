#!/usr/bin/env bash
# Build all validation programs (g++ with GMP; Strawberry Perl's toolchain at /c/Strawberry/c/bin works).
set -e
cd "$(dirname "$0")"
FLAGS="-O2 -std=c++17 -Wall -Wno-unused-variable -Wno-misleading-indentation"
for p in s2_factor main_check sampler lb lb_weights sh_search pre_check; do
  echo "building $p"
  g++ $FLAGS $p.cpp -o $p.exe -lgmp
done
