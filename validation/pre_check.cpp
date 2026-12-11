// pre_check.cpp -- PRE (numerical part): Pr[Bin(xi,p) >= xi/2] <= (4p(1-p))^(xi/2) for p < 1/2,
// checked exactly (squared, to avoid the half-integer power) for xi = 1..80, p = i/200, i = 1..99.
// The event "the coordinatewise median is inaccurate in some coordinate" is contained in
// "at least xi/2 runs are bad" (if more than half the runs are simultaneously accurate, every
// coordinate's median lies between two accurate values); that containment is also checked by
// brute force for xi <= 9 over all good/bad patterns with adversarial bad values (lower, upper or
// either median for even xi).
#include "common.hpp"
int main() {
  long n = 0, viol = 0; double worst = 0; int wx = 0, wi = 0;
  for (int xi = 1; xi <= 80; xi++) for (int i = 1; i <= 99; i++) { Rat p(i, 200), q = Rat(1) - p, tail(0), c(1);
    std::vector<Rat> pp(xi + 1), qq(xi + 1); pp[0] = qq[0] = Rat(1); for (int j = 1; j <= xi; j++) { pp[j] = pp[j - 1] * p; qq[j] = qq[j - 1] * q; }
    for (int j = 0; j <= xi; j++) { if (2 * j >= xi) tail += c * pp[j] * qq[xi - j]; c = c * Rat(xi - j) / Rat(j + 1); }
    Rat rhs = rpow(Rat(4) * p * q, xi), lhs = tail * tail; n++; if (lhs > rhs) viol++; double r = (lhs / rhs).dbl(); if (r > worst) { worst = r; wx = xi; wi = i; } }
  printf("PRE binomial tail: %ld (xi,p) pairs, violations=%ld, worst (tail^2)/(4p(1-p))^xi = %.6f at xi=%d p=%d/200\n", n, viol, worst, wx, wi);
  // containment: values in {0 = too low, 1 = accurate, 2 = too high}; median (lower and upper) must be 1 whenever #accurate > xi/2
  long pat = 0, bad = 0;
  for (int xi = 1; xi <= 9; xi++) { long tot = 1; for (int j = 0; j < xi; j++) tot *= 3;
    for (long code = 0; code < tot; code++) { std::vector<int> v(xi); long c = code; int good = 0; for (int j = 0; j < xi; j++) { v[j] = (int)(c % 3); c /= 3; if (v[j] == 1) good++; }
      if (2 * good <= xi) continue; std::sort(v.begin(), v.end()); pat++; if (v[(xi - 1) / 2] != 1 || v[xi / 2] != 1) bad++; } }
  printf("PRE median containment: %ld patterns with a strict majority of accurate runs (xi<=9), median inaccurate in %ld\n", pat, bad);
  return 0;
}
