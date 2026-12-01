# OEIS A336344, the progression 6 modulo 32

The denominator for each density and fraction here is the set of numerators \(n\equiv6\pmod{32}\). The conjecture asks for \(1\le k\le n\) coprime to \(n\) such that the Euclidean division count satisfies \(L(n^2,k^2)=2L(n,k)\). The results below concern a subset of numerators and the density of those left over.

## Lean certificates

* For every \(n\ge71\) in any of the 260 disjoint progressions of DyadicCover.lean, the theorem A336344EvenCover.covered gives such a \(k\). The cover consists of 9 classes modulo 2,048, 26 additional classes modulo 16,384, and 225 additional classes modulo 131,072. The union covers exactly 1,009 of 4,096 residues of the branch (24.6337890625%). These proofs include the finite starts and have no computational threshold beyond 71. The earlier 9-class certificate covers 14.0625%.
* AffinePeriod.lean proves a reusable Euclidean-length identity. If \(1\le s<w\), \(\gcd(w,s)=1\), \(C>0\), and \(T>2wC\), then \(L(w(T+wC),s(T+wC)+C)=L(wT,sT+C)\). UnimodularLength.lean proves the determinant-one matrix lemma used here.
* The two final theorems list exactly propext, Classical.choice, and Quot.sound as axioms under Lean 4.33.1. The imported registered statement contains the problem's original placeholder. Neither result depends on it. The finite-family verifier derives from [vidvudsc's odd-numerator proof](https://github.com/lefttosolve2/open-math-agents/pull/128425).

## Periodicity and exact finite enumerations

For any positive \(h\) divisible by 4, and \(n=2m\) with \(m\) odd and \(n\ge16h^3\), the two denominators \(k=m\pm h\) each have a test depending only on \(n\bmod4h^3\). The argument and decision formula are in periodic.md. Lean checks the matrix identity in this argument. The full formula and its combination with the prime sieve have mathematical proofs and computational verification.

Enumerating \(h=4,8,\dots,2048\) yields 377,393,854 of the 1,073,741,824 branch residues modulo 34,359,738,368, or about 35.14754%. The uniform threshold is \(n\ge137,438,953,472\). conditional_union.csv reports all stages, and conditional.csv distinguishes the eight classes \(m\bmod128\).

For an odd prime \(p\), the test \(k=p\) depends only on \(n\bmod p^2\). In the previous exhaustive table, \(g_p\) of \(p^2\) residues pass. The new tests \(k=m\pm4p\) have periods dividing \(128p^3\) in \(m\). After fixing \(c=m\bmod128\), write \(J_{p,c}\) for the number of residues of \(m\bmod p^3\) that fail all three tests. The multiplier refining the old fixed-prime cap for this prime and this class is
\[
 \frac{J_{p,c}}{p(p^2-g_p)}.
\]
For the chosen dyadic shifts, let \(U_c\) be the proportion of the pure power-of-two residues within \(c\) missed by all the shifts. The eight choices of \(c\), namely \(3,19,\ldots,115\), have equal weight. The Chinese remainder theorem makes the odd-prime factors independent conditional on the dyadic digits. Thus the exact density of numerators missed by every test, beyond all size thresholds, is
\[
 \left(\prod_{3\le p\le4093,\ p\ {\rm prime}}
 \frac{p^2-g_p}{p^2}\right)
 \frac18\sum_c U_c\prod_{3\le p\le211,\ p\ {\rm prime}}
 \frac{J_{p,c}}{p(p^2-g_p)}.
\]
The resulting upper relative density of counterexamples is below \(5.79323\times10^{-23}\). The exact fraction evaluates to approximately \(5.7932294747757912\times10^{-23}\), or 20.09403% of the earlier fixed-prime bound. The baseline uses all 563 odd primes through 4093. The new tests use all 46 odd primes through 211. The fixed-prime counts come from the [previous independent exhaustive verification](https://github.com/NOELOO6/lean-conjecture-proofs/tree/main/Research/continued_fraction_sieve). The included Python program independently checks all 46 overlapping fixed-prime counts. The earlier [finite numerator scan](https://github.com/NOELOO6/lean-conjecture-proofs/actions/runs/46413433561) reported no counterexamples through \(10^{12}\); this packet does not repeat that scan.

## Reproduce

In a shell with GNU C++ supporting unsigned __int128 and Python 3, run these commands from this folder. They regenerate the enumerations and compare exact integer ratios. The dyadic count examines more than a billion classes. The C++ programs separately compare sample rows with raw Euclidean division, including all relevant rows for primes through 23 in the joint prime test.

~~~sh
g++ -O3 -std=c++17 conditional_period.cpp -o conditional-period
./conditional-period 11 >conditional_union.csv 2>conditional.csv
g++ -O3 -std=c++17 joint_sieve.cpp -o joint-sieve
./joint-sieve 211 >joint211.csv
python joint_bound.py
~~~

To recheck the Lean proofs with the pinned formal-conjectures checkout at 9097e2f90e66d2f6244209cb1c07f7120d17ec53 and its mathlib dependency, set the two absolute shell paths below. The first Lean invocation compiles the original registered problem statement. The final two modules print the axioms of the proved results.

~~~sh
export BUNDLE="$PWD"
cd /path/to/formal-conjectures
lake env bash -c '
  cd "$BUNDLE" || exit 1
  export LEAN_PATH="$BUNDLE:$LEAN_PATH"
  for f in OMAStatements/S_oeis_a336344 ProgressionVerifier DyadicCover UnimodularLength AffinePeriod; do
    lean --root "$BUNDLE" -o "$f.olean" "$f.lean" || exit 1
  done
'
~~~

