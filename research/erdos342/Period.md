# Restrictions on an eventual Ulam period

This partial result concerns [Erdős 342(ii)](https://www.erdosproblems.com/342). AI-assisted derivation, no priority claim. Start U at 1,2. Use zero-based indexing for the theorem. If the gaps repeat every p > 0 positions starting at N, then a(i+p) = a(i)+T for all i >= N, with T > 0. Necessarily

* N >= 30,769,478.
* T >= 46,357. Among T <= 100,000 only 46,357, 68,180, 87,292, 90,003 and 92,714 survive the test below.

T is an increment in value. The second bound does not apply to p. These tests place no finite upper bound on N or T.

## Proof of the restrictions

Each tail residue modulo T supplies a full progression from some point on. If two such residues sum to a tail residue, every sufficiently large term in the latter has arbitrarily many decompositions, even when the two residues agree. This contradicts uniqueness. Likewise two distinct terms divisible by T would both be usable as first summand of every sufficiently large tail term. More generally each tail residue has exactly one early term that can be subtracted to leave a tail residue. For existence, consider terms bigger than twice every early term. For uniqueness, translate far enough down the progression.

PeriodicUlam.lean proves the structural restrictions against FormalConjectures revision 9097e2f90e66d2f6244209cb1c07f7120d17ec53, Lean 4.33.1. In particular translation and modular_sum_free work at the given N. PeriodicAudit.lean lists axiom checks. The computation below is separate from the kernel proof.

## Reproduce the finite calculation

Compile Ulam.cpp with g++ -O3 -std=c++17 and run with argument 1000000000. See billion.txt. The witness is 416008108 + 557484680 = 973492788. Its smaller summand has one-based index 30769478, hence it must precede the tail. For each T discard it as soon as two multiples belong to the prefix.

The enumeration borrows the phase idea and frequency from [Gibbs and McCranie](https://vixra.org/pdf/1711.0134v1.pdf), who computed a much longer prefix. No distribution hypothesis enters. With Q = 2^48 let F(x) be the distance of 115196049354017 x to Q times the integers. For a+b=n the three distances F(a), F(b), F(n) are pairwise circular distances on three points (phases of 0, a, n). Each is bounded by the corresponding consecutive arc, so their sum is at most Q. Scan monotone buckets through the one containing floor((Q-F(n))/2), counting each distinct pair from the endpoint with lesser (F,index). Unsigned wraparound preserves residues modulo Q. Reject early on two distinct representations already tracked using the first 1024 terms. The ring buffer length exceeds each of these terms, checked by assertion. At most 1024 tracked pairs contribute to any entry. Compare counts with a direct pair scan through 20000 and published counts at three powers of ten.
