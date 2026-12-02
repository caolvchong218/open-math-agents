# Convex prime sequences and Erdős 455

AI-assisted work in progress. We do not prove divergence of q(n)/n². No priority or peer review is claimed. The Lean sources target Lean 4.33.1 with formal-conjectures revision 9097e2f90e66d2f6244209cb1c07f7120d17ec53.

## Overlapping windows

ConvexPrimes.lean proves the deterministic estimate H1 and derives the original conclusion from H2 alone. H2 is an open finite-chain counting hypothesis. Counting *every* starting position lets the sum of the k-step gap increases telescope. Markov's inequality bounds the number of starts with excessive spread. Injectivity then gives many distinct starting primes.

[The source of the chain approach, §5](https://satoru.net/math/455/) counts disjoint blocks. In its notation write U(X) for the number of distinct starts of eligible chains and T(X) for the total chain count. Even U(X)=o(√X) implies H2, whereas the cited criterion uses T(X)=o(√X/K). Indeed for fixed C≥1 set X=(2Cn)² and k=K(X)−2. For large n the size conditions hold and 16Ck ≤ K log log X. Starts below √X contribute at most π(2Cn)=o(n). Above the cutoff all gaps are even, bounded by √X, and the endpoint is at most X. These starts therefore contribute at most U(X). This comparison is on paper only.

## Multiplicities

The same file bounds the number of occurrences of a set B of gaps up to D by the sum over r≥1 of min(|B|,⌊D/P(r)⌋), where P(r) is the product of primes up to r. Already known ideas include the [least omitted prime bound on repetitions](https://www.erdosproblemaday.com/report/455). A repeated gap d gives consecutive primes in the selected sequence forming an arithmetic progression. If a prime p≤d+1 is at most the multiplicity, terms 1 through p all exceed p, forcing p to divide d. A prime factor of d+1 therefore bounds the multiplicity by d. This lets the same argument apply to every prime up to the multiplicity.

For U=|B|≥1 with U=o(D), the bound is at most (1+o(1))U log(D/U). Indeed, fix ε>0 and truncate at (1+ε)log(D/U). By the prime number theorem, the remaining geometric tail is o(U). Then send ε to zero. It follows that zero natural density of the gap values implies o(D) occurrences up to D. By monotonicity the latter implies d(n)/n→∞, hence q(n)/n²→∞ by summing the last half of the gaps. Conversely q(n)≤q(0)+n d(n), so divergence forces zero density. The asymptotic estimate uses paper reasoning.

The equivalence with zero density is also checked by growth_iff_sparse. GrowingSieve.md and SmoothSigns.md give a paper-only convex model that passes increasingly strong small-prime tests but has quadratic growth and gap density one half.
