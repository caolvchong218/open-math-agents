# How many extremal integer models?

Use the classification in Diameter.md, with s=n−3 and M=2^s−1. As s→∞ the number of saturated configurations of maximum primitive diameter, up to real affine equivalence, is

    (φ(M)/(2s)) (1 + O(exp(−c√s)))

for an absolute c>0. In particular the primitive constraint has asymptotically the same frequency as for a uniform residue. The residues themselves need not be close to uniform modulo M.

Take a uniformly chosen proper cyclic ternary word of length s. Put X=Σ_{j=0}^{s−1} 2^j t_j, using the reversed indexing convention for the weighted sum. We estimate Pr(gcd(X,M)=1).

## Mixing at small moduli

Let U be the three by three matrix with zero diagonal and other entries 1/2, and D(v)=diag(1,exp(2πiv),exp(4πiv)). The characteristic function at v is

    tr( D(v) U D(2v) U … D(2^(s−1)v) U ) / tr(U^s).

Here tr(U^s)=1+2(−1/2)^s. The Euclidean operator norm of U is one and it preserves the norm only on constant vectors, by its eigenvalues 1,−1/2,−1/2. Thus whenever the distance of w from the integers is at least 1/4, the norm of U D(w) U is at most a uniform ρ<1 by compactness. Equality would force D(w) to preserve the constant line.

For nonzero v=a/q mod 1 with q odd, each consecutive block of ⌈log₂ q⌉+2 iterates contains such a w. Indeed the distances are at least 1/q and double at each step as long as they are less than 1/4. Select a disjoint collection of these contracting triples by skipping the first phase and taking alternate blocks. All other factors have norm at most one. The trace is bounded by three times the norm. Fourier inversion now gives uniformly in every residue b and odd q≥3

    Pr(X=b mod q) = 1/q + O(exp(−c₀ s/log q))

for some absolute c₀>0, because the factor 1/q cancels the cost of summing frequencies.

## Anti-concentration for large primes

For large p dividing M put l=⌊log₂ p⌋−1. Condition on all digits except the l lowest. The number of allowed completions with the two neighboring digits fixed is at least c₁ 2^l for l≥2, since it is an entry of (2U)^(l+1). Their weighted sum fits in [0,2^(l+1)−2], so at most one integer sum works for a given residue.

Even allowing improper words, the number of representations of an integer by l digits 0,1,2 with binary weights is at most F_(l+1), where F_1=F_2=1. Indeed let N_l(j) count them, zero outside the range. Then N_l(2j)=N_(l−1)(j)+N_(l−1)(j−1) and N_l(2j+1)=N_(l−1)(j). Each adjacent pair at level l therefore comes from an adjacent pair at level l−1 by replacing one entry by the sum. Starting at level zero with a single unit mass, the sorted pair is componentwise bounded by (F_l,F_(l+1)), with F_0=0. Thus Pr(p|X) ≪ p^(−η) for η=1−log₂((1+√5)/2)>0.

## Truncating the sieve by product

Take Y=exp(a√s) with sufficiently small constant a>0. At most s distinct primes divide M. Discarding those above Y costs O(sY^(−η)) in the probability and at most s/Y in the Euler product. For primes dividing M up to Y expand the product of (1−1_{p|X}) in fixed prime order, stopping a branch as soon as the product d of its selected primes first exceeds Y. At a stopped branch the still unexpanded factors have absolute value ≤1, so the error is bounded by the sum of 1_{d|X} over its stopping products. Each stopping product belongs to (Y,Y²] and arises at most once (the last selected prime identifies the stopping step). Complete branches likewise have distinct products d≤Y. Apply the same truncation to the Euler product with factors (1−1/p), now bounding each stopped term by 1/d.

By small-modulus mixing the total comparison cost on both kinds of branches is bounded by

    O(Y² exp(−c₀ s/(2 log Y))) + 2 Σ_{d|M, squarefree, d>Y} 1/d.

The first term decays exponentially in √s when a is small. The sum is at most

    Y^(−1/4) ∏_{p|M} (1+p^(−3/4)) ≤ Y^(−1/4) exp(O(s^(1/4))),

by bounding the sum over at most s distinct primes by the first s positive integers. This proves Pr(gcd(X,M)=1)=φ(M)/M + O(exp(−c₂√s)). Since the j-th smallest prime divisor is ≥j+1, the main term is ≥1/(s+1), so the error can be made relative after decreasing the constant.

Finally the number of proper words is 2^s+2(−1)^s. On primitive words the rotation/complementation action is free: a nontrivial stabilizer would imply 2^j≡±1 mod M for some 0≤j<s, which forces the identity for s≥3. Dividing by 2s gives the stated result.

This is a paper argument only, with no claim of priority or independent peer review.
