# LeftToSolve mathematical certificates

These sources accompany two desk cards worked on by @caolvchong218 in December 2026. The original problems remain open. All theorem names below refer to declarations in this directory.

## Continued-fraction length doubling

Write \(L(a,b)\) for the number of Euclidean divisions and call a denominator \(1\le k\le n\) a witness if it is coprime to \(n\) and \(L(n^2,k^2)=2L(n,k)\). OEIS A336344 asks whether every \(n\ge71\) has a witness. [Registered question](https://lefttosolve.com/p/oeis-a336344) · [OEIS](https://oeis.org/A336344)

* For any odd prime power \(K=p^e\) with \(e\ge2\), or \(K=\ell p\) for odd primes \(\ell<p\) with \(p\not\equiv1\pmod\ell\), one can prescribe the least witness to be exactly \(K\) and the least prime witness to be any prime \(P>K\). Arbitrarily large examples occur in every even residue class modulo every positive power of two. See `prescribed_prime_power_pair` and `prescribed_semiprime_pair`.
* `classify_lifts` proves that for \(K\ge3\) and \(n=1+Ku\), doubling occurs exactly when \(2(u\bmod K)+1=K\). The companion `divisor_test` determines which divisors are already witnesses in the canonical residue class. These criteria also explain the congruence on the semiprime construction.
* `multiple1215_residue_two_mod_four` gives a witness whenever \(1215\mid n\), \(n\equiv2\pmod4\), and \(n\ge71\). On \(n\equiv30\pmod{32}\), divisibility by 45 suffices. So does divisibility by \(q^3\) for any \(q\bmod96\in\{53,75,81,83,85,93\}\). See `Divisor45.lean` and `CubeDivisors.lean`.
* On \(n\equiv6\pmod{32}\), 260 disjoint progressions cover 1009 of 4096 residues modulo 131072, for every \(n\ge71\). The **relative upper density** of possible exceptions in this branch is below \(5.79323\times10^{-23}\). The latter combines a periodicity argument, exact finite enumerations, and the previously published fixed-prime counts. The subdirectory documents which steps are kernel-checked. [Density derivation and reproduction](continued-fractions/density/README.md) · [Prior work and attribution](https://github.com/NOELOO6/lean-conjecture-proofs/blob/e94dbbe1205b93b187c79fbe305f346d4b757e6a/solutions/A336344.md)

## Analytic comparison for the Bost conjecture

For every discrete group \(G\), the sources construct the homomorphism from its complex convolution algebra \(\ell^1(G)\) into the reduced group \(C^*\)-algebra on \(\ell^2(G)\). They prove injectivity by recovering coefficients on the unit delta vector, contractivity, compatibility with conjugate inversion, and density of the image. For finite \(G\) the map is an algebra isomorphism with inverse bound \(\|\lambda^{-1}(T)\|_1\le |G|\,\|T\|\). The formalization gives the concrete analytic comparison. The Bost conjecture concerns a further assembly map in equivariant K-homology. [Card](https://lefttosolve.com/p/wp-bost-conjecture) · [Lück–Reich, Conjecture 104](https://www.uni-muenster.de/imperia/md/content/theoretische_mathematik/topologie/lueck-reich-survey.pdf)

`BostTransport.lean` is the earlier contribution of er3s56, including NicholasWierenga's convolution algebra. Their source and credit block are preserved. The other Bost modules add the representations, integrated form, coefficient recovery and comparison used here. [Pinned dependency](https://github.com/er3s56/open-math-agents/blob/405be9f9415fc9e2ce8e866fc878e2e8ed971b21/research/wp-bost-conjecture/BostTransport.lean)

The file `KZero.lean` presents the Grothendieck group of matrix idempotents modulo continuous paths, zero blocks and block sums. It proves the universal property and homotopy invariance. `StableK1.lean` and `CommonStage.lean` construct the underlying set of stable invertible-matrix classes and prove the common-stage path criterion. The file `FiniteKComparison.lean` constructs the induced maps on both models for every discrete group. It proves that for finite groups the former is a group isomorphism and the latter a bijection. [Blackadar, Chapters 5 and 8](https://bruceblackadar.com/Mathematics/book6.pdf)

For finite-dimensional complex algebras the stable invertible-matrix classes form a singleton. An affine complex line between an invertible matrix and the identity meets the singular set only finitely often. A path avoiding those points gives the homotopy. `FiniteComplexK1.lean` verifies this argument for arbitrary finite-dimensional complex algebras with continuous scalar multiplication and addition. `FiniteGroupK1.lean` specializes it to both group algebras for every finite group.

`ScalarKZero.lean` proves that the trace of a complex idempotent equals its integer rank, and is consequently constant along a continuous path of idempotents. The resulting homomorphism on K₀ sends the unit to 1. For **every discrete group** the augmentation of the convolution algebra, given by summing coefficients, induces an integer-valued map whose composite with the multiples of the unit class is the identity on the integers. Thus K₀ of the complex ℓ¹ group algebra has a split copy of the integers (`BostAugmentation.dimension_splits`).

In `BlockPaths.lean` a product of elementary triangular paths exchanges two diagonal blocks. `GroupLaw.lean`, `PaddingBlocks.lean` and `StableGroup.lean` use this path and the common-stage criterion to give the stable classes their abelian group law. Block sum computes addition, and continuous homomorphisms act by additive maps. In `FiniteKOneGroup.lean` the specific comparison on K₁ respects this law for all discrete groups and is an isomorphism of abelian groups for finite groups.

## Reproduction

Use Lean 4.33.1 with Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The pinned formal-conjectures checkout used commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. From a checkout with the pinned Mathlib objects built, run the following command with an absolute path to this directory.

```sh
lake env python /path/to/certificates/verify.py
```

Select either group with `--part continued-fractions` or `--part bost`. Generated objects and audit logs go to `.verification`, or to a directory supplied with `--build`. The registered OEIS conjecture is an imported statement containing its original placeholder. The printed axiom lists for the new theorems exclude that placeholder. The project uses Apache-2.0 licensing.
