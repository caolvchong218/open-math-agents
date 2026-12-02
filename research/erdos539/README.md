# Erdős 539 — fixed dimensions and the logarithmic correction

This AI-assisted research draft proves two related partial results. It leaves the order of the unrestricted cofactor threshold up to constant factors open. No independent peer review or priority claim.

* For finite sets of vectors in d positive integer dimensions, count distinct coordinatewise positive parts of ordered differences. The minimum for n points is of order n^β(d), with constants depending on d. The lower estimate holds over the reals and the upper construction uses nonnegative integer coordinates. β(1)=1. For d>1 minimize (β(a)+β(b))/(1+β(a)+β(b)) over positive a+b=d. In particular β(3)=5/8 and β(4)=4/7.
* For the actual FormalConjectures function h, which allows sets containing zero, log(h(n)/√n) has order √log n. FineBounds proves eventual lower and upper bounds of √n exp(c√log n) for c=1/9 and c=9/4 respectively. The lower bound uses axis compression and a sparse coordinate projection. Stretched gives another proof via weak PFR with constants 1/10000 and 100.

## Replaying the checks

Use Python 3 and elan with Lean 4.33.1. Prepare the following Git checkouts at the specified commits.

* FC — [FormalConjectures](https://github.com/google-deepmind/formal-conjectures), 9097e2f90e66d2f6244209cb1c07f7120d17ec53. Use the Lake project with the pinned dependencies and prebuilt Mathlib and FormalConjectures imports.
* LOWER — [Kenta Kitamura](https://github.com/KitaKen1/erdos-539-sqrt-disproof), 78e0a02a462321e110c182b58e48dbbb8280ad4b.
* UPPER — [Kenta Kitamura](https://github.com/KitaKen1/erdos-539-formal-conjectures), 79897cf9241390eb168572f4a481e29e0e64b5f7.

Substitute checkout paths and new output directories in the commands below.

```
python FineReplay.py FC LOWER UPPER NEW_DIR_1
python Replay.py FC LOWER UPPER NEW_DIR_2
```

The first command uses the elementary projection. The second uses weak PFR. Each rebuilds the problem and research modules from source, adjusts three proofs for Lean version compatibility, and audits the final theorem types and axiom lists. Both rely on the installed library artifacts. The upstream problem file contains placeholders. The audited conclusions depend only on propext, Classical.choice and Quot.sound. See FineAudit.txt and FinalAudit.txt.

## Sources and scope

Anchored.tex presents the geometry and fixed-dimensional construction. The formal proofs use different counting estimates in places. The exponent-vector reduction, cofactor transfer and construction modules build on Kitamura's Lean projects linked above. The upper family is due to [ProofCouncil, Appendix A](https://arxiv.org/abs/2607.09474). For earlier fixed-dimensional lower bounds see [Holzman, Lev and Pinchasi](https://doi.org/10.1017/S0963548308009139). See the source headers for reused code and attribution.

Constants.tex is a separate, unformalized investigation of stronger constants. Summary.tex is a Chinese guide. FineAudit.txt certifies only the constants 1/9 and 9/4.
