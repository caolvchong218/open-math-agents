# Fixed-dimensional exponent recurrence: checked supplements

This directory concerns the recurrence

    beta(1) = 1
    beta(d) = min_{a+b=d, a,b>0} (beta(a)+beta(b))/(1+beta(a)+beta(b)).

Its interpretation as the sharp exponent for fixed-dimensional positive-difference counts is part of the earlier Erdős 539 research draft. This supplement does not determine the unrestricted cofactor threshold up to constant factors.

## Kernel-checked results

`Equality.lean` proves, for every positive integer d,

    beta(d) = d/(2d-1)  iff  d is a power of two.

Consequently the lower bound is strict for all other positive dimensions. The proof uses equality conditions in the quadratic convexity gap and strong induction. It is not a finite computation.

`All64.lean` proves all exact values for 1<=d<=64, tests all 2016 ordered positive splits, and proves uniqueness of the minimizing split up to swapping its two children. In this range the minimizing split agrees with the proposed dyadic rule. For example beta(12)=116/221, attained by 4+8, whereas 6+6 gives 52/99. Python proposes the rational table; Lean independently checks it with `decide +kernel`.

`FixedBeta.lean`, `AnchorScalar.lean`, and `FixedValues.lean` are snapshots of our earlier definitions and proofs with narrowed Mathlib imports. The declarations are unchanged. The audit files list only `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` or native evaluation axiom is used.

## Paper theorem and algebraic checks

`Audit.tex` proves the optimal dyadic split in every dimension and gives an explicit bound for the second-order interpolation error. It contains the full statement and proof, with precise verification limits. The algebraic helper modules supplied alongside it check the stated coefficient, error-budget, and telescoping identities, but the general tree-optimization argument itself remains a paper proof.

`audit.py` compares the original minimum-over-all-splits recurrence against the proposed rule through d=512, and checks the expansion at every d from2 through8191 using exact rational arithmetic. Finite tests support the paper proof; they do not replace the proof in unbounded dimensions.

## Reproduction and scope

Use Lean4.33.1 and the Mathlib dependency pinned by FormalConjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Compile the dependency modules before importing the final modules, and run `audit.py` with Python3.

This is AI-assisted research, not external peer review. No priority claim is made. The original unrestricted Erdős539 problem is not claimed solved by these files.
