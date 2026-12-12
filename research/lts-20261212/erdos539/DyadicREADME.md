# Dyadic exponent audit, 12 December 2026

This directory audits the previous `Trees.tex` and `Dyadic.tex` for the fixed-dimensional exponent recurrence associated with Erdős 539. It does not claim a solution of the unrestricted Erdős problem.

The full paper proof is `Audit.tex`. It confirms the two-depth optimizer and sorted-neighbor pairing argument, then strengthens the asymptotic remainder to

    |m² E_h(t) - (1/32) Σ_{ell=0}^{h-1} H(2^ell t)|
        ≤ 1/12 - (h+2)/(24·2^h) ≤ 1/12.

Here `m=2^h`, `t=(d-m)/m`, `u_h=m/(2m-1)`, `E_h(t)=beta_d-(1-t)u_h-t*u_(h+1)`, and `H(x)={x}(1-{x})`.

The maximum interpolation error satisfies

    |m² max E_h - h/144| ≤ 19/192.

The earlier constants `1/32`, `1/144` and the subsequential-limit interval `[1/4,9/32]` survived the audit. A transcription error in a newly written polynomial positivity certificate was caught while checking it in Lean and corrected before the final version: the coefficient of `y(1-2y)^3` is **1662**.

## Exact rational computation

Run `python audit.py`. All arithmetic relevant to assertions uses `fractions.Fraction`.

- The original minimum-over-all-splits recurrence matches the proposed optimizer for every `1 ≤ d ≤ 512`.
- Three eight-input examples exhaust all balanced recursive partitions and confirm sorted-neighbor pairing.
- Every dimension `2 ≤ d ≤ 8191` satisfies the stronger finite-depth remainder bound above.

The saved output is `results.json`. The largest observed absolute scaled remainder is about `0.016061`. The finite checks support the general paper proof; they are not its substitute.

## Lean verification scope

Use Lean `leanprover/lean4:v4.33.1` with the Mathlib environment from the pinned formal-conjectures checkout. Put this directory and that checkout's built library paths on `LEAN_PATH`, then compile in this order:

    lean -o Constants.olean Constants.lean
    lean -o Coefficients.olean Coefficients.lean
    lean -o SharpCoefficients.olean SharpCoefficients.lean
    lean -o Propagation.olean Propagation.lean
    lean CheckAll.lean

`Constants.lean` checks the interpolation-gap identity, quadratic orbit inequalities, exact original error budget, and generic telescoping. `Coefficients.lean` checks rational denominator bounds and the denominator simplification. `SharpCoefficients.lean` checks the stronger coefficient bound `c-1/32 ≤ y/6`, the exact finite `1/12` error budget, local error estimate, and telescoping. `Propagation.lean` checks the bound for the propagation factor. `CheckAll.lean` requests axiom audits for the eleven principal helpers.

All four modules compiled successfully with Lean 4.33.1. The final `AxiomsAll.log` confirms that all eleven principal helpers depend only on `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` occurs. The failed intermediate compilation logs are retained for provenance and are superseded by these final checks.

**Boundary:** The optimal-tree argument and identification of actual tree values with the hypotheses of these helper lemmas remain paper mathematics. No theorem in these files asserts the full optimizer or the full asymptotic result. This is additional AI-assisted checking, not external peer review or a priority claim.

The current `Audit.tex` is authoritative. The parent agent rebuilds the final PDF from the maintained LaTeX project before delivery; any older PDF in this working directory can predate the final `1/12` improvement.
