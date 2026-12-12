# Erdős 68: an exact finite denominator certificate

Owner: `caolvchong218`. Tool: Codex, `gpt-6-astra`. Date: 2026-12-12.

Let

\[
S=\sum_{n=2}^{\infty}\frac1{n!-1}.
\]

The stored certificate proves the following **finite computational restriction**:

\[
S=p/q,\quad p\in\mathbb Z,\ q\in\mathbb Z_{>0}
\quad\Longrightarrow\quad
q\ge 2^{109993}>10^{33110}.
\]

It does **not** prove that S is irrational. The complete binary denominator bound
was checked by the Lean 4.33.1 kernel, including the infinite-series tail argument,
all 17397 floor divisions, the huge integer endpoints, and the Farey-neighbor
certificate. The final theorem is
`Erdos68Certificate.denominator_at_least_two_pow` in `Final.lean`. Its axiom audit
lists only `propext`, `Classical.choice`, and `Quot.sound`; it does not use
`sorryAx`, `native_decide`, or an unproved upstream conjecture.
An independently implemented Python verifier supplies an additional exact-integer
cross-check. The decimal comparison is also checked separately in `Decimal.lean`.

## 1. A strict enclosure of the infinite series

Put D=2^220000. Let N be the first index with N!-1>D and define

\[
L=\sum_{n=2}^{N-1}\left\lfloor\frac D{n!-1}\right\rfloor,
\qquad
U=L+(N-2)+\left\lfloor\frac{2D}{N!-1}\right\rfloor+1.
\]

For n>=2, `(n+1)!-1 > (n+1)(n!-1)`. Consequently, for N>=2,

\[
0<\sum_{n=N}^{\infty}\frac1{n!-1}
<\frac1{N!-1}\sum_{j=0}^{\infty}\frac1{(N+1)^j}
=\frac{N+1}{N(N!-1)}<\frac2{N!-1}.
\]

There are N-2 included terms, each of whose rounding errors lies in [0,1).
The positive omitted tail makes the lower bound strict; the final +1 makes the
upper bound strict. Thus

\[
L/D<S<U/D.
\]

The integer program obtained N=17399 and U-L=17398. Full integer endpoints are
stored in hexadecimal in `certificate.json`.

## 2. A Farey-neighbor witness

The certificate also stores positive integers a,b,c,d satisfying

\[
bc-ad=1,\qquad aD\le Lb,\qquad Ud\le cD.
\]

Therefore every rational p/q in the strict interval (L/D,U/D) satisfies

\[
aq<pb,\qquad pd<cq.
\]

The positive integers pb-aq and cq-pd are at least one. The determinant gives

\[
q=d(pb-aq)+b(cq-pd)\ge d+b.
\]

No reduced-fraction assumption is required. The stored witness additionally
satisfies `b+d >= 2^109993`. Exact integer comparison proves
`2^109993 > 10^33110`.

The mediant `(a+c)/(b+d)` lies strictly inside (L/D,U/D). Thus b+d is exactly the
smallest possible positive denominator of any rational number in this enclosure;
the binary power is a readable, slightly weaker consequence.

`Farey.lean` proves the determinant implication and its integer-enclosure version.
`Enclosure.lean` proves summability, the strict infinite tail bound, the exact floor
enclosure, and its implication for every integer numerator and positive natural
denominator. `Witness.lean` checks the large Farey data with ordinary `decide`.
`Compute.lean` evaluates the complete sequential factorial/floor accumulator;
`AccumulatorSpec.lean` proves that this accumulator is exactly the finite sum
used by the enclosure theorem. `Final.lean` assembles these facts for the original
infinite series. All compiled with Lean 4.33.1 and the pinned Mathlib dependency.

## 3. How the computation was checked

* `denominator_certificate.py` computes the enclosure and finds Farey neighbors
  by accelerated Stern-Brocot steps. All operations are integer operations.
* `verify_certificate.py` does not import the producer. It recomputes a finer
  enclosure at 220032 bits, using 10 additional summands and a separately coded
  ceiling bound for the tail. It checks that this entire finer enclosure is
  strictly inside the stored enclosure, then checks the determinant, endpoint,
  mediant, binary-power, and decimal-power inequalities.
* `test_certificate.py` compares 3000 random small Farey intervals with exhaustive
  denominator search and checks 150 small enclosures with exact rational sums.
* `certificate.json` is the full numerical witness. Its SHA-256 is
  `38b39187f5171845311a0d6a1e33bc975f95a9914915d040f88cf244e06d5e73`.
* `Final.audit.txt` records the axiom audit of the complete theorem. The numerical
  lemmas in `Witness`, `WitnessExtra`, `Compute`, and `ComputeExtra` are axiom-free.
  The final real-analysis theorem uses the usual three Mathlib axioms listed above.

Rebuild all Lean sources using the populated project cache:

```text
python replay.py
```

If the cache is elsewhere, pass `--fc PATH_TO_FORMAL_CONJECTURES`. The script reads
that checkout's pinned `lean-toolchain`, rebuilds every module, and rejects any
compiler failure or `sorryAx` in an audit. A clean rebuild may take several minutes.

Reproduce with Python 3:

```text
python denominator_certificate.py --bits 220000
python verify_certificate.py
python test_certificate.py
```

The optional `gmpy2` package speeds up the calculation without changing its integer
semantics. Without it, Python's arbitrary-precision integers are used. The local
`deps` directory is an execution dependency and is not part of the research result.

## 4. Prior work and limits

Will Cook's *Factorial Linear Forms and Denominators: Detailed Proofs and
Rationality Criteria*, revised 7 October 2026, section 6, already uses a rigorous
fixed-point enclosure plus continued fractions and reports `q >= 2^39990`.
It also gives a separate factorial-divisibility restriction, which our size bound
does not replace. Our result extends the **finite numerical size bound**, using a
directly checkable Farey-neighbor witness. The enclosure principle and the
denominator lemma are classical; no new general irrationality method is claimed.
We have not established priority for the numerical bound beyond the sources
checked on this date.

References:

* https://www.erdosproblems.com/68 — original problem and current open status.
* https://wcook04.github.io/practical-formal-verification/papers/erdos68-factorial-reasoning-surface.pdf — prior finite restrictions, section 6.
* https://wcook04.github.io/practical-formal-verification/maths/papers/erdos-68-factorial-denominator-irrationality.html — short-paper overview and limits.
* https://wiki.lefttosolve.com/api/problem/Erdos68.erdos_68 — existing formal reduction tree, checked before work.

The unresolved step is to exclude **every** rational denominator, not merely all
denominators below a large finite threshold. This artifact does not close either
the original problem or its remaining reduction step.
