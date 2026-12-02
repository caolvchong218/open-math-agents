# An algebraic pair estimate related to Erdős 349

AI-assisted research draft, not peer reviewed. No priority claim.
The parity question in [Erdős 349](https://www.erdosproblems.com/349)
remains open. Repeated.lean checks only finite repetition estimates
for the floors of $(3/2)^n$ modulo four. The following argument is
on paper and invokes the Subspace Theorem externally.

For any reduced rational $b=u/v>1$ with $v\ge2$, any nonzero real
algebraic $K$ and $0<\theta<1$, only finitely many $0\le n<m$
satisfy $\mathrm{dist}(K(b^m-b^n),\mathbb Z)\le\theta^m$.
In particular this gives the hypothesis in
[Stephan, arXiv:2609.19007, Theorem 5.15](https://arxiv.org/pdf/2609.19007#page=20)
for algebraic growth constants, including the distinct-gap case.

Suppose infinitely many, and take a nearest integer z.
In the unbounded-gap case pass to a subsequence with gaps tending
to infinity. Apply [Schlickewei's theorem as stated by Bilu,
Theorem 2.3](https://arxiv.org/pdf/0907.2098#page=4)
to integer vectors $v^m(b^m,b^n,z)$, with the real place and the
primes dividing $uv$. Use the coordinate forms everywhere except
for the last real form $K(X-Y)-Z$. The forms are independent at
each place and algebraic. The product of absolute values is at
most $\theta^m$. Indeed the first two coordinates prior to scaling
are S-units, z is integral at all finite places, and the scaling
factor itself is an S-unit. The sup norm is $O_K(u^m)$, so the
bound beats a negative fixed power of the norm.

A proper rational linear subspace therefore contains infinitely
many of the vectors. Write a fixed nonzero vanishing linear form
on it as $AX+BY+CZ$. Divide out the scaling and substitute for z.
First divide by $b^m$ to deduce $A+CK=0$, then by $b^n\ge1$ to
deduce $B-CK=0$. Thus $C\ne0$ and $z=K(b^m-b^n)$ exactly.
For irrational K this is impossible. For rational K take any
prime p dividing v. The valuation of the RHS is
$\nu_p(K)-m\nu_p(v)$, eventually negative.

In the bounded-gap case fix a gap h recurring infinitely often.
Use two coordinates $v^m(b^m,z)$ and the last real form
$K(1-b^{-h})X-Z$. The identical product and norm bounds apply.
A fixed rational line forces an exact equality by division by
$b^m$, giving the same contradiction.

For b=3/2 and K=1, any repeated mod-four floor blocks of length
r+1 yield distance strictly below $(2/3)^r$ by the Lean lemma.
Thus the longest such repetition ending its two starting positions
at or before m has length $o(m)$ (fixed early pairs also cannot
repeat indefinitely, since the power difference is nonintegral).
For each fixed C, all length-r blocks starting through Cr are
therefore different for large r. In particular their factor
complexity divided by r tends to infinity. This does not exclude
an all-odd tail, which would still have two residues available.

The later revision [Nair–Kumar–Rout, Theorem 1.4(i)](https://arxiv.org/pdf/2506.02898v4#page=2)
also supplies the positive-distance case after subsequence selection.
See [AlgebraicBlocks.tex](AlgebraicBlocks.tex) for this comparison,
a bounded-coefficient multishift extension with growing Hamming
separation and the application to [Stephan's Problem 5.3](https://arxiv.org/pdf/2607.11648v4#page=13).
The full manuscript is a mathematical draft, not a Lean certificate.

