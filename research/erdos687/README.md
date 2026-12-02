# How many integers escape a residue sieve?

[Erdős 687(iii)](https://www.erdosproblems.com/687) asks whether
$Y(x)=O_\epsilon(x^{1+\epsilon})$ for every $\epsilon>0$. Here $Y(x)$
is the longest initial interval covered by one residue class for each
prime up to $x$. The conjecture remains open.

## Finite statements checked in Lean

Write $H$ for the number of integers in $(t,t+L]$ missed by the classes,
where $t$ is any nonnegative integer. If $z\ge x$ and $L>Y(z)$,
then $H>\pi(z)-\pi(x)$. Otherwise translate back to the initial interval
and assign a distinct prime in $(x,z]$ to each missed site. The resulting
complete cover contradicts the definition of $Y(z)$.

Equivalently, for any natural-valued function $B$,
$Y(x)\le B(\pi(x))$ for every $x$ if and only if
$L\le B(\pi(x)+H)$ for every choice of cutoff, classes and interval.
Choose $z$ adding exactly $H$ primes. In reverse, take complete covers.
There is no monotonicity requirement on $B$.

Run `lake env lean /path/to/Survivors.lean` in a built Formal Conjectures
checkout at 9097e2f90e66 with Lean 4.33.1.

## Asymptotic consequence proved on paper

Part (iii) is equivalent to the following uniform statement. For each
$\delta,\eta>0$, for all sufficiently large $x$ and all
$L\ge x^{1+\delta}$, every such interval and sieve satisfy
$H\ge Lx^{-\eta}$.

Assume (iii). Put $b=\min(\delta,\eta)/2$ and $D=1+Y(2x)$.
Then $D=O_b(x^{1+b})$, so eventually $L\ge 2D$. Each of
$\lfloor L/D\rfloor\ge L/(2D)$ disjoint full blocks misses more than
$\pi(2x)-\pi(x)\sim x/\log x$ sites by the finite lemma and the prime
number theorem. Thus $H/L\gg_b x^{-b}/\log x\ge x^{-\eta}$ up to a
fixed positive factor, absorbed since $x^{\eta-b}/\log x\to\infty$.
Conversely, the uniform bound excludes every complete cover at or above
$x^{1+\delta}$. Take $\delta=\epsilon$.

This uses the elementary practice of reserving fresh primes to fill
holes. No originality or improved unconditional exponent is claimed.
