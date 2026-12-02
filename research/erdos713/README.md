# A rationality criterion for Erdős 713(ii)

[Problem](https://www.erdosproblems.com/713).
Let $f(n)=\mathrm{ex}(n,G)\sim c n^\alpha$ as in the question.
The following elementary criterion is independent of the graph.
It does not show that extremal numbers satisfy the criterion.

Suppose that for arbitrarily large n there is a positive $y_n$
with $\log(y_n/f(n))=o(\log n)$ and a nonzero integer polynomial
$P_n(X,Y)$ of bounded degree and height $n^{o(1)}$ such that

$$ |P_n(n,y_n)|\le \tfrac12\max_{i,j}|a_{ij} n^i y_n^j|. $$

Here $a_{ij}$ are the coefficients after collecting terms, and
height means their maximum absolute value. All growth statements may
be restricted to one unbounded subsequence. Then $\alpha$ is rational.
Conversely if $\alpha=p/q$ with nonnegative numerator, take
$y_n=n^{p/q}$ and $P=Y^q-X^p$. Even if one insists on $y_n=f(n)$,
choose positive integers U,V with $U/V$ sufficiently close to $c^q$,
and use $VY^q-UX^p$.

### A quantitative proof

Set $d=\deg P_n$, $H$ its height, $E=|\log y_n-\alpha\log n|$.
Near cancellation requires at least two terms. The largest term
in absolute value is at most $2(d+1)^2$ times the second largest
by the triangle inequality. Taking logs of their ratio gives

$$ |p-q\alpha|\log n\le\log(2(d+1)^2 H)+dE $$

for integers $|p|,|q|\le d$ not both zero (differences of the two
bidegrees, reversing one sign). For bounded d the RHS is $o(\log n)$.
One of the finitely many differences recurs infinitely often and
gives $p=q\alpha$, with $q\ne0$.

For example if $\alpha$ is badly approximable, $E=O(1)$ and
$H\le(\log n)^B$ for a fixed B, then $d=\Omega(\sqrt{\log n})$.
Indeed $|p-q\alpha|\gg 1/d$ also when $q=0$. If already
$d>\sqrt{\log n}$ there is nothing to prove. Otherwise the inequality
implies $\log n\ll d(\log\log n+d)$, yielding the assertion.

### A possible route through relaxations

Suppose a fixed first-order formula over the ordered real field,
with rational constants and a fixed finite list of variable rational
parameters of numerator and denominator size $n^{o(1)}$, defines a
feasible set of positive y at input n. Quantified variables here
range over the reals. If for an unbounded subsequence this set has
a finite positive supremum $y_n=f(n)n^{o(1)}$, the exponent is rational.

Use real closed field quantifier elimination once, leaving n, y and
the parameters as free variables. Specialization of the parameters
and clearing denominators gives a Boolean combination of polynomial
sign tests in n,y with bounded degrees and integer heights $n^{o(1)}$.
For that n discard tests constant in y, including ones that become
identically zero. At least one remaining polynomial vanishes at the
supremum, or every sign and hence membership would be constant in a
neighborhood of this boundary point. Apply the criterion. In fact for
quantifier-free tests it suffices to bound degrees and heights
uniformly, even if the number of tests grows.

No such sharp bounded-complexity model is known here for arbitrary
bipartite G. Unboundedly many quantified variables or arbitrary
real parameters carrying information about n would invalidate the
argument. This is a conditional obstruction, with no priority claim.

Rigidity.lean (Lean 4.33.1) verifies the noncancellation lemma for
y=f(n), a fixed finite set of possible bidegrees and variable integer
coefficients of height at most n^δ for some δ>0. The quantitative
estimate, perturbed-y and real quantifier elimination consequences
above are paper arguments.

