# Erdős 686, ratios 4 and 25

For both ratios we exclude even k from 2 to 400 for all starting integers,
and odd k from 3 to 201 for 2n+k+1 < 2^1024. The counts4.txt and
counts25.txt totals are 37,277,878 and 39,467,106 pairs respectively.

This is a computer-assisted partial result and a separate complexity
argument. Neither is Lean-verified. The unrestricted question is open.
The starting points are Vjeko Kovač's expansion on the
[Erdős forum](https://www.erdosproblems.com/forum/thread/686) and the
[LeftToSolve four subproblem](https://lefttosolve.com/p/Erdos686.erdos_686.variants.four).
There jgabel27, crediting JaviSoto and KagaminTheMirror, reported exclusion
through even length 180 and through odd length 129 (from 5) below a
640-bit centered denominator. Below we use affine lines that include
nonprimitive lattice points directly. No priority claim is made.

## Coordinates and strip

Set $X=2m+k+1$, $Y=2n+k+1$ and
$P(u)=\prod_{j=1-k,3-k,\ldots,k-1}(u-j)$.
The exact conditions are $P(X)=4P(Y)$, $Y\ge k+1$, $X\ge Y+2k$
and $X,Y\equiv k+1\pmod 2$.
Write $\alpha=4^{1/k}$. Pairing opposite roots shows

$$ (X/Y)^k < 4 \le
  \left((X^2-(k-1)^2)/(Y^2-(k-1)^2)\right)^{k/2}. $$

Indeed the ratio of paired factors increases with the squared root.
For odd length the central factor contributes $X/Y$.
Consequently $0<(\alpha Y-X)Y\le (\alpha^2-1)(k-1)^2/2<3k$,
using $4^{2/k}\le1+6/k$ by convexity. This holds for every $k\ge2$.

## Tail for even length

Write $k=2s$. Take the polynomial part of the positive square root
of $P$ at infinity, clear its denominators with $D>0$, and call the
result $G$. The code computes coefficients in descending order by
matching the highest $s+1$ coefficients of the square.
Let $R=D^2P-G^2$. Its degree $d<s$ and it is nonzero since $P$ has
simple roots. Write $r$ for its leading coefficient.

Choose $Z=2^b>k$ such that for each of $G,R$ the sum of the absolute
values of all lower terms evaluated at $Z$ is at most one tenth the
magnitude of the leading term there. Also require $DZ^{s-d}>8|r|$.
The inequalities persist above $Z$ by division by the leading power.

If $Y\ge Z$, then $R(X),R(Y)$ have the same sign and
$|R(X)/R(Y)|\le(11/9)\alpha^d<22/9$. Hence

$$ (G(X)-2G(Y))(G(X)+2G(Y))=4R(Y)-R(X) $$

is nonzero with absolute value at most $4.4|r|Y^d$.
But the first factor is a nonzero integer and the second is at least
$2.7DY^s$. This contradicts the choice of $Z$.

## Exhaustive finite test

For odd length simply set $b=1024$, with no tail conclusion.
Set $M=2^{2b+4}$, $v=\lfloor M\alpha\rfloor$. Decimal arithmetic only
proposes $v$. Integer powers certify both inequalities before any use.
For $A=1,2,4,\ldots,2^{b-1}$ take the last convergent $p/q$ of $v/M$
with $q\le A$. The code checks $|vq-pM|A\le M$ exactly.
On $A\le Y<2A$ we have

$$ qX-pY=q(X-\alpha Y)+qY(\alpha-v/M)+Y(qv/M-p). $$

The first term lies between $-3kq/A$ and zero, the second is between
zero and one, and the third has magnitude below two. Thus looping over
integer intercepts from $-\lfloor3kq/A\rfloor-3$ to 3 suffices.
On each line $qX-pY=t$, the permitted $Y$ form one residue class
$-p^{-1}t\pmod q$ (all integers if $q=1$). Apply the size and parity
conditions, reject unequal products modulo 1009, 1013 or 1019, and
test surviving pairs with exact integers. The modular tests cannot
discard an equality.

## A polynomial-time variant for given even k

For input $k$ in unary, all admissible pairs for ratio four can be
listed deterministically in time polynomial in $k$. This is a
theoretical variant. The direct progression loop in the executable
does not have this worst-case guarantee.

First $b=O(k\log k)$ suffices. In the reversed square root
$\prod_{j=1,3,\ldots,k-1}(1-j^2 w^2)^{1/2}$, truncate at degree $s$.
All coefficient denominators divide $2^s s!$ by the binomial series
and the multinomial formula. At $w=1/(2k)$ the sum of absolute terms
in each factor is at most $\sum_{i\ge0}4^{-i}<2$, since
$|\binom{1/2}{i}|\le1$. Thus every retained coefficient has magnitude
at most $2^s(2k)^s$. After clearing denominators the coefficients
of $G$ and then $R$ have $O(k\log k)$ bits (use also
$\|P\|_1\le(1+k)^k$). Taking $Z$ larger than ten times the sum of
all absolute coefficients of both integer polynomials suffices for
the tail inequalities. The coefficients, cutoff and exact root
enclosure can all be computed in polynomial time, using integer binary
search for the root in this variant.

There are $O(kb)$ lines. The convergent bound follows from the usual
next-denominator estimate, or zero error at the last convergent.
On each line find the integer roots of

$$q^k[P((pY+t)/q)-4P(Y)].$$

This integer polynomial has degree at most $k$ and polynomial bit size
by the product formula and $O(b+\log k)$-bit line coefficients.
It cannot vanish identically. Otherwise the increasing affine map
would permute the distinct ordered roots of $P$, fixing each, hence
would be the identity, incompatible with the multiplier four.
[Lenstra, Lenstra and Lovász](https://doi.org/10.1007/BF01457454)
give deterministic polynomial-time rational polynomial factorization.
Read the integer roots from linear factors, recover $X$, and keep
integral admissible pairs in the specified dyadic interval.
This proves the complexity claim. For odd $k$ the same argument takes
polynomial time in $k+b$ for a prescribed bit cutoff $b$.
 
## Extension to other perfect powers (theoretical only)

Fix a constant C. Given k in unary, integers e >= 2 dividing k and
r >= 2 in binary with N = r^e <= k^(C k), all pairs with ratio N
can likewise be listed in polynomial time. Here k may be odd.

Put s = k/e. Use the monic polynomial part of P^(1/e) at infinity
and clear denominators to get G with leading coefficient D. Now
R = D^e P - G^e has degree d < k-s, by matching through degree s
in the reversed polynomial. P has simple roots, so R is nonzero.
The denominator bound becomes e^s s!. For coefficient size use the
reversed factors (1-jw)^(1/e) for all k roots j. At w=1/(2k) each
absolute series sum is <=2. Thus the retained coefficients before
clearing denominators are <=2^k (2k)^s in magnitude. Raising to the
eth power still costs polynomially many bits.

As before take Z above k where both 10% domination tests hold.
With alpha = N^(1/k) and leading coefficient a of R we have
0 < R(X)/R(Y) <= (11/9) alpha^d < (11/9) r^(e-1) < N.
Consequently G(X)^e - (r G(Y))^e is nonzero, of magnitude
<= (11/10) N |a| Y^d. By factoring and integrality its magnitude
is at least (r G(Y))^(e-1) >= Y^(k-s), since r >= 2 and D >= 1.
Requiring Z > 2 N |a| suffices for a contradiction. Hence the
cutoff again has polynomial bit length.

The strip constant can be enlarged to (alpha^2 - 1) k^2 / 2,
at most k^(2C+2). The number of lines remains polynomial.
Replace 4 by N in the root enclosure and the line polynomial.
The same nonidentity and rational factorization arguments apply.
This extension alone says nothing about ratios without a suitable
perfect-power decomposition, e.g. four with odd length.
 
## Second computation for ratio 25

The [25 desk](https://lefttosolve.com/p/Erdos686.erdos_686.variants.twenty_five)
already reports exclusion through even length 128, and through odd
length 129 below a 640-bit cutoff, with a separate all-size proof
for length three. We use the same degrees and 10% tests as for four,
but require D Z^(s-d) > 50 |r| in the notation of the even tail.
Indeed |R(X)/R(Y)| < (11/9) 5 < 25. The difference of squares
has absolute value at most 27.5 |r| Y^d, while its nonzero integer
first factor and second factor give at least 5.4 D Y^s.
For the strip replace 3k by the exact integer
floor((((v+1)/M)^2-1)(k-1)^2/2)+1, using the root enclosure for 25.

In fast4.py and ratio25.py the starting lattice point for each
successive intercept is updated additively. If u = inverse(p) mod q,
the step ((1-pu)/q,-u) in (X,Y) raises the intercept by one,
and adding (p,q) if necessary restores A <= Y < A+q.
The fast versions may also reject modulo 65537. All versions
perform the same exact comparison if the modular tests pass.

## Reproduction

Run with Python 3.12, assertions enabled, no third-party packages.
The columns of the output are k, b, and the number of pairs sent to
the modular tests. A successful equality stops the run with the pair.
The count includes points outside the necessary thin strip since the
enumeration takes full lines on each dyadic interval.

    python fast4.py 2 400 2
    python fast4.py 3 201 2
    python ratio25.py 2 400 2
    python ratio25.py 3 201 2
    python validate.py

The original, slower version even.py was used for the first portion
of the ratio-four run. Overlapping rows were checked for identical
cutoffs and counts. The initial lengths through 201 for 25 used only the first
three modular filters. The added rejection does not change counts.
The independent small-denominator strip check (Y < 65536) covers
17263 pairs for four (k = 2 through 400) and 65527 for 25 (k = 2
through 201). A positive control recovers the length-three ratio-nine
example 26*27*28 = 9*12*13*14.
