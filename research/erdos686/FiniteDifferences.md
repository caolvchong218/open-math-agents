# Integer roots and rational ratios in Erdős problem 686

The affine-line search admits an elementary polynomial-time integer-root
step. It also extends to rational perfect powers. These are theoretical
variants of the search. The counts for 4 and 25 were obtained by direct
progression enumeration.

## Finding the integer roots on one line

Let $F$ be a nonzero degree-$d$ integer polynomial in dense representation.
On an integer interval $[A,B]$, compute the maximal consecutive intervals
where its sign is constant. The zero intervals give all the integer roots.

For a constant or a singleton interval read the sign directly. Otherwise
solve the same problem **once** for $\Delta F(x)=F(x+1)-F(x)$ on $[A,B-1]$.
Each sign interval $[L,R]$ for $\Delta F$ makes $F$ strictly increasing,
strictly decreasing or constant on the integers of $[L,R+1]$. Keep the
shared endpoint with the preceding interval only once. If the endpoint
signs agree, the entire piece has that sign. Otherwise binary-search for
the first index where the sign changes. If the new sign differs from the
final sign, that index is a single zero. Merge adjacent pieces of equal
sign. This proves correctness by induction on degree.

At most $2d+1$ maximal sign intervals occur, since the real roots split
the line into at most $d$ singletons and $d+1$ open intervals of constant
sign. If $B\ge A$, the algorithm therefore requires
$O((d+1)^2\log(B-A+2))$ polynomial evaluations. All arithmetic has
polynomial bit cost in the dense input and endpoint lengths. Indeed,

$$
\Delta^j F(X)=\sum_{i=0}^j(-1)^{j-i}\binom ji F(X+i)
$$

has coefficient absolute sum at most $2^j(1+j)^d\|F\|_1$, where
$\|F\|_1$ denotes the original coefficient absolute sum. Horner evaluation
adds at most $O(d\log(2+|A|+|B|))$ bits. Each difference row is built
by the binomial formula in polynomial time. The zero intervals contain
at most $d$ integers in total.

The Python implementation takes coefficients in ascending order.
Run the standard-library tests with

    python -B test_finite_differences.py

## Rational perfect powers

Let $k\ge2$ be given in unary, and let $N>1$ be a positive rational in
binary. Suppose $N=(r/t)^e$ for integers $r>t\ge1$, $e\ge2$, $e\mid k$.
All admissible pairs can be listed in deterministic polynomial time if
$\alpha=N^{1/k}$ is bounded by a fixed polynomial in the input length.
This includes $N\le k^{Ck}$ for any fixed $C$. To detect the decomposition,
reduce $N$ and test each divisor $e\ge2$ of $k$ by exact integer root
search on both numerator and denominator.

Use $X=2m+k+1$, $Y=2n+k+1$ and
$P(u)=\prod_{j=1-k,3-k,\ldots,k-1}(u-j)$. We seek $P(X)=NP(Y)$ with
$Y\ge k+1$, $X\ge Y+2k$ and $X,Y\equiv k+1\pmod2$.
Set $s=k/e$. As in the integer perfect-power argument, let $G/D$
be the polynomial part of $P^{1/e}$ at positive infinity, with
$D=e^s s!$. The binomial expansion of the reversed product shows that
$G$ is integral with leading coefficient $D$. Since the first $s+1$
reversed coefficients match and $P$ has simple roots,
$R=D^eP-G^e$ is nonzero with degree $d<k-s$. Write $a$ for its leading
coefficient. Both polynomials have polynomial coefficient bit lengths
by the same series bound as for integer ratios.

Set $\delta=(r-t)/(4r)$. Choose the least power of two $Z=2^b$ larger than
$k$, $2r^e|a|$ and $\delta^{-1}(\|G\|_1+\|R\|_1)$. Its bit length
is polynomial even for $r/t$ close to one. For either polynomial at
any $u\ge Z$, the total absolute contribution of lower terms is at
most $\delta$ times the leading magnitude. Pairing opposite roots
gives $X<\alpha Y$. Thus, if $Y\ge Z$,

$$
0<\frac{R(X)}{R(Y)}
\le\frac{1+\delta}{1-\delta}\alpha^d
<\frac rt\alpha^{k-s}=N.
$$

Here $\delta<(r-t)/(r+t)$. Consequently the integer

$$
(tG(X))^e-(rG(Y))^e=r^e R(Y)-t^e R(X)
$$

is nonzero with magnitude at most $(1+\delta)r^e|a|Y^d$.
Both bases are positive integers. Factoring the difference of powers
gives magnitude at least $(rG(Y))^{e-1}\ge Y^{k-s}$, since
$r(1-\delta)D>1$. This contradicts the choice of $Z$.

Below $Z$, the paired-root bound gives
$0<(\alpha Y-X)Y\le(\alpha^2-1)(k-1)^2/2$. For
$M=2^{2b+4}$ compute $v=\lfloor M\alpha\rfloor$ by integer binary search
with denominator cleared. Use $U=\lceil ((v+1)/M)^2 k^2\rceil$ as an
integer strip bound. On $A\le Y<2A$ for dyadic $A<Z$, take the last
convergent $p/q$ of $v/M$ with $q\le A$. Then $|qv/M-p|\le 1/A$.
It follows that $|qX-pY|\le U+3$. Hence there are polynomially many
lines in all. For each possible integer intercept $w$ find the integer
roots on the dyadic interval of

$$
q^k\left[t^e P((pY+w)/q)-r^e P(Y)\right].
$$

This polynomial has polynomial bit length. An identity would make the
increasing affine map permute the $k$ ordered roots of $P$, forcing
it to be the identity and $N=1$. Apply the sign algorithm above and
check integrality of $X$ and the original admissibility conditions.
