# Central exceptions and rational slopes in Erdős problem 699

Call $(n,i,j)$ a strict exception if $1\le i<j\le n/2$ and no prime $p>i$ divides both $\binom ni$ and $\binom nj$. The [formal strengthening](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/699.lean#L53) asks for finiteness of all such triples. The [main problem and forum](https://www.erdosproblems.com/forum/thread/699) use $p\ge i$ and discuss the examples with $i=3$ separately. The central carry test and a simultaneous-prime sufficient condition already appear in [LeftToSolve notes](https://lefttosolve.com/p/Erdos699.erdos_szekeres_strengthening).

We give an upper bound of density zero for the exceptional exponents of $3$, and restrictions on rational approximation for noncentral exceptions at fixed $i$. Neither estimate establishes finiteness.

## A local restriction

For $0\le r<i$ and a prime power $p^v\mid n-r$ with $p>i$, the numerator of $\binom ni$ contains $n-r$, and $p\nmid i!$. In a strict exception $p\nmid\binom nj$. Lucas's theorem then bounds every base-$p$ digit of $j$ by the corresponding digit of $n$. Since $n\bmod p^v=r$,

$$
j\bmod p^v\in\{0,\ldots,r\}.
$$

## The central case at index three

For $i=3$ and $2j=n$, any $p>3$ dividing $n-1$ would give $2j\equiv1\pmod p$ with $j\equiv0$ or $1\pmod p$, impossible. Since $n-1$ is odd, $n=3^k+1$.

Conversely, in a strict exception at $i=3$ with $n=3^k+1$ the index $j$ is necessarily central. Indeed $k\ge2$, and the odd part of $n$ divides $j$ by the restriction for $r=0$, since $3\nmid n$. For even $k$ this odd part is $n/2$, and for odd $k$ it is $n/4$, by reduction modulo eight. In the latter case $(3^k-1)/2$ is odd, greater than one, and prime to three. Take any prime divisor $p$ of it. If $j=n/4$ we get $2j\equiv1\pmod p$, impossible for $j\bmod p\in\{0,1,2\}$ since $p>3$.

Thus on these rows only $m=(3^k+1)/2$ needs testing. Since $\binom n3=3^{k-1}(3^{2k}-1)/2$, Kummer's theorem gives an exact criterion. For every $p>3$ dividing $3^{2k}-1$, every digit of $m$ in base $p$ must be at most $(p-1)/2$. This is equivalent to no carries in $m+m$ in that base.

## Counting exceptional exponents

Let $E(K)$ count the $k\le K$ passing this test with $k\ge2$. Then

$$
E(K)\le (e^{-\gamma}+o(1))\frac{K}{\log\log K},
$$

where $\gamma$ is Euler's constant and logs are natural.

For an odd prime $\ell$ choose $p\mid(3^\ell-1)/2$. This integer is odd and prime to three, so $p\ge5$. Restrict to $k=\ell u$. For $\ell=2$ instead use $p=5$ and split the even $k$ into the progressions $k=4u$ and $k=4u+2$. In every case $p\mid3^{2k}-1$. Write the chosen progression as $k=tu+b$ and $v=v_p(3^t-1)\ge1$.

On this progression the low $v$ digits of $m(u)=(3^{tu+b}+1)/2$ are constant. For distinct nonnegative $u,w$, lifting the exponent gives

$$
v_p(m(u)-m(w))=v+v_p(u-w).
$$

Consequently the next $h$ digits, in positions $v,\ldots,v+h-1$, run bijectively through all $p^h$ strings in every $p^h$ consecutive values of $u$. At most $((p+1)/2)^h$ strings pass the test. If there are $Y\ge1$ candidate indices in the progression up to $K$, take $h=\lfloor\log Y/\log p\rfloor$. Partitioning into full periods and at most one partial period bounds the count by

$$
2Y\left(\frac{p+1}{2p}\right)^h.
$$

This bound is independent of $v$, even when $p^2\mid3^t-1$.

Put $y=\log K/\log\log K$. Uniformly for $\ell\le y$, we have $\log p\le\ell\log3$, $Y\asymp K/\ell$, and $h\gg\log\log K$. Since $(p+1)/(2p)\le3/5$, summing the bound over these primes costs $O(K\log y\,(\log K)^{-c})$ for some absolute $c>0$, which is $o(K/\log\log K)$. Every remaining exponent avoids all primes up to $y$. Inclusion-exclusion and Mertens' product theorem bound their number by

$$
K\prod_{\ell\le y}(1-1/\ell)+O(2^{\pi(y)})
=(e^{-\gamma}+o(1))K/\log\log K,
$$

where the product runs over primes. This proves the bound.

## Separation from rational slopes

Fix $i\ge3$. For every $\epsilon>0$, all sufficiently large strict exceptions with $2j\ne n$ satisfy

$$
\max\{d,|dj-an|\}\ge n^{1/3-\epsilon}
\qquad(0\le a\le d,\ d\ge1,\ a,d\in\mathbb Z).
$$

In particular, each fixed affine relation $dj=an+b$ contains only finitely many such exceptions. For the reduced fraction $a/d=j/n$ the stronger estimate $d\ge n^{1/2-\epsilon}$ holds. The thresholds are ineffective and may depend on $i,\epsilon$.

Write $S$ for the primes up to $i$, $[x]_S$ for the part of a positive integer supported on $S$, and $U_r=(n-r)/[n-r]_S$. For any fixed finite set $T$ of distinct nonnegative integers,

$$
\prod_{r\in T}[n-r]_S\le n^{1+o(1)}.
$$

Indeed for each $p\in S$ choose $r_p$ maximizing $v_p(n-r)$ in $T$. All other valuations are bounded by $v_p(r-r_p)$. There are only finitely many choices of the $r_p$. Apply the [Schlickewei subspace theorem, as stated by Bilu in Theorem 2.3](https://arxiv.org/pdf/0907.2098#page=4) to $(X,Y)=(n,1)$, using the independent forms $X,Y$ at infinity and $X-r_pY,Y$ at $p$. The product of their absolute values is $n\prod_{p\in S}p^{-v_p(n-r_p)}$. For any fixed $\delta>0$ it can be less than $n^{-\delta}$ only on finitely many proper linear subspaces, each containing at most one $(n,1)$. This proves the estimate.

Put $b=dj-an$, $H=\max(d,|b|)$, and

$$
P_r=\prod_{t=0}^r(b+ra-td)\qquad(0\le r<i).
$$

The local restriction gives $U_r\mid P_r$. The $U_r$ are pairwise coprime since any common prime would divide a positive difference smaller than $i$.

Among $P_0,P_1,P_2$ at most one vanishes. Indeed two zeros imply $(r'-r)a=(t'-t)d$. The endpoint slopes $a=0,d$ cannot give any zero since $j,n-j>i$. For $0<a<d$ this forces $r=0,r'=2,a=d/2$ and $b=0$, the excluded center.

If there are no zeros, $U_0U_1U_2\ge n^{2-o(1)}$ divides a nonzero product of size $O(H^6)$. If there is one zero, the product of the two other $U_r$ is at least $n^{1-o(1)}$ and divides a nonzero integer of size $O(H^3)$ as follows.

* If $P_0=0$, then $P_2=4a(a-d)(2a-d)$ is a multiple of $P_1$.
* If $P_1=0$, then $b=-a$ or $d-a$, and $P_2$ is a multiple of $b=P_0$.
* If $P_2=0$, take $P_0P_1$.

These cases prove the separation estimate. For $j/n=a/d$ in lowest terms we have $b=0$ and $d\mid[n]_S$ since $U_0\mid j$. Now $U_1U_2\ge d\,n^{1-o(1)}$ by the estimate on all three smooth parts, whereas $U_1U_2\le |P_2|\ll d^3$. This gives the stronger denominator bound.

For each fixed $i\ge4$ the center itself has only finitely many exceptions. Set $a=1,d=2,b=0$. Then $P_1,P_3$ are fixed nonzero integers, whereas $U_1U_3\ge n^{1-o(1)}$.

## Scope

At $i=2$ the index $j$ on a row $n=2^k$ is generally noncentral, so the same digit argument does not apply. In the special case where $2^k-1$ is a product of two primes, the exponent must be prime or a prime square. Indeed by Zsigmondy's theorem each divisor $t>1$ of $k$ other than six supplies a distinct prime of order $t$ for base two. If $6\mid k$, then $63=3^2\cdot7$ divides $2^k-1$, ruling out this case. Thus there are at most $(1+o(1))K/\log K$ such exponents up to $K$, irrespective of the binomial test.

These are AI-assisted written arguments. No priority or independent peer review is claimed. The asymptotic conclusions have not been formalized here.
