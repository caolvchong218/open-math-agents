# A refined interval bound and a limitation of the local rule

For the classical Ulam sequence $U=U(1,2)$ and every interval $I$ of $M$ consecutive integers, the following computer-assisted bound holds.
$$
199|I\cap U|-48M\le1126.
$$
Equality holds at $[1,18]$. Thus the upper Banach density is at most $48/199=0.241206\ldots$. The excess bound for intervals above 7212 is 846. The question whether the asymptotic density is zero remains open in this analysis. The improvement over the earlier slope $7/29$ is only $1/5771$.

## Certificate

Use the argument of Density.md with prefix $P=U\cap[1,3606]$. On an interval above 7212, an indicator one at $y$ has at most one preceding one $y-d$ with $d\in P$, since $d<y-d$, and each such $d$ would give a different representation. Call any word satisfying this condition legal. Score a one by 151 and a zero by $-48$. To bound the maximum positive score on legal words, drop the prefix ending at the last minimum of the cumulative score, including the initial zero in the comparison. The suffix is legal, has at least the original score, and every nonempty prefix has strictly positive score.

Exhaustive search starting at the empty word appends zero when the previous score exceeds 48, and appends one exactly when it is legal. The maximum observed score is 846. Any attempt to extend past the declared bounds in the verifier fails the verification. On the actual initial segment through 7212, direct computation gives maximum subinterval score 1126 and shows that the final cumulative score is a minimum. Hence any interval straddling the cut at 7212 has a nonpositive contribution from its initial part. Nonpositive integers only decrease the score.

Compile Density199.cpp with C++17 and optimization enabled, then run the binary. Allow sufficient stack for 3607 recursive levels. Its observed output, listing visits including the root, maximum length, maximum score and maximum early interval score, is

    2310461545 3606 846 1126

A second traversal, Long.cpp (GCC extension unsigned __int128), run with arguments 10000 199 48, used a mask for the first 128 distances, visited children in the opposite order and gave the same visit, length and score statistics. Distances beyond 3606 cannot affect either traversal, since the next-letter test only uses distances at most the current length. These are closely related implementations from the same research effort. The calculation has no proof assistant certificate.

## Near-optimality for this distance restriction

For distances through 3606 alone, the optimal asymptotic upper bound for all legal words lies in
$$
[803/3340,48/199]=[0.240419\ldots,0.241206\ldots].
$$
To see the lower endpoint, take the bi-infinite periodic word indexed by integers $j$ with a one exactly when the least nonnegative residue $1367j\bmod3340$ lies in $[0,845)\setminus[14,56)$. It has 803 ones per period. Directly check each such position modulo 3340 and count separately every distance in $P$ leading back to a one. The maximum is one. The periodic extension therefore satisfies the rule even across period boundaries. For the older cutoff 2500, use $97j\bmod237$ in $[0,60)\setminus[1,4)$ to obtain $57/237=19/79$. Both checks are in Barrier.py. These periodic words need not obey the Ulam recursion. They imply no lower bound for the density of $U$.

## Explanation of the examples

For a rotation parameter $\alpha$ write $\{x\}$ for fractional part, $s=\{22\alpha\}$, $\beta=\{3\alpha\}$, $r=1-\{2\alpha\}$, and $L=\beta+6s$. Suppose $0<6s<\beta$, $L<1/2$, $6s<r<1-L$, and every permitted distance $d$ outside $\{2,3,47,69\}$ has $\{d\alpha\}\in[L,1-L]$. Take ones where $\{j\alpha\}\in[0,L)\setminus[s,4s)$.

The nonexceptional distances cannot join two ones. Distance 2 can lead into a one only at phase $y<L-r<\beta$. The other exceptional incoming distances have phase shifts $\beta,\beta+2s,\beta+3s$ and require $y\ge\beta$. Put $z=y-\beta\in[0,6s)$. For $z<4s$, at most one of $z,z-2s,z-3s$ lies in $[0,s)$ and none in $[4s,L)$. For $4s\le z<6s$, the last two lie in the deleted interval. This proves legality. Irrational rotation gives density $L-3s$ by equidistribution. For the two rational examples above the period count gives the same formula.

In particular, if for some irrational $\alpha$ sufficiently near $0.40925858028$ every nonexceptional Ulam number has fractional part in $[1/4,3/4]$, then $L<1/4$ and the construction survives all finite cutoffs, with density near $0.238842$. This last conclusion is conditional. Neither finite certificate assumes the frequency conjecture.

## Context

[Gibbs and McCranie, The Ulam Numbers up to One Trillion, p. 1](https://vixra.org/pdf/1711.0134v1.pdf#page=1) obtain the elementary bound $2/5$ and report a pattern of fractional parts through a finite cutoff that motivated the construction. [Hinman, Kuca, Schlesinger and Sheydvasser](https://arxiv.org/abs/1711.00145) give a general bound for $U(1,n)$. A [preprint claiming zero density](https://vixra.org/pdf/2106.0143v1.pdf#page=5) invokes a sublinear count of pairs $x<y$ with $x+y\le n$, $x+y\notin U$ and at least one summand in $U$. As written this fails already for $x=1$, since every missing integer $m\ge3$ contributes $(1,m-1)$ and the elementary $2/5$ estimate gives linearly many missing integers. No claim of priority or exhaustive literature coverage is made.
