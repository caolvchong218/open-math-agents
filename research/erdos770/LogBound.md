# A conditional logarithmic bound for Erdős problem 770

Research draft, 2 December 2026. OpenAI Codex assisted with the proof,
literature review and preparation. Independent review is pending.

## Statement and reduction

For an integer $n\ge1$, set
$$
P(n)=\max\{p:\ p\text{ prime and }p-1\mid n\}
$$
and let $h(n)$ be the least $m\ge3$ for which
$\gcd(2^n-1,\ldots,m^n-1)=1$. The convention $m\ge3$ agrees with the
formal version of the problem. All logarithms are natural.

**Theorem.** Assume the generalized Riemann hypothesis for Dirichlet
$L$-functions. For all sufficiently large $n$,
$$
P(n)\le h(n)\le\max\{P(n),\,0.7615(\log n)^2\}.
$$
In particular $h(n)=P(n)$ whenever $P(n)\ge0.7615(\log n)^2$ and $n$ is
sufficiently large. This implies the eventual equality asked for in
Erdős problem 770(iii) under GRH [1].

The project [4] gives a Lean bound with $\lceil 200(\log n)^2\rceil$
in the maximum for every $n\ge2$. It credits earlier work by Zeng
and Korsky, including Korsky's GRH bound with an unspecified constant.
It also reports a proof of the explicit bound and part (iii) using
an external formalization of GRH. That external proof lies outside
this draft's audit. Here GRH is an explicit hypothesis, and the
coefficient $0.7615$ applies asymptotically.

The value $h(n)$ is finite. Indeed, every possible common prime divisor
$q$ divides $2^n-1$ and is eliminated upon including $q^n-1$. Fermat's
little theorem gives $h(n)\ge P(n)$, since $P(n)$ divides every
$i^n-1$ for $1\le i<P(n)$.

Suppose the upper bound fails along a sequence $n\to\infty$. Put
$M=h(n)-1$. Then $M\to\infty$ and $M\ge P(n)$. For large $n$ take
a common prime divisor $q$ of $2^n-1,\ldots,M^n-1$. Necessarily $q>M$.
In the group $G=(\mathbb Z/q\mathbb Z)^\times$, put
$$
H=\{x\in G:x^n=1\},\qquad D=[G:H].
$$
By cyclicity, $|H|=\gcd(n,q-1)\le n$. If $D=1$ then $q-1\mid n$,
contradicting $q>M\ge P(n)$. Hence $H$ is proper and contains the
residues of $1,\ldots,M$. We have $q=1+D|H|\le1+Dn$.

Throughout, $M<(\log q)^2$ by Lamzouri, Li and Soundararajan [2,
Theorem 1.1(2)]. Indeed, eventually $q\ge3000$ and the prime $q$ has
no prime divisor below $(\log q)^2$. The theorem produces a prime
outside $H$ at most $(\log q)^2$.

For $\log D<(\log\log q)^2$, the orders of magnitude of $\log q$ and
$\log n$ can be compared directly. For larger $D$, we use a
nonnegative average over the characters trivial on $H$ and then count
small products of primes in $H$.

## Small index

Along the subsequence where $\log D<(\log\log q)^2$, the inequality
$q\le1+Dn$ gives
$$
\log q\le\log n+(\log\log q)^2+\log 2,
\qquad \log q\le(1+o(1))\log n .
$$

If $D=2$ then $H$ is the subgroup of squares. The least quadratic
nonresidue exceeds $M$. Carneiro, Milinovich, Quesada-Herrera and Ramos
[3, Theorem 1] give a bound on the limsup of the least nonresidue divided
by $(\log q)^2$ strictly below $0.7615$. Thus the limsup of
$(M+1)/(\log n)^2$ is also strictly below $0.7615$ on this branch.

For $D\ge3$, [2, Theorem 1.2, corrected version] bounds the least
prime outside $H$ by $(c_D+o(1))(\log q)^2$, with $c_3=0.7$ and
$c_D=0.66$ for all $D\ge4$. These constants also give a strict margin.

To see why the latter estimate applies with varying $D$, the kernel in
[2, §6.3] is fixed. With parameter $\lambda$ the coefficient in the
squared bound is
$$
\lambda\left(
  \frac{\Gamma(1/4)}
  {2\pi\Gamma(3/4)\,[1-\frac{D}{D-1}e^{-\lambda}]}
\right)^2.
$$
Here $\int_{\mathbb R}|\Gamma(1/2+it)|\,dt=\Gamma(1/4)/\Gamma(3/4)$
by the reflection and beta formulas. At $(D,\lambda)=(3,2.025)$ and
$(4,1.825)$ the coefficients are approximately $0.69807$ and $0.65661$.
For fixed $\lambda=1.825$ the denominator is positive and increases
with $D\ge4$. In the character average, each nonprincipal character
has conductor $q$, so the fixed-kernel error estimates of [2, §6]
are uniform after division by the number of characters.

## Large index and the explicit formula

Suppose $T=\log D\ge(\log\log q)^2$. Define
$$
F_T(x)=\max(1-|x|/T,0),\qquad
g_T(s)=T\left(\frac{\sin(Ts/2)}{Ts/2}\right)^2,
$$
with the removable singularity filled in at zero. For
$\widehat g(\xi)=\int_{\mathbb R}g(s)e^{-2\pi i s\xi}\,ds$ we have
$\widehat g_T(\xi)=2\pi F_T(2\pi\xi)$. For each $T$, $g_T$ is entire
and decays quadratically on every fixed horizontal strip as
$|\operatorname{Re}s|\to\infty$.

Let $\chi$ be a nonprincipal character modulo the prime $q$. It is
primitive. Write $\Lambda$ for the von Mangoldt function,
$\psi=\Gamma'/\Gamma$, and $\kappa_\chi=(2-\chi(-1))/4$. The
Guinand--Weil formula [3, Lemma 9] reads
$$
\begin{aligned}
2\operatorname{Re}\sum_{m\ge2}
  \frac{\Lambda(m)\chi(m)}{\sqrt m}F_T(\log m)
={}&\log(q/\pi)
 +\frac{1}{2\pi}\int_{\mathbb R}g_T(s)
        \operatorname{Re}\psi(\kappa_\chi+is/2)\,ds\\
 &-\sum_{\rho_\chi}g_T\!\left((\rho_\chi-1/2)/i\right).
\end{aligned}
$$
Under GRH the arguments indexed by nontrivial zeros are real, so each
term being subtracted is nonnegative. The integral is $O(1)$ uniformly
for $T\ge1$. Indeed, $\kappa_\chi\in\{1/4,3/4\}$,
$|\psi(\kappa_\chi+is/2)|\ll\log(2+|s|)$ by Stirling's formula, and
$0\le g_T(s)\le\min(T,4/(Ts^2))$ on the real line. Split the integral
at $|s|=1/T$ and $|s|=1$. The right side is therefore bounded above
by $\log q+O(1)$.

Average the left side over the $D$ characters of $G/H$, viewed as
characters modulo $q$. For the principal character, bound the sum
directly by $O(T e^{T/2})$ using $m\le e^T$ on the support and
$\Lambda(m)\le\log m$. Orthogonality now gives
$$
2\sum_{\substack{m\ge2\\m\bmod q\in H}}
  \frac{\Lambda(m)}{\sqrt m}F_T(\log m)
\le \log q+O(1)+O(T/\sqrt D).
$$
All summands are nonnegative. For $m\le M$, the residue belongs to $H$
and $F_T(\log m)\ge1-2\log\log q/T=1-o(1)$. By the prime number
theorem and partial summation,
$\sum_{m\le M}\Lambda(m)/\sqrt m=(2+o(1))\sqrt M$.
Hence
$$
(4-o(1))\sqrt M\le\log q,\qquad
M\le(1/16+o(1))(\log q)^2 .
$$

## Transferring the bound from the modulus to the exponent

Still on the large-index branch, fix $0<\eta<1$ and put
$$
j=\left\lfloor(4-\eta)\frac{\sqrt M}{\log M}\right\rfloor.
$$
Every product of $j$ distinct primes up to $M$ represents an element
of $H$. Its logarithm is at most $j\log M<\log q$ eventually.
Unique factorization makes the products distinct integers, and being
below $q$ makes their residues distinct. Thus
$$
n\ge |H|\ge \binom{\pi(M)}j .
$$
By the prime number theorem $j\le\pi(M)$ for large $M$ and
$\log(\pi(M)/j)=\tfrac12\log M+O(1)$. Using
$\binom bj\ge(b/j)^j$ for $b\ge j\ge1$ gives
$$
\log n\ge j\log(\pi(M)/j)\ge(2-\eta/2-o(1))\sqrt M.
$$
Letting $\eta\downarrow0$ gives
$\limsup (M+1)/(\log n)^2\le1/4$ on this branch. Each of the three
branches contradicts the assumed failure if it occurs infinitely
often. This proves the theorem.

## References

1. P. Erdős, [Remarks on some problems in number theory (1974), p. 200](https://www.renyi.hu/~p_erdos/1974-27.pdf#page=4).
   See also [Erdős problem 770](https://www.erdosproblems.com/770).
2. Y. Lamzouri, X. Li and K. Soundararajan, [Conditional bounds for the least quadratic non-residue and related problems](https://arxiv.org/pdf/1309.3595v3),
   corrected version 3, Theorems 1.1 and 1.2 and §6.3.
3. E. Carneiro, M. B. Milinovich, E. Quesada-Herrera and A. P. Ramos,
   [Fourier optimization, the least quadratic non-residue, and the least prime in an arithmetic progression](https://arxiv.org/pdf/2404.08380v2),
   Theorem 1 and Lemma 9. [Journal version](https://doi.org/10.1090/mcom/4154).
4. senamakel, [Erdős 770(iii) under GRH in Lean](https://github.com/senamakel/erdos-770), README and accompanying proofs.
