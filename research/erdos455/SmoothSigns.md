# Prescribing quadratic character values in an interval

This note strengthens the constant in [GrowingSieve.md](GrowingSieve.md) from $1/(3\log 2)$ to $1/\log 2$. We retain the character expansion from [Pomerance and Shparlinski, §2](https://arxiv.org/pdf/0712.1081#page=5) and give a differencing argument for its nonprincipal terms. All logarithms are natural.

**Proposition.** Fix $0<c<1/\log 2$ and put $z=c\log H\,\log\log\log H$. Write $M=\prod_{2<p\le z}p$ and $s=\pi(z)-1$. For each odd prime $p\le z$ choose any sign $\epsilon_p\in\{-1,1\}$. In every interval of length $H$, the number of integers $D$ in a specified residue class modulo $8$ satisfying $(D/p)=\epsilon_p$ for all these primes is

$$
(1+o(1))\frac{H\varphi(M)}{8M2^s}.
$$

The error is uniform in the signs, class and interval as $H\to\infty$.

## Expansion and factorization

Sum $\prod_{p\mid M}(1+\epsilon_p(D/p))$ over the indicated class and interval, restricting to $(D,M)=1$. This is $2^s$ times the desired count. The constant term sums to $H\varphi(M)/(8M)+O(2^s)$ by inclusion-exclusion. Its main term is $\gg H/\log z$ by Mertens' theorem.

The other terms involve primitive Jacobi characters $\chi_f$ with $1<f\mid M$. They vanish on integers sharing a prime with $f$. Expanding the remaining coprimality condition by Möbius inversion gives sums over progressions of step $8d$ for $d\mid M/f$. Since $8d$ is invertible modulo $f$, factoring it out of the character and translating the argument gives, up to sign, a sum of $\chi_f$ on an integer interval $I$ of size $L\le H$. There are at most $3^s$ such sums. By the prime number theorem, $\log M\sim z$ and $s\sim z/\log z=o(\log H)$.

Choose a fixed $0<\eta<1/8$ so small that $c\log 2<1-3\eta$. If $L<H^{1-\eta}$ use the trivial bound. If $f\le H$ use the Pólya–Vinogradov bound $O(\sqrt H\log H)$. Both give a total $o(H/\log z)$. Henceforth $L\ge H^{1-\eta}$ and $f>H$.

Partition the prime factors of $f$ to obtain

$$
f=Q_0 Q_1\cdots Q_k,\qquad
H^\eta\le Q_0\le zH^\eta,\qquad
Q_i\le H^{1-3\eta}\quad (1\le i\le k).
$$

Multiply primes until first reaching $H^\eta$ for $Q_0$. For each subsequent factor take consecutive remaining primes until the next would exceed the upper bound. Every such factor except possibly the last exceeds $H^{1-3\eta}/z$. Consequently

$$
k\le 1+\frac{\log M}{(1-3\eta)\log H-\log z}
\le \left(\frac{c}{1-3\eta}+o(1)\right)\log\log\log H .
$$

In particular $Q_0Q_i\le L$ eventually.

## Differencing with uniform residues

The following details keep the estimate uniform as $k$ grows. At each of $k$ steps we remove one periodic factor. Let $J$ be the current interval, of size at most $L$, let $A$ be the factor of period $Q_i$ to be removed, and let $B$ be the product of the remaining factors. All are real and bounded in absolute value by one. Write $V=\mathbf 1_J B$. For independent $u,v$ uniform on $\{0,\ldots,Q_0-1\}$, periodicity gives

$$
\sum_x A(x)V(x)=\sum_x A(x)\,\mathbb E_u V(x+uQ_i).
$$

The right side uses at most $L+Q_0Q_i\le 2L$ integers. Cauchy–Schwarz, expansion of the square and translation thus give

$$
\left|L^{-1}\sum_x A(x)V(x)\right|^2
\le 2\,\mathbb E_{u,v}
\left|L^{-1}\sum_x V(x)V(x+(v-u)Q_i)\right|.
$$

The new interval is an intersection of translates of $J$, possibly empty. Each remaining periodic factor is multiplied by its translate and keeps its period. Start with $J=I$ and the factors $\chi_{Q_i}$ for $0\le i\le k$. Use fresh independent pairs $(u_i,v_i)$ to remove $Q_1,\ldots,Q_k$ in that order. Set $b_i=(v_i-u_i)Q_i$. At each stage the square of the expected normalized absolute sum is at most twice the expected normalized absolute sum at the next stage, by Jensen's inequality. Iterating gives

$$
\left|L^{-1}\sum_{x\in I}\chi_f(x)\right|^{2^k}
\le 2^{2^k-1}\,\mathbb E
\left|L^{-1}\sum_{x\in J_*}
\prod_{S\subseteq\{1,\ldots,k\}}
\chi_{Q_0}\left(x+\sum_{i\in S} b_i\right)\right|.
$$

Although the final interval $J_*$ depends on all the shifts, its size is at most $L$. Splitting it into full periods and one remainder bounds the absolute value inside the expectation by $|m(b)|+Q_0/L$, where $m(b)$ is the mean of the product over a full period modulo $Q_0$.

## Averaging the complete means

Each difference $v_i-u_i$ is exactly uniform modulo $Q_0$, and multiplication by $Q_i$ permutes the residues. Thus the $b_i$ modulo $Q_0$ are independent uniform residues. By the Chinese remainder theorem their vectors modulo different prime divisors of $Q_0$ are independent too. The complete mean factors as $m(b)=\prod_{p\mid Q_0}m_p(b)$, where $m_p$ replaces $Q_0$ by $p$. In particular

$$
\mathbb E|m(b)|=\prod_{p\mid Q_0}\mathbb E|m_p(b)|.
$$

Write $R=2^k$. For any two different subsets the difference of their sums is a linear form with at least one coefficient $1$ or $-1$. The probability of equality modulo $p$ is $1/p$. The union bound gives probability at most $\binom R2/p$ of any collision. On that event use $|m_p|\le1$. Otherwise the polynomial inside the quadratic character has $R$ distinct linear factors. The [Weil bound](https://doi.org/10.1073/pnas.34.5.204) for a squarefree polynomial gives $|m_p|\le(R-1)/\sqrt p$. It follows that

$$
\mathbb E|m(b)|\le\prod_{p\mid Q_0}
\left(\frac{R-1}{\sqrt p}+\frac{\binom R2}{p}\right)
\le (2R^2)^s Q_0^{-1/2}.
$$

This estimate allows all shifts to collide at small primes. Since $ks=O(\log H\,(\log\log\log H)^2/\log\log H)=o(\log H)$ and $Q_0/L\le zH^{-1+2\eta}$, the expected normalized absolute sum at the last stage is at most $H^{-\eta/3}$ for large $H$. Taking the $R$th root gives

$$
\left|\sum_{x\in I}\chi_f(x)\right|
\le 2H\exp\!\left(-\frac{\eta\log H}{3R}\right).
$$

For some fixed $\beta<1$ we have $R\le(\log\log H)^\beta$ by the bound on $k$. Hence $\log H/(Rs)\to\infty$ uniformly. Even after summing over $3^s$ terms the error is $o(H/\log z)$, as required.

## Consequence for Erdős 455

Use the class $5\pmod8$ and all negative signs. The dyadic construction in [GrowingSieve.md](GrowingSieve.md) maximizes the least prime divisor on each block without reference to $c$. Its **same sequence** therefore satisfies

$$
a_n\sim n^2,\qquad
\liminf_{n\to\infty}\frac{P^-(a_n)}{\log n\,\log\log\log n}\ge\frac1{\log 2},
$$

with strictly increasing gaps. This limits an approach via small-prime exclusions. Primality of the terms is not established and the original question remains open.

This AI-assisted research draft has not been formalized or independently peer reviewed. The argument uses classical character-sum methods and makes no priority claim.
