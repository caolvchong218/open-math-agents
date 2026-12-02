# A limitation of sieving convex sequences

[Erdős problem 455](https://www.erdosproblems.com/455) asks whether an increasing prime sequence with nondecreasing gaps must grow faster than quadratically. Even if the largest prime used in a divisibility test grows with the index, the answer for sequences passing that test can be negative.

**Proposition.** There is a single increasing sequence of integers $a_n>1$ with strictly increasing gaps, $a_n\sim n^2$, and

$$
\liminf_{n\to\infty}
\frac{P^-(a_n)}{\log n\,\log\log\log n}
\ge \frac{1}{3\log 2},
$$

where $P^-$ is the least prime divisor and all logs are natural.

## Choosing a discriminant

Fix $0<c<1/(3\log 2)$ and put $z=c\log H\,\log\log\log H$. For all sufficiently large $H$, every real interval of length $H$ contains an integer $D\equiv5\pmod 8$ with $(D/p)=-1$ for all odd primes $p\le z$. Here $(D/p)$ is the Legendre symbol.

We adapt [Pomerance and Shparlinski, *On pseudosquares and pseudopowers*, §2](https://arxiv.org/pdf/0712.1081#page=5), giving the parameters explicitly. Their Lemma 4 bounds a sum of a primitive character of squarefree modulus $f>1$ over any interval of length $L$ by

$$
4L\,\tau(f)^{r/2^r} f^{-1/(r2^r)}
$$

if every prime dividing $f$ is at most $L^{1/9}$ and $L^r\ge f^3$, for a positive integer $r$. Here $\tau$ counts divisors.

Let $M=\prod_{2<p\le z}p$ and $s=\pi(z)-1$. Sum $\prod_{p\mid M}(1-(D/p))$ over $D$ in the interval with $D\equiv5\pmod8$ and $(D,M)=1$. The sum is $2^s$ times the desired count. Expanding, the constant term contributes $H\varphi(M)/(8M)+O(2^s)$ by inclusion-exclusion. The main term is $\gg H/\log z$ by Mertens' theorem.

Each remaining term has a sign and a primitive quadratic character $\chi_f(D)=(D/f)$ for some $1<f\mid M$. It already vanishes when $(D,f)>1$. Expand the remaining coprimality condition by Möbius inversion over $d\mid M/f$. Now $d\mid D$ and $D\equiv5\pmod8$ give one progression of step $8d$. Since $(8d,f)=1$, the character along this progression is a constant of modulus one times $\chi_f$ on consecutive integers, by factoring out $8d$ modulo $f$. The interval length is $L=H/(8d)$. There are at most $3^s$ pairs $(f,d)$.

Choose $0<\delta<1$ and $\alpha>0$ so that

$$
3c<(1-\delta)\alpha,\qquad \alpha\log 2<1,
$$

and set $r=\lfloor\alpha\log\log z\rfloor$. If $L<H^{1-\delta}$, the trivial bound $L+1$ suffices. If $f\le H$, Pólya–Vinogradov gives $O(\sqrt H\log H)$. These bounds remain negligible after multiplication by $3^s=H^{o(1)}$.

Otherwise $L\ge H^{1-\delta}$ and $f>H$. The prime number theorem gives $\log M\sim z$ and $s\sim z/\log z$. Since $\log\log z\sim\log\log\log H$, we have $r\log L\ge3\log M$ eventually. Also $z\le L^{1/9}$. Lemma 4 therefore bounds the total absolute contribution of these pairs by

$$
4H\exp\!\left(O(s)-\frac{\log H}{r2^r}\right)
=o(H/\log z).
$$

Indeed $\tau(f)\le2^s$ and $(\log H)/(s r2^r)\gg (\log z)^{1-\alpha\log 2}/(\log\log z)^2\to\infty$. Thus the weighted count is positive, uniformly in the interval's location.

## Joining the quadratic pieces

Start with $F(n)=n^2+n+1$ for $1\le n<4$. At every $N=4,8,16,\ldots$, let $F$ denote the preceding polynomial, continued to all integers. For $N\le n<2N$ use

$$
G(n)=F(n)+2h(n-N)+t,\qquad h=\lceil N/\log N\rceil,
$$

where $t$ ranges over even integers from $0$ to $2h$. Choose the $t$ maximizing $\min_{N\le n<2N}P^-(G(n))$, breaking ties by the smallest $t$. This finite choice is independent of $c$.

All values increase and exceed one. At the join, the gap ending at $N$ increases by $t$ over the continuation of $F$, and the next gap increases by $2h$ over that continuation. Hence the two successive gap increments there are $2+t$ and $2+2h-t$, both positive. Elsewhere the increment is two. The total increase of $a_n$ over $n^2+n+1$ is at most $2(n+1)\sum_{N\le n}h_N$, summing over dyadic joins. This sum of $h_N$ is $O(n/\log n)$ by splitting at $\sqrt n$ and summing geometric series. Thus $a_n\sim n^2$.

The linear and constant coefficients of each monic quadratic stay odd, so its values are odd. As $t$ varies, the discriminants of $G$ run through consecutive integers in the class $5\pmod8$ with step $-8$, spanning an interval of length $8h$. Apply the discriminant result with $H=8h$. For one choice, $G$ has no root modulo any odd prime up to $z$, since its discriminant is a nonsquare there. The maximizing choice thus gives $P^-(a_n)>z$ throughout the block. Uniformly for $N\le n<2N$, $\log H\sim\log n$ and $\log\log\log H\sim\log\log\log n$. Taking $c$ arbitrarily close to $1/(3\log2)$ proves the proposition.

## Scope

The sequence also has $a_{n+1}-a_n\sim2n$ by the same bound on the total slope increase. Its distinct gaps therefore have natural density $1/2$, as large as possible for an odd sequence. The construction gives no guarantee of primality. It only rules out replacing primality by the stated eventual small-prime exclusions in the growth or gap-density question. Large prime divisors and stronger sieve information remain available to a proof of the original problem.

This AI-assisted argument is a research draft. It has not been formalized in Lean or independently peer reviewed. No priority is claimed.
