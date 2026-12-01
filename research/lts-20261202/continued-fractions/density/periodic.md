# A periodic test for affine denominators in OEIS A336344

Let \(L(a,b)\) be the number of divisions in the Euclidean algorithm, with \(L(a,0)=0\). A witness for \(n\) is a positive \(k\le n\), coprime to \(n\), with \(L(n^2,k^2)=2L(n,k)\).

## A uniform period

Fix a positive \(h\) divisible by \(4\). For even \(n=2m\) with \(m\) odd and for \(\varepsilon\in\{1,-1\}\), set \(k=m-\varepsilon h\). For \(n\ge16h^3\), whether \(k\) is a witness depends only on \(n\bmod 4h^3\). The result applies to shifts having odd prime factors as well as to powers of two.

If \(\gcd(m,h)>1\), then \(k\) and \(n\) have a common odd factor. Otherwise \(k\) is odd and \(\gcd(n,k)=\gcd(2m,m-\varepsilon h)=1\). In the latter case put

\[
 w=8h,\quad C=h^2/4,\quad D=wC=2h^3,\quad T=k+\varepsilon h/2,\quad
 s=(k-\varepsilon h/2)\bmod w.
\]

The integer \(s\) is odd. Every odd prime factor of \(w\) divides \(h\), and \(s\equiv m\) modulo any such prime. Thus \(1\le s<w\) and \(\gcd(w,s)=1\).

Write \(a=L(2h,k\bmod 2h)\). Direct division of \(n=2k+2\varepsilon h\) by \(k\) gives

\[
 L(n,k)=\begin{cases}2+a&\varepsilon=1,\\3+a&\varepsilon=-1.\end{cases}
\]

Set \(d=wT\). The identity \(n^2=4k^2+\varepsilon d\) gives

\[
 L(n^2,k^2)=\begin{cases}
 1+L(k^2,d)&\varepsilon=1,\\
 2+L(k^2,d)&\varepsilon=-1.
 \end{cases}
\]

Indeed, \(0<2d<k^2\) follows from \(n\ge16h^3\) and \(h\ge4\). In the second case, the first two remainders are \(k^2-d\) and \(d\), and removing \(d\) from the first argument of \(L(k^2,d)\) leaves the length unchanged.

Now let \(q=\lfloor(k-\varepsilon h/2)/w\rfloor\). Multiplication of \(k+\varepsilon h/2\) by \(k-\varepsilon h/2\) gives

\[
 k^2=q d+sT+C.
\]

Since \(T>C\) and \(s<w\), the last summand \(sT+C\) lies strictly between \(0\) and \(d\). Hence
\[
 L(k^2,d)=1+L(wT,sT+C).
\]

Choose the simple continued fraction of \(w/s\) with an even number \(e\) of quotients. If its usual length is odd, split its last quotient \(A\ge2\) into \(A-1,1\). Let \(p/q'\) denote its penultimate convergent. The continuant matrix has determinant \(1\), so \(wq'-sp=1\) and \(0\le p<w\). In particular \(p\equiv-s^{-1}\pmod w\).

Put \(X=T-pC\). The factorization
\[
 \binom{wT}{sT+C}=
 \begin{pmatrix}w&p\\s&q'\end{pmatrix}
 \binom{X}{D}
\]
follows from the determinant identity. The size assumption gives \(T>2wC\), and therefore \(X>D\). Appending the canonical continued fraction of \(X/D\) to the chosen prefix for \(w/s\) yields the canonical continued fraction of \(wT/(sT+C)\). Every noninitial digit is positive and the last digit is at least two. Consequently
\[
 L(wT,sT+C)=e+1+L(D,X\bmod D).
\]

Combining the preceding equalities gives the following exact decision rule.
\[
 L(D,(T-pC)\bmod D)=
 \begin{cases}
 1+2a-e&\varepsilon=1,\\
 2+2a-e&\varepsilon=-1.
 \end{cases}
\]
The right side is interpreted as an integer, so a negative value fails the test. Increasing \(n\) by \(2D=4h^3\) increases \(m,k,T\) by \(D\). Both \(2h\) and \(w\) divide \(D\), so every quantity in this test is unchanged.

## Finite, reproducible counts

The program conditional_period.cpp applies the test to all \(n\equiv6\pmod{32}\) in a full period, using shifts \(h=2^j\). At each stage the preceding period divides the new one, so previously covered residues repeat exactly. Its output conditional_union.csv records the union and the two signs separately. It checks samples with direct 128-bit Euclidean division through \(h=1024\). All reported coverage fractions use the progression \(n\equiv6\pmod{32}\) as denominator. For \(n\ge16(\max h)^3\) each covered residue supplies a witness by the proof above.

As an independent check for \(h\le32\), DyadicCover.lean proves the same 260 disjoint affine families with their small initial values. The Lean proof works from \(n\ge71\) on those families. Its polynomial verifier is adapted from the earlier [odd-numerator proof](https://github.com/lefttosolve2/open-math-agents/pull/128425). These certificates concern a subset of the remaining even branch.
