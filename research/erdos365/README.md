# Counting square classes in Erdős 365(ii)

[The question](https://www.erdosproblems.com/365) asks for a
polylogarithmic upper bound on the number of positive n up to x with
both n and n+1 powerful. This remains open. The elementary reduction
groups by the square class of n(n+1). Here is a more precise counting
identity, on paper only, using classical Pell theory. No priority
claim is made.

### Elementary gap

If 0<n<m<=5n, put B=2nm+n+m. Then

$$B^2-4n(n+1)m(m+1)=(m-n)^2 < 2B-1,$$

since $(m-n)^2\le 4n(m-n)$. Four times the product lies
strictly between consecutive squares. Thus all indices in any one
dyadic block represent distinct square classes. If any set containing
at most one eligible index per class has size $O((\log x)^k)$ up
to x, summing over blocks gives $O((\log x)^{k+1})$. The converse
with the original exponent is immediate by inclusion.

### The precise cost of counting repetitions

Take D to be the squarefree part of n(n+1). It is greater than one
since $n^2<n(n+1)<(n+1)^2$. As n and n+1 are coprime, both are
powerful precisely when their product is powerful. For a number with
squarefree part D, this says precisely that it equals $D^3 v^2$
for an integer $v>0$, by checking the parity and size of each prime
exponent. Hence in class D the admissible pairs correspond exactly to

$$u^2-4D^3 v^2=1,\qquad u=2n+1,\qquad u,v>0.$$

Conversely u is automatically odd and greater than one. Every
squarefree D>1 occurs by the Pell theorem. For each D write
$\lambda_D=\log(u_1+v_1\sqrt{4D^3})$ for its least positive solution.
All the solutions are powers of this unit. Indeed division by an
integer power preserves the integer coefficient ring and norm one.
Dividing down to a unit between 1 inclusive and the fundamental unit
exclusive must yield 1 by minimality (a unit strictly above 1 has
positive second coefficient since its conjugate is its reciprocal).
In particular $u_j=\cosh(j\lambda_D)$.

Let $T=\operatorname{arcosh}(2x+1)$, and let $A(t)$ count squarefree
$D>1$ with $\lambda_D\le t$. This equals the number of represented
classes at $x=(\cosh t-1)/2$. The total pair count is exactly

$$F(x)=\sum_D\lfloor T/\lambda_D\rfloor=\sum_{j\ge1} A(T/j).$$

These sums are finite in support by the original correspondence and
$\lambda_D\ge\operatorname{arcosh}3$. Because $T\asymp\log x$
at infinity, for any fixed real $a>1$, the bounds $A(t)=O(t^a)$
and $F(x)=O((\log x)^a)$ are equivalent with **no loss in exponent**.
Indeed extend the A bound to all positive t by increasing the
constant, then sum $j^{-a}$. Conversely use the first summand.
For $a=1$ the forward estimate becomes $O(T\log T)$, and for
$0<a<1$ it becomes $O(T)$ by truncation at $j\le T/\operatorname{arcosh}3$.
The unresolved issue is how many D have a small fundamental unit
for the specific nonsquare radicand $4D^3$.

### Which square classes still require a bound?

Let $\beta=u+v\sqrt{4D}$ be the least unit above one from the
positive Pell equation with radicand $4D$. Then exactly

$$\lambda_D=\frac{D}{\gcd(D,v)}\log\beta.$$

Indeed the solutions for radicand $4D^3$ correspond to those
$\beta^j=x_j+y_j\sqrt{4D}$ with $D\mid y_j$. Modulo D the norm
shows $x_j^2=u^2=1$. Multiplication shows
$x_{j+1}y_{j+1}=x_jy_j+uv$ modulo D. Thus $x_jy_j=juv$ modulo D,
and cancellation gives $D\mid y_j$ exactly when $D\mid jv$.
The displayed index is the least positive such j.

For any fixed $0<\delta<1$, the classes with
$D/\gcd(D,v)\ge D^\delta$ contribute only
$O_\delta((\log x)^{1/\delta})$ pairs. Indeed their restricted
$A(t)$ is at most $(t/\operatorname{arcosh}3)^{1/\delta}$ by
the identity and $u\ge3$. Apply the preceding summation argument.
It therefore suffices to handle the exceptional classes with
$\gcd(D,v)>D^{1-\delta}$ for just one fixed $\delta>0$ below one.

As a small independent check, enumerating all powerful numbers
through $10^{10}+1$ as $a^2 b^3$ with b squarefree gives 14
pairs with $n\le10^{10}$ in six classes. In every class the n's
agree with the recurrence $u_{j+1}=2u_1u_j-u_{j-1}$ starting at
$u_0=1$ and the first observed $u_1=2n_1+1$. This observation
does not bound the number of classes.

### Coverage of the Lean files

Classes.lean verifies the elementary gap and equivalence to counting
representatives. Index.lean verifies the divisibility criterion for
powers in the Pell group. The exact counting identity, fundamental
unit argument and asymptotic consequences above are on paper.
Checked in Lean 4.33.1, Formal Conjectures revision 9097e2f90e66.

