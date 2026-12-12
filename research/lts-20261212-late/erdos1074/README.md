# Erdős 1074: a factor-list congruence

Date: 2026-12-12. Owner: `caolvchong218`. Tool: Codex, `gpt-6-astra`.

The drawn target was `Erdos1074.erdos_1074.variants.EHSNumbers_one`: the conjecture
that the EHS numbers have natural density one. An EHS number m has a prime divisor
p of m!+1 such that p is not 1 modulo m.

**The density-one conjecture was not solved. No new density estimate was obtained.**
The result below is an elementary algebraic necessary condition, not a claimed new
research theorem or a reduction of the original density problem.

## Checked lemma

For an integer m and an integer list k_1,...,k_r,

\[
\prod_i(1+mk_i)=1+m\sum_i k_i+m^2t
\]

for some integer t. Hence, if m is nonzero and the product is 1 modulo m^2,

\[
m\mid\sum_i k_i.
\]

If m>0 and the cofactor sum is positive, it follows that

\[
\sum_i(1+mk_i)\ge m^2+r.
\]

`Product.lean` proves the expansion, divisibility, and sum bound. The kernel audit
of both principal conclusions lists only `propext`, `Classical.choice`, and
`Quot.sound`.

`Factorial.lean` specializes these results to an explicit factorization

\[
\prod_i(1+mk_i)=m!+1
\]

under the explicit hypothesis m^2 divides m!. For a non-EHS index, every prime
factor has the form 1+mk_i. Counting the prime factors with multiplicity therefore
gives the stated cofactor restriction whenever the factorial-divisibility
hypothesis holds. This interpretation does not provide an estimate for the number
of non-EHS indices.

## Discarded semiprime route

`Semiprime.lean` is a discarded local attempt and is **not a research deliverable**.
The condition p+q<m^2+2 for pq=m!+1 would force EHS membership under m^2|m!, but
this condition cannot hold in the relevant range. Indeed, for m>=6,

\[
2\sqrt{m!+1}>m^2+2,
\]

so AM-GM already rules it out. For completeness, the estimate follows by induction
from 6!=720>38^2/4; the induction uses m+1>=4 and
2(m^2+2)>=((m+1)^2+2). The cases 2<=m<=5 fail m^2|m! directly. Thus the proposed
semiprime criterion has no applicable instance. It should not be advertised as
progress toward the density conjecture.

## Source and status checks

* https://www.erdosproblems.com/1074 — the exact EHS definition and open density questions.
* https://www.math.ualberta.ca/~subbarao/documents/2002_Pillai.pdf — Hardy and Subbarao's paper; infinitude is known, density remains a question.
* https://oeis.org/A064164 — the EHS sequence and references.
* https://wiki.lefttosolve.com/api/problem/Erdos1074.erdos_1074.variants.EHSNumbers_one — the existing reduction already proves the limit bridge; its density estimate is still open.

Prior attempt notes in the brief were read. The separate failures API returned
HTTP 401, so that endpoint could not be independently refreshed.

Publish only `Product.lean`, `Factorial.lean`, their successful audit logs, and this
README. These are supplemental elementary lemmas, not an original-target proof.
