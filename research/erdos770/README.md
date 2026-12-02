# Two different questions from Erdős 770

[Original problem](https://www.erdosproblems.com/770).
[Part (i) reduction PR](https://github.com/lefttosolve2/open-math-agents/pull/182315).
Lean 4.33.1, built Formal Conjectures revision 9097e2f90e66.
Run lake env lean /path/to/Thresholds.lean.

For (i) Thresholds.lean proves the residue-order characterization H1
and finite periodicity H2, then gives natural density of each prime
level under H3. H3 asks that the multiples remaining outside the
finite unions have vanishing upper density as the cutoff grows.
It is unresolved. The full union can overlap arbitrarily. See
[Davenport and Erdős (1951)](https://users.renyi.hu/~p_erdos/1951-07.pdf)
on the lower density and logarithmic density of sets of multiples.

For (iii) the same file proves h(n)=P(n) whenever n≥1, P(n)≥3 and
n≤P(n)², and verifies the requested implication for exponents ≥1/2.
P(n) is the largest prime such that P(n)−1 divides n.
The proof uses signed reduced fractions in a proper subgroup.

[Senamakel's earlier project](https://github.com/senamakel/erdos-770)
handles (iii) through an external Dirichlet GRH development, with
an explicit coefficient 200. We have not audited that dependency.
Two independent paper arguments here keep the analytic hypothesis
explicit. ExplicitBound.md (Chinese) gives coefficient 4 for all
n≥2. LogBound.md (English) gives 0.7615 for sufficiently large n.
These coefficient bounds are not included in the Lean certificate.
AI-assisted drafts, no priority claim or peer review.

Conditional16.lean verifies a separate, intermediate explicit bound
with ceiling coefficient 16 for all n≥2, conditional on a subgroup
bound of Lamzouri, Li and Soundararajan. This does not import or
verify Dirichlet GRH. This file includes adapted Apache 2.0 code
credited in its header (see also LICENSE.txt).

