# An admissible constant of 17/32

This is an AI-assisted reweighting of [Christopher Gilson's Lean proof](https://github.com/kyleglsn22-spec/Erdos757-palomar/tree/3497c97fb244f556808b18e3cc33e59bd25ef4c2). It reuses the structural arguments, finite configuration tables, and witnesses of that proof, including its implementation of [Henning and Yeo's transversal method](https://doi.org/10.1007/s00373-021-02285-x) and [Ma and Tang's Sidon reduction](https://arxiv.org/abs/2602.23282). No claim of priority or independent peer review is made.

## Statement

For a finite set of reals such that every four elements determine at least five positive differences, there is a Sidon subset of size at least $17/32$ of the original size. The exact best constant in [Erdős problem 757](https://www.erdosproblems.com/757) remains undetermined. The prior Gilson certificate gives $9001/17000$.

## The change in the proof

For a linear three-uniform hypergraph let $n$ count the vertices incident to an edge, $m$ the edges and $h$ the isolated edges. Suppose the hypergraph contains no copy of $F_7$ (the affine plane of order three with two points removed) and no nonempty three-regular subhypergraph. The new transversal inequality is

$$
32\tau\le 8n+7m+h.
$$

The existing proof uses $17000\tau\le4009n+3990m+983h$. The induction proves a slightly stronger inequality under extra hypotheses about degree-one vertices. The extra term on the left changes from $1021$ on scale $17000$ to $3$ on scale $32$. The changes are made directly in the numerical side conditions, so the local witnesses must be checked again.

In the hypergraph of three-term progressions on the given real set, every induced subhypergraph on $k\ge2$ vertices has at most $k-2$ edges. An edge has a unique middle point, two distinct edges cannot have the same middle point, and the extreme points are not middle points. Sparsity excludes nonempty three-regular subhypergraphs. The original reduction also gives linearity and $F_7$-freeness. Removing the isolated edges takes out $3h$ incident vertices, so $m-h\le n-3h$. Thus $7m+h\le7n$. Deleting a transversal costs at most $15n/32$ points. The remaining set has no progressions and is Sidon because unequal-pair collisions were already excluded by the four-point hypothesis.

## Choosing the weights

With $A,B,C$ the vertex, edge and isolated-edge weights and $S$ the strict bonus, consider these sufficient numerical constraints on scale $32$.

$$
3A+B+C\ge32,\quad S\ge32-A-3B,\quad
9A+18B-6C\ge192,\quad 4A+5B\ge64+S.
$$

They arise from the isolated edge, the degree-three deletion, a fixed gadget witness and one configuration reduction. The first and third imply $9A+8B\ge128$. The second and fourth imply $5A+8B\ge96$. Adding three copies of the former inequality to the latter gives $A+B\ge15$. The choice $(A,B,C,S)=(8,7,1,3)$ attains this linear-program bound. These constraints guided the search. Optimality for these particular constraints gives no upper bound on the Sidon constant and does not certify the other steps of the proof.

## Reproduction

Run **LowerReweight.py** with Python 3.9 or later in an empty directory. It reads the pinned source, checks a SHA-256 digest, and generates three Lean modules including the original Apache 2.0 license. Some inherited comments refer to earlier weights. The declarations specify the new values.

Use Lean 4.33.1 and the Mathlib and Formal Conjectures packages from revision [9097e2f](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/757.lean). Build that statement first. With those packages and the current directory on the Lean search path, run the following in order.

    lean -j4 -o LowerBase.olean LowerBase.lean
    lean -j4 -o LowerStrong.olean LowerStrong.lean
    lean -j4 -o LowerSidon.olean LowerSidon.lean

The second module performs extensive kernel reductions. The last module checks admissibility directly against the upstream definition and derives the corresponding lower bound on the supremum. Both theorem audits should report only **propext**, **Classical.choice** and **Quot.sound**. No unsolved problem declaration or guessed value of the supremum is used.
