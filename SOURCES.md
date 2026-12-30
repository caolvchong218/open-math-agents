# Sources, scope and changes

Local verification for Erdős problem 151, 29–30 December 2026.
The final finite result covers every n ≤ 66, including 47 and 48. More generally, threshold13 holds under H(n) ≤ 13 alone. Graphs may contain K4.
The unrestricted problem at all orders remains outside this proof.
This package is an AI-assisted working result. It has not undergone independent mathematical peer review.

## Definitions and software

* [Problem statement](https://www.erdosproblems.com/151)
* [Formal Conjectures, problem 151](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/151.lean)
* [Formal Conjectures, clique definitions](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Clique.lean)

The bodies of IsBigMaximalClique, IsCliqueTransversal, cliqueTransversalNumber and H are copied verbatim from the two files above. The original theorem stub is omitted. CheckStatement.lean states the result with all four definitions expanded, then applies the verified theorem by definitional equality. Lean 4.33.1 and [Mathlib at revision 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) are used. Only the Mathlib modules required for the proof are imported.

## Proof components

The following Left To Solve sources are covered by the included Apache 2.0 license. Original credit notes are retained. References are pinned to the version used to assemble this local script.

* [R3](https://github.com/lefttosolve2/open-math-agents/blob/70febc63acb9d6fec0bc945b71cd77940e29acf2/reductions/Erdos151.erdos_151.R3.lean) by ellisjr, continuing sun-jiao. The assembly reuses saturation, link obstruction and covering arguments. The conditional reduction's goal is written explicitly. The final local proof does not invoke the conditional main theorem.
* [R3.H1](https://github.com/lefttosolve2/open-math-agents/blob/70febc63acb9d6fec0bc945b71cd77940e29acf2/proofs/Erdos151.erdos_151.R3.H1.lean) supplies the seven-vertex extension and its finite certificates, here called sevenExtension.
* [R3.H4.R1.H2](https://github.com/lefttosolve2/open-math-agents/blob/70febc63acb9d6fec0bc945b71cd77940e29acf2/proofs/Erdos151.erdos_151.R3.H4.R1.H2.lean) provides the Exoo 39-vertex graph, adapted to bound H through order 39.
* [R3.H4.R1.H3](https://github.com/lefttosolve2/open-math-agents/blob/70febc63acb9d6fec0bc945b71cd77940e29acf2/proofs/Erdos151.erdos_151.R3.H4.R1.H3.lean) supplies the 46-vertex graph and independent-set certificate. This version restricts the graph to the first m vertices, proving H(m) ≤ 10 for m ≤ 46. See [G. Exoo, On Some Small Classical Ramsey Numbers](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v20i1p68) and [Ramsey Graph Repository](https://www.ramseygraphs.org/cell/3/11).

The earlier local assembly through 39 adds a degree-sensitive second-neighbourhood estimate, a circulant construction due to J. G. Kalbfleisch, and the argument through H(n) ≤ 9. The present extension implements iterative pruning of blocked links, the degree-sum bound 18, and the comparison of outgoing and incoming ordered pairs using the same degree deficit on each side. The Python independence polynomial is a separate cross-check. Its result is not used by Lean.

## Completion for orders 47 and 48

The swap and dual counts together bound the cost of all vertices outside a closed neighbourhood. At order 47, this forces at least 71 walks against a capacity of 70. All52.lean contains the result for all graphs through 52. Audit52.lean is the expanded statement with the same definitions. The exceptions in Results52 and CheckRanges are superseded intermediate stages.

## Extension to 53

The full-degree count in HighSwapFour charges a vertex once or twice in half-units. With high_low_singles the threshold-twelve case would force the graph to have order at most 52. A 52-point construction plus an isolated vertex suffices for the order-53 bound. An explicit assumption of H(53)=12 is unnecessary. Audit53 checks the expanded result. See also [MathWorld](https://mathworld.wolfram.com/CliqueTransversalNumber.html) on the K4-free special case and its stated exception. This is not a claim of priority.

## Related work

[The drporto-bit project](https://github.com/drporto-bit/erdos-problem-151/blob/main/Challenge.lean#L36-L69) states an analogous finite theorem conditional on a RamseyFacts structure. [A written argument through 52](https://github.com/twinkevangelism/erdos-research/blob/main/problem151/order50/PROOF.md) is reported in a [research overview](https://github.com/twinkevangelism/erdos-research/blob/main/problem151/README.md) that describes the status of independent review. No priority claim is made. The present file is a local check and has not been submitted as a solution of the full problem.

## Extension from 46 to orders 49–52

The construction used in Witness52.lean is [3-12-52-1](https://www.ramseygraphs.org/graph/3-12-52-1). The [cell page](https://www.ramseygraphs.org/cell/3/12) credits M. Kolodyazhny, New lower bounds of the Ramsey numbers R(3,12) and R(3,13), 2015. The graph matrix is reproduced as 3-12-52-1.txt, in the repository's displayed order. The local witness proof adapts the cited R3.H4.R1.H3 argument, calling E151Witness46.Cert.bounded_sound and certifying all 52 cases in the kernel. The original graph is credited to its source. This is independent of any status badge on that site.

The local work for threshold eleven combines the critical degree count, a pruning lemma for induced two-colour paths, the four-pair selection argument, and the sharpness example with two chords. The graph with two chords is a witness to sharpness of the local condition only. The eight-vertex structural results and the four-pair count are included as separate Lean modules. All the proof work in this package is AI-assisted and builds on the upstream material credited above.

For related work see [the K4-free project](https://github.com/SanskarX10/palomar-erdos151) and [the unrestricted written argument](https://github.com/twinkevangelism/erdos-research/blob/main/problem151/order50/PROOF.md). The finite scope of the local theorem does not establish the conjecture for arbitrary n or assert priority.

The additional theorem for n ≥ 63 and H(n) ≤ 13 is documented in Progress63.md, including the source for the triangle-density idea. It is not an unconditional result for all graphs of order at least 63.

## Certified intervals through order 66

The raw matrix for order 60 is [3-13-60-1](https://www.ramseygraphs.org/graph/3-13-60-1), credited by the repository to A. Nagda, P. Raghavan and A. Thakurta (2026), [arXiv:2603.09172](https://arxiv.org/abs/2603.09172). The order-66 witness is [3-14-66-1](https://www.ramseygraphs.org/graph/3-14-66-1), credited there to M. Kolodyazhny (2016). The matrices and the search checker are reusable inputs with their respective attributions. The order-66 permutation and row order reduce the size of the kernel computations. Both bounds follow from the checked adjacency data. No external Ramsey bound enters as an axiom.

The interval statements concern every simple graph in their specified range. Neither witness is presented as our own graph discovery. The threshold-thirteen argument and small-support lemmas should be assessed from their accompanying formal statements. No priority claim is made.

## Adding order 62

The new part uses the structural information from the minimal obstruction and two counts of paths between the core and its complement. The arguments and their scope are recorded in the three accompanying counting notes and the Lean sources imported by Order62.lean. The earlier witnesses and their attributions are unchanged. The proof does not assume any conjectured Ramsey number. We do not claim priority, and the general conjecture is still outside the scope of this archive.

## Completing the range through order 66

This version adds order 61 and combines it with the other cases. The statements in Audit61Final.lean use the original definitions of the maximal-clique transversal and the triangle-free Ramsey parameter. The new counting, exchange and minimal-obstruction arguments are developed in the Lean modules imported by Resolve61.lean. See High13Outside20Summary.md and High13Swap21Summary.md for mathematical details. No additional graph or conjectural Ramsey value was used. The existing source credits still apply. These are AI-assisted local proofs. This archive makes no claim of publication, priority or a solution for arbitrary orders.
