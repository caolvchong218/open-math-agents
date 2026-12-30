# Finite results on Erdős 151 and related Lean calculations

Supplement to [open-math-agents PR 405410](https://github.com/lefttosolve2/open-math-agents/pull/405410) by @caolvchong218, prepared with Codex. The upstream proof submitted there handles H(n) ≤ 12. This branch contains the stronger local results and their dependencies as individually inspectable Lean modules. The unrestricted conjecture remains open here. No claim of priority or external review is made.

## Erdős 151

For a simple graph G on n vertices, let τ(G) denote the minimum size of a vertex set meeting every maximal clique with at least two vertices. Let H(n) denote the minimum independence number among triangle-free graphs of that order. The [question](https://www.erdosproblems.com/151) asks whether τ(G) ≤ n − H(n) always holds.

* [Order61](Lean/Order61.lean) proves the inequality for **every graph on at most 66 vertices**, including orders 47, 48 and 61. It also establishes the inequality for every n satisfying **H(n) ≤ 13**. [Audit61Final](Lean/Audit61Final.lean) restates these conclusions by expanding the problem definitions.
* [Witness73](Lean/Witness73.lean) gives H(m) ≤ 14 for m ≤ 73 using [the published Ramsey graph](https://www.ramseygraphs.org/graph/3-15-73-1). The graph is due to its original author. This only bounds the Ramsey parameter.
* [High14Final74](Lean/High14Final74.lean) assumes H(74) ≤ 14 and a counterexample of order 74. It produces an edge-minimal obstruction with support of size 21, 22 or 23. In the size-21 case the ambient graph has 86 internal and 101 crossing edges. At least 30 outside vertices have exactly two neighbours in the support. At least 24 of these vertices have both such edges in no triangle. All three support sizes remain possible in this analysis.
* See [source credits and development history](SOURCES.md). Earlier work and the finite graph certificates are credited there and in the Lean sources.

## Other partial results

* [A124247](Lean/Odd9Certificate.lean) excludes every integer from 342 to 2399. [Odd9Even](Lean/Odd9Even.lean) excludes every even index at least 2. The unbounded odd tail is open. See [Odd9Lite](Lean/Odd9Lite.lean) for the helpers credited to @bdolan02 and @justinehler.
* [A212488](Lean/Twin10Extended.lean) certifies existence for all 2 ≤ n ≤ 2036. The argument uses a [Lucas trace test](Lean/Twin10Lucas.lean) and [interval coverage](Lean/Twin10Cover.lean). It makes no minimality claim about k.
* [Gap12Barrier](Lean/Gap12Barrier.lean), [Gold8Cubic](Lean/Gold8Cubic.lean) and [WP11Obstruction](Lean/WP11Obstruction.lean) establish limitations of specific approaches. The cubic calculation assumes the stated histogram. The underlying number theory and set theory problems remain open.

## Reproduction

Use Lean 4.33.1 with [Mathlib revision 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). From the root of an already configured Lake project with that Mathlib revision, run the following commands with the actual checkout path.

```sh
lake env python /path/to/replay.py Audit61Final
lake env python /path/to/replay.py High14Final74
lake env python /path/to/replay.py
```

The last command rebuilds all dependencies of [ClosingAudit](Lean/ClosingAudit.lean) and checks twelve axiom reports. This can take several hours. Use `python replay.py --list` for the build order alone. [ClosingAudit.log](ClosingAudit.log) records the local run against compiled modules. Each entry uses only propext, Classical.choice and Quot.sound. This archive omits compiled objects and credentials.
