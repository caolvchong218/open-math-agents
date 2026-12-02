# Repeated divisor counts

AI-assisted research draft about Erdős 945. No claim of priority or peer review. The uniform polylogarithmic bound remains open.

DivisorWindows.tex gives a hierarchy of almost-everywhere estimates and a separate squarefree-pair estimate with comparisons to earlier work. These counting arguments are not checked in Lean.

DivisorCounts.lean checks a sufficient condition: uniformly polylogarithmic gaps between integers q whose divisor counts have boundedly many distinct prime factors. It proves the finite counting step H1, leaving the gap condition H2 open. It adapts the original R1 in open-math-agents by @marcusbuffett, including lemmas by Jonathan Kleid, under Apache-2.0. See the source for attribution and LICENSE.txt for the license. Checked against formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53 with Lean 4.33.1.