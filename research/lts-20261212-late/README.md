# Additional work before Beijing noon, 12 December 2026

This continuation examined Erdős problems 359, 1074 and 1159. None of the three original problems was solved in this session. The files distinguish checked partial results, elementary consequences and discarded approaches.

The previous morning's research bundle is available separately under `research/lts-20261212`.

## Erdős 359: divisibility of a greedy sequence

The sequence starts with 1. Each following term is the smallest larger integer that cannot be expressed as a sum of consecutive earlier terms. The requested target predicts its precise asymptotic growth.

Our partial result concerns divisibility instead. For every integer modulus q at least 2 and every threshold B, some selected term above B is not divisible by q. A quantitative version places such a term in an explicitly bounded interval. This extends the earlier parity argument documented by @itsreiji; the coverage and short-block helpers are credited in the source.

Every positive integer is a consecutive sum, while a sum with bounded size can use only a bounded number of terms. If every large selected value were divisible by q, every nonmultiple sum would have to pass through one of finitely many small terms. Counting those possible intervals gives a contradiction.

This does not determine the sequence's growth rate, and no global claim of novelty is made. The card's README specifies the strongest compiled bound.

## Erdős 1159: correcting an overly broad impossibility claim

The original question asks for one constant that works uniformly across all finite projective planes. In the plane over the field of three elements, we exhibit two nonsingular conics whose six-point union meets every line in between one and three points. All 13 lines are checked exactly, along with the incidence and nondegeneracy properties.

This small example corrects a problem-board assertion that two conics can never form a blocking set for any field size. It does not establish a uniform construction for arbitrary planes and does not contradict an asymptotic obstruction for large field sizes.

## Erdős 1074: structural checks and an unproductive criterion

The target concerns the density of integers m for which m!+1 has a prime divisor not congruent to 1 modulo m. A proposed sufficient criterion for the semiprime case was found to have impossible hypotheses once the factorial size is taken into account. It is not presented as progress toward the density conjecture.

Any retained general product-congruence lemma is elementary supporting arithmetic, not a density estimate. See the card's README for its precise statement and verification status.

## Verification and limits

Each published card folder records its checked declarations and assumptions. Lean proofs use the pinned Lean 4.33.1 environment. Mathematical paper remarks are labeled separately from compiled declarations. No proof of an original target and no new upstream proof PR is claimed by this bundle.
