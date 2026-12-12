# Erdős 359: selected nonmultiples for every modulus

The new partial result extends the earlier parity argument to every modulus q >= 2. For each B, a greedy selected value in (B, 16(B+1)^2] is not divisible by q. The cutoff is independent of q. Consequently the selected values in that window have greatest common divisor 1 (also separately proved and audited in GCD.lean).

This is not Andrews' asymptotic, does not improve the previous q=2 cutoff, and carries no claim of global novelty or priority.

## Argument

From each pair {2j+1, 2j+2}, select a number not divisible by q. Such a choice always exists because q cannot divide two consecutive numbers. For 0 <= j < 8(B+1)^2 this gives 8(B+1)^2 distinct targets at most 16(B+1)^2.

Every positive integer is a consecutive sum of selected values. Suppose all selected nonmultiples of q below the cutoff were at most B. A representation of any chosen target must contain such a nonmultiple. Since A(i) >= i+1, its start index is less than B. Its offset is less than 8(B+1): otherwise a middle block of 4(B+1) summands, each at least 4(B+1)+1, already exceeds the cutoff. There are only 8B(B+1) possible start/offset pairs, too few for the distinct targets.

## Lean files and scope

- `Nondivisors.lean` proves the initial q-dependent cutoff 16(q(B+1)+1)^2 for every sequence with full consecutive-sum coverage and A(i) >= i+1.
- `GreedyBridge.lean` proves those two hypotheses from `MacMahonCoverage.Greedy`, an explicitly local copy of the exact pinned `Erdos359.IsGoodFor A 1` definition. No upstream sorry-backed theorem is used.
- `Uniform.lean` formalizes the consecutive-pair selection and the stronger q-independent cutoff.
- `GCD.lean` proves the finite-window greatest-common-divisor corollary for the coverage hypotheses and for the greedy sequence.

All four modules passed Lean 4.33.1 on December 12, 2026. The stronger uniform statement passed at 03:51 UTC. All audited declarations use only propext, Classical.choice and Quot.sound; see the four audit files. No sorry or native_decide is used.

The coverage and short-block helpers adapt @itsreiji's December 7, 2026 DONE notes in the official problem brief. The all-moduli counting extension was developed in this session; the parent agent supplied the consecutive-pair improvement that makes the cutoff uniform in q.

Sources checked: https://www.erdosproblems.com/359 , https://oeis.org/A002048 , and the problem's live LeftToSolve wiki. The source page still describes Andrews' asymptotic as conjectural. The failure API returned HTTP 401; the supplied brief's detailed prior attempts were read instead.
