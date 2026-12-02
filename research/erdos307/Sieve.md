# A finite exclusion for Erdős 307

The code `Sieve.cpp` finds zero admissible supports among subsets of the primes up to 523. Consequently any solution of [Erdős 307](https://www.erdosproblems.com/307) would need a prime at least 541. This is a computer-assisted result under a bound on the largest prime. It does not decide existence or put an upper bound on the size of a prime that could appear.

The local tests are established ideas. See [the earlier project report](https://github.com/umaia1234/agentic-conjectures/blob/main/problems/erdos-307/README.md) and the [LeftToSolve problem notes](https://lefttosolve.com/p/Erdos307.erdos_307), in particular the reported binary Legendre exclusion through 461 by MacChan1203. We add a table of minimum weights of omitted primes for specified parity patterns to make the finite search faster. We do not claim priority or independent peer review.

## Necessary tests

Let $A,B$ be the respective products of the two sets of primes, $a=\sum_{p\mid A} A/p$, $b=\sum_{p\mid B} B/p$. Both sums of reciprocals must be positive. Each fraction is in lowest terms since modulo any prime of its denominator just one summand in its numerator survives. The relation $(a/A)(b/B)=1$ therefore gives $a=B$, $b=A$ and $(A,B)=1$.

Put $D=AB$ and $C=\sum_{p\mid D} D/p$. Then

$$
C=A^2+B^2,\qquad C/D\ge 2.
$$

At each odd prime $p\mid D$, exactly one of $A,B$ is divisible by $p$. Thus $D/p\equiv C$ is a nonzero square modulo $p$. Write $x_q$ for the indicator of inclusion of $q$. For each odd $p$ with $x_p=1$ this imposes the homogeneous binary linear equation

$$
\sum_{q\ne p,\ (q/p)=-1} x_q=0\pmod 2.
$$

Here $(q/p)$ denotes the Legendre symbol, computed by Euler's criterion. At the bounds used in the main runs, even selecting all odd primes would give reciprocal mass less than two, as checked using the integer bound below. Thus 2 belongs to the support. Write $D=2R$, let $s$ count its odd prime factors, and let $t$ count those congruent to 3 modulo 4. Since $A,B$ have opposite parity, $C\equiv1\pmod4$. On the other hand $C=R+2\sum_{p\mid R}R/p\equiv(-1)^t+2s\pmod4$. Hence $s-t$ is even. The equation at index 0, corresponding to 2, requires an even number of primes congruent to 1 modulo 4.

## Exhaustive enumeration

Each prime $p$ has integer weight $w_p=\lceil 10^8/p\rceil$. Rounding upwards means the necessary lower bound of $2\cdot10^8$ on total weight cannot exclude a solution. Start with an omission budget of $\sum_p w_p-2\cdot10^8$ and subtract $w_p$ whenever $p$ is omitted. All decisions use integer arithmetic.

The search assigns indicators in increasing order of the primes. Whenever a prime is selected its parity equation is inserted by binary Gaussian elimination with the highest unassigned index as pivot. A reduced equation supported on assigned indices is checked against those assignments. At any pivot index the earlier assignments determine the indicator uniquely. At each nonpivot index both choices are considered, subject to the weight budget and inclusion of 2. If no free coordinates remain, forward substitution gives the unique completion. We test its budget and every newly selected row. Adding rows at pivots and removing them upon return leaves the earlier rows unchanged. Thus every feasible support has a unique path.

## Optional pruning table

Use the first $K$ parity rows, including the one for 2, in a fixed order. Compress each column of their binary matrix into a $K$-bit vector $c_j$. Choose a tail starting at index $J\ge K$ (indices start at zero). For each vector $v$ store the minimum total weight of a subset of that tail whose column sum is $v$, adding vectors modulo 2. Initially the empty subset gives cost zero at the zero vector. Other entries have sentinel cost $3\cdot10^8$, larger than any budget. To add a column of weight $w$ and vector $c$, update each pair $v,v+c$ to the minimum costs for excluding or including the column. A column with $c=0$ cannot reduce the minimum. An update using a value already lowered at the paired location cannot help, because using the same column twice adds $2w$.

Once the first $J$ assignments are fixed, evaluate the first $K$ rows provisionally with every remaining prime selected. Further omissions must cancel this vector in every coordinate whose prime was selected. Try all bit patterns on coordinates corresponding to omitted primes. Discard a branch only if every such minimum exceeds the remaining budget. The table may let some already assigned tail primes be omitted again. This can weaken pruning, but cannot exclude a valid completion.

## Reproduction and checks

Use a recent 64-bit GCC supporting unsigned 128-bit integers. The recorded runs used GCC 13.2.0, one process per run. The parameters after the prime bound are $K$ and $J$. Setting $K=0$ disables the optional pruning table.

```sh
g++ -std=c++17 -O3 -march=native -Wall -o Sieve Sieve.cpp
python SieveTest.py ./Sieve
./Sieve 463 17 38
./Sieve 463 20 35
./Sieve 491 18 38
./Sieve 509 19 39
./Sieve 523 21 42
```

| Bound | $K$ | $J$ | Nodes visited | Table prunes | Forced completions attempted | Surviving sets |
|---:|---:|---:|---:|---:|---:|---:|
| 463 | 17 | 38 | 274443103 | 72938500 | 36092994 | 0 |
| 463 | 20 | 35 | 193614016 | 52644505 | 24935010 | 0 |
| 491 | 18 | 38 | 2595355410 | 646533830 | 384189263 | 0 |
| 509 | 19 | 39 | 13229041767 | 3153328608 | 2030107428 | 0 |
| 523 | 21 | 42 | 34224235026 | 8063820548 | 5023419427 | 0 |

The Python test independently enumerates all supports containing 2 at five small cutoffs, directly forming $C$ and checking $C\bmod4$ and its quadratic character at each selected odd prime. This is compared with the program at five weight thresholds and four table configurations. At cutoff 59, the respective counts are 344, 118, 39, 0 and 0. These checks exercise nonempty outputs as well. The largest full enumeration is not certified in Lean and has not been independently replicated.
