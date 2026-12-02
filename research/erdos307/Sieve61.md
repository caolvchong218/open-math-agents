# A largest-prime obstruction at cardinality 61

For [Erdős 307](https://www.erdosproblems.com/307), if exactly 61 primes occur in the union, our computation requires the largest one to exceed **10,000,000**. This holds without a hypothesis on which small primes are present. The argument is computer-assisted and has not been formally certified or independently peer reviewed. The original existence question and the entire case of 61 primes remain open.

Prior work includes [Bonfioli's enumeration of two families of cores](https://github.com/ElVec1o/erdos307/blob/main/paper/erdos307-computational.tex) and [Royce's 61-prime study](https://github.com/JA-Royce/erdos-problem-307/blob/main/Erdos307.tex). Royce describes a sieve through $10^7$ in the branch missing 139, as part of a larger argument forcing every prime up to 139. We use neither that result nor a classification by the first missing prime.

## Why so few large primes?

As explained in [Sieve.md](Sieve.md), the union has reciprocal mass at least 2. It passes the local Legendre tests at all its odd primes, as well as a parity test on the number of primes congruent to 1 modulo 4 when 2 is present. The initial 61 primes (through 283) have total mass about 2.00944244. Three primes at least 2500 are impossible because the initial 58 primes have mass less than 1.99875, and $3/2500=0.0012$. We consider zero, one or two primes at or above a splitting point $F\ge2500$.

In the computation let $w(p)=\lceil10^{10}/p\rceil$, $b=w(283)$ and $R$ be the initial 61 primes. The total weight must reach $2\cdot10^{10}$. The initial set has an excess $E=94424424$ above that threshold. Charge a cost $w(p)-b$ to omit a reference prime and $b-w(q)$ to insert a new one. Costs are nonnegative. With equal numbers of omissions and insertions, total cost is the exact decrease in weight. Thus it must be at most $E$. This also forces all 21 primes through 73, since each omission would exceed $E$. Set $u=b-w(F)$, the minimum cost we reserve for each large prime. Three such insertions, with the three cheapest omissions, cost more than $E$. These checks are performed with integer arithmetic.

## Matching local information

For each candidate prime $q$ store a 61-bit vector. Bit zero indicates $q\equiv1\pmod4$. The other bits, indexed by odd $p\in R$, indicate that $q$ is a quadratic nonresidue modulo $p$. At $q=p$ the bit is zero. Summing vectors modulo two therefore performs all 61 local tests, except that rows indexed by omitted reference primes are ignored. No checks at newly inserted primes are needed for the zero-survivor runs. The tests are necessary even if some omitted rows happen to pass.

A group of omissions or insertions is represented by its total cost, the binary sum of its vectors, and a mask for omitted rows. To combine two groups, the binary sum of their vectors must agree with the sum over $R$ in all retained coordinates. Each lookup first matches a fixed number of low bits, chosen only among forced rows. Buckets retain every record, including duplicates. The complete costs and every retained bit are checked on a hash match. Hash collisions can only increase the work.

## Enumeration

Let $h$ count the omitted reference primes, $t$ the inserted primes at least $F$. Each support consists of exactly $h$ omissions, $h-t$ insertions between 283 and $F$, and $t$ large insertions. Lists are ordered by increasing cost. The sum of the cheapest required number of entries gives a lower bound on the cost of choosing from a list. Recursion on a list takes entries in increasing index order and stops if the cost of its next entry times the number still needed exceeds the remaining budget.

* $t=0$. For each $h$, index all eligible omissions. Query all eligible insertions against them. Each list is allowed the whole budget minus the cheapest cost of filling the other list.
* $t=1$. Index the possible large primes. Enumerate all combinations of omissions and smaller insertions costing at most $E-u$. Query each such combination.
* $t=2$. Index all combinations of omissions and smaller insertions costing at most $E-2u$. Query every unordered pair of large primes.

The build with `INVERT_PAIRS` transposes the last search. Index the large primes, and for each small combination and smaller large prime, look up the larger prime. Stop increasing the smaller prime once its cost plus the cost of its successor would exceed the remaining budget. The bucket chains are traversed in decreasing order of prime index and stop upon reaching the smaller index or lower. A bitmap of nonempty buckets skips unsuccessful lookups. The extra forced bits in these buckets are justified by the remaining omission budget $E-2u$. Thus all qualifying pairs are still checked once.

## Runs

```sh
g++ -std=c++17 -O3 -march=native -Wall -o Sieve61 Sieve61.cpp
python Sieve61Test.py ./Sieve61
./Sieve61 1000000
g++ -std=c++17 -O3 -march=native -Wall -DINVERT_PAIRS -o Sieve61Fast Sieve61.cpp
python Sieve61Test.py ./Sieve61Fast
./Sieve61Fast 10000000 61 2600 20000000000 20
./Sieve61Fast 10000000 59 2600 20000000000 20
./Sieve61Fast 10000000 60 2600 20000000000 20
```

| $Y$ | $F$ | Large primes | Records inserted | Queries | Hash matches | Survivors |
|---:|---:|---:|---:|---:|---:|---:|
| 1000000 | 2500 | 0 | 640965 | 2134319659 | 153073469 | 0 |
| 1000000 | 2500 | 1 | 78131 | 961283591 | 35808429 | 0 |
| 1000000 | 2500 | 2 | 466537 | 3052187515 | 679006920 | 0 |
| 10000000 | 2600 | 0 | 640965 | 2198934947 | 314431604 | 0 |
| 10000000 | 2600 | 1 | 664201 | 935524592 | 592541287 | 0 |
| 10000000 | 2600 | 2 | 664201 | 33451473726 | 666625083 | 0 |

The second run used the transposed method for $t=2$, matching 24 forced rows in its buckets. Both runs covered the domain up to one million, partitioned at different thresholds. The transposed search changes the meaning of queries and records in the row for $t=2$.

For a self-contained finite exclusion of smaller supports, we also ran the transposed program at $Y=10^7$, $F=2600$ with a reference set of size 59 and 60 respectively, always matching the target cardinality. The budget and reference weight are recalculated for each size. The program again checks the forced inclusion of 2 and the impossibility of three large insertions. At size 59 the query counts in the three cases are 2,585, 0 and 0. At size 60 they are 4,451,781, 150,909 and 0. Both runs gave zero survivors. Sizes below 59 are impossible by the reciprocal mass bound alone. Thus with maximum prime at most $10^7$ the required cardinality is **at least 62**. These checks need no external lower bound on the cardinality.

The small tests use cardinalities 3, 5, 7, 9 and deliberately relaxed mass bounds. The comparison program enumerates the supports directly and computes the cofactor sum. It checks that sum modulo four and at each retained odd reference prime. All three cases have positive test examples. The main calculations use 64-bit integer costs and 61-bit parity vectors. The index buckets use fewer than two billion records, which the program checks. No primality database, heuristic model or floating-point decision is used. This is AI-assisted work and no priority claim is made.
