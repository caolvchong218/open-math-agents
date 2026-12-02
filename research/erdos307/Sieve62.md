# A conditional 63-prime lower bound for Erdős 307

If the largest allowed prime is 5000, every solution of [Erdős 307](https://www.erdosproblems.com/307) needs at least 63 distinct primes. The new calculation here excludes supports of size exactly 62. See [the separate cardinality-61 calculation](Sieve61.md) for smaller sizes, and [the unrestricted-cardinality search](Sieve.md) for a largest-prime lower bound applying at every size. This is a finite computer-assisted result. There is no unconditional exclusion of sizes 61 or 62.

## Indexing a larger reference set

Use the mass and local tests from the other two notes. Put $w(p)=\lceil10^{10}/p\rceil$. The union of the two prime sets must have total weight at least $T=2\cdot10^{10}$. Write $n=62$. If a prime $p$ among the initial $n$ is absent, even the best possible $n$-element set of remaining primes has weight at most the sum over the initial $n+1$ primes minus $w(p)$. If that falls short of $T$, then $p$ is forced.

This time use the first $m$ primes as the reference set $R$, with $m=65$ or $68$. This permits a smaller list of insertions. Let $b$ be the weight of the last reference prime and set

$$
E=\sum_{p\in R}w(p)-(m-n)b-T.
$$

As before, assign omission of $p\in R$ the cost $w(p)-b$ and insertion of $q\notin R$ the cost $b-w(q)$. Any support with $h$ insertions has $h+m-n$ omissions. Its weight is $T+E$ minus the sum of both types of cost. A candidate therefore has total cost at most $E$.

Use a 64-bit vector of tests. The first bit represents the test modulo 4, which applies since 2 is forced. Subsequent bits through bit 63 represent the Legendre equations at the odd primes among the first 64 primes, whenever selected. No equation at reference primes beyond the 64th or any newly inserted prime is required in this calculation.

For each $h$ enumerate all lists of $h+m-n$ omissions whose cost, plus the cheapest possible cost of $h$ insertions, does not exceed $E$. Each record stores the cost, the binary sum of the parity vectors of the omitted primes, and a mask of the rows to disregard. Index by the first $k$ bits, which correspond to forced primes. Order each bucket by increasing cost. Now enumerate lists of $h$ insertions, allowing the entire budget minus the cheapest cost of $h+m-n$ omissions. Look up the binary sum of the insertion and reference vectors. Within the corresponding bucket, process all omission records affordable with the remaining budget. The test compares every retained coordinate. The cheapest cost in each bucket suffices to skip lookups where no record is affordable.

All costs are nonnegative. Once the combined minimum cost exceeds $E$, increasing $h$ cannot help. Since 2 is forced, $h<n$. These facts justify stopping the enumeration. Other list pruning uses only monotonicity of costs, as in [the cardinality-61 search](Sieve61.md).

## Reproduction

```sh
g++ -std=c++17 -O3 -march=native -Wall -o Sieve62 Sieve62.cpp
python Sieve62Test.py ./Sieve62
./Sieve62 2000
./Sieve62 5000 62 68 20000000000 17
```

The run at cutoff 2000 used $m=65$, $k=18$, $E=129383984$. It stopped after completing $h=12$. There were 34,874,593 omission records, 145,480,837,245 insertion queries and 1,166,210,384 affordable records matching a query key. **Zero supports** passed the remaining tests.

The run at cutoff 5000 used $m=68$, $k=17$, $E=138619898$. It stopped after completing $h=11$. There were 218,477,498 omission records, 287,275,420,981 insertion queries and 5,801,551,230 affordable records matching a query key. **Zero supports** passed the remaining tests. The range up to 2000 is thus covered with two different decompositions.

The Python tests directly form the cofactor sums for small cardinalities, including tests with 64 and 65 reference primes in which hundreds of sets pass. They check agreement with the search at three relaxed weight thresholds and three choices of hash length. All decisions use integer arithmetic. The complete run has not been independently replicated or formally certified. This is AI-assisted work without a claim of priority.
