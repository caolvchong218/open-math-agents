# A uniform interval bound for the classical Ulam sequence

Let $U=U(1,2)$. For every interval $I$ of $M$ consecutive integers,
$$
29|U\cap I|-7M\le164.
$$
The additive constant is sharp for this slope, as $[1,18]$ contains ten terms. For intervals above 5004 the same proof gives the constant 123. In particular the upper Banach density, defined here by $\limsup_{M\to\infty}\sup_{|I|=M}|U\cap I|/M$ over such intervals, is at most $7/29<0.242$. This does not require periodicity. It does not decide whether even the ordinary upper density is zero, as asked in [Erdős 342(iii)](https://www.erdosproblems.com/342).

This computer-assisted bound uses a finite search verified by two implementations. For context, [*The Unreasonable Rigidity of Ulam Sets*, Theorem 4.2](https://arxiv.org/pdf/1711.00145#page=16) gives a general local restriction on $U(1,n)$ implying the bound $1/2$ at $n=2$. We do not claim the best known bound, priority or independent peer review.

## Local restriction

Compute $P=U\cap[1,2500]$. If $y>5000$ is in $U$, there is at most one $d\in P$ with $y-d\in U$. Indeed $d<y-d<y$, and distinct such $d$ give distinct representations. Thus the indicator word on any interval above 5000 obeys the following rule. At each one, among preceding ones in the word, at most one has distance in $P$. The rule remains valid on every subword. We call these words legal.

Give each one score $22$ and each zero score $-7$. We claim that every legal word has total score at most 123. If a word has positive score, discard its prefix ending at the **last minimum** of its cumulative score, considering also the initial zero score. The surviving subword has score at least the original and every nonempty prefix of it has strictly positive score. It therefore suffices to enumerate legal words with this latter property.

## Finite certificate

Start with the empty word, score zero. Append zero only if the score exceeds 7. Append one only if the local rule holds. These two operations generate exactly the desired words, each once. Reject the computation if it encounters length above 2895 or score above 123. The visit count including the empty word is 169,516,251, the longest length is 2895 and the maximum score is 123. Reaching either limit does **not** silently stop a branch. An extension exceeding a limit would invalidate the certificate.

For the initial segment through 5004 compute $S(j)=29|U\cap[1,j]|-7j$ including $S(0)=0$. Direct computation gives
$$
\max_{0\le i\le j\le5004}(S(j)-S(i))=164,\qquad
S(5004)=\min_{0\le i\le5004}S(i).
$$
An interval crossing the cut thus has a nonpositive initial contribution and a tail contribution at most 123. Intervals including nonpositive integers only lose score there. This proves the uniform bound.

## Reproducing the search

Both programs use integer arithmetic throughout and generate the Ulam prefix themselves. After the initial two terms, the membership test takes the next integer in increasing order and accepts exactly one representation as the sum of two distinct smaller terms. This scans precisely the possibilities in the defining greedy construction. No external sequence file is needed.

```sh
g++ -O3 -std=c++17 -Wall -o DensityCheck DensityCheck.cpp
./DensityCheck
python DensityCheck.py
```

The first implementation computes the prefix using a direct sum over smaller candidate summands, then tests legal words letter by letter. The second accumulates pair counts when a new term is found, visits only words ending in one, and tries all possible numbers of zeros before the next one. It encodes prefix distances and the word by integer bit masks. Words ending in zeros are included in its totals. The expected output from each is

```text
169516251 2895 123 164
```

Both implementations were run and agreed. The two programs were written during the same AI-assisted research effort. The exhaustive search has no Lean certificate.
