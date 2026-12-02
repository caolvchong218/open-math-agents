"""Check periodic witnesses for the local relaxation of the Ulam problem."""
from math import gcd

N = 3606
U, counts = [], [0] * (N + 1)
for n in range(1, N + 1):
    if n <= 2 or counts[n] == 1:
        for d in U:
            if d + n > N:
                break
            counts[d + n] += 1
        U.append(n)

for K, a, m, count in [(2500, 97, 237, 57), (3606, 1367, 3340, 803)]:
    s = 22 * a % m
    width = 135 * a % m
    S = {i for i in range(m) if i * a % m < width
         and not s <= i * a % m < 4 * s}
    maximum = max(sum((i - d) % m in S for d in U if d <= K) for i in S)
    print(K, a, m, s, width, len(S), maximum)
    if gcd(a, m) != 1 or len(S) != count or maximum != 1:
        raise ValueError("certificate failed")

