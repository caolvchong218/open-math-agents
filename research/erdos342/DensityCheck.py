"""Positive-prefix certificate for U(1,2). Python 3.10+, no packages."""
import sys
sys.setrecursionlimit(3500)
if not __debug__:
    raise RuntimeError("enable assertions")

# Incrementally count sorted pairs with distinct entries.
terms = []
counts = [0]*5005
score = minimum = early_max = 0
for y in range(1,5005):
    chosen = y in (1,2) or counts[y] == 1
    if chosen:
        for a in terms:
            if a+y >= len(counts):
                break
            counts[a+y] += 1
        terms.append(y)
    score += 29*chosen - 7
    minimum = min(minimum,score)
    early_max = max(early_max,score-minimum)
assert score == minimum and early_max == 164
assert sum(d<=18 for d in terms)==10

# Record only words ending in one. Each invocation also accounts for
# all possible terminal zero strings and checks whether to append one.
mask = sum(1<<(d-1) for d in terms if d<=2500)
nodes = 1  # empty word
longest = best = 0
def check(word, length, excess):
    global nodes, longest, best
    zmax = (excess-1)//7
    assert length+zmax<=2895 and 0<excess<=123
    longest=max(longest,length+zmax)
    best=max(best,excess)
    nodes+=zmax+1
    for z in range(zmax+1):
        if (word & mask).bit_count()<=1:
            check(2*word+1,length+z+1,excess+22-7*z)
        word <<= 1

check(1,1,22)
print(nodes,longest,best,early_max)
assert (nodes,longest,best)==(169516251,2895,123)
