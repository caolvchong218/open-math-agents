"""Exact rational checks for the 2026-12-12 audit of Dyadic.tex.

Finite checks support, but do not replace, the proof in Audit.tex.
Run: python audit.py
"""
from fractions import Fraction as Q
from functools import cache
from itertools import combinations
import json


def g(x):
    return x / (1 + x)


@cache
def proposed(d):
    if d == 1:
        return Q(1)
    m = 1 << (d.bit_length() - 1)
    a = m // 2 if 2 * d <= 3 * m else m
    return g(proposed(a) + proposed(d - a))


def check_recurrence(n=512):
    values = [Q(0), Q(1)]
    for d in range(2, n + 1):
        value = min(g(values[a] + values[d - a]) for a in range(1, d // 2 + 1))
        assert value == proposed(d), (d, value, proposed(d))
        values.append(value)
    return {"dimensions_checked": n, "beta_6": str(values[6]), "all_match": True}


def check_balanced_pairings(inputs):
    """Enumerate all equal-sized recursive partitions, without a greedy assumption."""
    inputs = tuple(map(Q, inputs))

    @cache
    def optimum(indices):
        if len(indices) == 1:
            return inputs[indices[0]]
        half = len(indices) // 2
        first = indices[0]
        candidates = []
        for rest in combinations(indices[1:], half - 1):
            a = (first,) + rest
            aset = set(a)
            b = tuple(i for i in indices if i not in aset)
            candidates.append(g(optimum(a) + optimum(b)))
        return min(candidates)

    greedy = sorted(inputs)
    while len(greedy) > 1:
        greedy = [g(greedy[i] + greedy[i + 1]) for i in range(0, len(greedy), 2)]
    best = optimum(tuple(range(len(inputs))))
    assert best == greedy[0]
    return {"inputs": list(map(str, inputs)), "minimum": str(best)}


def check_expansion(max_h=12):
    rows = []
    for h in range(1, max_h + 1):
        m = 1 << h
        u = Q(m, 2 * m - 1)
        v = Q(2 * m, 4 * m - 1)
        max_abs_residual = Q(0)
        max_scaled_error = Q(0)
        worst_k = 0
        for k in range(m):
            t = Q(k, m)
            error = proposed(m + k) - ((1 - t) * u + t * v)
            orbit_sum = sum((Q((k * (1 << ell)) % m, m) *
                             (1 - Q((k * (1 << ell)) % m, m))
                             for ell in range(h)), Q(0))
            residual = m * m * error - orbit_sum / 32
            assert error >= 0
            finite_budget = Q(1, 12) - Q(h + 2, 24 * m)
            assert abs(residual) <= finite_budget, (h, k, residual, finite_budget)
            if abs(residual) > max_abs_residual:
                max_abs_residual = abs(residual)
                worst_k = k
            max_scaled_error = max(max_scaled_error, m * m * error)
        rows.append({"h": h, "m": m, "checked_dimensions": m,
                     "max_abs_residual": str(max_abs_residual),
                     "max_abs_residual_decimal": float(max_abs_residual),
                     "worst_k": worst_k,
                     "proved_finite_remainder_bound": str(finite_budget),
                     "max_scaled_error": str(max_scaled_error),
                     "max_scaled_error_decimal": float(max_scaled_error),
                     "leading_maximum": str(Q(h, 144))})
    return rows


if __name__ == "__main__":
    result = {
        "recurrence": check_recurrence(),
        "pairing_examples": [check_balanced_pairings(xs) for xs in
                             [(1, 2, 3, 4, 5, 6, 7, 8),
                              (1, 1, 2, 2, 3, 3, 4, 4),
                              (Q(2, 3), Q(2, 3), Q(2, 3), 1, 1, 1, 1, 1)]],
        "expansion": check_expansion(),
        "status": "All exact rational checks passed. The general theorem is proved separately."
    }
    print(json.dumps(result, indent=2))
