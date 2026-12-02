"""Exact integer sign intervals for dense polynomials, lowest coefficient first."""

from math import comb


def _sign(coefficients, x):
    value = 0
    for coefficient in reversed(coefficients):
        value = value * x + coefficient
    return (value > 0) - (value < 0)


def _difference(coefficients):
    """Coefficients of F(x + 1) - F(x)."""
    return [
        sum(comb(j, i) * coefficients[j] for j in range(i + 1, len(coefficients)))
        for i in range(len(coefficients) - 1)
    ]


def _monotone_pieces(coefficients, lo, hi):
    """Split an inclusive integer interval on which F is strictly monotone or constant."""
    first = _sign(coefficients, lo)
    last = _sign(coefficients, hi)
    if first == last:
        yield lo, hi, first
        return

    # Locate the first index where the sign differs from its starting value.
    left, right = lo, hi
    while right - left > 1:
        mid = (left + right) // 2
        if _sign(coefficients, mid) == first:
            left = mid
        else:
            right = mid
    yield lo, left, first
    if _sign(coefficients, right) != last:
        # Strict monotonicity permits only one zero between opposite signs.
        yield right, right, 0
        right += 1
    yield right, hi, last


def sign_intervals(coefficients, a, b):
    """Return maximal (lo, hi, sign) triples covering every integer in [a, b].

    Supply integer coefficients in ascending order. Empty coefficients denote
    the zero polynomial. Both endpoints are inclusive. Signs are -1, 0 or 1.
    """
    if b < a:
        return []
    row = list(coefficients)
    while row and row[-1] == 0:
        row.pop()

    # The j-th forward difference is needed only on [a, b-j].
    rows = []
    end = b
    while len(row) > 1 and a < end:
        rows.append(row)
        row = _difference(row)
        end -= 1
    intervals = [(a, end, _sign(row, a))]
    for row in reversed(rows):
        merged = []
        for lo, hi, _ in intervals:
            # [lo, hi+1] shares its first point with the preceding piece.
            start = lo + 1 if merged else lo
            for x, y, sign in _monotone_pieces(row, start, hi + 1):
                if merged and merged[-1][2] == sign:
                    merged[-1] = (merged[-1][0], y, sign)
                else:
                    merged.append((x, y, sign))
        intervals = merged
    return intervals
