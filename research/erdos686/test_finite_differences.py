"""Reproduce the finite-difference checks with Python's standard library."""

from itertools import groupby, product
from random import Random
import unittest

from finite_differences import sign_intervals


def exhaustive(coefficients, a, b):
    def sign(x):
        value = sum(c * x**j for j, c in enumerate(coefficients))
        return (value > 0) - (value < 0)

    intervals = []
    for s, group in groupby(range(a, b + 1), key=sign):
        points = list(group)
        intervals.append((points[0], points[-1], s))
    return intervals


def from_roots(roots):
    coefficients = [1]
    for root in roots:
        coefficients = [
            y - root * x
            for x, y in zip(coefficients + [0], [0] + coefficients)
        ]
    return coefficients


class SignTests(unittest.TestCase):
    def test_small_exhaustive(self):
        for coefficients in product(range(-2, 3), repeat=5):
            self.assertEqual(sign_intervals(coefficients, -9, 9),
                             exhaustive(coefficients, -9, 9))

    def test_random(self):
        rng = Random(686)
        for _ in range(3000):
            coefficients = [rng.randint(-20, 20) for _ in range(rng.randrange(22))]
            a = rng.randint(-50, 50)
            b = a + rng.randint(-3, 60)
            self.assertEqual(sign_intervals(coefficients, a, b),
                             exhaustive(coefficients, a, b))

    def test_zero_and_endpoint_cases(self):
        self.assertEqual(sign_intervals([], -5, 5), [(-5, 5, 0)])
        self.assertEqual(sign_intervals([3, 5], 2, 1), [])
        self.assertEqual(sign_intervals([-6, 3], 2, 2), [(2, 2, 0)])
        self.assertEqual(sign_intervals(from_roots(range(-9, 10)), -9, 9),
                         [(-9, 9, 0)])

    def test_large_roots(self):
        x, h = 2**1024 + 686, 2**2048
        # Two adjacent roots, a double root and a simple root.
        f = from_roots([-x, 0, 0, x, x + 1])
        self.assertEqual(sign_intervals(f, -h, h), [
            (-h, -x - 1, -1), (-x, -x, 0), (-x + 1, -1, 1),
            (0, 0, 0), (1, x - 1, 1), (x, x + 1, 0), (x + 2, h, 1)
        ])
        # A rational root between two integers contributes no zero interval.
        self.assertEqual(sign_intervals([2 * x + 1, -2], -h, h),
                         [(-h, x, 1), (x + 1, h, -1)])


if __name__ == "__main__":
    unittest.main()
