"""Small exact tests independent of the large numerical claim."""
from fractions import Fraction
from random import Random

from denominator_certificate import enclosure, farey_bracket


def main():
    rng = Random(68)
    tested = 0
    for _ in range(3000):
        scale = rng.randrange(2, 300)
        lower = rng.randrange(scale, 2 * scale - 1)
        upper = rng.randrange(lower + 1, 2 * scale + 1)
        a, b, c, d, _ = farey_bracket(lower, upper, scale)
        q_min = b + d
        # Brute-force every smaller denominator and exhibit the mediant.
        for q in range(1, q_min):
            p = lower * q // scale + 1
            assert p * scale >= upper * q
        assert Fraction(lower, scale) < Fraction(a+c, b+d) < Fraction(upper, scale)
        tested += 1
    for bits in range(1, 151):
        lower, upper, scale, n = enclosure(bits)
        factorial = 1
        partial = Fraction(0)
        for i in range(2, n):
            factorial *= i
            partial += Fraction(1, factorial - 1)
        factorial *= n
        assert Fraction(lower, scale) <= partial
        assert partial + Fraction(2, factorial-1) < Fraction(upper, scale)
    print(f'Passed {tested} exact Farey tests and 150 rational enclosure tests.')


if __name__ == '__main__':
    main()
