"""Independently verify a stored witness using a finer enclosure.

This verifier does not import the producer. It uses 32 more precision bits,
ten more summands, and separately coded floor/ceiling error bounds.
gmpy2 is optional and changes only speed; all quantities remain exact integers.
"""
import hashlib
import json
import sys
import time
from pathlib import Path

try:
    from gmpy2 import mpz as Integer
except ImportError:
    Integer = int


def main():
    started = time.monotonic()
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name('certificate.json')
    raw = path.read_bytes()
    cert = json.loads(raw)
    bits = cert['scale_bits']
    factor = Integer(1) << 32
    scale = Integer(1) << bits
    fine_scale = scale * factor
    lower, upper, a, b, c, d = [Integer(cert[k], 16) if Integer is not int else int(cert[k], 16)
                               for k in ('lower_hex', 'upper_hex', 'a_hex', 'b_hex', 'c_hex', 'd_hex')]
    omitted = cert['first_omitted_index'] + 10
    factorial = Integer(1)
    fine_lower = Integer(0)
    for n in range(2, omitted):
        factorial *= n
        quotient, remainder = divmod(fine_scale, factorial - 1)
        assert 0 <= remainder < factorial - 1
        fine_lower += quotient
    factorial *= omitted
    tail_numerator = 2 * fine_scale
    tail_denominator = factorial - 1
    tail_ceiling = (tail_numerator + tail_denominator - 1) // tail_denominator
    fine_upper = fine_lower + omitted - 2 + tail_ceiling + 1
    assert lower * factor < fine_lower < fine_upper < upper * factor
    assert b > 0 and d > 0
    assert b * c - a * d == 1
    assert a * scale <= lower * b
    assert upper * d <= c * scale
    assert lower * (b+d) < (a+c) * scale < upper * (b+d)
    exponent = cert['denominator_lower_bound_bits']
    assert b+d >= Integer(1) << exponent
    decimal_exponent = 33110
    assert Integer(1) << exponent > Integer(10) ** decimal_exponent
    print(json.dumps({'independently_verified': True, 'fine_precision_bits': bits+32,
                      'first_omitted_index': omitted, 'denominator_at_least_power_of_2': exponent,
                      'denominator_strictly_exceeds_power_of_10': decimal_exponent,
                      'certificate_sha256': hashlib.sha256(raw).hexdigest(),
                      'seconds': round(time.monotonic()-started, 3)}))


if __name__ == '__main__':
    main()
