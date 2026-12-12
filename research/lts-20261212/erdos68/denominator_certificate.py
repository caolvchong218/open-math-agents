"""Exact finite denominator exclusion for sum_{n>=2} 1/(n!-1).

No floating point is used.  The result is a finite computational bound,
not an irrationality proof.  See README.md for the mathematical argument.
The enclosure method is the classical one also used in Will Cook (2026),
section 6; this implementation adds a directly checkable Farey-neighbor witness.
"""
import argparse
import hashlib
import json
import time
from pathlib import Path

try:
    from gmpy2 import mpz as Integer
except ImportError:
    Integer = int


def enclosure(bits):
    scale = Integer(1) << bits
    factorial, n, lower = Integer(1), 1, Integer(0)
    while True:
        n += 1
        factorial *= n
        if factorial - 1 > scale:
            break
        lower += scale // (factorial - 1)
    # n is the first omitted index, so there are n-2 included terms.
    # The omitted tail is strictly below 2/(n!-1).
    upper = lower + n - 2 + (2 * scale) // (factorial - 1) + 1
    return int(lower), int(upper), int(scale), n


def farey_bracket(lower, upper, scale):
    # Invariant: a/b <= lower/scale < upper/scale <= c/d, bc-ad=1.
    # The finite sum starts with 1, and its sum is below 2.
    a, b, c, d = 1, 1, 2, 1
    assert a * scale <= lower * b and upper * d <= c * scale
    # Maintain endpoint gaps rather than repeating large cross-products.
    # A=lower*b-a*scale, B=c*scale-lower*d,
    # C=upper*b-a*scale, E=c*scale-upper*d.
    A, B, C, E = lower - scale, 2 * scale - lower, upper - scale, 2 * scale - upper
    steps = 0
    while True:
        if B <= A:
            k = A // B
            assert k >= 1
            a, b = a + k * c, b + k * d
            A, C = A - k * B, C - k * E
        elif C <= E:
            k = E // C
            assert k >= 1
            c, d = c + k * a, d + k * b
            B, E = B - k * A, E - k * C
        else:
            break
        steps += 1
    assert b * c - a * d == 1
    assert a * scale <= lower * b and upper * d <= c * scale
    assert lower * (b + d) < (a + c) * scale < upper * (b + d)
    return a, b, c, d, steps


def check_certificate(cert, recompute=True):
    bits = cert['scale_bits']
    scale = 1 << bits
    values = [int(cert[k], 16) for k in ('lower_hex', 'upper_hex', 'a_hex', 'b_hex', 'c_hex', 'd_hex')]
    lower, upper, a, b, c, d = values
    assert b > 0 and d > 0
    assert b * c - a * d == 1
    assert a * scale <= lower * b
    assert upper * d <= c * scale
    assert lower * (b + d) < (a + c) * scale < upper * (b + d)
    assert b + d >= 1 << cert['denominator_lower_bound_bits']
    if recompute:
        expected = enclosure(bits)
        assert (lower, upper, scale, cert['first_omitted_index']) == expected
    return True


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--bits', type=int, default=220000)
    p.add_argument('--output', type=Path, default=Path(__file__).with_name('certificate.json'))
    p.add_argument('--check', type=Path)
    args = p.parse_args()
    started = time.monotonic()
    if args.check:
        check_certificate(json.loads(args.check.read_text()))
        print(json.dumps({'verified': True, 'seconds': round(time.monotonic()-started, 3)}))
        return
    lower, upper, scale, n = enclosure(args.bits)
    print(json.dumps({'phase': 'enclosure', 'bits': args.bits, 'first_omitted_index': n,
                      'width_units': upper-lower, 'seconds': round(time.monotonic()-started, 3)}), flush=True)
    a, b, c, d, steps = farey_bracket(lower, upper, scale)
    cert = {'problem': 'Erdos68.erdos_68', 'scale_bits': args.bits,
            'first_omitted_index': n, 'width_units': upper-lower,
            'denominator_lower_bound_bits': (b+d).bit_length()-1,
            'stern_brocot_steps': steps,
            **{name+'_hex': hex(value) for name, value in zip(('lower','upper','a','b','c','d'), (lower,upper,a,b,c,d))}}
    check_certificate(cert, recompute=False)
    args.output.write_text(json.dumps(cert, indent=2)+'\n', encoding='utf-8')
    print(json.dumps({'verified': True, 'denominator_at_least_power_of_2': cert['denominator_lower_bound_bits'],
                      'steps': steps, 'seconds': round(time.monotonic()-started, 3),
                      'certificate_sha256': hashlib.sha256(args.output.read_bytes()).hexdigest()}), flush=True)


if __name__ == '__main__':
    main()
