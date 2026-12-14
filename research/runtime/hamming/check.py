"""Compare four literal FRACTRAN listings; also check the new rule counts."""
from math import gcd
from pathlib import Path
import re


BASELINE = [(1, 45), (7, 6), (15, 7), (18, 5), (65, 2)]
FUSED = BASELINE[:-1] + [(273, 2)]
SIX = [(14, 15), (5, 7), (2, 5), (3, 4), (13, 2), (5, 3)]
NEW = [(234, 175), (1, 30), (250, 39), (105, 2), (26, 7)]


def execute(program, n):
    z = 2**n
    for t in range(6*n + 1):
        for a, d in program:
            quotient, remainder = divmod(z*a, d)
            if not remainder:
                z = quotient
                break
        else:
            return z, t
    raise TimeoutError((program, n))


def exponents(n):
    # Hand-transcribed deltas for NEW in prime order 2, 3, 5, 7, 13.
    x, a, b, q, h = n, 0, 0, 0, 0
    counts = [0]*5
    for _ in range(6*n + 1):
        if q and b >= 2:
            x, a, b, q, h = x+1, a+2, b-2, q-1, h+1
            counts[0] += 1
        elif x and a and b:
            x, a, b = x-1, a-1, b-1
            counts[1] += 1
        elif h and a:
            x, a, b, h = x+1, a-1, b+3, h-1
            counts[2] += 1
        elif x:
            x, a, b, q = x-1, a+1, b+1, q+1
            counts[3] += 1
        elif q:
            x, q, h = x+1, q-1, h+1
            counts[4] += 1
        else:
            return (x, a, b, q, h), counts
    raise TimeoutError(n)


def main():
    proof = Path(__file__).with_name('Proof.v').read_text()
    listing = proof.split('Definition hamming : program :=')[1].split('%positive.')[0]
    assert re.sub(r'\s+', '', listing) == '[' + ';'.join(f'({a},{d})' for a,d in NEW) + ']'
    assert all(gcd(a, d) == 1 for a, d in NEW)
    examples = {0, 1, 2, 3, 13, 1023, 1024, 1025, 4095, 4096, 4097, 12345}
    cases = set(range(257)) | examples
    cases.update(2**k + delta for k in range(8, 13) for delta in (-1, 0, 1))
    print('n  H  baseline  fused  new  six')
    for n in sorted(cases):
        h = n.bit_count()
        costs = []
        for program, expected in [(BASELINE, 6*n-h), (FUSED, 6*n-3*h),
                                  (NEW, 5*n-2*h), (SIX, 3*n-2*h)]:
            result, steps = execute(program, n)
            assert (result, steps) == (13**h, expected), (n, program, result, steps)
            costs.append(steps)
        assert exponents(n) == ((0, 0, 0, 0, h), [n-h, 2*n-h, n-h, n, h]), n
        if n in examples:
            print(n, h, *costs)
    print(f'{len(cases)} inputs passed')


if __name__ == '__main__':
    main()
