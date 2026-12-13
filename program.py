"""16-fraction unary self-interpreter. See CONTROL.md for the construction.
Adapted from benrg's https://codegolf.stackexchange.com/a/246682
CC BY-SA 4.0 https://creativecommons.org/licenses/by-sa/4.0/
"""
from math import prod

# 2/3 and 7/5 restore the two sides of the control factor.
control = (2, 3, 7, 5)
primes = dict(P=37, T=19, C=17, X=13, Y=31, B=23, D=11, R=29)
width = 14
start = 1
reader = 9
# Inclusive mode bounds, relative jump, signed changes in prime exponents.
rules = [
    (1, 3, 11, 'R-1 D+3 T+1 P+1 C-1'),
    (1, 1,  0, 'X-1'),
    (1, 1,  0, 'C-1 T+2'),
    (3, 3,  0, 'Y-1 X+1'),
    (12,12, 0, 'Y-1'),
    (3, 3,  0, 'D-2'),
    (8, 8,  0, 'B-1 X+1 D-2 R+1'),
    (8, 8, -6, 'B-1 X+1 Y+1'),
    (9,10,  0, 'T-4 C+1 P+2'),
    (9,12, -9, 'T-2 C+1 D-1'),
    (9, 9, -2, 'P-1 T+1 D+2'),
    (10,10, 0, 'X-1 B+1'),
    (7,14, -2, 'P-1 T+1'),
    (0, 8,  2, ''),
]


def compile_rules():
    m, u, complement, v = control
    yield {m:1, u:-1}
    yield {complement:1, v:-1}
    for lo, hi, jump, ops in rules:
        assert 0 <= lo <= hi <= width and 0 <= lo+jump <= hi+jump <= width
        delta = {m:-lo, complement:hi-width, u:lo+jump, v:width-hi-jump}
        for op in ops.split():
            p = primes[op[0]]
            assert p not in delta
            delta[p] = int(op[1:])
        yield {p:v for p,v in delta.items() if v}


code = list(compile_rules())


def fractions(rows=code):
    for row in rows:
        yield '/'.join(str(prod(p**(s*v) for p,v in row.items() if s*v>0)) for s in (1,-1))


def encode(program):
    """Append 1 and k zeroes for each positive field k, high end first."""
    f = 0
    for a,d in reversed(program):
        if min(a,d) <= 0:
            raise ValueError('positive fractions only')
        for k in (a,d):
            f = (2*f+1) << k
    return f


def pack_control():
    """Use the exponent of 3 for both pending control updates. Same seed."""
    yield {2:1, 3:-14}
    yield {7:1, 3:-1}
    for row in code[2:]:
        out = row.copy()
        q, r = out.pop(3,0), out.pop(5,0)
        assert q >= 0 and 0 <= r < 14
        if q or r:
            out[3] = 14*q + r
        yield out


if __name__ == '__main__':
    from argparse import ArgumentParser
    cli = ArgumentParser(description=__doc__)
    cli.add_argument('--pack-control', action='store_true',
                     help='use three control primes instead of four, with larger fractions')
    print(', '.join(fractions(pack_control() if cli.parse_args().pack_control else code)))
