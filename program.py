"""17-fraction unary direct reader. See CONTROL.md for the construction.
Adapted from benrg's https://codegolf.stackexchange.com/a/246682
CC BY-SA 4.0 https://creativecommons.org/licenses/by-sa/4.0/
"""
from math import prod

# 3/2 and 5/7 restore the two sides of the control factor.
control = (3, 2, 5, 7)
primes = dict(P=37, T=11, C=17, X=19, Y=29, B=23, D=13, R=31)
width = 13
reader = 12
# Inclusive mode bounds, relative jump, signed changes in prime exponents.
rules = [
    (2, 2, 4, 'R-1'),
    (2, 2, 0, 'X-1'),
    (2, 2, 0, 'C-1 T+1'),
    (4, 4, 0, 'Y-1 X+1'),
    (6, 6, 0, 'Y-1'),
    (6, 7, 0, 'R-1 D+2'),
    (6, 6, 0, 'D-2'),
    (11,11, 0, 'B-1 X+1 D-2 R+1'),
    (11,11,-4, 'B-1 X+1 Y+1'),
    (12,13, 0, 'T-2 C+1 P+1'),
    (12,13,-11,'T-1 C+1 D-1'),
    (12,12,-2, 'P-1 T+1 D+2'),
    (13,13, 0, 'X-1 B+1'),
    (10,13,-2, 'P-1 T+1'),
    (1,11,  2, ''),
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


if __name__ == '__main__':
    print(', '.join(fractions()))
