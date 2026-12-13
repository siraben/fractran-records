"""Unary-field alternative, adapted from ../program.py (CC BY-SA 4.0)."""
from math import prod

primes = dict(P=31, T=13, C=11, X=17, Y=37, B=29, D=41, R=23)
width = 13
reader = 12
# Inclusive mode bounds, jump, prime-exponent changes, in priority order.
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
    (12,12,-2, ''),  # distinguished loop; omit for ordinary halting
]


def encode(program):
    """Fields have n zeros, not the binary digits of n."""
    digits = ''.join('1' + '0'*a + '1' + '0'*d for a,d in reversed(program))
    return int(digits or '0', 2)


def compile_rules():
    yield {2:1, 3:-1}
    yield {5:1, 7:-1}
    for lo, hi, jump, ops in rules:
        assert 0 <= lo <= hi <= width and 0 <= lo+jump <= hi+jump <= width
        delta = {2:-lo, 5:hi-width, 3:lo+jump, 7:width-hi-jump}
        for op in ops.split():
            delta[primes[op[0]]] = int(op[1:])
        yield {p:v for p,v in delta.items() if v}


code = list(compile_rules())


def fractions():
    for row in code:
        yield tuple(prod(p**(s*v) for p,v in row.items() if s*v>0) for s in (1,-1))


if __name__ == '__main__':
    print(', '.join(f'{a}/{b}' for a,b in fractions()))
