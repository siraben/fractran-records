"""Unary-field variant, with ordinary FRACTRAN halting, not a loop signal.
Run python3 unary.py to print the listing. See UNARY.md for the encoding.
"""
from accelerator import dispatch, run
from verify import compile_rules, fractions

primes = dict(P=31, T=13, C=11, Y=37, A=19, B=29, D=41, R=23)
width = 17
reader = 11
rules = [
    (1, 4, 13, 'R-1 T+1 P+1 C-1 A-1 D+3'),
    (0, 1,  0, 'B-1'),
    (14,14, 0, 'Y-1'),
    (9, 9,  0, 'B-1 A+2 D+2'),
    (10,10, 0, 'B-1 A+2 D-2 R+1'),
    (10,10,-6, 'B-1 A+2 Y+1'),
    (11,12, 0, 'A-2 B+1'),
    (11,12, 0, 'T-4 C+1 P+2'),
    (11,15,-11,'T-2 C+1 D-1 A+1'),
    (0, 0,  0, 'Y-1 A+2'),
    (1, 1,  0, 'C-1 T+2'),
    (3, 3,  0, 'D-2'),
    (3, 3,  0, 'B-1 Y+1'),
    (9,17, -2, 'P-1 T+1'),
    (0, 10, 2, ''),
]
code = list(compile_rules(rules, primes, width))
table = dispatch(code, width, primes.values())


def encode(program):
    """Binary tape: a field of length k is 1 followed by k zeroes."""
    f = 0
    for a,d in reversed(program):
        if min(a,d) <= 0:
            raise ValueError('positive fractions only')
        for k in (a,d):
            f = (2*f+1) << k
    return f


def simulate(program, n, limit=100000):
    if n <= 0:
        raise ValueError('positive guest input required')
    initial = dict(C=encode(program), T=1, Y=n, A=2)
    return run(table, 1, [initial.get(k,0) for k in primes], limit)


if __name__ == '__main__':
    print(', '.join(fractions(code)))
    print('Unary variant:',len(code),'fractions')
