"""14-fraction interpreter with a common denominator.
Adapted from benrg's https://codegolf.stackexchange.com/a/246682
CC BY-SA 4.0 https://creativecommons.org/licenses/by-sa/4.0/
"""
from math import prod, lcm

control = (2, 3, 7, 5)
primes = dict(P=19, T=11, C=17, X=13, Y=29, B=23, D=37, R=31)
width = 8
start = 0
reader = 5
rules = [
    (0,2, 6,'R-1 D+1 T+1 P+1 C-1'),
    (0,0, 0,'X-1'),
    (0,0, 0,'C-1 T+2'),
    (1,1, 0,'Y-1 X+1'),
    (6,6, 0,'Y-1'),
    (4,4, 0,'B-1 X+1 D-1 R+1'),
    (4,4,-2,'B-1 X+1 Y+1'),
    # In mode 6, T=2: the separator beats the buffer transfer.
    (5,6, 0,'T-4 C+1 P+2'),
    (5,7,-5,'T-2 C+1'),
    (5,6, 0,'X-1 B+1'),
    (4,8,-1,'P-1 T+1'),
    (0,4, 1,''),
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
    if any(min(a,b)<=0 for a,b in program):
        raise ValueError('positive fractions only')
    d = lcm(*(b for a,b in program))
    f = 0
    for a,b in reversed(program):
        f = (2*f+1) << (a*(d//b))
    return f,d


if __name__ == '__main__':
    print(', '.join(fractions()))
