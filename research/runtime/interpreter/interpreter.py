"""Compile the biased reader for the published tape and integer seed.

Adapted from program.py and benrg's https://codegolf.stackexchange.com/a/246682
CC BY-SA 4.0 https://creativecommons.org/licenses/by-sa/4.0/
"""
from math import prod

PRIME = dict(A=2, K=3, H=5, L=7, T=11, Z=13, C=17, P=19, u=23,
             Y=29, v=31, D=37, X=41, R=43, B=47)

# Jumps change (A,H,Z,L,T,K) in these ratios; in particular t = T - H.
JUMP = dict(A=2, H=1, Z=1, L=-1, T=1, K=1)
U = dict(A=2, H=3, L=-1, T=1, K=2, u=-1)
V = dict(A=-1, H=-8, L=3, K=-2, v=-1)

# Allowed modes, jump, U and V counts, data delta (T here denotes t).
ROWS = [
    (0, 2,  6, 0, 0, dict(C=-1, P=1, R=-1, D=1)),
    (0, 0,  0, 1, 3, dict(X=-1)),
    (0, 0,  0, 1, 3, dict(C=-1, T=2)),
    (1, 1,  0, 2, 3, dict(Y=-1, X=1)),
    (6, 6,  0, 7, 3, dict(Y=-1)),
    (4, 4,  0, 5, 3, dict(B=-1, X=1, D=-1, R=1)),
    (4, 4, -2, 3, 3, dict(B=-1, X=1, Y=1)),
    (5, 5,  0, 6, 3, dict(T=-4, C=1, P=1)),
    (5, 7, -5, 0, 2, dict(T=-2, C=1)),
    (5, 5,  0, 6, 3, dict(X=-1, B=1)),
    (4, 8, -1, 1, 0, dict(P=-1, T=2)),
    (0, 4,  1, 0, 1, {}),
]


def compile_rows():
    yield U
    yield V
    for _, _, jump, u, v, data in ROWS:
        # The redundant register K = T + 4P - 1 guards the empty reader.
        data = dict(data, K=data.get('T', 0) + 4 * data.get('P', 0))
        yield {p: data.get(p, 0) + jump * JUMP.get(p, 0)
               - u * U.get(p, 0) - v * V.get(p, 0) for p in PRIME}


def listing():
    for row in compile_rows():
        yield tuple(prod(PRIME[p] ** (sign * n) for p, n in row.items() if sign * n > 0)
                    for sign in (1, -1))


if __name__ == '__main__':
    print(', '.join(f'{a}/{b}' for a, b in listing()))
