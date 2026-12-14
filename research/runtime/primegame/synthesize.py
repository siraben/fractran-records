"""Reconstruct the fast branch, not an exhaustive search. See README.md."""

from itertools import permutations, product
from math import prod

from check import FAST, PRIMES, ROWS


# Fix the selected control walk, and drain one A without changing B on 1,2,3.
JUMPS = ((0, -2), (1, -1), (-1, 1), (-1, 3), (0, 2))


def columns(pair, reload, prep):
    # Solve for a column of changes on rows 1..5 from the sums on 51, 23, 412.
    for a, b in product(range(-4, 5), repeat=2):
        col = (a, b, reload-b, prep-a-b, pair-a)
        if max(map(abs, col)) <= 4:
            yield col


def cores():
    A, = (c for c in columns(1, -2, 0) if c[:3] == (-1, -1, -1))
    B, = (c for c in columns(1, 0, -1) if c[:3] == (0, 0, 0))
    # Only row 5 is enabled at the control origin; it should consume D alone.
    for F in columns(-1, 2, 0):
        for D in columns(-3, 0, 3):
            if F[4] >= 0 and -3 <= D[4] < 0:
                yield tuple(row + jump for row, jump in zip(zip(A, B, F, D), JUMPS))


def offsets(core, limit):
    # Each of A+F and 3B+D is unchanged on the three independent cycles.
    # Resolve (x,y) as x times jump 2 plus (x+y)/2 times jump 5.
    for x in range(limit+1):
        for y in range(x % 2, limit-x+1, 2):
            a, b, f, d = (x*u + (x+y)//2*v for u, v in zip(core[1][:4], core[4][:4]))
            yield x, y, a+f, 3*b+d


def run(core, row, cases):
    """Total literal steps to specified endpoints, or None if a sample fails."""
    cost = 0
    for start, target in cases:
        a, b, f, d, x, y = (u+v for u, v in zip(start, row))
        if min(a, b, f, d, x, y) < 0:
            return None
        for t in range(1, 20*target[1]+1):
            if x == y == d == 0:
                if (a,b,f,d,x,y) != target:
                    return None
                cost += t
                break
            for i, j, k, l, u, v in core:
                if x+u >= 0 and y+v >= 0 and a+i >= 0 and b+j >= 0 and f+k >= 0 and d+l >= 0:
                    a, b, f, d, x, y = a+i, b+j, f+k, d+l, x+u, y+v
                    break
            else:
                return None
        else:
            return None
    return cost


def restarts(core):
    # The last row adds 1 to both effective divisor and candidate.
    cases = [(((n-1) % 2,n-1,0,0,0,0), (2 if n % 2 == 0 else 0,n,n % 2,0,0,0))
             for n in range(2, 14)]
    for x, y, divisor, candidate in offsets(core, 6):
        for a in range(2+divisor):
            for b in range(-1, 3):
                row = a, b, 1+divisor-a, 3+candidate-3*b, x, y
                cost = run(core, row, cases)
                if cost:
                    yield cost, row


def advances(core):
    # A failed trial consumes one F and adds 2 to the effective divisor.
    cases = []
    for n in range(3, 20, 2):
        for d in range(3, n+1, 2):
            r = n % (d-2)
            if d == 3 or r:
                a = 1 + (n-1) % d
                cases.append(((r,n,d-2-r,0,0,0), (a,n,d-a,0,0,0)))
    for x, y, divisor, candidate in offsets(core, 4):
        for b in range(-3, 3):
            row = 3+divisor, b, -1, candidate-3*b, x, y
            cost = run(core, row, cases)
            if cost:
                yield cost, row


def programs():
    for core in cores():
        fresh = list(restarts(core))
        if fresh:
            for c, advance in advances(core):
                for t, last in fresh:
                    rows = core + (advance, (-2,0,0,0,0,0), last)
                    yield (c, t), rows


def assignments(rows):
    for ab in ((2, 5), (5, 2)):
        for rest in permutations((3, 7, 11, 13)):
            primes = ab + rest
            sides = [prod(p**(sign*e) for p,e in zip(primes, row) if sign*e > 0)
                     for row in rows for sign in (1, -1)]
            yield max(sides), primes, tuple(zip(sides[::2], sides[1::2])), rows


if __name__ == '__main__':
    results = list(programs())
    score = min(cost for cost, _ in results)
    best = [rows for cost, rows in results if cost == score]
    print(sum(1 for _ in cores()), 'cores;', len(results), 'bounded survivors;',
          len(best), 'with best sampled (advance, restart) cost', score)
    limit, primes, program, rows = min(a for rows in best for a in assignments(rows))
    print('Smallest maximum side among these:', limit, 'with primes', primes)
    print(' '.join(f'{a}/{b}' for a,b in program))
    assert (primes, program, rows) == (PRIMES, FAST, ROWS)
