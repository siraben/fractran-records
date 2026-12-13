"""Reconstruct the eight rows from one promising two-counter control walk."""

from itertools import permutations, product
from math import prod


JUMPS = ((-3, 3), (2, -2), (-2, 1), (-1, -1), (1, 1))


def cycle(x, y):
    start = x, y
    word = []
    for _ in range(20):
        for i, (dx, dy) in enumerate(JUMPS):
            if x+dx >= 0 and y+dy >= 0:
                x, y = x+dx, y+dy
                word.append(i)
                break
        if (x, y) == start:
            return word
    raise ValueError('no short return')


def cores():
    loops = cycle(0, 0), cycle(0, 4), cycle(0, 1)
    # Target sums on the three cycles, for each data coordinate A,B,F,D.
    columns = {(1,-1,0): [], (1,0,-1): [], (-1,1,0): [], (-3,0,3): []}
    for col in product(range(-3, 4), repeat=5):
        totals = tuple(sum(col[i] for i in word) for word in loops)
        # The only row enabled at X=Y=0 must consume D and no other data.
        if totals in columns and (col[4] < 0) == (totals[0] == -3):
            columns[totals].append(col)
    for data in product(*columns.values()):
        yield tuple(row + jump for row, jump in zip(zip(*data), JUMPS))


def entries(core):
    # A+F and 3B+D have zero net changes on all three independent cycles.
    # Thus their changes are linear in (X,Y) displacement. Recover each
    # functional from its values at jumps (1,1) and (2,-2), times four.
    def offset(cost, x, y):
        return 2*(x+y)*cost(core[4]) + (x-y)*cost(core[1])

    for x in range(6):
        for y in range(6-x):
            a = offset(lambda r: r[0]+r[2], x, y)
            d = offset(lambda r: 3*r[1]+r[3], x, y)
            if not (a % 4 or d % 4) and a >= -8:
                yield 2 + a//4, d//4, x, y


def trial(core, start, n, divisor):
    a, b, f, d, x, y = start
    for _ in range(40*n):
        if x == y == d == 0:
            return b == n and a+f == divisor and a == (n-1) % divisor + 1
        for i, j, k, l, u, v in core:
            if x+u >= 0 and y+v >= 0 and a+i >= 0 and b+j >= 0 and f+k >= 0 and d+l >= 0:
                a, b, f, d, x, y = a+i, b+j, f+k, d+l, x+u, y+v
                break
        else:
            return False
    return False


def programs():
    for core in cores():
        # Enter divisor 2 from B=n-1, using an unconditional last row.
        fresh = [(0,0,a,d+3,x,y) for a,d,x,y in entries(core) if d+3 >= 0
                 and all(trial(core, (0,n-1,a,d+3,x,y), n, 2) for n in range(2,14))]
        if not fresh:
            continue
        # Advance from divisor m-1 with nonzero remainder r, consuming one F.
        for a, offset, x, y in entries(core):
            for k in range(4):
                d = offset + 3*k
                if d >= 0 and all(trial(core, (a+r,n-k,m-r-2,d,x,y), n, m)
                                  for m in range(3,9) for n in range(m,14) for r in range(1,m-1)):
                    for last in fresh:
                        yield core + ((a,-k,-1,d,x,y), (-1,0,0,0,0,0), last)


def listings():
    for rows in programs():
        for ab in ((2, 5), (5, 2)):
            for rest in permutations((3, 7, 11, 13)):
                primes = ab + rest
                sides = [prod(p**(s*e) for p,e in zip(primes, row) if s*e > 0)
                         for row in rows for s in (1, -1)]
                yield max(sides), primes, tuple(zip(sides[::2], sides[1::2]))


if __name__ == '__main__':
    from eight import PROGRAM

    candidates = list(listings())
    limit, primes, result = min(candidates)
    print(len(candidates), 'bounded survivors including prime assignments')
    print('Smallest maximum side:', limit, 'with primes', primes)
    print(' '.join(f'{a}/{b}' for a,b in result))
    assert result == PROGRAM
