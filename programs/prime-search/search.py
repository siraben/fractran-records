"""Necessary control-plane tests for eight-fraction Kilminster variants. See README.md."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product


RULES = range(5)
ZERO = (0, 0)


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def cross(a, b):
    return a[0] * b[1] - a[1] * b[0]


def det(a, b, c):
    return sum(a[i] * (b[i-2]*c[i-1] - b[i-1]*c[i-2]) for i in range(3))


def control_vectors(cols):
    """Two basis vectors of the count matrix kernel, transposed into five jumps."""
    for i, j, k in combinations(RULES, 3):
        a, b, c = cols[i], cols[j], cols[k]
        d = det(a, b, c)
        if not d:
            continue
        basis = []
        for t in RULES:
            if t not in (i, j, k):
                q = cols[t]
                u = [0] * 5
                u[t] = d
                u[i], u[j], u[k] = -det(q, b, c), -det(a, q, c), -det(a, b, q)
                assert all(sum(n*x for n, x in zip(row, u)) == 0 for row in zip(*cols))
                basis.append(u)
        return list(zip(*basis))


def possible_priority(states, jumps, first, extra=()):
    # A valid full-dimensional set of visited rays fits in an angle < pi.
    rays = [p for p in [*states, *extra] if p != ZERO]
    left = right = rays[0]
    for p in rays[1:]:
        if cross(left, p) < 0:
            left = p
        if cross(p, right) < 0:
            right = p

    def inside(p):
        return cross(left, p) >= 0 and cross(p, right) >= 0

    if cross(left, right) <= 0 or not all(map(inside, rays)):
        return False

    before = [set() for _ in RULES]
    before[first] = set(RULES) - {first}  # Always available in the interior.
    for p, chosen in states.items():
        for other, v in enumerate(jumps):
            if other != chosen and inside(add(p, v)):
                before[other].add(chosen)
    done = set()
    for _ in RULES:
        done.update(i for i in RULES if before[i] <= done)
    return len(done) == 5


def words(counts):
    return set(permutations(i for i, count in enumerate(counts) for _ in range(count)))


def check(rows, jumps, totals, stats):
    # H is a submultiset of X+Y+Z and starts with the same rule as X.
    modes = set()
    for h in product(*(range(n + 1) for n in totals)):
        c = tuple(sum(t*n for t, n in zip(axis, h)) for axis in zip(*jumps))
        if c != ZERO:
            modes.update((i, c) for i in RULES if h[i] and rows[0][i])

    cycles = [words(row) for row in rows]
    for first, c in modes:
        for x, y, z in product(*cycles):
            if x[0] != first:
                continue
            states = {}
            for p, cycle in zip((ZERO, c, add(c, c)), (x, y, z)):
                for rule in cycle:
                    states[p] = rule
                    p = add(p, jumps[rule])
            if len(states) != sum(totals):
                continue
            stats['disjoint'] += 1
            if not possible_priority(states, jumps, first):
                continue
            stats['ordered'] += 1
            rest = list(totals)
            rest[first] -= 1
            for tail in words(rest):
                path = [jumps[first]]
                for rule in tail:
                    path.append(add(path[-1], jumps[rule]))
                if c in path and possible_priority(states, jumps, first, path):
                    print('Unresolved:', x, y, z, c, first, tail)
                    stats['survivors'] += 1


def splits(n):
    return [(a, b, n-a-b) for a in range(n+1) for b in range(n-a+1)]


def search(n):
    stats = Counter()
    # Order columns by (total, X count, Y count, Z count) up to rule renaming.
    for totals in combinations_with_replacement(range(1, n-3), 5):
        if sum(totals) != n:
            continue
        for cols in product(*map(splits, totals)):
            if any(cols[i] > cols[i+1] and totals[i] == totals[i+1] for i in range(4)):
                continue
            rows = list(zip(*cols))
            if min(map(sum, rows)) < 2:
                continue
            jumps = control_vectors(cols)
            if jumps and len(set(jumps)) == 5 and ZERO not in jumps:
                stats['matrices'] += 1
                check(rows, jumps, totals, stats)
    return stats


if __name__ == '__main__':
    print('length matrices disjoint ordered survivors')
    for n in range(6, 10):
        result = search(n)
        print(n, *(result[key] for key in ('matrices', 'disjoint', 'ordered', 'survivors')))
