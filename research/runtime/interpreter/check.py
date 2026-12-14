"""Differential checks. Both integer listings are read from their README files."""
from argparse import ArgumentParser
from itertools import product
from math import gcd, lcm
from pathlib import Path

from interpreter import PRIME, ROWS, listing

HERE = Path(__file__).resolve().parent


def published(directory, heading):
    text = (directory / 'README.md').read_text().split(heading)[1].split('```')[1]
    rows = [tuple(map(int, f.split('/'))) for f in text.replace(',', ' ').split()]
    assert len(rows) == len(set(rows)) == 14 and all(gcd(a, b) == 1 for a, b in rows)
    return rows


OLD = published(HERE.parents[2], '## The program')
NEW = published(HERE, '## Listing')


def factor(n):
    out = {}
    for p in PRIME.values():
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
    assert n == 1
    return out


def vectors(rows):
    return [factor(a) | {p: -e for p, e in factor(b).items()} for a, b in rows]


def controls():
    assert list(listing()) == NEW
    code = vectors(NEW)
    projection = [PRIME[p] for p in 'AHZLuv']
    table = [line.split('|')[1:-1] for line in (HERE / 'README.md').read_text().splitlines()
             if line.startswith('|') and len(line.split('|')) == 10 and line[1].isdigit()]
    assert len(table) == len(ROWS) == 12
    for row, (lo, hi, delta, u, v, data), spec in zip(code[2:], ROWS, table):
        _, _, _, _, word, t_min, k_min, price = spec
        assert int(price) == 1 + u + v
        assert int(t_min) == max(0, -row.get(11, 0))
        for m in range(9):
            initial = dict(zip(projection, (2*m, m, m, 8-m, 0, 0)))
            state = {p: initial.get(p, 0) + row.get(p, 0) for p in PRIME.values()}
            assert (min(state[p] for p in projection) >= 0) == (lo <= m <= hi)
            if not lo <= m <= hi:
                continue
            # Temporarily grant plenty of K; record how much was necessary.
            state[3] += 100
            least = min(100, state[3])
            # U and V can contend for resources: test actual first-match priority.
            trace = ''
            for _ in range(u + v):
                i = next(i for i, r in enumerate(code[:2])
                         if all(state[p] + e >= 0 for p, e in r.items() if e < 0))
                trace += 'UV'[i]
                for p, e in code[i].items():
                    state[p] += e
                least = min(least, state[3])
            assert trace == word.replace('–', '')
            assert k_min == f'{max(0, -row.get(3, 0))}/{100 - least}'
            end = m + delta
            expected = {p: 0 for p in PRIME.values()}
            expected.update(zip(projection, (2*end, end, end, 8-end, 0, 0)))
            expected.update({PRIME[p]: e for p, e in data.items()})
            expected[11] += delta
            expected[3] = 100 + expected[11] + 4 * expected[19]
            assert state == expected


def encoding(guest):
    d = lcm(*(b for a, b in guest))
    fields = [a * (d // b) for a, b in guest]
    f = 0
    for k in reversed(fields):
        f = (2*f+1) << k
    return f, d, fields


def seed(guest, n):
    f, d, _ = encoding(guest)
    return {7: 8, 11: 1, 17: f, 29: n, 37: d-1}


def bills(guest, n, scans=100):
    f, d, fields = encoding(guest)
    old, new = 9*f + 9*n + 25, 5*f + 6*n + 10
    for _ in range(scans):
        u = f
        for (a, b), k in zip(guest, fields):
            s = u >> (k + 1)
            q, r = divmod(n*a, b)  # direct guest semantics
            old += 28*(u-s) + 4 + 36*n*k
            new += 14*(u-s) - 1 + 25*n*k
            if not r:
                old += 9*(n + f-s)
                new += 5*(n + f-s) + 2*q
                n = q
                break
            new += 7*q
            u = s
        else:
            return old + 8*n, new
    raise TimeoutError(guest, n)


def integers(rows, guest, n, limit):
    x = 1
    for p, e in seed(guest, n).items():
        x *= p**e
    for _ in range(limit + 1):
        yield x
        for a, b in rows:
            if x % b == 0:
                x = x // b * a
                break
        else:
            return
    raise TimeoutError(guest, n)


def literal(rows, guest, n, limit):
    anchor = None
    for step, x in enumerate(integers(rows, guest, n, limit)):
        if x == anchor:
            return 'cycle'
        if step & (step-1) == 0:
            anchor = x
    return step


def growth():
    # d=1, F=4. Test raw integers at full-reader checkpoints, not a cycle.
    for rows, base, prime in [(OLD, 2**5 * 7**3 * 11**9, 13),
                              (NEW, 2**10 * 3**13 * 5**5 * 7**3 * 11**14 * 13**5, 41)]:
        orbit = integers(rows, [(2, 1)], 1, 100_000)
        for j in range(9):
            assert base * prime**(2**j) in orbit


def exponent_runner(rows):
    # Factor the decimal listing independently. Each successful pass still
    # performs exactly one fraction, including every individual restoration.
    ops = [(tuple(factor(b).items()), tuple(factor(a).items())) for a, b in rows]

    def run(guest, n, limit):
        state = [0] * (max(PRIME.values()) + 1)
        for p, e in seed(guest, n).items():
            state[p] = e
        for step in range(limit + 1):
            for consume, produce in ops:
                for p, e in consume:
                    if state[p] < e:
                        break
                else:
                    for p, e in consume:
                        state[p] -= e
                    for p, e in produce:
                        state[p] += e
                    break
            else:
                return step
        raise TimeoutError(guest, n)
    return run


def main():
    parser = ArgumentParser()
    parser.add_argument('--article', action='store_true',
                        help='also execute the article example at input 5 (~33M steps)')
    args = parser.parse_args()
    controls()
    print('Listing, control intervals, restoration and net deltas checked')
    old_run, new_run = map(exponent_runner, (OLD, NEW))

    def verify(g, n, integer=False):
        old, new = bills(g, n)
        assert 24 * new < 19 * old
        if g:
            assert old <= 2 * new
        assert old_run(g, n, old) == old
        assert new_run(g, n, new) == new
        if integer:
            assert literal(OLD, g, n, old) == old
            assert literal(NEW, g, n, new) == new
        return old, new

    for g, n in [([], 1), ([], 50), ([(1, 2)], 64), ([(2, 4)], 32),
                 ([(1, 6), (1, 3), (1, 2)], 72), ([(3, 2)], 16),
                 ([(1, 3), (5, 6)], 6), ([(9, 17)], 91), ([(1, 2)], 2048)]:
        print(g, n, *verify(g, n, integer=True))
    count = 0
    for a, b, n in product(range(1, 6), range(2, 8), range(1, 13)):
        if a % b:
            verify([(a, b)], n)
            count += 1
    for a, b, n in product(range(1, 4), range(1, 4), range(1, 14)):
        verify([(a, 4), (b, 4)], n)
        count += 1
    print(count, 'additional exponent comparisons')
    for g, n in [([(1, 1)], 1), ([(2, 2)], 5), ([(1, 2), (1, 1)], 4),
                 ([(1, 2), (2, 1)], 3)]:
        for rows in (OLD, NEW):
            assert literal(rows, g, n, 2_000_000) == 'cycle'
    growth()
    print('4 cycles and 9 growth checkpoints checked in both integer listings')
    if args.article:
        g = [(3, 2), (1, 5)]
        print(g, 5, *verify(g, 5))


if __name__ == '__main__':
    main()
