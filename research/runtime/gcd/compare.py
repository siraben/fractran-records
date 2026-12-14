"""Check both linear GCDs and the gallery baseline by literal FRACTRAN steps."""

import json
from itertools import product
from math import gcd
from pathlib import Path


HERE = Path(__file__).resolve().parent
BASELINE = HERE.parents[2] / 'programs/gcd/program.json'
SEVEN = [(77, 26), (13, 11), (7, 13), (2, 35), (3, 7), (5, 3), (13, 2)]
EIGHT = [(5, 3), (26, 77), (11, 13), (2, 11), (7, 10), (17, 2), (5, 17), (11, 7)]


def listings():
    proof = (HERE / 'Linear.v').read_text()
    for name, rows in [('Seven', SEVEN), ('Eight', EIGHT)]:
        literal = '; '.join(f'({p},{q})' for p, q in rows)
        assert f'| {name} => [{literal}]%positive' in proof
        assert all(gcd(p, q) == 1 for p, q in rows)
    baseline = [tuple(map(int, row.split('/')))
                for row in json.loads(BASELINE.read_text())['fractions']]
    return baseline, SEVEN, EIGHT


def execute(rows, a, b, limit):
    n = 2**a * 3**b
    for t in range(limit + 1):
        for p, q in rows:
            m, r = divmod(n * p, q)
            if not r:
                n = m
                break
        else:
            assert n == 5**gcd(a, b), (a, b, t, n)
            return t
    raise AssertionError((a, b, limit, 'did not halt'))


def baseline_cost(a, b):
    t = 0
    while a and b:
        t += 3 * max(a, b)
        a, b = min(a, b), abs(a - b)
    return t + a + b


def compare(programs, a, b):
    g = gcd(a, b)
    expected = baseline_cost(a, b), 7*a + 4*b - 3*g, 5*a + 4*b - 3*g
    times = tuple(execute(rows, a, b, limit) for rows, limit in zip(programs, expected))
    assert times == expected, (a, b, times, expected)
    return times


def main():
    programs = listings()
    maxima = [(0, 0, 0)] * 65
    for a, b in product(range(65), repeat=2):
        m = max(a, b)
        maxima[m] = tuple(map(max, maxima[m], compare(programs, a, b)))
    for m, times in enumerate(maxima):
        assert times == (3*m*(m+1)//2 + int(m > 0),
                         max(8*m, 11*m-7), max(6*m, 9*m-7))
    print('0..64 square: exact integers, times and worst cases passed')
    print('    a     b   baseline     seven     eight')
    for a, b in [(6, 4), (0, 1024), (1024, 0), (1024, 1024), (987, 610),
                 (768, 512), (255, 17), (1, 512), (512, 1), (512, 511)]:
        baseline, seven, eight = compare(programs, a, b)
        print(f'{a:5} {b:5} {baseline:10} {seven:9} {eight:9}')


if __name__ == '__main__':
    main()
