"""Check three linear GCDs and the gallery baseline by literal FRACTRAN steps."""

from itertools import product
from math import gcd
from pathlib import Path


HERE = Path(__file__).resolve().parent
# programs/gcd/program.json at 9fa68c3; keep the comparison reproducible.
BASELINE = [(26, 77), (39, 35), (7, 13), (2, 7), (11, 6), (5, 2), (5, 3), (7, 11)]
SEVEN = [(77, 26), (13, 11), (7, 13), (2, 35), (3, 7), (5, 3), (13, 2)]
EIGHT = [(5, 3), (26, 77), (11, 13), (2, 11), (7, 10), (17, 2), (5, 17), (11, 7)]


def batched(width):
    return [(11 * 7**width, 13 * 2**width)] + SEVEN


def listings():
    proof = (HERE / 'Linear.v').read_text()
    batch = batched(8)
    for name, rows in [('Seven', SEVEN), ('Eight', EIGHT), ('Batch', batch)]:
        literal = '; '.join(f'({p},{q})' for p, q in rows)
        assert f'| {name} => [{literal}]%positive' in proof
        assert all(gcd(p, q) == 1 for p, q in rows)
    return BASELINE, SEVEN, EIGHT, batch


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


def batch_cost(a, b, width=8):
    def saved(k):
        return 2*(width-1)*(max(k-1, 0)//width)

    t = 7*a + 4*b - 3*gcd(a, b) - saved(a)
    while a and b:
        a, b = min(a, b), abs(a - b)
        t -= saved(a)
    return t


def compare(programs, a, b):
    g = gcd(a, b)
    expected = baseline_cost(a, b), 7*a + 4*b - 3*g, 5*a + 4*b - 3*g, batch_cost(a, b)
    times = tuple(execute(rows, a, b, limit) for rows, limit in zip(programs, expected))
    assert times == expected, (a, b, times, expected)
    assert 2*times[3] <= 15*max(a, b) + 43
    return times


def main():
    programs = listings()
    maxima = [(0, 0, 0, 0)] * 65
    for a, b in product(range(65), repeat=2):
        m = max(a, b)
        maxima[m] = tuple(map(max, maxima[m], compare(programs, a, b)))
    for m, times in enumerate(maxima):
        assert times[:3] == (3*m*(m+1)//2 + int(m > 0),
                             max(8*m, 11*m-7), max(6*m, 9*m-7))
        if m:
            assert 15*m - 14 <= 2*batch_cost(m, m-1) <= 2*times[3]
        if m > 1 and m % 8 == 1:
            assert 2*batch_cost(m-1, m) == 15*m + 43
    print('0..64 square: exact integers, times and worst cases passed')
    for width in (4, 5, 7, 16):
        rows = batched(width)
        for a, b in product(range(2*width+2), repeat=2):
            t = batch_cost(a, b, width)
            assert execute(rows, a, b, t) == t
            bound = (7*width+4)*max(a, b) + 4*width**2 - 10*width - 4
            assert width*t <= bound
            if a and a % width == 0 and b == a+1:
                assert width*t == bound
    print('Additional batch widths 4, 5, 7 and 16 passed')
    print('    a     b   baseline     seven     eight     batch')
    for a, b in [(6, 4), (0, 1024), (1024, 0), (1024, 1024), (987, 610),
                 (768, 512), (255, 17), (1, 512), (512, 1), (512, 511)]:
        baseline, seven, eight, batch = compare(programs, a, b)
        print(f'{a:5} {b:5} {baseline:10} {seven:9} {eight:9} {batch:9}')


if __name__ == '__main__':
    main()
