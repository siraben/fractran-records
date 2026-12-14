"""Literal six-row first returns, without accelerated loops or schedule-based stopping."""

from json import loads
from math import gcd
from pathlib import Path


HERE = Path(__file__).resolve().parent
BASELINE = HERE.parents[2] / 'programs' / 'fibonacci' / 'program.json'
FASTER = ((7844067, 500000), (500, 1617), (1, 210),
          (441, 250), (11, 3), (5250000, 1))


def listings():
    spec = loads(BASELINE.read_text())
    assert spec['seed'] == '3'
    old = tuple(tuple(map(int, f.split('/'))) for f in spec['fractions'])
    literal = '; '.join(f'({p},{q})' for p, q in FASTER)
    assert f'[{literal}]%positive.' in (HERE / 'Faster.v').read_text()
    for rules in (old, FASTER):
        assert len(rules) == 6
        for p, q in rules:
            assert gcd(p, q) == 1 and min(p, q) > 0
            # Thus the only possible non-output prime factors are 5, 7, 11.
            m = p * q
            for r in (2, 3, 5, 7, 11):
                while m % r == 0:
                    m //= r
            assert m == 1
    return old, FASTER


def first_return(rules, x):
    counts = [0] * len(rules)
    for time in range(1, 1_000_001):
        for row, (p, q) in enumerate(rules):
            y, rem = divmod(x * p, q)
            if not rem:
                x = y
                counts[row] += 1
                break
        else:
            raise AssertionError('halt')
        if gcd(x, 5 * 7 * 11) == 1:
            return time, x, counts
    raise AssertionError('step cap')


def compare(programs, a, b, states):
    times, outputs = [], []
    for rules, state in zip(programs, states):
        t, x, counts = first_return(rules, state)
        assert x == 2**b * 3**(a+b), (a, b, t)
        if rules == FASTER:
            assert counts == [a, 2*a+b, 3, b+1, b, 1], counts
        times.append(t)
        outputs.append(x)
    assert times == [3*a + 5*b + 5, 3*a + 3*b + 5], (a, b, times)
    return times, outputs


def main():
    programs = listings()
    for a in range(41):
        for b in range(41):
            compare(programs, a, b, [2**a * 3**b] * 2)
    print('41 x 41 first returns passed for both listings')
    print('         (a, b)      old      new')
    for a, b in [(0, 0), (0, 1), (1000, 0), (0, 1000), (999, 1001), (2584, 4181)]:
        (old, new), _ = compare(programs, a, b, [2**a * 3**b] * 2)
        print(f'{str((a,b)):>15} {old:8} {new:8}')

    states = [3, 3]
    a, b = 0, 1
    old = new = 0
    for n in range(1, 19):
        (s, t), states = compare(programs, a, b, states)
        old += s
        new += t
        a, b = b, a+b
        assert old == 3*b + 5*(a+b) + 5*n - 8
        assert new == 3*(a+2*b) + 5*n - 6
    print(f'{n} consecutive returns from 3 through {(a,b)}: {old} -> {new}')


if __name__ == '__main__':
    main()
