"""Independent integer/exponent walks, cross-checked against phase costs."""

from collections import deque
from json import loads
from math import gcd, prod
from pathlib import Path

from pigame import A, B, E, W, X, baseline_setup, listing, products, setup

ROOT = Path(__file__).resolve().parents[3]
BASE = [tuple(map(int, s.split('/'))) for s in
        loads((ROOT/'programs/pigame/program.json').read_text())['fractions']]
PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 89)


def literal(code, seed, limit):
    x = seed
    for i in range(1, limit+1):
        for a, b in code:
            x1, r = divmod(x*a, b)
            if not r:
                x = x1
                break
        else:
            raise AssertionError('halt')
        if not x & (x-1):
            return i, x
    raise AssertionError('timeout')


def factors(n):
    out = []
    for p in PRIMES:
        e = 0
        while not n % p:
            n //= p
            e += 1
        out.append(e)
    assert n == 1
    return tuple(out)


def unpack(code):
    assert all(gcd(a, b) == 1 for a, b in code)
    return [(tuple((i, e) for i, e in enumerate(factors(b)) if e),
             tuple(a1-b1 for a1, b1 in zip(factors(a), factors(b)))) for a, b in code]


def walk(table, seed, target=None):
    # No knowledge of the phases, restorations or quotient. A recorded block
    # is repeatable under translations preserving all its guard slacks.
    x, steps = seed, 0
    history = deque(maxlen=80)
    for _ in range(2_000_000):
        if steps and (not any(x[1:]) or x == target):
            return steps, x
        guards = []
        if steps:
            i = next(j for j in range(1, len(x)) if x[j])
            guards.append((i, 1, x[i]-1))
            if target is not None:
                i = next(j for j in range(len(x)) if x[j] != target[j])
                guards.append((i, 1 if x[i] > target[i] else -1, abs(x[i]-target[i])-1))
        for row, (need, delta) in enumerate(table):
            for i, e in need:
                if x[i] < e:
                    guards.append((i, -1, e-1-x[i]))
                    break
            else:
                guards.extend((i, 1, x[i]-e) for i, e in need)
                break
        else:
            raise AssertionError('halt')
        for k in range(len(history)-1, -1, -1):
            old_row, start, when, _ = history[k]
            if old_row != row:
                continue
            shift = tuple(a-b for a, b in zip(x, start))
            # Ignore repetitions with a different path through a data loop.
            bounds = [slack // (-sign*shift[i]) for j in range(k, len(history))
                      for i, sign, slack in history[j][3] if sign*shift[i] < 0]
            if not bounds or not min(bounds):
                continue
            repeats = min(bounds)
            # Keep the tightest translated guard for an enclosing repetition.
            tight = {}
            while len(history) > k:
                _, here, _, block = history.pop()
                for i, sign, slack in block:
                    bound = slack + min(0, repeats*sign*shift[i])
                    tight[i, sign] = min(bound, tight.get((i, sign), bound))
            history.append((row, start, when, [(i, s, b) for (i, s), b in tight.items()]))
            x = tuple(v+repeats*d for v, d in zip(x, shift))
            steps += repeats*(steps-when)
            break
        else:
            if steps:  # the seed, unlike a repeated block, can be a power
                history.append((row, x, steps, guards))
            x = tuple(v+d for v, d in zip(x, delta))
            steps += 1
    raise AssertionError('budget exhausted')


def entry(n, cutoff, size):
    if size == 'baseline':
        data = {5: 3, 13: 3, 29: 2*cutoff-2, 7: 20*10**n, 23: 2}
    else:
        data = {A: 3, B: 2, E: 2*cutoff-2, W: 10*10**n, X: 1}
    return tuple(data.get(p, 0) for p in PRIMES)


def main():
    for size, code in [('baseline', BASE), (21, listing(21)), (22, listing(22))]:
        assert len(code) == (22 if size == 'baseline' else size)
        table = unpack(code)
        print(size)
        for n in range(4):
            cutoff, init = baseline_setup(n) if size == 'baseline' else setup(n, size)
            target = entry(n, cutoff, size)
            for tagged in range(2):
                seed = (89 if tagged else 1) << n
                state = factors(seed)
                assert walk(table, state, target) == (init-tagged, target)
                if n == 0 or (size != 'baseline' and n <= 2):
                    num, den, finish = products(n, cutoff, size)
                    answer = 1 << ((num//den) % 10)
                    assert answer == 1 << [3, 1, 4][n]
                    assert walk(table, state) == (init+finish-tagged, factors(answer))
                    if n == 0:
                        assert literal(code, seed, 2000) == (init+finish-tagged, answer)
            if n == 0 or (size != 'baseline' and n <= 2):
                total = str(init+finish) if n < 2 else f'{(init+finish).bit_length()} bits'
                print(f'n={n}: E={cutoff}, setup={init}, T={total}')
            else:
                print(f'n={n}: E bits={cutoff.bit_length()}, setup bits={init.bit_length()}')
        if size != 'baseline':
            # The q>=10 modulo guard must never act during setup.
            for n in (10, 31):
                cutoff, init = setup(n, size)
                target = entry(n, cutoff, size)
                for tagged in range(2):
                    seed = (89 if tagged else 1) << n
                    assert walk(table, factors(seed), target) == (init-tagged, target)
        if size == 22:
            cutoff, init = setup(3, size)
            num, den, finish = products(3, cutoff, size)
            assert num//den == 3141 and (init+finish).bit_length() == 42780
        for n in (0, 1):
            for cutoff in (2, 4, 6, 8):
                start = entry(n, cutoff, size)
                num, den, finish = products(n, cutoff, size)
                digit = (num//den) % 10
                assert walk(table, start) == (finish, factors(1 << digit))
                if finish < 100000:
                    seed = prod(p**v for p, v in zip(PRIMES, start))
                    assert literal(code, seed, finish) == (finish, 1 << digit)
    print('both seeds, first powers, setups and common-cutoff products OK')


if __name__ == '__main__':
    main()
