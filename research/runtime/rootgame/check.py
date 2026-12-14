"""Compare the digit recurrence and the existing ROOTGAME by ordered stepping."""
from json import loads
from math import gcd, isqrt, prod
from pathlib import Path


ROOT = Path(__file__).resolve().parents[3]
PROGRAMS = {
    'original': loads((ROOT/'programs/rootgame/program.json').read_text())['fractions'],
    **loads(Path(__file__).with_name('listings.json').read_text()),
}
PRIMES = (2, 3, 5, 7, 11, 13, 173)


def rows(listing):
    pairs = [tuple(map(int, f.split('/'))) for f in listing]
    assert len(pairs) == 12 and all(a > 0 and b > 0 and gcd(a, b) == 1 for a, b in pairs)
    return pairs


def literal(pairs, n, limit):
    x = 173 << n
    for step in range(limit):
        for a, b in pairs:
            y, r = divmod(x * a, b)
            if not r:
                x = y
                break
        else:
            return step, x
    raise AssertionError('literal step limit')


def vector(x):
    exps = []
    for p in PRIMES:
        e = 0
        while x % p == 0:
            x //= p
            e += 1
        exps.append(e)
    assert x == 1
    return tuple(exps)


def run(pairs, n, limit):
    # Compile only from the reduced decimal listing. No loop acceleration.
    ops = []
    for a, b in pairs:
        guards = [(i, e) for i, e in enumerate(vector(b)) if e]
        updates = [(i, e) for i, e in enumerate(vector(a)) if e]
        ops.append((guards, updates))
    x = list(vector(173 << n))
    seen = set()
    for step in range(limit):
        for row, (guards, updates) in enumerate(ops):
            for i, e in guards:
                if x[i] < e:
                    break
            else:
                for i, e in guards:
                    x[i] -= e
                for i, e in updates:
                    x[i] += e
                seen.add(row)
                break
        else:
            return (step, prod(p**e for p, e in zip(PRIMES, x))), seen
    raise AssertionError('exponent step limit')


def cost(name, n):
    k = isqrt(2 * 100**n)
    if name == 'original':
        return 1 + 48 * (100**n - 1) // 99 + 4*n + 8 * 100**n + 2*k + k//10
    digit_sum = sum(map(int, str(k)))
    assert name in ('digits', 'compact', 'batch')
    twice_steps = (12 + 7*k + digit_sum if name == 'batch'
                   else 14 + 4*k - 2*digit_sum)
    for i in range(n):
        q = isqrt(2 * 100**i)
        r = 2 * 100**i - q*q
        if name == 'batch':
            twice_steps += 16*q + 4 + 497*r
        elif name == 'compact':
            twice_steps += 64*q + 644*r
        else:
            twice_steps += 16*q + 596*r
    assert twice_steps % 2 == 0
    return twice_steps // 2 + k//10


def main():
    for name, listing in PROGRAMS.items():
        pairs = rows(listing)
        covered = set()
        through = 3 if name == 'original' else 5
        literal_through = 2 if name == 'original' else 3
        for n in range(through + 1):
            expected = cost(name, n), 1 << (isqrt(2 * 100**n) % 10)
            result, seen = run(pairs, n, 10_000_000)
            assert result == expected, (name, n, result, expected)
            covered.update(seen)
            if n <= literal_through:
                assert literal(pairs, n, 200_000) == expected
        assert len(covered) == len(pairs)
        print(f'{name}: exponents n=0..{through}, literal n=0..{literal_through}, all rows used')
    print('n digit', *PROGRAMS, '(formula beyond checked ranges)')
    for n in [*range(7), 13, 20]:
        print(n, isqrt(2 * 100**n) % 10, *(cost(name, n) for name in PROGRAMS))


if __name__ == '__main__':
    main()
