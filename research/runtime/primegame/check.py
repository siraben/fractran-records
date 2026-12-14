"""Symbolic word checks and independent integer runs of both eight-rule listings."""

from math import gcd, isqrt, prod


# A B F D X Y. The order of the two output primes is intentional.
PRIMES = (5, 2, 7, 3, 11, 13)
ROWS = (
    (-1,  0, -1, -1,  0, -2),
    (-1,  0,  0,  0,  1, -1),
    (-1,  0,  2,  0, -1,  1),
    ( 2, -1,  1,  4, -1,  3),
    ( 2,  1,  0, -2,  0,  2),
    ( 3, -3, -1, 11,  4,  0),
    (-2,  0,  0,  0,  0,  0),
    ( 0,  2,  5,  0,  2,  4),
)
FAST = ((1, 17745), (11, 65), (637, 55), (31142475, 22), (8450, 9),
        (324201153375, 56), (1, 25), (232331967868, 1))
BASELINE = ((27, 1886500), (26950, 9), (507, 26950), (5, 39039),
            (42, 13), (766584, 1375), (1, 2), (4719, 1))


def word(low, free, digits, end):
    """Carry arbitrary increments of the free counters unchanged, as in eight.py."""
    for pos, digit in enumerate(digits):
        if pos:
            assert any(low[2:]), (digits, pos, low)  # No internal powers.
        i = int(digit) - 1
        for earlier in ROWS[:i]:
            # Earlier rows must fail on a coordinate unaffected by any increment.
            assert any(k not in free and a + b < 0
                       for k, a, b in zip('ABFDXY', low, earlier)), (digits, low, earlier)
        low = tuple(a + b for a, b in zip(low, ROWS[i]))
        assert min(low) >= 0, (digits, low)
    assert low == end, (digits, low, end)


def check_words():
    for row, (num, den) in zip(ROWS, FAST, strict=True):
        assert gcd(num, den) == 1
        assert prod(p**max(0, e) for p, e in zip(PRIMES, row)) == num
        assert prod(p**max(0, -e) for p, e in zip(PRIMES, row)) == den

    # Start an even candidate, start an odd one, clear a success.
    word((1,1,0,0,0,0), 'B',    '82411411411', (0,0,2,6,0,0))
    word((0,2,0,0,0,0), 'B',    '8411411511',  (0,3,1,0,0,0))
    word((2,2,0,0,0,0), 'AB',   '7',           (0,2,0,0,0,0))
    # Advance the odd divisor, drain A and prepare D.
    word((0,3,1,0,0,0), 'ABF',  '6',           (3,0,0,11,4,0))
    word((2,0,0,11,4,0),'ABF',  '32',          (0,0,2,11,4,0))
    word((1,0,0,11,4,0),'BF',   '3',           (0,0,2,11,3,1))
    word((0,1,1,0,1,1), 'BFDX', '411',         (0,0,0,2,0,0))
    word((0,1,0,0,2,0), 'BFDX', '412',         (0,0,0,3,2,0))
    word((0,0,4,11,3,1),'',     '512412',      (0,0,3,11,4,0))
    word((0,0,1,3,2,0), 'FDX',  '513411',      (0,0,1,2,0,0))
    # Count and reload. The last word of a reload is the 411 checked above.
    word((0,0,1,3,0,0), 'ABFD', '51',          (1,1,0,0,0,0))
    word((0,0,0,3,0,0), 'ABD',  '52',          (1,1,0,1,1,1))
    word((2,0,0,0,1,1), 'ABFD', '23',          (0,0,2,0,1,1))


def least_factor(n):
    return next((d for d in range(2, isqrt(n) + 1) if n % d == 0), n)


def cost(n, f, fast):
    if not fast:
        reloads = sum((n-1)//d for d in range(2, f+1))
        return 14*n*(f-1) + 5*f - 22 + 14*reloads
    if n % 2 == 0:
        return 16
    reloads = sum((n-1)//d for d in range(3, f+1, 2))
    odd_remainders = sum((n % d) % 2 for d in range(3, f, 2))
    return (9 + 3*n*(f-1) + 6*(reloads + odd_remainders)
            + 12*(n == 3))


def compare(program, limit):
    """Apply the literal fractions one by one, observing every resulting integer."""
    assert len(program) == 8 and all(gcd(a, b) == 1 for a, b in program)
    fast = program == FAST
    value = 10
    steps = 0
    hits = []
    expected = []
    boundary = 0 if fast else 1  # Baseline first goes from 10 to 5.
    for n in range(2, limit+1):
        f = least_factor(n)
        boundary += cost(n, f, fast)
        if n == f:
            expected.append((n, boundary - (n//2 if fast else n)))
        while steps < boundary:
            for num, den in program:
                if value % den == 0:  # Both listings are reduced.
                    value = value // den * num
                    break
            else:
                raise AssertionError(('halt', value))
            steps += 1
            if value % 10 == 0:
                digits = str(value)
                if digits.rstrip('0') == '1':
                    hits.append((len(digits)-1, steps))
        assert hits == expected, (n, hits, expected)
        assert value == (2**n * 5**(n % 2) if fast else 5**n), (n, value)
    print(f'{steps:,} steps through candidate {limit}; {len(hits)} hits')
    return dict(hits)


if __name__ == '__main__':
    check_words()
    print('13 word families and decimal listing checked')
    old = compare(BASELINE, 127)
    new = compare(FAST, 127)
    print('prime   baseline        new')
    for p in (2, 3, 5, 7, 11, 13, 31, 61, 97, 127):
        print(f'{p:5} {old[p]:10,} {new[p]:10,}')
