"""An eight-fraction prime generator from 10. See EIGHT.md for the proof."""

from math import gcd, isqrt, prod


PRIMES = (2, 5, 11, 13, 7, 3)  # A B F D X Y
ROWS = (
    (-2, -3, -1,  0, -3,  3),
    ( 1,  2,  1,  0,  2, -2),
    (-1, -2, -1,  2, -2,  1),
    ( 0,  1, -1, -2, -1, -1),
    ( 1,  0,  0, -1,  1,  1),
    ( 3, -3, -1,  2,  1,  4),
    (-1,  0,  0,  0,  0,  0),
    ( 0,  0,  2,  1,  0,  1),
)
PROGRAM = ((27, 1886500), (26950, 9), (507, 26950), (5, 39039),
           (42, 13), (766584, 1375), (1, 2), (4719, 1))


def check_words():
    """Check whole families of traces. Each free coordinate may grow arbitrarily."""
    for row, (num, den) in zip(ROWS, PROGRAM, strict=True):
        assert gcd(num, den) == 1
        assert prod(p**max(e, 0) for p, e in zip(PRIMES, row)) == num
        assert prod(p**max(-e, 0) for p, e in zip(PRIMES, row)) == den

    def word(low, free, digits, end):
        for pos, digit in enumerate(digits):
            if pos:  # Exclude a power of 10 strictly inside a word.
                assert any(low[2:])
            chosen = int(digit) - 1
            for earlier in ROWS[:chosen]:
                # A fixed coordinate fails throughout the box.
                assert any(k not in free and n+e < 0
                           for k, n, e in zip('ABFDXY', low, earlier))
            low = tuple(n+e for n, e in zip(low, ROWS[chosen]))
            assert min(low) >= 0
        assert low == end  # All free increments are carried through unchanged.

    # New candidate and new divisor.
    word((1,1,0,0,0,0), 'AB',  '7',            (0,1,0,0,0,0))
    word((0,1,0,0,0,0), 'B',   '8',            (0,1,2,1,0,1))
    word((1,3,1,0,0,0), 'ABF', '6',            (4,0,0,2,1,4))
    word((1,1,0,2,1,4), 'ABF', '21221',        (0,1,1,2,1,4))
    word((1,0,0,2,1,4), 'AF',  '22121',        (0,0,1,2,1,4))
    word((0,0,4,2,1,4), 'BF',  '221232345323', (0,0,3,7,0,1))
    # Prepare the dividend, count one, then count more.
    word((0,1,2,1,0,1), 'BFD', '5212323',      (0,0,2,4,0,1))
    word((0,0,2,4,0,1), 'FD',  '5234',         (1,1,1,3,0,0))
    word((0,1,1,3,0,0), 'ABFD','54',           (1,2,0,0,0,0))
    # Reload F for another block of d steps.
    word((2,2,0,3,0,0), 'ABD', '552121',       (2,0,0,1,0,4))
    word((1,0,0,1,0,4), 'ABFD','22121',        (0,0,1,1,0,4))
    word((0,0,2,1,0,4), 'BFD', '22123234',     (0,2,2,3,0,0))


def direct(steps):
    """Run the literal fractions, checking every integer after the seed."""
    state = 10
    for step in range(1, steps+1):
        for num, den in PROGRAM:
            if state % den == 0:
                state = state // den * num
                break
        if state % 10 == 0:
            digits = str(state)
            if digits[0] == '1' and not digits[1:].strip('0'):
                yield step, len(digits)-1


if __name__ == '__main__':
    check_words()
    hits = list(direct(1_000_000))
    assert [p for _, p in hits] == [p for p in range(2, hits[-1][1]+1)
                                    if all(p % k for k in range(2, isqrt(p)+1))]
    print('13 word checks passed. (step, exponent) after the seed:')
    print(hits)
