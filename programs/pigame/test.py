"""Bounded checks with ordinary integers; no acceleration of FRACTRAN steps."""

import json
from math import gcd, prod
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent

# Numerical reference data: J. H. Conway, FRACTRAN (1987), Theorem 2, p. 5.
# https://doi.org/10.1007/978-1-4612-4808-8_2
CONWAY = """
365/46 29/161 79/575 679/451 3159/413 83/407 473/371 638/355 434/335
89/235 17/209 79/122 31/183 41/115 517/89 111/83 305/79 23/73 73/71
61/67 37/61 19/59 89/57 41/53 833/47 53/43 86/41 13/38 23/37 67/31
71/29 83/19 475/17 59/13 41/291 1/7 1/11 1/1024 1/97 89/1
""".split()


def fractions(rows):
    return [tuple(map(int, row.split("/"))) for row in rows]


def step(program, x):
    for a, b in program:
        y, r = divmod(x * a, b)
        if not r:
            return y
    raise AssertionError("unexpected halt")


def until(program, x, limit, checkpoint=None):
    for i in range(1, limit + 1):
        x = step(program, x)
        if x & (x - 1) == 0:
            assert checkpoint is None, "premature output"
            return i, x
        if x == checkpoint:
            return i, x
    raise AssertionError("step bound exceeded")


def wallis(e):
    # I_(e-1) / I_e times pi/2, as unreduced integer products.
    return (e * prod(range(2, e, 2))**2, prod(range(1, e, 2))**2)


def main():
    spec = json.loads((HERE / "program.json").read_text())
    program = fractions(spec["fractions"])
    literal = (HERE / "Proof.v").read_text().split("Definition pigame : program :=")[1]
    rows = re.findall(r"\((\d+),(\d+)\)", literal.split("]%positive.")[0])
    assert program == [(int(a), int(b)) for a, b in rows]
    assert len(program) == 35 and all(gcd(a, b) == 1 for a, b in program)
    original = fractions(CONWAY)
    assert len(original) == 40
    assert until(original, 89, 800) == (775, 8)
    assert until(original, 1 << 10, 1) == (1, 1)  # p. 5 seed problem
    assert spec["seed"] == "1"
    assert until(program, int(spec["seed"]), 800) == (708, 8)
    assert until(program, 89, 800) == (707, 8)
    for n in range(40):
        assert step(program, 1 << n) == 89 << n

    # n=1: literal initialisation is still feasible, full product execution is not.
    e = 8188
    until(program, 2, 50_000, 41 * 3**e * 5**20 * 11)
    a, b = wallis(e)
    assert 20 * a // b == 31

    # Enter at the multiplier with independent factors, then check the entire
    # path to the first power against the unreduced Wallis quotient.
    for e in (2, 4, 6):
        a, b = wallis(e)
        for x, w in ((1, 1), (2, 1), (3, 2), (10, 1), (4, 5)):
            if e == 6 and x > 2:
                continue
            start = 41 * 3**e * 5**x * 11**w
            digit = (x * a // (w * b)) % 10
            assert until(program, start, 50_000)[1] == 1 << digit

    # Test partial remainders, exact divisibility, modulo wrap and divisor 1.
    for d in range(1, 9):
        for q in (0, 2, 9):
            for n in (1, d, 2*d + 1, 10*d - 1, 10*d, 21*d + d//2):
                start = 2**q * 11**n * 7**(d - 1)
                digit = (q + n // d) % 10
                assert until(program, start, 1000)[1] == 1 << digit
    print("PIGAME: listing, seed conventions, first output, scaling, products and division OK")


if __name__ == "__main__":
    main()
