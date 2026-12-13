"""Check the literal listing, first-return times and observed Fibonacci pairs."""

import json
import math
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent


def read_listing():
    program = json.loads((HERE / "program.json").read_text())
    fractions = [tuple(map(int, f.split("/"))) for f in program["fractions"]]
    literal = "; ".join(f"({p},{q})" for p, q in fractions)
    proof = (HERE / "Proof.v").read_text()
    assert re.search(r"Definition listing : program :=\s*" +
                     re.escape(f"[{literal}]%positive."), proof)
    assert program["seed"] == "3"
    return fractions, int(program["seed"])


def step(fractions, x):
    for number, (p, q) in enumerate(fractions, 1):
        y, r = divmod(x * p, q)
        if r == 0:
            return number, y
    raise AssertionError("unexpected halt")


def check_round(fractions, x, a, b):
    assert x == 2**a * 3**b
    schedule = [5]*a + [6] + [1, 2, 2]*b + [3] + [4, 2]*(a+b) + [4, 3, 3]
    assert len(schedule) == 3*a + 5*b + 5
    for i, expected in enumerate(schedule, 1):
        number, x = step(fractions, x)
        assert number == expected, (a, b, i, "wrong row")
        if i < len(schedule):
            # A witness that the current integer cannot be 2^i * 3^j.
            assert math.gcd(x, 5 * 7 * 11) > 1, (a, b, "extra observation")
    assert x == 2**b * 3**(a+b), (a, b, "wrong endpoint")
    return x


def main():
    fractions, x = read_listing()
    for a in range(25):
        for b in range(25):
            check_round(fractions, 2**a * 3**b, a, b)

    a, b = 0, 1
    for _ in range(18):
        x = check_round(fractions, x, a, b)
        a, b = b, a + b
    print(f"625 input pairs and 18 consecutive rounds through ({a}, {b}) passed")


if __name__ == "__main__":
    main()
