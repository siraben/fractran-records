"""Check the GCD listing and exact cost by ordinary integer stepping."""

import json
from math import gcd
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent


def read_listing():
    data = json.loads((HERE / "program.json").read_text())
    rows = [tuple(map(int, f.split("/"))) for f in data["fractions"]]
    literal = "; ".join(f"({p},{q})" for p, q in rows)
    assert re.search(r"Definition listing : program :=\s*" +
                     re.escape(f"[{literal}]%positive."), (HERE / "Proof.v").read_text())
    assert int(data["seed"]) == 2**6 * 3**4
    return rows


def execute(rows, a, b, limit):
    n = 2**a * 3**b
    for t in range(limit + 1):
        for p, q in rows:
            m, r = divmod(n * p, q)
            if not r:
                n = m
                break
        else:
            assert n == 5**gcd(a, b), (rows, a, b, t, n)
            return t
    raise AssertionError((rows, a, b, "step limit"))


def cost(a, b):
    t = 0
    while a and b:
        t += 3 * max(a, b)
        a, b = min(a, b), abs(a - b)
    return t + a + b


def main():
    rows = read_listing()
    assert execute(rows, 6, 4, 38) == 38
    pairs = [(a, b) for a in range(33) for b in range(33)]
    pairs += [(0, 256), (256, 0), (1, 144), (144, 1), (233, 144),
              (120, 120), (135, 90), (255, 17), (96, 97)]
    for a, b in pairs:
        t = cost(a, b)
        assert execute(rows, a, b, t) == t
    print(f"{len(pairs)} GCD pairs passed; exact costs agree")


if __name__ == "__main__":
    main()
