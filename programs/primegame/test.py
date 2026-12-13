"""Compare the eight literal fractions to independent division and primality tests."""

import json
from math import isqrt
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent


def checkpoints(limit):
    """Predict the boundaries and step counts with ordinary integer division."""
    index = 1
    yield index, 5
    for n in range(2, limit + 1):
        for d in range(2, n + 1):
            if d == 2:
                index += 1  # row 8
                k = 1
            else:
                # Previous trial: the residue is nonzero, so row 6 starts a new one.
                index += 1 + 5 * (n % (d - 1) + 3) + 12
                k = 3
            while True:
                yield index, 5 ** (n - k) * 11**d * 13 ** (3*k - 2) * 3
                if k == n:
                    break
                k += 1
                index += 7
            index += 4
            for b in range(1, n + 1):
                a = (b - 1) % d + 1
                yield index, 2**a * 5**b * 11 ** (d - a) * 13 ** (3*(n - b))
                if b < n:
                    if b % d == 0:
                        index += 6 + 5*d + 8  # reload before counting the next pair
                    index += 2
            if n % d == 0:
                break
        index += d
        yield index, 5**n


def main():
    data = json.loads((HERE / "program.json").read_text())
    source = (HERE / "Proof.v").read_text()
    listing = source.split("Definition eight : program :=")[1].split("%positive.")[0]
    assert data["fractions"] == [f"{a}/{d}" for a, d in re.findall(r"\((\d+),(\d+)\)", listing)]
    fractions = [tuple(map(int, f.split("/"))) for f in data["fractions"]]
    assert len(fractions) == 8 and data["seed"] == "10"
    value = int(data["seed"])
    limit = 64
    index = 0
    hits = []
    for target, expected in checkpoints(limit):
        assert index < target < 400_000
        while index < target:
            for num, den in fractions:
                nxt, rem = divmod(value * num, den)
                if not rem:
                    value = nxt
                    break
            else:
                raise AssertionError(f"halt at {value}")
            index += 1
            if value % 10 == 0 and str(value).rstrip("0") == "1":
                hits.append((index, len(str(value)) - 1))
        assert value == expected, (index, value, expected)

    primes = [n for n in range(2, limit + 1) if all(n % d for d in range(2, isqrt(n) + 1))]
    assert [p for _, p in hits] == primes
    assert [i for i, _ in hits[:6]] == [15, 105, 500, 1311, 3773, 6546]
    print(f"Eight-fraction PRIMEGAME: {index} steps, {len(hits)} primes through {limit}")


if __name__ == "__main__":
    main()
