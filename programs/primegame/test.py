"""Check Kilminster's literal orbit against trial division and OEIS A183132."""

from hashlib import sha256
import json
from math import isqrt
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent


def main():
    data = json.loads((HERE / "program.json").read_text())
    source = (HERE / "Proof.v").read_text()
    listing = source.split("Definition kilminster : program :=")[1].split("%positive.")[0]
    assert data["fractions"] == [f"{a}/{d}" for a, d in re.findall(r"\((\d+),(\d+)\)", listing)]
    fractions = [tuple(map(int, f.split("/"))) for f in data["fractions"]]
    assert data["seed"] == "10"
    value = int(data["seed"])
    limit = 64
    end = 5**limit
    orbit = [value]
    for _ in range(200_000):
        for num, den in fractions:
            nxt, rem = divmod(value * num, den)
            if not rem:
                value = nxt
                orbit.append(nxt)
                break
        else:
            raise AssertionError(f"halt at {value}")
        if value == end:
            break
    assert value == end

    # https://oeis.org/A183132/b183132.txt (Alois P. Heinz, OEIS Foundation,
    # CC BY-SA 4.0): SHA-256 of the second column with one LF per term.
    table = "".join(f"{v}\n" for v in orbit[:10547]).encode("ascii")
    assert sha256(table).hexdigest() == "db905e3a23063d2d0d0959a88b8f51e7f64774c13452e5f79499d2a20c49ae7a"

    # Witnesses for the local replacement bound in proof.html.
    for i, j, x, y in [(46, 47, 1000, 500), (24, 25, 700, 300), (8, 9, 8281, 910),
                       (25, 27, 300, 1950), (50, 53, 900, 1260)]:
        assert (orbit[i], orbit[j]) == (x, y)

    positions = {x: i for i, x in enumerate(orbit)}
    assert len(positions) == len(orbit)
    for n in range(2, limit + 1):
        factor = next(d for d in range(2, n + 1) if n % d == 0)
        checkpoints = [5**(n - 1)]
        checkpoints.extend(7**n * 13**d for d in range(2, factor + 1))
        checkpoints.extend([2**factor * 5**n, 5**n])
        times = [positions[x] for x in checkpoints]
        assert times == sorted(times)

    outputs = [len(s) - 1 for x in orbit[1:] if (s := str(x)).rstrip("0") == "1" and x > 1]
    primes = [n for n in range(2, limit + 1) if all(n % d for d in range(2, isqrt(n) + 1))]
    assert outputs == primes
    print(f"PRIMEGAME: {len(orbit) - 1} steps, {len(outputs)} primes through {limit}, A183132 matches")


if __name__ == "__main__":
    main()
