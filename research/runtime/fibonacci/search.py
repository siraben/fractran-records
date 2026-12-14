"""Optional Z3 check of the fixed unit-transfer template (z3-solver 4.16.0)."""

from itertools import permutations
from math import prod
from pathlib import Path
import sys

import z3

from check import FASTER

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / 'programs' / 'fibonacci'))
import synthesize as template


def problem(gaps, primes=(3, 2, 11, 5, 7)):
    # Store threes, move twos to threes, return the saved threes to both.
    template.PRIMES = primes
    template.DELTAS = ((-1, 0, 1), (1, -1, 0), (1, 1, -1))
    template.LOOP = (1, 3, 2)
    template.GAP = gaps
    solver = z3.SolverFor('QF_LIA')
    rows, choices = template.constrain(solver, 6)
    # Rows 5, 6 are respectively the unconditional-on-controls store and
    # default. The other four rows are free, including row numbers in gaps.
    solver.add(choices[0] == 4, choices[1] == 5)
    return solver, rows


def weighted_bits(n):
    return (n**50).bit_length() - 1


def exclude_smaller(gaps, primes):
    limit = max(max(f) for f in FASTER) - 1
    solver, rows = problem(gaps, primes)
    sides = [[sign*d for d in row] for sign in (-1, 1) for row in rows]
    for side in sides:
        # Necessary condition: sum e_i floor(50 log2 p_i) <= floor(50 log2 limit).
        solver.add(sum(z3.If(d > 0, d * weighted_bits(p), 0)
                       for d, p in zip(side, primes)) <= weighted_bits(limit))
    while True:
        status = solver.check()
        if status == z3.unsat:
            return
        assert status == z3.sat, solver.reason_unknown()
        model = solver.model()
        # Resolve any rounding slack with exact integer products. Block only
        # vectors dominating a side that is already strictly over the limit.
        for side in sides:
            exps = [max(0, model.eval(d).as_long()) for d in side]
            if prod(p**e for p, e in zip(primes, exps)) > limit:
                solver.add(z3.Or(*[d < e for d, e in zip(side, exps) if e]))
                break
        else:
            raise AssertionError((gaps, primes, model))


def main():
    for total in (3, 4, 5):
        for i in range(1, total-1):
            for j in range(1, total-i):
                gaps = (i, j, total-i-j)
                solver, _ = problem(gaps)
                status = solver.check()
                print(gaps, status, flush=True)
                assert status in (z3.sat, z3.unsat)
                if status == z3.sat:
                    assert total == 5
                    for aux in permutations((5, 7, 11)):
                        exclude_smaller(gaps, (3, 2, *aux))
                    print('  no smaller maximum operand for any of 6 assignments')


if __name__ == '__main__':
    main()
