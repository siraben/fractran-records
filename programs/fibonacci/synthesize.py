"""Optional discovery experiment, using z3-solver (tested with 4.16.0).

Fit a fixed schedule, not fixed row numbers. LOOP gives the lengths of
one store, copy and return iteration; GAP gives the lengths of the paths
after each loop. Change those tuples to try other schedules. The integer
program's correctness is proved separately in Proof.v, with no SMT oracle.
"""

from math import prod

from z3 import And, If, Implies, Int, Optimize, Or, SolverFor, sat, unsat


PRIMES = (2, 3, 11, 5, 7)  # x, y, z, two control coordinates
LOOP = (1, 3, 2)
GAP = (1, 1, 3)
DELTAS = ((-1, 0, 1), (1, -1, 1), (0, 1, -1))


def vector(name):
    return [Int(f"{name}_{p}") for p in PRIMES]


def constrain(solver, count):
    rows = [vector(f"row{i}") for i in range(count)]
    choices = []
    zero = [0] * len(PRIMES)
    # A rule applicable to 1 is needed; nothing after it would be used.
    solver.add(*[d >= 0 for d in rows[-1]])
    for row in rows[:-1]:
        solver.add(Or(*[d < 0 for d in row]))
    # Break the symmetry between the control primes.
    solver.add(rows[-1][3] >= rows[-1][4])

    def same(a, b):
        solver.add(*[x == y for x, y in zip(a, b)])

    def step(base, fixed, final=False):
        # Model the whole family base + arbitrary surplus in the other
        # coordinates. A chosen row must work with no surplus. Every earlier
        # row must still fail when all the surplus coordinates are large.
        i = len(choices)
        choice = Int(f"choice{i}")
        choices.append(choice)
        after = vector(f"after{i}")
        solver.add(choice >= 0, choice < count)
        for j, row in enumerate(rows):
            result = [x + d for x, d in zip(base, row)]
            solver.add(Implies(choice > j, Or(*[result[k] < 0 for k in fixed])))
            solver.add(Implies(choice == j, And(*[x == y for x, y in zip(after, result)])))
        solver.add(*[x >= 0 for x in after])
        if not final:
            solver.add(Or(*[x > 0 for x in after[2:]]))
        return after

    base = zero
    for source, delta in enumerate(DELTAS):
        # One iteration with exactly one source unit, above the fixed
        # offsets. It must restore all offsets and produce the data delta.
        before = base.copy()
        before[source] += 1
        state = before
        for _ in range(LOOP[source]):
            state = step(state, fixed=(3, 4))
        same(state, [x + d for x, d in zip(before, (*delta, 0, 0))])

        # On exit the source has only its fixed offset. The other two data
        # registers remain arbitrary; the one-time gap may alter offsets.
        for i in range(GAP[source]):
            final = source == 2 and i + 1 == GAP[source]
            base = step(base, fixed=(source, 3, 4), final=final)
    same(base, zero)
    return rows, choices


def fraction(deltas):
    num = prod(p**d for p, d in zip(PRIMES, deltas) if d > 0)
    den = prod(p**(-d) for p, d in zip(PRIMES, deltas) if d < 0)
    return f"{num}/{den}"


def main():
    # The infeasibility check concerns just this template. For the longer
    # listing use total absolute exponent change as a secondary objective.
    for count in (5, 6):
        solver = SolverFor("QF_LIA") if count == 5 else Optimize()
        rows, choices = constrain(solver, count)
        if count == 6:
            solver.minimize(sum(If(d < 0, -d, d) for row in rows for d in row))
            # Prefer the copy trigger first when tied.
            solver.minimize(choices[LOOP[0] + GAP[0]])
        result = solver.check()
        print(f"{count} rows: {result}")
        if result == unsat:
            continue
        if result != sat:
            raise RuntimeError(solver.reason_unknown())
        model = solver.model()
        print("row numbers:", *[model[v].as_long() + 1 for v in choices])
        for row in rows:
            print(fraction([model[d].as_long() for d in row]))


if __name__ == "__main__":
    main()
