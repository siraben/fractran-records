# Checking the interpreter in Rocq

From the repository root, `nix flake check` runs the tests, compiles the
proof and runs `rocqchk`. For an incremental build, use `nix develop` and
`make check`. After changing `program.py` or the decimal listing, run
`make regen` and review `proof/SharedMachine.v`.

[SharedTheorem.v](SharedTheorem.v) proves

```coq
Theorem shared_self_interpretation (g:program) (n:Z) : 0<n ->
  (halts (guest shared_published) (shared_seed (divisor g) (tape (divisor g) g) n)
   <-> halts (guest g) n).
```

Both sides use [Semantics.v](Semantics.v): `guest` takes the first integral
product or returns `None`, and `halts` means that a finite run reaches such
a state. The proof does not require the final integers to match.

## From the guest to the counters

1. [UnaryTape.v](UnaryTape.v) defines `divisor` as the LCM of the denominators
   and `tape` as one unary field per scaled numerator. The empty list has
   divisor 1 and tape 0. [Scan.v](Scan.v) proves `scaled_division`: scaling
   numerator and denominator by the same positive integer preserves the
   quotient and the test for zero remainder.
2. [SharedPaths.v](SharedPaths.v) proves that `field_n` counts `n*k` units
   for a field with k marks. The `tick` tactic follows the first applicable
   row. `loop` proves a counted iteration, for example
   `loop H body 2 exit 1 add 1 to t` for the reload path 4→3→4 followed by
   4→5. `count_at` applies the division induction in [Loops.v](Loops.v).
3. [SharedScan.v](SharedScan.v) proves the two outcomes of `shared_trial`.
   A successful trial takes a nonempty path back to the full tape with the
   quotient. A rejection restores the divisor and preserves the original
   input for the shorter suffix. `shared_empty` accounts for the final
   transfer of X to B before halting. [Scan.v](Scan.v) combines these
   results by induction on the list.
4. [Simulation.v](Simulation.v) lifts a step simulation to halting equivalence.
   Each simulated guest step costs at least one interpreter step, so the
   reverse implication follows by induction on the length of a halting run.

## Counting literal steps

[Timed.v](Timed.v) defines `elapsed` for unit steps and `paid` for weighted paths. The generated `shared_price` charges one for the selected row plus one per factor of 3 and 5 that must be restored. `check_modes` verifies the price against the selected exponent vector. `normalize` counts the restorations, and `timed_bridge` translates the entire bill to `stops` on the actual integer listing.

[SharedScan.v](SharedScan.v) proves `scan_time` for each prefix of attempted fractions. The induction `bills_exact` includes the final unsuccessful scan; `interpreter_bound` sandwiches the total including initialization between 8 and 74 times `volume`. [SharedTheorem.v](SharedTheorem.v) gives the exact connection for a guest taking `fuel` successful steps:

```coq
Theorem interpreter_runtime g n fuel : 0<n -> stops (guest g) fuel n ->
  stops (guest shared_published) (Z.to_nat (interpreter_cost g n fuel))
    (shared_seed (divisor g) (tape (divisor g) g) n).
```

## From the counters to the decimal fractions

[Raw.v](Raw.v), [Integer.v](Integer.v), [Product.v](Product.v) and
[Arithmetic.v](Arithmetic.v) relate signed exponent changes to ordinary
integer divisibility and multiplication. [UnaryLink.v](UnaryLink.v) proves
that the first two fractions restore the control factor. The sum of the
exponents of 3 and 5 decreases on every restoration step.

[generate.py](generate.py) generates the restored-mode dispatch and signed
vectors from the Python rules, and separately reads the decimal fractions
from the [README](../README.md#the-program). `check_modes` checks all nine
modes with symbolic data counters. `shared_listing_exact` checks the decimal
values, `fourteen` checks the length and `shared_input` checks the seed.
`Print Assumptions shared_self_interpretation` reports `Closed under the global context`.
