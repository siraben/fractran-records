# Simulation proof in Coq / Rocq

The final statement in [Theorem.v](Theorem.v) is:

```coq
Theorem fractran_self_interpretation (g:program) (n:Z) : 0<n ->
  (halts (guest published) (seed_number (encode g) n) <-> halts (guest g) n).
```

`program` is a list of pairs of positive binary integers. `guest` scans in
order, testing `(n*a) mod d = 0` and returning `(n*a)/d` at the first
success. `None` means no fraction applies. `halts` means some finite number
of applications reaches `None`. Thus the same definition handles the guest
and the interpreter. Neither reduction to lowest terms nor termination is
assumed. The theorem is about halting, not equality of output values, speed,
or a lower bound on program length.

`published` is the literal list from the root README. `nineteen` proves
its length and `exact_listing` checks its equality to the ordered fractions
constructed from the signed prime exponents. The seed is
`11^F * 37^n * 2^2 * 5^36 * 13^5 * 19^2`. `encode` uses the binary
constructors of each positive integer to place digits at the low end of a
base-three tape, separated by 2. The empty program encodes to zero.

## Why a terminating simulation works in both directions

We use finite paths, not a timeout or a decision procedure for divergence.
A scan starting with the complete tape either reaches an interpreter halt
(if the guest has no successor), or takes **at least one** interpreter step
and returns to the complete tape with the exact next guest value. The
nonempty condition matters for self-loops such as `[1/1]`: a simulation
that allowed zero steps could mistakenly relate a loop to a halted state.

Forward correctness follows by induction on a finite guest execution.
Backward correctness follows by strong induction on the length of a finite
interpreter execution. Determinism and the nonempty path strictly reduce
that length at each successful guest step. No assumption that the guest
halts is made in the scan lemma.

## Proof map

1. [Machine.v](Machine.v) defines the signed listing, published integers,
   and a mode-specialized transition function `next`. [Paths.v](Paths.v)
   proves finite execution of the individual transfer loops, including
   carry/reset and weighted addition with a quotient/remainder invariant.
2. [Fields.v](Fields.v) proves binary field decoding by induction over
   digits. The numerator lemma proves the stronger bound `w*(a+1) <= b`
   on the spent weight. This supplies the surplus needed to erase Y.
3. [Restart.v](Restart.v) verifies cancellation, restoration, and rewind
   on both paths. [Correct.v](Correct.v) composes these into `simulate_scan`
   and the two inductions described above.
4. [Raw.v](Raw.v) defines ordered fraction application on signed exponent
   vectors. `linked` checks the generated priority chains for all 39 modes
   and **symbolic** data registers. [Interpreter.v](Interpreter.v) proves
   restoration terminates by decreasing the sum of the exponents of 3 and
   7, then transfers halting equivalence to the raw 19 rules.
5. [Integer.v](Integer.v) proves coprimality of the constructed numerator
   and denominator. [Product.v](Product.v) proves the multiplication law and
   connects the guards to nonnegative exponents. [Theorem.v](Theorem.v)
   proves the integer divisibility test is equivalent to those guards, the
   resulting quotient is exact, and the integer and raw runs have identical
   step counts. It then instantiates the simulation at the numeric seed.

## Two 17-fraction proofs

The two unary interpreters have their own exact listings, control graphs,
scan lemmas and end-to-end theorems. They use the same `guest` and `halts`
as the positional proof. [UnaryTape.v](UnaryTape.v) defines a shared `tape`:
appending a field of value k to suffix s computes `(2*s+1)*2^k`, i.e. one
separator followed by k zeroes. Both quantify over all finite guest programs
and every positive integer input. Neither requires that the guest terminate.

**Paired reader.** [UnaryPaths.v](UnaryPaths.v) checks the borrowed separator
and the mode-17 guard that distinguishes a carry from a failed division.
[UnaryFields.v](UnaryFields.v) proves that each numerator mark contributes N
and that B still contains N at the end. [UnaryScan.v](UnaryScan.v) uses that
fact to roll back a failed trial and proves `scanU` and the initial loading
path. [UnaryTheorem.v](UnaryTheorem.v) concludes:

```coq
Theorem unary_self_interpretation (g:program) (n:Z) : 0<n ->
  (halts (guest unary_published) (unary_seed (tape g) n) <-> halts (guest g) n).
```

**Direct reader.** [DirectPaths.v](DirectPaths.v) proves the pairwise
reader and the transfer from X to B and back. [DirectScan.v](DirectScan.v)
proves that rejection preserves X and acceptance replaces it with Y, then
establishes `direct_scan`. There is no initial loading loop.
[DirectTheorem.v](DirectTheorem.v) concludes:

```coq
Theorem direct_self_interpretation (g:program) (n:Z) : 0<n ->
  (halts (guest direct_published) (direct_seed (tape g) n) <-> halts (guest g) n).
```

[Simulation.v](Simulation.v) proves that a finite positive-step simulation
reflects and preserves halting. [UnaryLink.v](UnaryLink.v) applies it to
restoration and the shared integer semantics. The two final files separately
check all control modes, input factorizations, decimal fraction lists and
lengths. The direct listing excludes the optional 18th loop signal. These
proofs do not claim that a contest accepts unary fields as positional notation.

## Reproduce

From the repository root, `nix flake check` builds and rechecks the proof
and runs the executable tests. `nix build` produces the compiled `.vo`
files. For development:

```sh
nix develop
make clean
make -j2 all
rocqchk -silent -Q proof Fractran Fractran.Theorem Fractran.UnaryTheorem Fractran.DirectTheorem
```

`Print Assumptions` on each of the three theorems should report `Closed under
the global context`. No Python simulator, cycle detector or finite test suite
is an assumption of the theorem. `make regen` regenerates `Machine.v`, `UnaryMachine.v` and `DirectMachine.v`
from their respective source programs and printed listings. `make check` checks that the
committed file is up to date, compiles the proofs, runs `rocqchk`, and runs
the Python tests. The Coq source is self-contained once generated; the
specialization and numerical listing are checked inside the proof.
