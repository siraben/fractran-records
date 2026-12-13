# A guide to the Rocq proof

[DirectTheorem.v](DirectTheorem.v) proves:

```coq
Theorem direct_self_interpretation (g:program) (n:Z) : 0<n ->
  (halts (guest direct_published) (direct_seed (tape g) n) <-> halts (guest g) n).
```

`program` is a list of pairs of positive integers. `guest` searches in
order for the first fraction a/d such that `(n*a) mod d = 0`, and returns
`Some ((n*a)/d)` or `None` if no fraction works. `halts` means some finite
number of applications leads to `None`. The theorem uses exactly this
integer semantics on both sides. It does not assume the guest terminates,
require reduced input fractions, or assert equality of the final integers.

`direct_published` contains the decimal fractions in the [listing](../README.md#the-program).
`direct_seventeen` checks their number, `direct_listing_exact` checks their
values, and `direct_input` checks the seed `3^12 · 5 · 11^F · 19^N`.

## Simulation

[Simulation.v](Simulation.v) uses an embedding of a source state into a
target state. For each source state satisfying an invariant, show that:

- A halt reaches a target halt along a finite path.
- A step to a new source state preserves the invariant and takes a **finite,
  nonempty** target path to the embedding of that new state.

The first direction, `lift_finite`, follows by induction on a terminating
source run. For `reflect_finite`, determinism forces the target run to follow
the simulated prefix. The prefix consumes at least one step, so induction on
the remaining length of the target run is valid. This strict decrease matters
for `[1/1]`: reaching the same integer is not a justification for doing no work.

## Reading the proof scripts

[Loops.v](Loops.v) provides a small Ltac vocabulary. For example, the
proof of `even_load` is `intros H. loop H body 2 exit 1 add 1 to t.`
Here `H : 0 <= p` supplies the induction counter. Each unit of P takes
two restored transitions (10 → 8 → 10) and adds one T. With P empty,
one transition exits to 12. These counts are checked, not assumed.

- `tick` evaluates the priority chain and proves the first enabled step.
- `loop` inducts over a counter, generalizing up to two accumulators.
- `count_at` applies `count_pass` to a specified register layout, leaving
  the increment and carry paths as the two local proof obligations.
- `useU` composes proved paths and checks that their endpoints agree.
- `finish_trial` composes both field proofs and splits commit from rejection.
- `check_modes` in [UnaryLink.v](UnaryLink.v) derives the finite case count
  from the width and checks each priority chain symbolically.

[Scan.v](Scan.v) packages the list induction and the conversion from the
quotient/remainder invariant to integer division. A machine supplies an empty
tape proof and a `trial` lemma for a single positive fraction. The same
simulation theorem then covers all program lengths.

## From guest scans to the 17 fractions

1. [Semantics.v](Semantics.v) defines the integer semantics. [UnaryTape.v](UnaryTape.v)
   defines the encoding by `marks k s = (2*s+1)*2^k`, which appends one
   separator and k zeroes to the binary suffix s. The empty tape is zero.
2. [DirectPaths.v](DirectPaths.v) uses induction on register counts to prove
   the transfer loops. `even_field` counts denominator marks. `add_units`
   preserves the quotient and remainder while moving B to X. `odd_field`
   applies that lemma once per numerator mark, each time processing N units.
3. [DirectScan.v](DirectScan.v) proves `direct_success` and `direct_failure`.
   The former rewinds and installs the quotient; the latter keeps X and loads
   the suffix. `direct_trial` combines these paths with the field lemmas. `direct_scan`
   specializes the shared list induction. A successful scan passes through
   mode 1, distinct from the initial mode 12.
   `direct_machine_correct` then applies the simulation theorem.
4. [DirectMachine.v](DirectMachine.v) contains the exact signed listing and
   a mode-specialized priority chain. `direct_modes` in [DirectTheorem.v](DirectTheorem.v)
   checks the specialization for all 14 modes with symbolic data counters.
   [UnaryLink.v](UnaryLink.v) proves that restoration ends: the sum of the
   exponents of 2 and 7 decreases. The raw vectors use one inert coordinate
   for prime 41; it is zero in the input and in every fraction.
5. [Raw.v](Raw.v) defines ordered vector execution. [Integer.v](Integer.v)
   proves coprimality, [Product.v](Product.v) the multiplication law, and
   [Arithmetic.v](Arithmetic.v) that nonnegative exponents correspond to
   integer divisibility with the correct quotient. `integer_bridge` in
   [UnaryLink.v](UnaryLink.v) applies the simulation theorem to both the
   restoration and the integer layers. The final proof composes the results.

## Reproduce

Run `nix flake check` from the repository root, or use the development shell:

```sh
nix develop
make clean
make -j2 all
rocqchk -silent -Q proof Fractran Fractran.DirectTheorem
```

`Print Assumptions direct_self_interpretation` reports `Closed under the
global context`. `make regen` regenerates `DirectMachine.v` from the source
rules and README. `make check` compares the generated file, compiles the
proofs, runs `rocqchk` and tests the executable implementations. The theorem
does not rely on the Python or browser accelerators, the prime search or a
finite test suite. It concerns this particular unary encoding, not minimality.
