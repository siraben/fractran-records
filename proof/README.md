# Reading the Coq proof

[SharedTheorem.v](SharedTheorem.v) states the result in terms of integers:

```coq
Theorem shared_self_interpretation (g:program) (n:Z) : 0<n ->
  (halts (guest shared_published) (shared_seed (tape g) n) <-> halts (guest g) n).
```

`program` is a list of pairs of positive integers. For each `(a,d)` in order,
`guest` tests whether `(n*a) mod d = 0`. It returns the first integral product
or `None` if there is none. `halts` means a finite run reaches `None`.
The same `guest` function appears on both sides.

`shared_published` contains the [decimal listing](../README.md#the-program).
`shared_listing_exact` checks its values, `sixteen` checks its length, and
`shared_input` checks the seed `2 · 7^13 · 19 · 17^F · 31^N`.

## What the induction counts

[Simulation.v](Simulation.v) associates each source state with a target
state. A source halt must lead to a target halt in finitely many steps.
Each source step must take a finite, **nonempty** target path to the next
associated state.

For `lift_finite`, induct on the length of a terminating source execution.
For `reflect_finite`, induct on the length of a terminating target execution.
Determinism forces the target to follow the simulated prefix. The prefix
consumes at least one step, leaving strictly fewer steps for the induction.
A guest such as `[1/1]` returns to the same integer, so comparing the two
integers alone would not establish progress.

## Following a carry through the proof

In [SharedPaths.v](SharedPaths.v), `restore_divisor` has this proof:

```coq
Proof. intros P C H. loop H body 3 exit 3 add 2 to z. Qed.
```

Here H says that the remainder is nonnegative. One iteration takes three
restored-mode steps, 2→13→11→2. It consumes one remainder unit and adds two
to the divisor countdown z. At zero, three steps 2→4→6→8 return to division.
The tactic checks the priority chain at every step. The bounds on P and C
ensure the temporary loan and its repayment are legal.

[Loops.v](Loops.v) defines `tick` for one step, `loop` for counter induction,
and `count_at` for the two cases of `count_pass`: increment and carry.
`useU` in [UnaryTape.v](UnaryTape.v) composes paths after checking their
endpoints. In [SharedScan.v](SharedScan.v), `finish_trial` composes the
field paths and leaves two goals, one for success and one for failure.

## From a guest program to the printed fractions

1. [UnaryTape.v](UnaryTape.v) encodes a field of length k after suffix s as
   `(2*s+1)*2^k`. [SharedPaths.v](SharedPaths.v) proves how `field_d` and
   `field_n` process these runs, with N units counted per numerator mark.
2. [SharedScan.v](SharedScan.v) proves the two paths after division. On
   rejection the machine erases Y in mode 12. During a carry the path goes
   through 11 instead. [Scan.v](Scan.v) turns the trial lemma into a scan
   of the entire list. `shared_boot` accounts for the initial load.
3. [SharedMachine.v](SharedMachine.v) gives the signed listing and the
   transition function for restored states. `check_modes` in
   [UnaryLink.v](UnaryLink.v) checks all 15 modes with symbolic data
   counters. Each restoration consumes one factor of 3 or 5. The proof's
   spare coordinate for prime 41 stays zero.
4. [Raw.v](Raw.v) defines vector execution. [Integer.v](Integer.v) proves
   coprimality, [Product.v](Product.v) the multiplication law, and
   [Arithmetic.v](Arithmetic.v) the correspondence between exponent guards
   and integer division. `integer_bridge` applies the simulation argument
   to restoration and the integer semantics.

## Reproduce

Run `nix flake check` in the repository root, or:

```sh
nix develop
make clean
make -j2 all
rocqchk -silent -Q proof Fractran Fractran.SharedTheorem
```

`Print Assumptions shared_self_interpretation` reports `Closed under the
global context`. `make regen` rebuilds `SharedMachine.v` from the source
rules and README listing. `make check` compares the files, checks the proof
and runs the Python and JavaScript tests. The theorem does not rely on the
simulators, the prime search or any finite set of examples.
