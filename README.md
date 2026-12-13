# A 16-fraction FRACTRAN self-interpreter

[Evaluator](https://siraben.github.io/fractran-self-interp/evaluate.html) · [Proof (PDF)](docs/fractran-proof.pdf) · [LaTeX](docs/fractran-proof.tex) · [Coq theorem](proof/SharedTheorem.v)

A FRACTRAN program tries its fractions in order. It multiplies the current
integer by the first fraction that gives an integer, then starts again at the
beginning of the list. If none works, it halts.

The 16 fractions below take another FRACTRAN program and its input, encoded
in a single integer. They halt if and only if that program halts. The two
final integers need not agree.

## Input

Write each fraction `a/d` as a `1`, then `a` zeroes, another `1`, then `d`
zeroes. Concatenate the blocks in reverse order and read the result in base
two. Call this integer F. The empty list has F = 0. For guest input N > 0,
start the interpreter at

```
2 · 7^13 · 19 · 17^F · 31^N
```

For example, `3/2` gives `1|000|1|00`, or 68. The program `[3/2, 1/5]`
gives `10100000 1000100`, or 20548. At N = 5, the first trial fails because
15 leaves remainder 1 on division by 2. The second succeeds, producing 1.
Neither fraction works at 1, so the program halts.

The fields are unary: a value k takes k zeroes. Whether this counts as base 1
under [Bubbler's challenge](https://codegolf.stackexchange.com/q/204779) is
an open question about the rules. The proof uses the encoding specified here.

## The program

```
2/3, 7/5, 497265623613/1949644168598, 3662109375/2519114270582,
1322021484375/3294226353838, 17138671875/490377032264, 13286025/6221824,
1318359375/1914052287224, 38648390625/83818794752, 885498046875/692717312,
286301536875/160205169152, 830078125/99624448, 392805703125/318391808,
848829375/31962112, 115425/4736, 5625/117649
```

## How it works

The exponent of each prime acts as a counter. Reading a zero in the numerator
means counting N units into a running division. For `3/2` at 5, three passes
through the input give quotient and remainder pairs `(2,1)`, `(5,0)`, `(7,1)`.
Only the last pair decides whether the fraction applies.

On a carry the machine needs to reset the remainder and keep the quotient.
On a failed trial it needs to reset the remainder and discard the quotient.
Both operations start with fraction 3. The difference is where the tape
reader sends control next. [CONTROL.md](CONTROL.md) traces both paths using
the [factored listing](program.py).

## Verification

[SharedTheorem.v](proof/SharedTheorem.v) proves halting equivalence for every
finite list of positive fractions and every positive input. It checks the
decimal listing and seed above. The [proof guide](proof/README.md) explains
the simulation argument and the Ltac scripts.

```sh
python3 program.py       # print the fractions
python3 verify.py        # compare with direct guest execution
python3 compact.py       # search prime assignments
nix flake check          # run tests, compile the proof and run rocqchk
nix develop              # shell for make check
```

## Prime assignment

`python3 program.py --pack-control` uses [three control primes](CONTROL.md#three-control-primes)
instead of four. This saves one prime but makes the numerators larger.
The decimal listing above and the browser use four.

Renaming primes consistently preserves every divisibility test and update.
For this set of exponent changes, [compact.py](compact.py) minimizes the
largest numerator or denominator, breaking ties by total decimal digits and
then by sum. The maximum is 3,294,226,353,838. The 32 integers occupy 281
digits. The search excludes the input integer.

It suffices to try the twelve smallest primes: a larger one could be replaced
by an unused smaller one. For each partially assigned numerator or denominator,
pair its largest remaining exponents with the smallest unused primes. Swapping
an inverted pair cannot increase the product, so this bounds that side from
below. If the bounds already rule out an improvement, the search skips the
remaining assignments in that branch. This argument says nothing about the
minimum number of fractions.

## Site and attribution

GitHub Pages serves `docs/` from `main`. Preview with `python3 -m http.server -d docs`.
To rebuild the PDF, run `cd docs && nix shell nixpkgs#tectonic -c tectonic --keep-logs fractran-proof.tex`.

The control intervals follow [benrg's construction](https://codegolf.stackexchange.com/a/246682).
This adaptation uses unary fields, a shared remainder reset and a different
prime assignment. [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/).
