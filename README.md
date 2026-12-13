# FRACTRAN Records

[Program gallery](https://siraben.github.io/fractran-records/) · [Step through a program](https://siraben.github.io/fractran-records/evaluate.html) · [Self-interpreter proof](https://siraben.github.io/fractran-records/interpreter.html#proof)

FRACTRAN starts with a positive integer and an ordered list of positive
fractions. Multiply by the first fraction that gives an integer, then start
again at the left. If none works, halt.

The gallery gives the ordered fractions, an interactive flowchart and a proof for each entry. The stated counts refer to particular input and output conventions; no global minimality is assumed.

## Self-interpreter

The 14 fractions below run another FRACTRAN program, the guest. Given the
encoded guest and input, the interpreter halts if and only if the guest
halts. Their final integers need not agree.

## Input

Let `d` be the least common multiple of the denominators as written.
Write each guest fraction `a/b` as `k/d`, where `k = a(d/b)`. Encode it
as a one followed by `k` zero bits. Concatenate the blocks in reverse list
order and read the result as a binary integer `F`. For the empty program
use `d = 1` and `F = 0`.

For example, `[3/2, 1/5]` becomes `[15/10, 2/10]`. The tape is
`100 1000000000000000`, so `F = 294912`. For guest input `N > 0`, start at

```
7^8 · 11 · 17^F · 29^N · 37^(d−1)
```

```python
from program import encode
f, d = encode([(3, 2), (1, 5)])  # (294912, 10)
```

The tape uses unary numerators. Relatively prime denominators can make
it very large. Whether this encoding qualifies under
[Bubbler's challenge](https://codegolf.stackexchange.com/q/204779) is unresolved.

## The program

```
2/3, 7/5, 5637357/62001023, 390625/74942413, 47265625/98001617,
3046875/47765494, 18225/90944, 20401875/32692016, 53015625/883568,
37282275/22957088, 265625/27104, 139725/20384, 1485/304, 375/2401
```

## How it works

Each prime exponent is a counter. The interpreter reads the tape from the
right. Each zero tells it to count another `N` units into a running division
by `d`. A one ends the trial. At `N = 5`, the first trial counts 75 units.
Dividing by 10 gives 7 with remainder 5. The interpreter discards the 7 and
tries the next fraction on the original 5. Two passes of five units give
exactly 1, so it restarts the guest at 1. Neither fraction works there.

[CONTROL.md](CONTROL.md) traces the reader and the shared remainder reset.
[program.py](program.py) gives the fractions as changes to prime exponents.

## Verification

[SharedTheorem.v](proof/SharedTheorem.v) proves halting equivalence for every
finite guest program and positive input. It checks the decimal listing and
seed above. See the [proof guide](proof/README.md) for the simulation argument.

```sh
python3 program.py       # print the fractions
python3 verify.py        # compare with direct guest execution
python3 compact.py       # search prime assignments
nix flake check          # run tests, compile the proof and run rocqchk
nix develop              # shell for make check
```

## Prime assignment

For these exponent changes, [compact.py](compact.py) minimizes the largest
numerator or denominator, breaking ties by total decimal digits and then by
sum. The maximum is 98,001,617. The 28 integers occupy 156 digits. This
search excludes the input integer and does not establish a minimum fraction count.

Renaming primes consistently preserves every divisibility test and update.
It suffices to try the twelve smallest primes: a larger one could be replaced
by an unused smaller one. For each partially assigned numerator or denominator,
pair its largest remaining exponents with the smallest unused primes. Swapping
an inverted pair cannot increase the product, so this bounds that side from
below. If the bounds already rule out an improvement, the search skips the
remaining assignments in that branch.

## Site and attribution

GitHub Pages serves `docs/` from `main`. Preview with `python3 -m http.server -d docs`.
Run `python3 gallery.py` after editing `site/interpreter.html`, a program’s
`proof.html` or its `program.json`. The articles use LaTeX expressions
rendered locally with [KaTeX](docs/vendor/katex/LICENSE) 0.16.28 (WOFF2 fonts).
Flowcharts use the notation in [Conway’s 1987 paper, §7](https://www.cs.unc.edu/~stotts/COMP210-s23/madMath/Conway87.pdf#page=10).

The control intervals follow [benrg's construction](https://codegolf.stackexchange.com/a/246682).
This adaptation uses a common denominator, unary numerators, a shared remainder
reset and a different prime assignment. [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/).
