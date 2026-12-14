# FRACTRAN Records

[Program gallery](https://siraben.github.io/fractran-records/) · [Step through a program](https://siraben.github.io/fractran-records/evaluate.html) · [Self-interpreter proof](https://siraben.github.io/fractran-records/interpreter.html#proof)

FRACTRAN starts with a positive integer and an ordered list of positive
fractions. Multiply by the first fraction that gives an integer, then start
again at the left. If none works, halt.

The [gallery](https://siraben.github.io/fractran-records/) shows each ordered listing in prime factors on a continuous Conway-style diagram. Drag to pan, zoom in or fit the whole program. Each article includes a mathematical proof and a decimal listing. Choose a starting input and use **Next output** to run to the next observation, halt or one million steps. Switch to **Control node** to see the priority tests at the current integer.

The timeline plots prime exponents and lets you seek to any recorded multiplication. **Nearby steps** shows up to 128 consecutive steps rather than sampling the whole run. Each register has its own scale. **Reset** rewinds, **Latest** returns to the frontier, and loading a new input clears the run. The interpreter records the period and exponent changes of skipped blocks so you can inspect a step inside an accelerated scan. Dotted boxes group related control states in the flowchart and adjacent instructions in priority order.

| Program | Reference → current | What the Rocq proof checks |
|---|---:|---|
| [Prime generator](https://siraben.github.io/fractran-records/primegame.html) | 9 → [8](programs/primegame/Proof.v) | All positive powers of ten after the seed, and nonhalting |
| [Hamming weight](https://siraben.github.io/fractran-records/hamming.html) | 7 → [5](programs/hamming/Proof.v) | Output and exact running time for every natural number |
| [Fibonacci pairs](https://siraben.github.io/fractran-records/fibonacci.html) | 11 → [6](programs/fibonacci/Proof.v) | First return from any pair and the infinite output stream |
| [Greatest common divisor](https://siraben.github.io/fractran-records/gcd.html) | [8](programs/gcd/Proof.v)² | Exact halt, a global lower bound of four and a restricted bound of eight |
| [ROOTGAME](https://siraben.github.io/fractran-records/rootgame.html) | 59 → [12](programs/rootgame/Proof.v) | Exact integer square root modulo ten and halt for every digit index |
| [Self-interpreter](https://siraben.github.io/fractran-records/interpreter.html) | 24 → [14](proof/SharedTheorem.v)¹ | Halting equivalence for all guests and positive inputs |
| [PIGAME](https://siraben.github.io/fractran-records/pigame.html) | 40 → [22](programs/pigame/Proof.v) | First power of two, finite Wallis quotient and subsequent outputs |

¹ The interpreter uses a different input encoding from [benrg’s 24-fraction program](https://codegolf.stackexchange.com/a/246682).

² Eight is minimal under the [comparison and reload conditions](https://siraben.github.io/fractran-records/gcd.html#minimality). Global minimality is open.

For PIGAME the [article](https://siraben.github.io/fractran-records/pigame.html#proof) proves the analytic comparison with π separately. Counts refer to the specified input and output conventions. None is a claim of global minimality.

## Eight fractions for the primes

Start at 10. After the seed, record the exponent whenever the **entire** integer is a positive power of 10.

```
27/1886500, 26950/9, 507/26950, 5/39039,
42/13, 766584/1375, 1/2, 4719/1
```

The first three hits are 100, 1000 and 100000 at steps 15, 105 and 500.
This uses one fewer fraction than [Kilminster’s nine](https://oeis.org/A183132)
under the same convention. The last fraction always applies if reached.
The [search notes](programs/prime-search/EIGHT.md) explain how five rules share
three loops. The [formal proof](programs/primegame/Proof.v) checks the exact
integer orbit, including the absence of spurious outputs.

```sh
python3 programs/prime-search/eight.py       # symbolic paths and a million literal steps
python3 programs/prime-search/synthesize.py  # reconstruct the chosen control walk
```

## ROOTGAME

Start at `173 · 2^n` for digit `n` of √2, counting the units digit as zero.
Subtracting successive odd numbers from `2 · 100^n` counts exactly
`floor(10^n · √2)` complete subtractions. The program halts at `2^d`,
where `d` is the last decimal digit of that count. The [proof](https://siraben.github.io/fractran-records/rootgame.html#proof)
explains why a square modulo 9 lets the machine reuse its refill loop for cleanup.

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
it very large.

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

`nix flake check` runs the Python and Node tests, checks the generated pages,
compiles all seven formalizations and checks them independently with `rocqchk`.
The optional synthesis and exhaustive search programs are separate from this check.

For the interpreter, [SharedTheorem.v](proof/SharedTheorem.v) proves halting equivalence for every
finite guest program and positive input. It checks the decimal listing and
seed above. See the [proof guide](proof/README.md) for the simulation argument.

```sh
python3 program.py       # print the fractions
python3 verify.py        # compare with direct guest execution
python3 compact.py       # search interpreter prime assignments
python3 compact.py --pigame  # search with input primes 2 and 89 fixed
nix flake check          # run tests, compile the proof and run rocqchk
nix develop              # shell for make check
```

## Prime assignment

For the interpreter’s exponent changes, [compact.py](compact.py) minimizes the largest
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

For PIGAME, both input primes 2 and 89 stay fixed. The largest numerator is
`3^7 · 5^6 · 7^5 · 11^4 = 8,408,717,260,453,125`. The 22 fractions use 227
decimal digits in total, optimal among assignments with that maximum and
those fixed primes.

## Site and attribution

GitHub Pages serves `docs/` from `main`. Preview with `python3 -m http.server -d docs`.
For an optional layout check, run `node test_diagrams.mjs` with Chromium on
`PATH` or set `CHROMIUM` to its executable. It checks SVG text bounds,
arrow clearance and label overlap in the gallery and guest evaluator.
Run `python3 gallery.py` after editing `site/interpreter.html`, a program’s
`proof.html` or its `program.json`. The generator uses Node.js and the vendored
[KaTeX](docs/vendor/katex/LICENSE) 0.16.28 to typeset the gallery and article
introductions as native MathML. The proofs use KaTeX in the browser.
Flowcharts use the notation in [Conway’s 1987 paper, §7](https://www.cs.unc.edu/~stotts/COMP210-s23/madMath/Conway87.pdf#page=10).

The control intervals follow [benrg's construction](https://codegolf.stackexchange.com/a/246682).
This adaptation uses a common denominator, unary numerators, a shared remainder
reset and a different prime assignment. [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/).
