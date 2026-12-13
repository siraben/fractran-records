# A 17-fraction FRACTRAN self-interpreter

[Try the evaluator](https://siraben.github.io/fractran-self-interp/evaluate.html) · [Illustrated proof](docs/fractran-proof.pdf) · [LaTeX](docs/fractran-proof.tex) · [Rocq theorem](proof/DirectTheorem.v)

One fixed list of 17 fractions interprets any finite list of positive
fractions. It **halts if and only if the guest halts**. The final integer need
not equal the guest's output. This is ordinary FRACTRAN: there is no special
termination signal, external decoder during execution, or extra instruction.

A field encodes a positive integer by the length of a run of zeroes.
For each zero of the numerator, the interpreter counts the guest integer
into a running division. It stores the quotient and remainder, not the product.

## Encoding

For each fraction `a/d`, write a `1`, then **a zeroes**, another `1`, then
**d zeroes**. Concatenate these blocks in reverse fraction order and read the
result in base two. Call the resulting integer F. For an empty program F = 0.
For any positive guest input N, run the following list starting on

```
3^12 · 5 · 11^F · 19^N
```

For example `[3/2]` becomes `1|000|1|00` = `1000100₂` = 68. At N = 5 the
interpreter computes 15 = 2 × 7 + 1. Since the remainder is nonzero and there
are no more fractions, it halts. With `[3/2, 1/5]` the code is 20548; the
second trial succeeds and the guest restarts at 1, where both trials fail.

This is a binary tape of **unary fields**, not positional binary numbers.
A value k costs k marks. The [original challenge](https://codegolf.stackexchange.com/q/204779)
does not explicitly settle whether unary qualifies as base 1. The theorem
is about this precise encoding, not contest eligibility or minimality.

## The program

```
3/2, 5/7, 52706752/13623046875, 7909306972/8349609375,
87002376692/7470703125, 12267496528/4587890625, 52706752/1651640625,
1272491584/353109375, 52706752/9625078125, 59107328/17214259725,
8297548672/101859525, 2576384/64304361, 67229109262/75996063,
652940288/98316585, 188416/30292137, 137984/2184813, 8/75
```

[program.py](program.py) is the factored listing. [CONTROL.md](CONTROL.md)
explains the reader, arithmetic and control flow. [The proof guide](proof/README.md)
connects the argument to the Coq / Rocq files.

## Prime assignment

All 12 active primes can be renamed together without changing which row
fires. [compact.py](compact.py) minimizes the largest numerator or denominator,
then the total decimal digits in the 34 integers, then their sum. The largest
integer is **87,002,376,692**. The listing contains 259 decimal digits,
excluding punctuation. The objective does not include the encoded input.

The search is exhaustive by branch and bound. A larger prime outside the first
12 could always be replaced by a smaller unused one. For a partially assigned
numerator or denominator, pairing the highest remaining powers with the
smallest available primes minimizes that side alone: swapping an inverted
pair cannot increase the product. These independent minima lower-bound all
three objective components. The search skips a subtree only if its bound
cannot improve the best complete assignment. This is an optimization of the
fixed exponent vectors, not a proof that 17 fractions are necessary.

## Reproduce

```sh
python3 program.py       # print the 17 fractions
python3 verify.py        # compare 771 halting or cyclic cases
python3 compact.py       # reproduce the prime assignment
nix flake check          # regenerate and compare listings, test, compile, rocqchk
nix develop              # interactive shell; run make check inside
```

The [formal theorem](proof/DirectTheorem.v) checks the exact decimal listing
and input above using the same integer semantics for interpreter and guest.
It does not assume correctness of the Python or JavaScript simulators, or
certify the size search. The browser's **Step** applies one raw fraction.
**Next digit** and **Next scan** use exact BigInt counters and skip repetitions
while priority guards remain valid. **Back** undoes one click.

GitHub Pages serves `docs/` from `main`. Preview with `python3 -m http.server -d docs`.
Rebuild the PDF with `cd docs && nix shell nixpkgs#tectonic -c tectonic --keep-logs fractran-proof.tex`.

## Attribution

Adapted from [benrg's answer](https://codegolf.stackexchange.com/a/246682),
including the interval-mode technique. Changes include unary encoding,
direct loading, integrated division and the assignment of primes.
[CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/).
