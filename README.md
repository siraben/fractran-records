# A 19-fraction FRACTRAN self-interpreter

[Step-by-step evaluator](https://siraben.github.io/fractran-self-interp/evaluate.html) · [Explanation](https://siraben.github.io/fractran-self-interp/) · [Illustrated proof (PDF)](docs/fractran-proof.pdf) · [LaTeX source](docs/fractran-proof.tex) · [Formal proof](proof/README.md)

This improves on [benrg's 24 fractions](https://codegolf.stackexchange.com/a/246682)
for [Bubbler's Code Golf challenge](https://codegolf.stackexchange.com/q/204779).
The interpreter halts **if and only if** the guest halts. It need not return
the same output. I don't know whether 19 is minimal.

The latest saving comes from **using a spent place value to erase a rejected
quotient**. At the end of a k-bit numerator a, the interpreter still holds
`B = N·2^k`. This is always larger than `Y = floor(N·a/d)`, even when the
fraction would increase N. So cancelling one B against each Y always works.
On success the same cancellation rule discards the old state without touching
the new quotient. See [CONTROL.md](CONTROL.md) for the proof and mode graph.

## Two verified 17-fraction alternatives

Both use a binary tape of unary run lengths rather than positional binary
fields. They halt normally and have separate machine-checked proofs. Whether
unary meets the original challenge's base requirement is unclear, so the
19-fraction positional result remains separate.

| Unary variant | Exact input (F = unary tape, N = guest state) | Listing and argument | Rocq theorem |
|---|---|---|---|
| Paired reader | `11^F · 37^N · 2 · 5^16 · 13 · 19^2` | [unary.py](unary.py) · [proof](UNARY.md) | [unary_self_interpretation](proof/UnaryTheorem.v) |
| Direct reader | `2^12 · 5 · 13^F · 17^N` | [17-rule prefix](quasi/program.py) · [proof](quasi/README.md) | [direct_self_interpretation](proof/DirectTheorem.v) |

The optional 18th rule in `quasi/` changes a halt into a distinguished cycle.
It is excluded from the direct reader theorem. `nix flake check` verifies
all three ordinary halting interpreters.

## Input for the 19-fraction program

Reverse the list of positive fractions, write each numerator then denominator
in binary, separate all fields with `2`, prefix `2`, and read the string in
base 3. Call this integer F. For example `[3/2, 1/5]` gives
`2|1|2|101|2|11|2|10` (remove the bars). The empty list has F = 0.
For guest input N > 0, start at

```
11^F · 37^N · 2^2 · 5^36 · 13^5 · 19^2
```

The two variable exponents are exactly F and N. The interpreter builds its
internal program representation during loading.

## The program

```
2/3,
5/7,
440347172578426105622653886801516322877120816295975049736046545896506722721786895016917866995386261093/63034296035766601562500,
162350868113856335006878982547/33760443329811096191406250,
1104427674243920646305299201/24982728064060211181640625,
58067493828722615820793716090977/267568975687026977539062500,
369986446026983917549864082811754915783591104926722366064272089/640284270048141479492187500,
805127774523818151156563117529/2504885196685791015625000000,
2117601065251145140134783365260917/22053718566894531250000000,
200739410139679799382036742237338969/28320312500000000000000,
1177107104583828176881153668256683/19042578125000000000000000,
10309638553673818766596771017146697/1914453125000000000000000,
4320521811486544546576323/46208000000000000000,
16648317499578264753449799985767/476926619840775783668959450149421125622586832446206621812426738941289113082308144837443242977408000000000000000,
3852290824582409796279/10211320064132259509015057579167097912775180620595212503994852573914290722707024373044018675712,
1383784810789461746887276381557/6373494054132826598619415236548303144499352576604893983872000000000000000,
575519110221526551903937653567/145000000000000000000,
25230147126093/8126464,
7221041056623303/762939453125
```

[program.py](program.py) gives the same listing in factored form. Registers
are prime exponents. The first two fractions, `2/3` and `5/7`, restore the
control factor `2^m · 5^(38−m)` after every instruction. Each of the other
17 fractions tests an interval of modes, changes registers, and jumps.

| Registers | Meaning |
|---|---|
| P=31, T=13, C=11 | Unread suffix, digit reader, counterweight; T−m+7P+28C=28F+3 |
| X=17, Y=37 | Saved guest state and prospective quotient |
| A=19, B=29 | Place value, moved between two registers |
| D=41, R=23 | Denominator accumulator, then complement and remainder |

## Machine-checked correctness

[Theorem.v](proof/Theorem.v) proves that for **every** finite list of positive
fractions `g` and every integer `n > 0`, running the 19 fractions above
on the encoded input halts if and only if running `g` on `n` halts. Both
sides use the same integer FRACTRAN semantics. The proof is in Coq (Rocq 9).
See the [proof guide](proof/README.md) for the simulation argument.

```sh
nix flake check       # Python tests, compile proofs, independent kernel recheck
nix develop           # shell with Rocq, Stdlib, Python and make
make check            # same checks inside the shell
```

## Executable verification

Python 3, no packages required:

```sh
python3 verify.py       # print the 19 fractions and check 771 cases
python3 -m unittest -v  # listing, literal execution, arithmetic, reload and guest traces
```

[verify.py](verify.py) compiles the listing. [accelerator.py](accelerator.py)
folds the two mode-restoration fractions and precomputes eligible rules per
mode. It detects exact repeated states and accelerates linear cycles, an
idea also used by [pimlu's Fast FRACTRAN](https://github.com/pimlu/fractran).
On returning to a mode it computes the net register change of the path.
For each step it records the slack of every successful test and one failed
test per higher-priority rule. A test with slack s losing d>0 per repetition
permits `floor(s/d)` more repetitions. The minimum bound is safe for the
whole path. No finite bound means the path repeats forever.

The verifier compares halting and cycles against a direct guest interpreter.
A timeout is an error, not evidence of divergence. [test_program.py](test_program.py)
also runs small examples using integer divisibility and multiplication,
without those shortcuts. [test_reload.py](test_reload.py) checks the actual
control paths and resulting registers. This construction saves one
fraction at the expense of much larger integers and slower
execution than the [20-fraction version](https://github.com/siraben/fractran-self-interp/tree/538a8fa).

## Illustrated proof and site

The browser evaluator takes a custom guest list and starting integer. In the
interpreter view, **Step** applies one raw fraction; **Next digit** and
**Next scan** skip repeated paths with exact BigInt counters. Back undoes one
click. The browser implementation is tested against the listing and direct
steps, but is not part of the Rocq theorem. Run `node test_evaluator.cjs`
for the JavaScript checks.

The six-page proof in `docs/` starts with the rules of FRACTRAN and follows
one example from encoding through execution. Rebuild it with
`cd docs && nix shell nixpkgs#tectonic -c tectonic --keep-logs fractran-proof.tex`.
The first run may download TeX packages. GitHub Pages serves `docs/` from
`main` without a build step. Preview with `python3 -m http.server -d docs`.

## Search and attribution

The starting point was benrg's 24-fraction solution (`921aaaf`). A
[pi-autoresearch](https://github.com/davebcn87/pi-autoresearch) experiment
found a shared transfer and binary place update, reaching 23 (`cb66d3a`).
Subsequent changes used paired registers (`f8a50b5`, 22), a borrowed
separator (`768607f`, 21), and a paired program reader (`538a8fa`, 20).
A parallel search on arithmetic and state recovery found the 19-fraction
construction.

Adapted from [benrg's answer](https://codegolf.stackexchange.com/a/246682),
including its register representation and interval-mode technique. Changes
include the mode layout, transfer paths, and digit handling described above.
This repository is licensed under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/).
