# A 20-fraction FRACTRAN self-interpreter

This improves on [benrg's 24 fractions](https://codegolf.stackexchange.com/a/246682)
for [Bubbler's Code Golf challenge](https://codegolf.stackexchange.com/q/204779).
The interpreter halts **if and only if** the guest halts. It need not produce
the same output. I don't know whether 20 is minimal.

The new trick is to store one spare token in the program reader. It lets
one fraction do three jobs: reject a failed division, drain the leftover
remainder, and reset the divisor during a carry. [CONTROL.md](CONTROL.md)
shows exactly how a single token selects three different paths.

## Input

Reverse the list of positive fractions, write each numerator then denominator
in binary, separate all fields with `2`, prefix `2`, and read the string in
base 3. Call this integer F. For example `[3/2, 1/5]` gives
`2|1|2|101|2|11|2|10` (remove the bars). The empty list has F = 0.
For guest input N > 0, start at

```
11^F · 37^N · 2 · 5^14 · 13 · 19^2
```

The input contains **F itself**, not a transformed program. The interpreter
performs its own conversion to the doubled representation while loading.

## The program

```
2/3, 5/7, 678223072849/177001953125, 2494585407580227/5163769531250,
182284263/18944000, 15037262842065772707/9062500000,
88176352180040649/6093625000000, 772288533828085491/3625000000,
9593553249/577600000, 38467171218861/7722894400000,
92772942493/599552512, 3343820936841/3515200000,
234719659751661/290000000, 29135784986520191/1129150390625,
343859097934443/134277343750, 2034669218547/207519531250,
373714754427/3283203125000, 13827445913799/33203125000,
154791/3968, 151263/78125
```

[program.py](program.py) is the factored listing. Registers are prime
exponents. The first two fractions, `2/3` and `5/7`, restore the mode after
every instruction. At a decision point the control factor is `2^m · 5^(15−m)`.
A row `(l,h,j,ops)` denotes one fraction with control factor

```
(3^(l+j) · 7^(15-h-j)) / (2^l · 5^(15-h))
```

multiplied by the prime powers in `ops` (negative means denominator).
It tests `l ≤ m ≤ h`, requires the resources it consumes, and changes m to
m+j after restoration. The first applicable row wins. There are 18 rows
plus the two restoration fractions.

| Registers | Meaning |
|---|---|
| P=31, T=13, C=11 | Unread suffix, digit reader, counterweight; P+T+2C=2F+1 |
| X=17, Y=37 | Saved guest state and prospective quotient |
| A=19, B=29 | Place value, moved between two registers |
| D=41, R=23 | Denominator accumulator, then complement and remainder |

## Correctness argument

Initially mode 1 has C=F, Y=N, T=1, A=2 and all other data registers zero.
This is also the success path. Each C becomes two T, and the fallback
advances 1→3→5→7→9. At the start of each guest fraction, mode 9 has
T=2U+1 for remaining encoding U, Y equal to the current guest state N,
A=2 and P=X=B=D=R=0.

1. **Read a digit.** In mode 9 or 10 the place register holds `A=2w+e`,
   where e=0 for the denominator and e=1 for the numerator. Move pairs of A
   to B, giving B=w and A=e. Write U=3q+t. Repeatedly converting six T to
   two P and two C leaves P=2q and T=2t+1. The three cases are:

   | t | T | Action |
   |---|---|---|
   | 2 | 5 | Consume four T into two C, leaving T=1; handle separator |
   | 1 | 3 | Consume three T into one C and one P, leaving T=0; handle set bit |
   | 0 | 1 | Transfer one P into T and step back two modes; handle zero bit |

   These operations preserve `P+T+2C=2F+1`. Ordinary bits return four A
   per B, doubling w. The high separator guarantees q>0 on a zero digit.
2. **Read the denominator.** Starting at w=1, mode 5 adds two D per B on
   a one bit. A zero bit just doubles the weight via 7. Thus D=2d at the
   separator. Fraction 11 subtracts one D and adds one A. Mode 0 drops B
   and converts each Y into one X and two A. Now X=N, Y=R=0, D=2d−1, and
   A=2N+1: the numerator starts at weight N with one spare A.
3. **Read the numerator.** The weights are now N·2^k. For a one bit, mode
   6 consumes B one unit at a time. If D≥2, convert two D into one R.
   Otherwise D=1: increment Y and go to 4, which converts each R back into
   two D before returning to 6. The [reset paths](CONTROL.md) prove this
   even though each conversion now takes several instructions. After each
   unit (including any reset), `D=2(d−1−R)+1` and `d·Y+R` counts the units
   added. For d=1 every unit carries. A zero bit just doubles the weight
   via 8. At the separator Y and R are the quotient and remainder of N times
   the numerator divided by d. D is odd and positive, so fraction 11 can
   again subtract one D. It adds one A to the spare token, restoring A=2.
   Mode 1 discards B.
4. **Choose the next fraction.** If R=0, mode 1 restores C into T at two
   T per C, erases X, and advances to 3 with Y unchanged. If R>0, fraction
   4 instead starts a detour through 12, erasing Y and returning to 3 with
   X, C and P+T intact. Mode 3 drains any remaining R into D, clears D, and
   moves X to Y. Success therefore starts the full program on the quotient;
   failure tries the remaining program on the old state.
5. **Reload or halt.** The only fallback advances modes 0–8 by two. In
   7/8, after processing B, each load moves one P to T and jumps back to
   5/6. Since B is empty, the fallback immediately returns. This drains P
   before reaching 9/10 and restores T=2q+1 for the next field or digit
   (or T=2F+1 after success). If there is no guest fraction left, T=1 and
   P=0. After moving A to B in 9, no rule applies and the interpreter halts.

Every transfer loop consumes a finite register, each digit reduces the
unread integer by division by three, and a failed test advances to the next
fraction. Thus no internal computation can diverge within one guest scan.
The only unbounded behavior is an infinite sequence of successful guest steps.

## Verification

Python 3, no packages required:

```sh
python3 verify.py       # print the 20 fractions and check 771 cases
python3 -m unittest -v  # literal execution, arithmetic, reload and guest traces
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
without those shortcuts. Larger examples become impractical very quickly.

## Search and attribution

The starting point was benrg's 24-fraction solution (`921aaaf`). A
[pi-autoresearch](https://github.com/davebcn87/pi-autoresearch) experiment
found a shared transfer and binary place update, reaching 23 (`cb66d3a`).
The paired-register representation (`f8a50b5`, 22 fractions), borrowed
separator (`768607f`, 21 fractions), and paired program reader (20 fractions)
came from analyzing the control flow.

Adapted from [benrg's answer](https://codegolf.stackexchange.com/a/246682),
including its register representation and interval-mode technique. Changes
include the mode layout, transfer paths, and digit handling described above.
This repository is licensed under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/).
