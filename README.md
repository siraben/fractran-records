# A 21-fraction FRACTRAN self-interpreter

This improves on [benrg's 24 fractions](https://codegolf.stackexchange.com/a/246682)
for [Bubbler's Code Golf challenge](https://codegolf.stackexchange.com/q/204779).
The interpreter halts **if and only if** the guest halts. The challenge does
not require the same output. I don't know whether 21 is minimal.

The trick is to give one fraction three jobs. It handles the denominator
separator, handles the numerator separator, and returns from failed division.
The failure branch temporarily borrows two units from the stored program
to make a separator; processing it pays back the loan. This leaves just one
unconditional control-flow instruction. See [CONTROL.md](CONTROL.md) for
the graph and the register arithmetic.

## Input

Reverse the list of positive fractions, write each numerator then denominator
in binary, separate all fields with `2`, prefix `2`, and read the string in
base 3. Call this integer F. For example `[3/2, 1/5]` gives
`2|1|2|101|2|11|2|10` (remove the bars). The empty list has F = 0.
For guest input N > 0, start at

```
13^F · 37^N · 2^9 · 5^3 · 19^2
```

## The program

```
2/3, 5/7, 1977326743/1416015625, 3682354689/5163769531250,
261647022987/71875000, 531441/151552, 43840416449171349/72500000,
257073913061343/48749000000, 2251570069469637/29000000,
27969543/4620800, 3617715717/28121600, 92772942493/3547648,
314475777/166400, 684313876827/2320000, 84943979552537/9033203125,
77115742977/1074218750, 5931980229/1660156250, 1089547389/26265625000,
40313253393/265625000, 7584759/99200, 441/625
```

[program.py](program.py) is the factored listing. Registers are prime
exponents. The first two fractions, `2/3` and `5/7`, restore the mode after
every instruction. At a decision point the control factor is `2^m · 5^(12−m)`.
A row `(l,h,j,ops)` denotes one fraction with control factor

```
(3^(l+j) · 7^(12-h-j)) / (2^l · 5^(12-h))
```

multiplied by the prime powers in `ops` (negative means denominator).
It tests `l ≤ m ≤ h`, requires the resources it consumes, and changes m to
m+j after restoration. The first applicable row wins. There are 19 rows
plus the two restoration fractions.

| Registers | Meaning |
|---|---|
| P=31, T=13, C=11 | Unread suffix, digit reader, counterweight; P+T+C=F |
| X=17, Y=37 | Saved guest state and prospective quotient |
| A=19, B=29 | Place value, moved between two registers |
| D=41, R=23 | Denominator accumulator, then complement and remainder |

## Correctness argument

At the start of a fraction, mode 9 has T equal to the remaining encoding,
Y equal to the current guest state N, A=2, and P=X=B=D=R=0. This is exactly
the initial encoding for the first fraction, with C=0.

1. **Read a digit.** In mode 9 or 10 the weight register holds `A=2w+e`,
   where e=0 for the denominator and e=1 for the numerator. Move pairs of A
   to B, giving B=w and A=e. Drain triples of T into one P and two C.
   P is now the unread suffix and T the low ternary digit. A separator
   takes priority over a one bit. Consuming the digit into C preserves
   P+T+C. Each ordinary bit returns four A per B, doubling w.
2. **Read the denominator.** Starting at w=1, mode 5 adds two D per B on
   a one bit. A zero bit just doubles the weight via 7. Thus D=2d at the
   separator. Fraction 12 subtracts one D and adds one A. Mode 0 drops B
   and converts each Y into one X and two A. Now X=N, Y=R=0, D=2d−1, and
   A=2N+1: the numerator starts at weight N with one spare A.
3. **Read the numerator.** The weights are now N·2^k. For a one bit, mode
   6 consumes B one unit at a time. If D≥2, convert two D into one R.
   Otherwise D=1: increment Y and go to 4, which converts each R back into
   two D before returning to 6. After each unit (including any reset),
   `D=2(d−1−R)+1` and `d·Y+R` counts the units added. This includes d=1,
   where every unit carries. A zero bit just doubles the weight via 8.
   At the separator Y and R are the quotient and remainder of N times the
   numerator divided by d. D is odd and positive, so fraction 12 can again
   subtract one D. It adds one A to the spare token, restoring A=2.
   Mode 1 discards B.
4. **Choose the next fraction.** If R=0, mode 1 restores C directly into T,
   erases X, and advances to 3 with Y unchanged. If R>0, fraction 4 instead
   consumes one R and borrows a separator. This is always possible: the last
   separator just added two C and A is 2. Mode 12 erases Y, then fraction 12
   undoes the loan and returns to 3 with X, P and C intact. Mode 3 drains
   any remaining R into D, clears D, and moves X to Y. Success therefore
   starts the full program on the quotient; failure tries the remaining
   program on the old state.
5. **Reload or halt.** The only fallback advances modes 0–8 by two. In
   7/8, after processing B, each load moves one P to T and jumps back to
   5/6. Since B is empty, the fallback immediately returns. This drains P
   before reaching 9/10. A zero digit uses the same load to leave 9/10:
   P is positive because a separator is still above the digit. If there
   is no fraction left, T=P=0 instead. After moving A to B in 9, no rule
   applies and the interpreter halts.

Every transfer loop consumes a finite register, each digit reduces the
unread integer by division by three, and a failed test advances to the next
fraction. Thus no internal computation can diverge within one guest scan.
The only unbounded behavior is an infinite sequence of successful guest steps.

## Verification

Python 3, no packages required:

```sh
python3 verify.py       # print the 21 fractions and check 771 cases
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
The direct reload, paired-register representation (`f8a50b5`, 22 fractions)
and borrowed separator (21 fractions) came from analyzing the control flow.

Adapted from [benrg's answer](https://codegolf.stackexchange.com/a/246682),
including its register representation and interval-mode technique. Changes
include the mode layout, transfer paths, and digit handling described above.
This repository is licensed under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/).
