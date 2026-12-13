# A 22-fraction FRACTRAN self-interpreter

This improves on [benrg's 24 fractions](https://codegolf.stackexchange.com/a/246682)
for [Bubbler's Code Golf challenge](https://codegolf.stackexchange.com/q/204779).
The interpreter halts **if and only if** the guest halts. The challenge does
not require the same output. I don't know whether 22 is minimal.

Two ideas save a fraction each:

* **Load and branch together.** Moving a program unit into the digit reader
  also jumps forward 12 modes. Near the reader, a default jump takes it
  right back. At the start, an empty program halts instead.
* **Handle both separators with one fraction.** Count the place value and
  divisor in pairs. The first separator leaves an odd token in each register.
  The arithmetic ignores these tokens. The second separator completes the
  place-value pair and takes the spare divisor token back.

## Run it

Python 3, no packages required:

```sh
python3 verify.py       # print all 22 fractions and check 771 cases
python3 -m unittest -v  # literal integer execution and guest-state traces
```

[program.py](program.py) is the ordered, factored listing. [verify.py](verify.py)
expands it. [accelerator.py](accelerator.py) folds the two mode-restoration
fractions and precomputes eligible rules per mode. It detects exact repeated
states and accelerates linear cycles, an idea also used by
[pimlu's Fast FRACTRAN](https://github.com/pimlu/fractran).

On returning to a mode, the simulator computes the net register change of
the path. For every step it records the slack of every successful test and
one failed test per higher-priority rule. A test with slack `s` losing `d>0`
per repetition permits `floor(s/d)` more repetitions. The minimum bound
is safe for the entire path; no finite bound means the path repeats forever.
For batched stationary runs the simulator uses the tightest slack across
the run. A 64-entry path window limits work, not correctness.

The verifier compares
halting and cycles against a direct guest interpreter. A timeout is an error,
not evidence of divergence. [test_program.py](test_program.py) also runs
small examples using just integer divisibility and multiplication, without
those shortcuts. Larger examples become impractical very quickly.

## Input

For a list of positive fractions, reverse the list, write each numerator
then denominator in binary, separate all fields with `2`, prefix `2`, and
read the string in base 3. Call this integer F. For instance `[3/2, 1/5]`
gives `2|1|2|101|2|11|2|10` (remove the bars). The empty list has F = 0.
For guest input N > 0, start at

```
31^F · 17^N · 5^41 · 19^2
```

## How the fractions work

Registers are prime exponents. The first two fractions, `2/3` and `5/7`,
restore the mode after every instruction. At a decision point the control
factor is `2^m · 5^(41-m)`. A row `(l,h,j,ops)` in `program.py` denotes
one fraction with control factor

```
(3^(l+j) · 7^(41-h-j)) / (2^l · 5^(41-h))
```

multiplied by the prime powers in `ops` (negative means denominator).
It tests `l ≤ m ≤ h`, requires the resources it consumes, and changes m to
m+j after restoration. The first applicable row wins. There are 20 rows
plus the two restoration fractions.

| Registers | Meaning |
|---|---|
| P=31, T=13, C=11 | Unread program, transfer scratch, counterweight; P+T+C=F |
| X=17, Y=37 | Saved guest state and prospective quotient |
| A=19, B=29 | Place value, moved between two registers |
| D=41, R=23 | Denominator accumulator, then complement and remainder |

### Control flow

The last three rows are the key. If `m ≤ 29` and P is positive, move one
unit from P to T and jump by 12. Otherwise advance by 2 in modes 1–37 or
subtract 12 in modes 38–41. Mode 0 has **no** fallback.

* In 26–29 a transfer returns immediately via 38–41. Thus P drains before
  control advances to 30 or 31. In 28/29 the place update has priority.
* In 24/25, once local work finishes, a transfer goes via 36/37 and 38/39
  to 26/27; without a transfer the next mode is directly 26/27. A zero
  digit leaving 30/31 also reaches 26/27 via 32/33, 34/35, 36/37, 38/39.
* From 13 the next working mode is 25, either directly or by steps of two.
  From 9, 10 and 12 the paths feed the odd, even and even readers respectively.
  Mode 9 transfers to 21 because the numerator is still unread. On success,
  10 transfers to 22 if any suffix remains; otherwise it falls through 12,
  where D and X have already been cleared. At 21 or 22 another transfer can skip ahead to
  33 or 34; otherwise the intervening additions have B=0. At 12 the path
  leads through 24 with B=0. All these routes preserve the pending digits
  as P+T until the reader receives them in T.

### Correctness argument

At the start of a fraction, mode 30 has T equal to the remaining encoding,
Y equal to the current guest state N, A=2, and P=X=B=D=R=0. Initially mode
0 transfers the first unit if available, and mode 12 moves X into Y, giving
this invariant. With no program, mode 0 halts instead.

1. **Read a digit.** In 30/31 the place register holds `A=2w+e`, where
   `e=0` for the denominator and `e=1` for the numerator. Move pairs of A
   to B, giving B=w and A=e. Drain triples of T into one P and two C.
   P is now the unread suffix and T the low ternary digit. The separator
   rule takes priority over the one-bit rule. Consuming the digit into C
   preserves P+T+C. Each ordinary bit returns four A per B, doubling w.
2. **Read the denominator.** Starting at w=1, mode 24 adds two D per B
   on a one bit. A zero bit just doubles the weight via 28. Thus D=2d at
   the separator. Fraction 12 subtracts one D and adds one A. Mode 9 drops
   B and converts each Y into one X and two A. Now X=N, Y=R=0, D=2d−1,
   and A=2N+1: the numerator starts at weight N with one spare A.
3. **Read the numerator.** The weights are now N·2^k. For a one bit, mode
   25 consumes B one unit at a time. If D≥2, convert two D into one R.
   Otherwise D=1: increment Y and go to 13, which converts each R back
   into two D before returning to 25. After each unit (including any reset),
   `D=2(d−1−R)+1` and `d·Y+R` counts the units added. This includes d=1,
   where every unit carries. A zero bit just doubles the weight via 29.
   At the separator Y and R are the quotient and remainder of N times the
   numerator divided by d. D is odd and positive, so fraction 12 can again
   subtract one D. It adds one A to the spare token, restoring A=2.
   Mode 10 discards B.
4. **Choose the next fraction.** If R>0, mode 10 consumes one R and jumps
   to 0. There the remaining R is drained into D and Y is discarded. With
   P=0 the machine halts. Otherwise the transfer to 12 clears the way for
   D to be erased and X moved back to Y: try the next fraction on the same N.
   If R=0, mode 10 restores C directly into T, erases X and D, and starts
   the even reader with Y unchanged. The remaining P drains into T on the
   way to 30, restoring T=F. The next scan therefore starts on the exact new
   guest state, at the first fraction. See [CONTROL.md](CONTROL.md) for the
   load and reload costs and the constraints on sharing more instructions.

Every transfer loop consumes a finite register, each digit reduces the
unread integer by division by three, and a failed test advances to the next
fraction. Thus no internal computation can diverge within one guest scan.
The only unbounded behavior is an infinite sequence of successful guest steps.

## Search and attribution

The starting point was benrg's 24-fraction solution (commit `921aaaf`).
A [pi-autoresearch](https://github.com/davebcn87/pi-autoresearch) experiment
found the shared transfer and binary place update. Its first run hit the
simulator's step cap. After adding exact round-trip batching (`7c0f18c`),
the unchanged candidate passed the same 771 cases and was kept (`cb66d3a`).
The subsequent direct reload and paired-register construction were derived
by analyzing that 23-fraction program, not by the automated search.

Adapted from [benrg's answer](https://codegolf.stackexchange.com/a/246682),
including its register representation and interval-mode technique. Changes
include the mode layout, transfer paths, and digit handling described above.
This repository is licensed under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/).
