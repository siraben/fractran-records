# Unary fields: 18 fractions with a signal loop, 17 with ordinary halting

This is **not the standard ternary input** of the [main interpreter](../README.md).
It trades a potentially enormous encoding for simpler arithmetic. The guest
semantics are unchanged: positive fractions, not necessarily reduced, first
applicable fraction wins, and only halting matters. This construction adapts
the main interpreter's mode intervals, reader and division by repeated
counting, originally based on [benrg's answer](https://codegolf.stackexchange.com/a/246682).

Reverse the list. For each fraction `a/d` concatenate a `1`, `a` zeros,
a `1`, and `d` zeros. Read the result in base two as U (empty list: 0).
For example `[3/2, 1/5]` gives `10100000 1000100` without the space. For
input N > 0 start at

```
2^12 · 5 · 13^U · 17^N
```

## The 17-fraction prefix

This is the ordinary halting interpreter with a **direct reader** (T starts
at U, X at N). It uses a different program and seed from the
[paired reader](../UNARY.md). Both use the same unary tape.
[DirectTheorem.v](../proof/DirectTheorem.v) proves `direct_self_interpretation`
for the exact 17 fractions below. Run `nix flake check` at the repository
root to compile and kernel-check the proof.

```
2/3, 5/7, 600362847/4492187500, 17795940687/3320312500,
231347228931/2148437500, 55566916839/1156250000, 600362847/185000000,
144172849401/23000000, 600362847/8405000000, 3393959373/2495948800,
161840670327/1484800, 181221381/692224, 65251782519/2183168,
442606444371/634880, 46235367/139264, 4179357/31744, 27/50
```

## Optional signal loop

Append `20253807/20480` to obtain [program.py](program.py)'s full listing. **Application of fraction
18** signals guest termination: from that point on there is an exact cycle
of 18 raw applications. A repeating host state alone is not the signal.
Alternatively remove fraction 18 to get an ordinary halting interpreter.

From the repository root:

```
python3 -m quasi.program             # print the fractions, in order
python3 -m unittest -v quasi.test_program
```

The tests exercise the full listing on integers (checking the exact signal
path), compare the 17-fraction prefix against 771 guest outcomes using the
repository accelerator, and check guest traces including unbounded growth.
The 17-fraction prefix is formally verified. The final paragraph about the
optional signal cycle is a separate mathematical argument, not a Rocq claim.

## Why it works

Registers are prime exponents, named as in `primes`. At decision points
the control factor is `2^m 5^(13-m)`. The first two fractions exhaust 3
and 7 before any other fraction. Thus a row `(l,h,j,ops)` with control
multiplier `3^(l+j) 7^(13-h-j) / (2^l 5^(13-h))` tests `l ≤ m ≤ h`,
applies `ops` if none would go negative, and jumps to `m+j`. The fallback
in modes 1–11 adds two. Even modes read denominators; odd modes read
numerators.

**Reading.** On each fresh arrival at 12 or 13 from another mode, the
unread program is T and P is zero.
Always `C+P+T=U`. For `T=2q+t`, fraction 12 transfers pairs of T to C and
P, leaving `P=q, T=t`. A one is a separator: fraction 13 moves the last T
to C, spends one D (justified below), and jumps `12→1` or `13→2`.
A zero with `q>0` is a tally mark. In 12 take `12→10`, adding two D and
loading one P into T. In 13 first move **all** X into B, then load one P
into T via `13→11`. The work in 11 below empties B before the next load.
In 10/11 remaining P units each become one T via `10→8→10` or `11→9→11`.
After the last load, fall through to 12/13. Thus each digit leaves q to
read, except when success explicitly rewinds the reader. Separators also
reach 10/11 by fallback, with no B to process.

**Division.** Begin a fraction with `X=N` the current guest integer and
`B=Y=R=D=0`. After `d` denominator zeros, `D=2d`, so its separator enters
1 with `D=2d-1`. Each numerator zero makes one pass through N units:
13 moves them to B, then 11 returns them to X one by one. After each unit
(including any carry reset),

```
processed units = d·Y + R,    0 ≤ R < d,    D = 2(d-1-R)+1.
```

Indeed, if `D≥2`, subtract two D and increment R. Otherwise `R=d-1`:
increment Y, jump to 7, convert each R back to two D, then fall through
9 to 11. This works also for `d=1`. Ordinary loads only go back to 9,
not 7, so preserve a partial remainder. After all `a` numerator zeros,
`Y=floor(Na/d)` and `R=Na mod d`. D is positive, so the separator enters
2 with even D. It has priority over moving X into B.

**Decision.** If R is positive, jump from 2 directly to 6 consuming one
R. There erase Y, convert remaining R to pairs of D, and erase all D in
pairs. X is unchanged; the next denominator reader gets just the suffix.
Otherwise in 2 erase X and move C into T; in 4 transfer Y to X; in 6
clear D. Loading P now gives T=U, with the new positive guest integer in
X. These are exactly rejection and acceptance by the guest.

**Signal.** Every nonempty suffix ending in zero has `q>0` because the
high bit is one. Exhaustion occurs only between fractions in 12, including
at startup for the empty list. There `T=P=D=0` and no fraction before 18
applies. Fraction 18 jumps to 10; P is empty so the fallback immediately
returns to 12, with all registers identical. Including control restoration,
the cycle is `18, 1×10, 2×3, 17, 1×3` (numbers are fraction indices).
Every local transfer exhausts a finite counter, each carry consumes a B,
and each digit strictly shrinks the nonempty unread integer until rewind.
Thus 18 is reached exactly when a guest scan exhausts its list without
success. Infinite guest executions, cyclic or not, never use 18.
