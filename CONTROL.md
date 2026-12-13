# Correctness of the unary direct reader

Let G be a finite list of positive fractions and N a positive integer. Encode
a fraction a/d as `1`, then a zeroes, then `1`, then d zeroes. Concatenate
these blocks in reverse order and interpret the string in binary as F. The
empty program has F = 0. The [17 fractions](README.md#the-program), started
at `3^12 · 5 · 11^F · 19^N`, halt if and only if G halts at N.

## Exponents and modes

Each prime exponent is a nonnegative register. A fraction in lowest terms
can be applied exactly when enough units are available for each denominator
prime. The fraction adds its signed prime exponents to the registers.

| Register | Prime | Meaning |
|---|---:|---|
| P | 37 | unread suffix during a digit transfer |
| T | 11 | program reader |
| C | 17 | counterweight for rewind |
| X | 19 | current guest integer |
| Y | 29 | prospective quotient |
| B | 23 | buffer for a pass over X |
| D | 13 | twice the divisor, then a countdown |
| R | 31 | remainder |

The first two fractions, 3/2 and 5/7, exhaust the factors of 2 and 7 before
any other fraction applies. At these decision points the control factor is
`3^m · 5^(13−m)`. A row `(l,h,j,ops)` in [program.py](program.py) has control
factor `2^(l+j) · 7^(13−h−j) / (3^l · 5^(13−h))` times the indicated data
operations. This tests l ≤ m ≤ h and changes m to m+j after restoration.
The first applicable fraction wins. Numbers in this graph denote modes:

```
       denominator:  6 → 8 → 10 → 12
         numerator:  1 → 3 → 5 → 7 → 9 → 11 → 13
     load one unit: 10 → 8, 11 → 9, 12 → 10, 13 → 11
         separator: 12 → 1, 13 → 2
             carry: 11 → 7 → 9 → 11
            reject:  2 → 6
            commit:  2 → 4 → 6
```

## Reading a digit

At entry to 12 or 13, T holds the unread tape U and P is zero. Every row
preserves `C+P+T=F`. Write U=2q+t, t in {0,1}. Fraction 12 transfers pairs
of T to C and P until `P=q, T=t`. A one is a separator: fraction 13 moves
the remaining T to C, spends one D and jumps to 1 or 2. The arithmetic
below ensures D is positive at a separator.

A zero with q>0 is a mark. In mode 12, fraction 14 transfers one P to T,
adds two D and enters 10. In mode 13, fraction 15 moves all X into B, then
16 transfers one P to T and enters 11. After local work, modes 10 and 11
empty P into T via 10→8→10 or 11→9→11. The fallback advances by two until
the reader is reached again. The unread integer is now q. The only branch
that rewinds the tape is a successful guest trial.

## Division

At the start of a fraction X=N and B=Y=R=D=0. After d denominator marks,
D=2d. The separator enters mode 1 with D=2d−1. The path to mode 13 encounters
no carry work because R=B=0.

Each numerator mark transfers N units from X to B. Mode 11 returns the units
one at a time to X. After s units across all passes, including carry resets,

```
s = d·Y + R,    0 ≤ R < d,    D = 2(d−1−R)+1.
```

Initially s=0. If D≥2, subtract two D and increment R. Otherwise D=1 and
R=d−1. Increment Y, jump to 7, turn every R into two D and return through
9 to 11. This resets R to zero and D to 2d−1. For d=1 every unit carries.
Ordinary loads from 11 return through 9, not 7, preserving a partial
remainder. At the end of each pass X=N again.

After a marks, s=Na, so Y and R are the quotient and remainder. The numerator
separator has priority over the next X transfer. D is odd and positive, so
the separator enters 2 with even D.

## Decision and simulation

If R>0, jump from 2 to 6 consuming one R. Erase Y, convert remaining R into
pairs of D, then erase D in pairs. X is unchanged. Loading P recovers just
the suffix. If R=0, erase X and move C into T. In 4 transfer Y to X; in 6
clear D. Loading P now restores T=F, with the positive quotient in X.

Every nonempty tape ending in zero has q>0 because the high bit is one.
Exhaustion occurs only between fractions in 12, including at startup for an
empty list. With P=T=0 no fraction applies there. All local transfers and
resets consume finite counters, each digit shrinks the unread tape, and
each rejected fraction leaves a strict suffix. Thus a scan either halts or
implements exactly the first applicable guest fraction in finitely many
positive steps. Induction on guest execution length proves forward halting;
induction on remaining interpreter steps proves the converse.

[DirectTheorem.v](proof/DirectTheorem.v) checks the numeric result. See the
[proof guide](proof/README.md) for the correspondence between these arguments
and the Rocq lemmas.
