# How the 16 fractions work

For the [input and decimal listing](README.md#input), the claim is that
the interpreter halts exactly when the guest halts. Let F denote the
binary tape of unary fields and N the current guest integer.

## Registers

Each prime exponent is a nonnegative counter. A reduced fraction applies
when its denominator divides the current integer. In the [factored
listing](program.py) this means that no counter would become negative.

| Counter | Prime | Use |
|---|---:|---|
| P | 37 | suffix in transit |
| T | 19 | reader |
| C | 17 | counterweight for rewind |
| X | 13 | guest integer |
| Y | 31 | quotient |
| B | 23 | buffer for X |
| D | 11 | divisor countdown |
| R | 29 | remainder |

Fractions 1 and 2, `2/3` and `7/5`, exhaust the factors of 3 and 5 before
any other row can fire. The control factor then has the form `2^m · 7^(14−m)`.
The integer m is the mode. A row `(l,h,j,ops)` has control factor
`3^(l+j) · 5^(14−h−j) / (2^l · 7^(14−h))` times the indicated data powers.
This tests l ≤ m ≤ h and changes m to m+j after restoration. The first
applicable row wins. Fraction 16 advances by two in modes 0 through 8.

## Three control primes

The modes distinguish themselves by divisibility: among the 15 restored
control factors, none divides another. The guards do overlap. In mode 8,
for example, rows 9 and 10 both apply when B>0 and D≥2. Row 9 wins.

The two pending updates can share a prime because both counters start empty
on every dispatch. Run `python3 program.py --pack-control` to replace each
`3^q · 5^r` in rows 3–16 by `3^(14q+r)` and use these first two fractions,
in this order:

```
2/4782969, 7/3
```

Since 4782969 is 3^14 and every row has 0≤r<14, the first fraction fires
exactly q times and the second exactly r times. No other rule can intervene.
For example, row 4 writes 27 pending units: one group of 14 restores one
factor of 2, and the remaining 13 restore thirteen factors of 7. Reversing
the priority would send all 27 units to 7. The seed, data updates and number
of steps are unchanged. The price is the size of the numerators: row 7
alone contains 3^170. `compact_control_self_interpretation` in
[SharedTheorem.v](proof/SharedTheorem.v) proves halting equivalence for
this encoding of the same rules.

Simply writing the updates straight back to 2 and 7 would lose the guards.
Row 4 stays in mode 1, so its control powers would cancel, leaving `1/13`.
For `[3/1]` at 1, loading reaches mode 3 with X=1 and R=0. That unguarded
row would erase X before the first trial. This rules out direct substitution,
not every possible two-prime design.

## Loading and reading

The seed starts in mode 1 with C=F, T=1 and Y=N. Fraction 5 converts each C
to two T. In mode 3, fraction 6 moves Y into X. The path 3→5→7→9 reaches the
first denominator. At the start of each trial, with U the untried suffix,

```
m=9, T=2U+1, C=F−U, X=N, P=Y=B=D=R=0.
```

Each row preserves `P+T+2C=2F+1`. In 9 or 10, write U=2q+t. Fraction 11
turns groups of four T into one C and two P. After q applications, P=2q and
T=2t+1. With T=3, fraction 12 consumes two T into one C and spends one D.
This ends the field. With T=1 and U>0, q is positive, so a load can move one
P into T. The denominator counts a mark in 9→7; the numerator first moves
X into B, then enters 8 from 10. After local work, 7 and 8 drain P through
7→5→7 or 8→6→8. Each trip transfers one P into T. The reader then has T=2q+1.

## Arithmetic

Each denominator zero contributes two D. At the separator D=2d for positive
d, so the decrement is legal. The path 0→2→4→6→8 sees R=B=0 and reloads the
tape for the numerator. For each numerator zero, mode 10 moves N units from
X to B. Mode 8 returns them one at a time. After s units across all passes,
including complete carry resets,

```
dY+R = s,    0 ≤ R < d,    D = 2(d−1−R)+1.
```

Initially s=0. If D≥2, fraction 9 converts two D into one R. Otherwise
D=1 and R=d−1. Fraction 10 increments Y and jumps to 2. The reset below
converts R into pairs of D, then 2→4→6→8 resumes the pass. This also works
for d=1, when there is nothing to reset. Each case adds one to dY+R.
Ordinary loads from 8 visit 6 but never 2, so partial remainders survive.
For numerator a the machine processes Na units. At the separator Y and R
are the quotient and remainder, X=N, and D is positive and odd. Fraction 12
has priority over the next X transfer. It leaves an even D and enters 1.

## Why a carry keeps Y and a rejection erases it

Three fractions account for the reset. The data changes add along a path.

| Fraction | Modes | Jump | Data |
|---|---|---:|---|
| 3 | 1–3 | +11 | R−1, D+3, T+1, P+1, C−1 |
| 12 | 9–12 | −9 | T−2, C+1, D−1 |
| 15 | 7–14 | −2 | P−1, T+1 |

The sequence 3, 15, 12 returns to its starting mode with one less R and two
more D. Omitting the load advances the mode by two and moves one unit from
T to P. That unit rejoins T when the suffix loads. Here each pair is `mode:T`:

| Purpose | Path | Effect on Y |
|---|---|---|
| First rejection unit | 1:1 → 12:2 → 3:0 | Erase Y in 12 |
| Remaining units | 3:0 → 14:1 → 12:2 → 3:0 | Y already zero |
| Carry | 2:2 → 13:3 → 11:4 → 2:2 | Preserve Y |

In mode 12, fraction 7 empties Y before the separator fires. In mode 13
there is enough T for a separator, but its upper mode bound is 12. This
forces a load to 11, bypassing the erasure. Each trip can borrow one C
because a real separator has already deposited it. The borrow supplies the
P needed for the load and three D, enough to pay for the separator, which
returns the C. Each trip consumes exactly one R.

## Restart or halt

On success R=0, so mode 1 erases X and rewinds C. On failure, fraction 3
fires first, preserving X and C and routing execution through 12. Both paths
reach 3. Transferring Y into X commits the quotient on success and does
nothing on failure. Mode 3 clears even D. After P drains, conservation gives
the full tape on success and the untried suffix on failure. Even the last
rejection reloads the extra P. It leaves T=1 and P=0 in mode 9, where no
fraction applies. The empty guest reaches the same halt.

All local loops consume finite counters. Each digit shrinks U; each rejection
shortens the list. A successful scan implements the first applicable guest
fraction in finitely many positive steps. Induction on guest steps proves
forward halting. Induction on remaining interpreter steps proves the converse.
See the [formal proof guide](proof/README.md).
