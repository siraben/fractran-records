# How the 14 fractions work

See the [seed and listing](README.md#input) and the [signed exponent changes](program.py).
A reduced fraction applies if none of its changes would make an exponent negative.

| Counter | Prime | Use |
|---|---:|---|
| P | 19 | suffix in transit |
| T | 11 | reader |
| C | 17 | counterweight for rewind |
| X | 13 | current guest integer |
| Y | 29 | quotient |
| B | 23 | buffer for X |
| D | 37 | units before the next carry, excluding the carry itself |
| R | 31 | remainder |

## Modes

Fractions 1 and 2, `2/3` and `7/5`, exhaust the factors of 3 and 5 before
any other row can fire. The control factor then has the form `2^m · 7^(8−m)`.
The integer m is the mode. A row `(l,h,j,ops)` has control factor
`3^(l+j) · 5^(8−h−j) / (2^l · 7^(8−h))` times the indicated data powers.
This tests l ≤ m ≤ h and changes m to m+j after restoration.

No restored control factor divides another. The guards can overlap. In mode 4
with B and D positive, rows 8 and 9 both apply. The earlier row wins.
Rows 10 and 12 cover modes 5 and 6. Every visit to 6 has T=2, so row 10
cannot fire there and row 11 beats row 12 after Y empties.

## Loading and reading

The seed starts in mode 0 with C=F, T=1, Y=N and D=d−1. Row 5 converts
each C to two T. In mode 1, row 6 moves Y into X. Row 14 advances one mode
at a time. At the start of each trial, U encodes the untried suffix:

```
m=5, T=2U+1, C=F−U, X=N, D=d−1, P=Y=B=R=0.
```

Every row preserves `P+T+2C=2F+1` and `D+R=d−1`. To read one digit,
write U=2q+t. Row 10 takes groups of four T until P=2q and T=2t+1.
With T=3, row 11 turns two T into one C and ends the trial. With T=1,
row 12 moves X to B. If U was zero, P=0 and the machine now halts.
Otherwise q>0, so row 13 can spend one P to enter mode 4 with T=2.

## Division

Each zero bit contributes one pass of N units. Rows 8 and 9 move one B
at a time back to X. After s units, including any completed carry reset,

```
dY+R = s,    0 ≤ R < d,    D = d−1−R.
```

With D positive, row 8 trades one D for one R. With D=0, row 9 increments
Y and jumps to mode 2 to turn the d−1 units of R back into D. For d=1
every unit carries and there is nothing to reset. After the pass, the path
4→3→4 moves each remaining P into T. Row 14 returns to 5 with T=2q+1.

The separator after k zeroes finds `dY+R=Nk`. Because `k=a(d/b)`, this
is exact division precisely when `Na/b` is integral. In that case Y is the
new guest integer. A failed trial must keep X instead.

## Restoring the divisor

Each pair is `mode:T`. Parentheses give the row numbers.

| Purpose | Path | Effect on Y |
|---|---|---|
| Carry | `2:2 → 8:3 → 7:4 → 2:2` (3, 13, 11) | Keep Y |
| First rejection unit | `0:1 → 6:2 → 1:0` (3, then 7 until Y=0, then 11) | Erase Y |
| Remaining units | `1:0 → 7:1 → 6:2 → 1:0` (3, 13, 11) | Y already zero |

Row 3 trades one R for one D and borrows one C to add one each to P,T.
The borrow is possible: reading a mark has added at least one C, and a
separator deposits one too. In mode 8 the separator rule is out of range.
In `7:1` there is too little T. Both cases force row 13 to move the new P
to T. Row 11 then returns the borrowed C. Only the first rejection unit
skips row 13, leaving one extra P in place of one T.

On success R=0, so mode 0 erases X and rewinds C. On rejection row 3
wins first, bypassing both operations. In mode 1 the machine finishes
restoring the divisor and transfers Y to X. Row 13 drains P in mode 4.
By tape conservation the reader now holds twice the full code plus one
on success, or twice the remaining suffix plus one on rejection.
