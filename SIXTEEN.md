# Sixteen fractions: sharing a reset across three cycles

The guest tape F is the same binary encoding of unary fields: reverse the list,
append a one and a zero run of length a, then a one and a zero run of length d
for each fraction a/d. The empty tape is zero. For guest input N>0 use

```
2 · 7^13 · 19 · 17^F · 31^N
```

## The program

```
2/3, 7/5, 497265623613/1949644168598, 3662109375/2519114270582,
1322021484375/3294226353838, 17138671875/490377032264, 13286025/6221824,
1318359375/1914052287224, 38648390625/83818794752, 885498046875/692717312,
286301536875/160205169152, 830078125/99624448, 392805703125/318391808,
848829375/31962112, 115425/4736, 5625/117649
```

[Source and tests](sixteen.py) · [Rocq theorem](proof/SharedTheorem.v)

## Principle: count a whole cycle, not just a fraction

Think of each instruction as a signed current into a set of counters. To
implement a particular update, the sum along a path must be right. The
individual instructions may temporarily change counters unrelated to the
job. Here the tape is also a control signal for the division circuit.

At restored states the control factor is `2^m · 7^(14−m)`. The first two
fractions drain 3 and 5. P,T,C,X,Y,B,D,R are exponents of 37,19,17,13,31,
23,11,29 respectively. Read rows in [sixteen.py](sixteen.py) as interval
guards `[l,h]` with jump j: the control factor is
`3^(l+j) · 5^(14−h−j) / (2^l · 7^(14−h))` times the indicated data powers.

Three data operations interact:

| Fraction | Modes | Jump | Data |
|---|---|---:|---|
| 3: borrow | 1–3 | +11 | R−1, D+3, T+1, P+1, C−1 |
| 12: separator | 9–12 | −9 | T−2, C+1, D−1 |
| 15: load | 7–14 | −2 | P−1, T+1 |

Together, `3 + 15 + 12` has net jump zero and data effect **R−1, D+2**.
Omit the load and `3 + 12` jumps forward two modes, with the same reset
plus **T−1, P+1**. The latter change is harmless: only P+T matters after
reloading. The program maintains `P+T+2C=2F+1`.

| Purpose | Path, labelled mode:T | Other work |
|---|---|---|
| First failed unit | 1:1 → 12:2 → 3:0 | erase Y at 12 |
| Remaining failure units | 3:0 → 14:1 → 12:2 → 3:0 | Y already zero |
| Carry | 2:2 → 13:3 → 11:4 → 2:2 | preserve Y |

In 12, fraction 7 empties Y before the separator fires. In 13 the reader
has **enough T for a separator**, but the separator's upper mode bound is
12. The load is forced, taking the path through 11 rather than 12. This is
why the quotient survives a carry. The borrow always has a C available
from the preceding real separator. The load can use the newly created P,
and the new three D always suffice for the separator. The paths consume R
one unit at a time and cannot repeat indefinitely.

## Scan proof

1. Initially mode 1 has C=F, Y=N, T=1. Each C becomes two T. In mode 3,
   transfer Y to X. The +2 fallback reaches the denominator reader at 9.
   At the start of each fraction T=2U+1 for the remaining suffix U, C=F−U,
   X=N, and the other data registers are zero.
2. The readers 9 and 10 transfer four T into one C and two P until T is
   1 or 3. For U=2q+t this leaves P=2q, T=2t+1. T=3 means separator: remove
   two T into C and decrement D. Otherwise, for a nonempty tape, P>0 and a
   load branches back two modes. With no tape, mode 9 has no enabled rule.
   After local work, 7 and 8 load the remaining P through 5 and 6, giving
   T=2q+1. An ordinary load from 8 cannot visit the reset mode 2.
3. Each denominator mark uses fraction 13 to add two D. The separator
   enters 0 with D=2d−1. The fallback crosses 2 with R=0, reaching the
   numerator reader via 4, 6 and 8. Each numerator mark transfers X to B,
   then loads one P, entering mode 8 with T=2. Each B returns to X, either
   moving two D to one R or incrementing Y and jumping to 2. The carry
   loop above restores all R to D before returning via 4 and 6. Thus after
   s units `dY+R=s`, `0≤R<d`, `D=2(d−1−R)+1`. With a marks, s=Na, X=N.
   The numerator separator takes priority over copying X and leaves even D.
4. On success, mode 1 clears X and rewinds C. On failure, fraction 3
   fires before either operation, preserving X and C and erasing Y. Both
   routes reach 3. Transferring Y into X commits the quotient on success
   and does nothing on failure. Clear even D and load P. Conservation gives
   the full tape on success and the strict suffix on failure, including
   T=1 for the empty suffix.

Every local loop drains a finite counter. Reading a digit shrinks U; a
failed trial shortens the list. Each successful guest step costs a positive
finite number of host steps. Hence ordinary halting agrees in both directions.

The optimization objective is instruction count. Its largest numerator or
denominator is 3,294,226,353,838. The extra transitions also cost runtime.
