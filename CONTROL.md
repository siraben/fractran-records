# How 20 fractions suffice

The [21-fraction version](https://github.com/siraben/fractran-self-interp/tree/768607f)
had a branch testing for failed division and a separate loop resetting the
remainder. They both consume R. What distinguished them was where they had
to return. The 20-fraction version lets the **program reader itself** make
that decision. No separate flag or conditional instruction is needed.

## Map of the program

Numbers are one-based in [listing order](README.md#the-program).

| Fractions | Modes | Work |
|---|---|---|
| 1–2 | all | Restore the two mode registers |
| 3 | 0/1 | Discard spent place value |
| 4 | 1–4 | Reject or reset one remainder unit |
| 5 | 12 | Erase rejected quotient |
| 6–8 | 5/6 | Double weight while adding to divisor or product, with carry |
| 9–10 | 9/10 | Extract the weight and the low ternary digit |
| 11 | 9–15 | Process a separator or return from a reset |
| 12 | 9/10 | Dispatch a one bit |
| 13 | 7/8 | Double weight for a zero bit |
| 14 | 0 | Seed multiplication with the saved guest state |
| 15–16 | 1 | Load or rewind, discard old state |
| 17–18 | 3 | Erase divisor, recover saved state if present |
| 19 | 7–15 | Move one P to T and step back two modes |
| 20 | 0–8 | Advance two modes |

Here are the main paths. Each horizontal arrow is the same fraction,
`151263/78125`. Local work takes priority over these arrows.

```text
      boot or success: 1 → 3 → 5 → 7 → 9
            numerator: 0 → 2 → 4 → 6 → 8 → 10

        load P into T:    9 → 7 → 5       10 → 8 → 6
              set bit:    9 → 5           10 → 6
                carry:                     6 → 4
       real separator:    9 → 0           10 → 1
```

Mode 11 is unreachable. Mode 2 never sees R>0: it is entered only from 0,
before multiplication starts. Similarly 4 has R=0 on the first entry from
2, and only does reset work when reached from 6.

## One token makes the first iteration different

The reader holds `T=2U+1` for an unread integer U. A real separator leaves
T=1. A set bit temporarily moves the spare unit into P, leaving T=0. Thus:

* At the end of a failed numerator, **mode 1 has T=1**.
* During a carry, **mode 4 has T=0**.
* After the first failed-division step, **mode 3 has T=0** as well.

Fraction 4 has the same effect at all three sites:

```
mode += 11;  R -= 1;  T += 3;  P += 1;  C -= 2;  A -= 1;  D += 3
```

The separator rule (11) needs four T. It precedes the load rule (19),
which needs one P. A single token therefore decides which instruction fires.

| Starting point | After fraction 4 | Next operations | Return |
|---|---|---|---|
| 1, T=1 | 12, T=4 | erase Y, then separator | 3, T=0 |
| 3, T=0 | 14, T=3 | load to 12, then separator (Y already zero) | 3, T=0 |
| 4, T=0 | 15, T=3 | load to 13, then separator (Y untouched) | 4, T=0 |

The first case skips the load, leaving the spare token in P instead of T.
This is why it advances from 1 to 3 rather than looping at 1. Crucially,
**only the rejection paths visit 12**. Dropping Y during a carry would lose
the partially computed quotient.

Every path is enabled when required:

* At failure A=2 and C≥2, because the preceding real separator added two C.
  At carry A≥5 because the carry just added four A to the odd weight
  register. The denominator separator already contributed two C.
* When T=3, the load is possible because fraction 4 just added one P. It
  makes T=4. The set-bit rule is restricted to 9/10, not 14/15.
* The borrowed separator always finds D≥1 since fraction 4 added three D.
  It removes four T and one D, returns two C and one A, and jumps by −9.

The net effect per trip is `R−1, D+2`, with A, C, X and P+T preserved.
The first failure trip additionally clears Y and moves one T to P; all
later trips preserve P and T individually. Hence the loop terminates after
exactly the original R trips. In particular it also works on a failed last
fraction: the residual P=1 gets loaded into T, giving T=1 and P=0 in 9,
which halts rather than decoding a spurious bit.

## Why both real separators use one fraction

Let a be the logical place value and z the logical divisor accumulator or
complement. Outside temporary reset excursions, e=1 during the numerator
field and 0 during the denominator field. Store `A=2a+e` and `D=2z+e`.
Ordinary operations on those registers use pairs, ignoring the low bit.
The same `A+1 D−1` now does both jobs:

| Transition | Before (A,D) | After (A,D) | Effect on (a,z) |
|---|---|---|---|
| denominator → numerator | (2a, 2z) | (2a+1, 2z−1) | (a, z−1) |
| numerator → denominator | (2a+1, 2z+1) | (2a+2, 2z) | (a+1, z) |

The first subtraction is legal because z is a positive denominator. The
second is legal even when z=0. The temporary reset changes both low bits
together and restores them before ordinary work resumes.

## Loading and halting

The input puts F directly into C. Each C becomes two T. The fixed input
factor 13 supplies the odd token, and every program operation preserves
`P+T+2C=2F+1`. Counting raw fraction applications including restoration,
startup costs `16F+32`: F copies at 16 applications each plus four advances
at eight applications each. No preprocessing of F beyond the challenge's
base conversion is required.

In 7/8 the pending weight is doubled first. Loading one unit sends control
back to 5/6, but B is empty, so only the horizontal arrow can fire there.
Each round trip consumes one P. Once P is empty, the horizontal arrow from
7/8 returns to the reader. At 9/10 there is no unconditional exit. A zero
digit can always use the load rule because there is a high separator still
to read. With no guest digits left, that rule is disabled and execution
halts. [test_reload.py](test_reload.py) checks the raw states, costs and
rejection paths without batching.
