# How 21 fractions suffice

Numbers below are one-based, counting `2/3` and `5/7` as fractions 1 and 2.
The [factored listing](program.py) is in execution priority order.

| Fractions | Modes | Work |
|---|---|---|
| 1–2 | all | Restore the mode registers |
| 3–6 | 0/1, 1, 3/4, 12 | Drop weight; reject; restore divisor; discard quotient |
| 7–9 | 5, 6 | Double weight while adding to divisor or product, with carry |
| 10–13 | 9/10, also 12 for separator | Reverse weight, extract ternary digit, dispatch separators and set bits |
| 14 | 7/8 | Double weight for a zero bit |
| 15–19 | 0, 1, 1, 3, 3 | Seed multiplication; rewind; discard old state and divisor; recover old state |
| 20–21 | 7–10, 0–8 | Load and step back two modes; advance two modes |

## The control graph

At each node, perform the applicable local operations in priority order.
The horizontal arrows are **all the same fraction**, `441/625`.

```text
               denominator:     3 → 5 → 7 → 9
                 numerator: 0 → 2 → 4 → 6 → 8 → 10

load P into T:        9 → 7 → 5       10 → 8 → 6   (one unit per arrow)
set bit:              9 → 5           10 → 6
carry:                                 6 → 4
separator:            9 → 0           10 → 1       12 → 3
success:              1 → 3                         (horizontal rule)
failure:              1 → 12 → 3
```

Mode 11 is unreachable. The reader at 9 or 10 has no unconditional exit.
If a digit is zero, its unread suffix is nonempty because the high digit
is a separator. Loading one unit is therefore a reliable branch to 7 or 8.
If the whole program is exhausted, the same branch is disabled: the machine
halts without a dedicated end test.

In 7/8 the pending weight is doubled first. Loading one more unit sends
control back to 5/6, but the weight register B is now empty, so only the
horizontal arrow can fire there. Each round trip consumes one P. Once P is
empty the horizontal arrow from 7/8 returns to the reader.

## 22 → 21: borrow a separator to return from failure

The [22-fraction predecessor](https://github.com/siraben/fractran-self-interp/tree/f8a50b5)
used two unconditional jumps. With just one, success and failure must both
reach mode 3, but only failure should erase the prospective quotient Y.
Sending failure to a separate mode solves half the problem: how to return?

The two real separators go 9→0 and 10→1. Their common jump of −9 also
gets us from **12 to 3**. So the failure branch creates exactly the data
needed by that fraction, and mode 12 gives erasing Y higher priority.

| Step | ΔR | ΔT | ΔC | ΔA | ΔD |
|---|---:|---:|---:|---:|---:|
| 1→12, fraction 4 | −1 | +2 | −2 | −1 | +1 |
| 12→3, fraction 12 | 0 | −2 | +2 | +1 | −1 |
| Net | −1 | 0 | 0 | 0 | 0 |

This is a legitimate conditional, not an assumption about the magnitude of
the program. Immediately after the numerator separator, C≥2 because that
separator just deposited two units, A=2, and T=0. Thus fraction 4 is enabled
exactly when R>0. It leaves T=2 and D≥1, so the return is always enabled
once Y is empty. The remaining R drains in mode 3, before D is cleared.
Neither P nor X is touched during the detour. No guest digits are inserted.

## 23 → 22: two counters with a shared parity bit

Originally the denominator separator decremented a divisor register z;
the numerator separator initialized a weight register a by adding one.
Let e=1 during the numerator field and 0 during the denominator field.
Store `A=2a+e` and `D=2z+e`. Ordinary operations on those registers use
pairs, ignoring the low bit. Now the same `A+1 D−1` does both jobs:

| Transition | Before (A,D) | After (A,D) | Effect on (a,z) |
|---|---|---|---|
| denominator → numerator | (2a, 2z) | (2a+1, 2z−1) | (a, z−1) |
| numerator → denominator | (2a+1, 2z+1) | (2a+2, 2z) | (a+1, z) |

The first subtraction is legal because z is a positive denominator. The
second is legal even when z=0. The temporary separator in mode 12 changes
both low bits together and restores them before ordinary work resumes.

## Loading costs

Counting actual fraction applications, fraction 20 costs 10 including
restoration and fraction 21 costs 5. A 7/8→5/6→7/8 load loop costs 15.
Starting in mode 3 with P=F and X=N would cost `13N + 15F + 15`
applications before entering the first reader. Instead we supply that state
directly as `13^F · 37^N · 2^9 · 5^3 · 19^2`. Unlike the earlier design,
this also handles the empty program because there is no fallback from 9.

On success, C moves directly to T instead of going through P. Only the
unread suffix still pays the load-loop cost. [test_reload.py](test_reload.py)
checks the states and counts using the raw fractions without batching.
