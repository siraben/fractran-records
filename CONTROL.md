# Can the loader do more of the work?

Use one-based fraction numbers (including the two restorers). The 22 rows
are not 22 independent operations:

| Fractions | Modes | Work |
|---|---|---|
| 1–2 | all | Reconstitute the two sides of the mode |
| 3–6 | 9/10, 10, 0–13, 0 | Discard weight; reject; reset remainder; discard quotient |
| 7–9 | 24, 25 | Double weight while adding to divisor or product, with carry |
| 10–13 | 30/31 | Reverse weight, extract ternary digit, dispatch separators and set bits |
| 14 | 28/29 | Double weight for a zero bit |
| 15–19 | 9, 10, 10, 10–12, 12 | Seed multiplier; rewind; discard old state and divisor; recover old state |
| 20–22 | 0–29, 1–37, 38–41 | Load and jump +12, fall through +2, return −12 |

Mode parity distinguishes the two fields. For a one bit the jump is −6;
for a zero bit it is a sequence of +2 steps and a −12. Both pass through
28/29, but only a zero bit still has B to double. A carry at 25 visits 13,
which returns via a program load if there is one available, or six +2 steps.
The two paths agree on all data except the split of P+T. This is why the
loader can run during division without affecting the arithmetic.

## A cheaper successful restart

At the numerator separator, T=0 and C+P=F. Write s=P for the suffix. The
original transfer C→P followed by P→T copies F−s units twice. Change only
fraction 16 to C→T. Now only s units take the P→T path. Failure still jumps
out before the rewind; the counterweight is untouched in that case.

The old and new paths meet at exactly the same mode-30 state. For s>0 the
first two loads advance 10→22→34 (even the smallest nonempty suffix is 70).
Then 34→36→38→26, followed by the 26↔38 loop and 26→28→30. For s=0 the
new path just takes ten +2 steps. Mode 12 cannot modify the answer because
10 has already emptied X and D; 24 and 28 see no B.

Counting **actual fraction applications**, including restoration, +12 costs
13, +2 costs 6 and −12 costs 39. Thus a load/return pair costs 52. Starting
after the local work in 10, moving k≥2 units costs
`2·13 + 4·6 + 39 + (k−2)·52 = 52k−15`. The exact saving per success is

* `52(F−s)` if s>0;
* `52F−75` if s=0 (the new path costs 60).

For `[1/1]`, F=70, so this saves 3,565 applications every guest step.
`test_reload.py` checks both cases against the original row, one fraction
at a time, without the accelerator.

## What the input can supply for free

For **nonempty** guests one can start directly in the first reader at
`13^F · 37^N · 2^30 · 5^11 · 19^2`. This is still the permitted input form:
just change the two input primes and the fixed multiplier. It saves exactly
`52F−60 + 42N` startup applications (three loads to 36, then 38→26,
F−3 load/return pairs, two final +2 steps, and N copies at 12).
The default encoding retains the empty-program halt. Entering 30 with T=0
would repeatedly read zero bits instead. Neither direct entry nor direct
rewind removes fraction 19: after a failed fraction with a nonempty suffix,
the new prospective quotient must still be replaced by the saved guest.

## How one separator replaced two

In the 23-fraction version (`e1da60a`), fractions 12 and 13 both consume T=2, add two C and jump −21. But the first
must subtract one D to represent d by `D+R=d−1`, whereas the second must
seed A=1. If both add A, mode 9 seeds N+1 rather than N. If both subtract D,
a valid numerator separator at d=1 finds D=0 and falls into the bit handler.

Could the three control rows pay the missing A by fixed increments instead?
Keep the present weight reversal, arithmetic rows and mode layout. Let the
extra A on +2 be u. The repeatable 26↔38 load loop requires +12 and −12 to
cancel. The zero-bit cycle has six +2 steps and one −12, apart from such
pairs. It needs zero extra A, so −12 must contribute −6u and +12 must
contribute 6u. Hence a path contributes u times half its net displacement.
The 9→31 path would add 11u, the 10→30 path 10u. A common separator would
need the former to supply one **less** A, forcing u=−1. That would make
the +12 loader consume six A, even at carry returns with fewer than six A.
It also disables startup with A=1. This rules out that particular rewrite,
not a 22-fraction interpreter in general.

The solution is to change the representation, not the jumps. Let a and z
be the old A and D. Between the denominator and numerator separators let
e=1; at all other times let e=0. Maintain

```
A = 2a + e     D = 2z + e
```

All ordinary arithmetic works on pairs, ignoring e. The common separator
adds one A and removes one D:

| Transition | Before (A,D) | After (A,D) | Effect on (a,z) |
|---|---|---|---|
| denominator → numerator | (2a, 2z) | (2a+1, 2z−1) | (a, z−1) |
| numerator → denominator | (2a+1, 2z+1) | (2a+2, 2z) | (a+1, z) |

The first subtraction is legal since z=d>0; the second is legal even if
z=0. Every other A or D change is doubled, so every other guard has the
same truth value as before. The initial condition changes from one A to
two. No extra mode or flag is needed.
