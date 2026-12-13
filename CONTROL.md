# Correctness of the 19-fraction interpreter

[program.py](program.py) gives the exact factored listing. Compile as in
[verify.py](verify.py): start with 2/3, 5/7;
for (l,h,j,ops) multiply the factors in ops by
`3^(l+j) 7^(38-h-j) / (2^l 5^(38-h))`. Thus at decision points the control
is `2^m 5^(38-m)` and a row tests l ≤ m ≤ h, then advances m by j.
Use the challenge F unchanged, including F=0 for the empty program, and start at

    11^F 37^N 2^2 5^36 13^5 19^2

Run `python3 verify.py` to print the fractions and check 771 reference cases.

## Control flow

The first two fractions exhaust the exponents of 3 and 7 before testing
any other fraction. The numbers in this diagram are **modes**, not indices.
The only fallback, available in modes 0–21, adds two to both mode and T.

```
  denominator:   6 → 8 → 10 → 12 → 14 → 16 → 18 → 20 → 22
    numerator:   1 → 3 →  5 →  7 →  9 → 11 → 13 → 15 → 17 → 19 → 21 → 23

      set bit:  22 → 14         23 → 15
     zero bit:  22 → 18         23 → 19
    separator:  22 →  1         23 →  2
        carry:  15 → 13 → 15    reset at 13: 13 → 38 → 34 → 13
      success:   2 ↔  0          2 →  4 → 6
      failure:   2 → 27 →  6    reset at  6:  6 → 31 → 27 →  6
      restore:   6 ↔  4
```

Repeated local operations precede the fallback. Modes 18/19 consume all B
before loading P. They empty P before reaching 20/21, so those modes never
jump back. Fraction 3 tests R in modes 2–13, but R is zero there except
when rejecting in 2, draining in 6 or resetting in 13.

## Reader

At all decision points `T-m + 7P + 28C = 28F+3` by direct substitution.
The fallback adds 2 to both m and T. In 18/19 each load takes one P, adds
3 T and goes back four modes. B is already empty so two fallbacks complete
the transfer of one P to seven T. Two more fallbacks enter 22/23.
Initially mode 2 converts all F units of C to 28 T each, and only fallbacks
are needed to reach 22, with Y=N, A=2 and T=28F+25.

At 22+e (denominator e=0, numerator e=1), T=28U+25+e for unread U,
P=B=0, A=2w+e for weight w. Transfer pairs of A to B, leaving A=e.
For U=3q+t remove 84 T per iteration to get P=4q and T=28t+25+e.

* t=0: a load enters 18+e, where B becomes four A per unit. If P=0
  instead, U=0 and no rule applies: the guest scan is exhausted.
* t=1: spend 50 T and add two P to enter 14+e with T=3+e. Process B
  as below, then fall through to 18+e.
* t=2: spend 77 T and one D, add one A and enter 1+e with T=4+e.

The ordinary bits thus leave A=4w+e and, after loads, T=28q+25+e.
The separator advances to the other field with the same q unless rewound.
In all three cases the increase of C is 2q+t. The separator rule has
priority over the one-bit rule, which in turn precedes the load. For a
nonempty U ending in zero, q>0 because the high digit is a separator. For
U=0 the denominator reader has T=25 and P=0. After transferring the weight
no rule applies. This also covers an empty input program.

## Arithmetic

Start each fraction with w=1, Y=N, X=D=R=0. Mode 14 converts B to four A
and two D per unit. Thus at the denominator separator D=2d for positive d;
after it D=2d-1. Mode 1 discards B; 3 and 5 see X=0. Mode 7 converts Y
into X and two A per unit, so the numerator starts with A=2N+1 and X=N.

For a numerator set bit, mode 15 adds four A per B while counting each unit
into the quotient and remainder. If D≥2 consume two D and add one R.
Otherwise add one Y and enter 13 with T=2 to reset R. Each reset converts
one R to two D: go to 38 with T=76, load to 34 with T=79, borrow the
separator back to 13 with T=2. The other changes cancel. A≥5 after a carry,
and C≥2 since the denominator separator. Fall through to 15 with T=4.
Hence after each unit D=2(d-1-R)+1 and dY+R counts all units processed,
including for d=1. At the numerator separator Y=floor(Na/d), R=Na mod d.
D is positive so the separator is enabled, leaving A=2 and D=2(d-1-R).
Here a is the numerator. The spent weight obeys the crucial inequality

```
B = N·2^k > N·a ≥ floor(N·a/d) = Y,
```

where k is the bit length of a. In particular the argument does not assume
that Y≤N, or that a/d was supplied in lowest terms.

## Shared erasure

Success (R=0): mode 2 discards B first. Each X becomes one Y and one B
and jumps to 0, consuming two T. Mode 0 cancels Y and B together, then
falls through to 2 restoring T=5. This erases X without changing Y.
All C is then converted to T, and mode 6 clears D. Loading P gives U=F.

Failure (R>0): before discarding B, mode 2 instead takes the reset to 27
with T=79. The borrowed separator immediately returns to 6 with T=2,
leaving an extra P. Remaining R units reset via 31 (T=76), 27 (T=79),
6 (T=2), as in carries. A=2 and C≥2 suffice. In mode 6 the paired erase
now consumes all Y against the spent weight B. Each X then becomes Y+B
and jumps to 4 with T=0. Mode 4 drops all B, including any surplus weight
on the first trip (X=N>0). **T=0 disables a second X transfer**, so the
fallback returns to 6 with T=2. This restores Y=N. Mode 6 clears D; C
is unchanged since the real separator and loading P gives U=q.

On both kinds of reset the jump consumes one R and borrows two C and one
A. The separator returns both C and the A. The jump adds three D, guaranteeing
that the separator can remove one D; the net gain is two D. In modes 31 and
38 the separator cannot fire at T=76, but the new P guarantees the load can.
In modes 27 and 34 the separator takes priority at T=79. Thus no temporary
state can strand the machine. Even the final failed fraction, with no suffix,
loads the extra P from rejection and reaches mode 22 with exactly T=25.

Each reset, transfer, or load consumes a finite counter. Digits shrink U,
and failed tests move to a strict suffix. Thus the only infinite executions
are infinitely many successful guest steps, exactly as required.
