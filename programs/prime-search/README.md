# Searching for an eight-fraction Kilminster variant

**Update: [eight fractions suffice](EIGHT.md).** A separate search found a
program outside the fixed-word family. The original search below is a
bounded exclusion for that family, not a general lower bound.
The target is the ordinary run from 10, observing every positive power of
10 after the seed, with no decoding or filtering.

Run `python3 programs/prime-search/search.py` (standard library only):

```text
length matrices disjoint ordered survivors
6 0 0 0 0
7 15 2258 0 0
8 90 47750 5 0
9 492 850480 44 0
```

## Family tested

In Kilminster's list `3/11 847/45 143/6 7/3 10/91 3/7 36/325 1/2 36/5`,
fold the first fraction into the next two, which regenerate their tests on
C. With A,B,D,F,C the exponents of 2,5,7,13,3 respectively, the following
are the resulting **ordered** logical actions.

| Name | Requires | Change |
|---|---|---|
| Z | B + 2C | D − B |
| Y | A + C | F − A |
| L | C | D − C |
| X | D + F | A + B − D − F |
| H | D | C − D |
| U | F + 2B | 2A + 2C − F − 2B |
| R | A | −A |
| N | B | 2A + 2C − B |

We require an injective additive encoding of these counters by nonnegative
integer exponent vectors. A and B remain the two factors of 10 (either
order); the four data counters A,B,D,F have pairwise disjoint supports.
Each action expands to one fixed nonempty word of physical FRACTRAN rules,
possibly sharing rules, correct on **every** logical input where it wins
(C = 0, 1 or 2), not just reachable inputs. The all-zero state must halt,
so no reduced denominator is 1. We bound **both** `|X|+|Y|+|Z|` and
`|H|+|L|` by 9 physical steps, not the running time, number of primes, or
size of exponents. Kilminster's lengths are 6 and 2. These requirements are
stronger than needed for a prime generator. We even allow spurious powers
inside a word for this exclusion; a surviving control pattern would still
need to be realized and checked.

## Why only five core rules need testing

Write V for the matrix of physical exponent changes, and reuse each action
letter for its vector of rule counts. Call coordinates outside the four data
supports *control*. With all four data counters large enough, only control
can block a rule during a fixed word. Thus X,Y,Z are cycles of a single
deterministic control map, starting respectively at 0, c, 2c, where c is
the control projection of C. Their count vectors are independent: their
images under V have rank two with sole relation X+Y+Z, whose count sum is
nonzero. In particular c cannot be zero. The cycles are disjoint and
simple: intersecting cycles have proportional counts, and a repeated tour
within a word is impossible since each net change has a coordinate ±1 on
A or B.

Control has rank at least two. Otherwise every control change lies on the
line through c. On its nonnegative ray, translate any finite cycle down by
its minimum. Every chosen step is still feasible and previously blocked
steps remain blocked. All cycles therefore have a translate through zero,
contradicting their different counts. Since V also spans the four data
vectors (use R,Y,Z,N and H or L to recover the five logical directions),
its rank is at least six.

For at most eight rules, the kernel of V has dimension at most two. Three
vectors in it, directly from the table, are

```text
P = X + Y + Z       Q = H + L       S = U + R + 2L − X − 3Z.
```

The first rule of H consumes only D support (try the input D alone).
It outranks the first rule of R, which consumes A, by considering D+A.
Throughout X,Y,Z,H,L we can choose D arbitrarily large, so H's first rule
stays enabled and none of these words uses R's first rule. Thus S has a
positive coordinate absent from P and Q; **P and Q must be proportional**.

X's first rule consumes only data and outranks or equals H's first. If
strict, that rule would stay enabled throughout X,Y,Z with large data,
excluding H's first from P. Hence X and H start with the same rule, last
in priority among the rules of P. The first rules of U,R,N are distinct
and outside P: on minimal inputs they consume F and/or B, A, and B
respectively; H's first outranks U's (try X with all data large), and
U's outranks R's which outranks N's (add A to the minimal U or N input).
This leaves at most five rules for P.

On those rules control still has rank at least two: Q uses the same rules,
so H reaches c and the ray argument still applies. The three independent
counts X,Y,Z have zero control change. Hence there are exactly five rules
and control rank is exactly two. All five projected jumps are distinct
(identical guards in the interior would shadow one another), and none is
zero: a zero jump in a cycle would be a self-loop, enabled even at zero,
so it would have to be X's first rule. But X must spend F and cannot
consist solely of H's first rule. Each of X,Y,Z therefore has length at
least two. Finally P and Q have five positive entries and totals below ten, so
both are primitive. Proportionality means **P = Q**.

## Exact finite test

For each common total from 6 to 9, enumerate the three count rows X,Y,Z
up to renaming the five columns. Compute a basis of their nullspace by
integer determinants. Its two rows give all control jumps up to a linear
change of coordinates in the plane. Try every ordering of each cycle and
every possible c from a submultiset H of P containing the common first
rule. Count disjoint simple cycles, then test priority as follows.

The nonnegative control orthant intersects this plane in a pointed cone.
It must contain the cone generated by all visited control points. Those
points span the plane since their differences include every jump. If an
alternative jump lands inside the generated cone, it is certainly enabled
at large data, so the chosen rule must precede it. Reject cyclic priority
constraints. Finally try every ordering of H followed by L starting with
X's first rule and visiting c. These extra points enlarge the required
cone; rerun the same priority test on X,Y,Z. No ordering survives. This
uses only necessary conditions, not a heuristic prime-prefix score.
