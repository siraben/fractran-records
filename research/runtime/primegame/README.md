# Eight rules: odd trial divisors and a two-at-a-time reload

Start at **10**. Log every subsequent positive power of ten, with no other test.

```text
1/17745  11/65  637/55  31142475/22  8450/9  324201153375/56  1/25  232331967868/1
```

This is a new listing, not a different way of running the old one. One
successful multiplication costs one step. Even candidates take **16 steps**
including cleanup. For prime candidates the leading cost falls from
**14 n² to 3 n²**. The time from the seed to prime p is still Θ(p³/log p),
with a limiting speedup of **14/3**. No optimality claim. The tradeoff is
larger fraction sides; all eight are reduced.

Run these checks from the repository root (Python 3.10+, standard library):

```sh
python3 -B research/runtime/primegame/check.py
python3 -B research/runtime/primegame/synthesize.py
```

The first checks 13 families of words and compares both decimal listings by
literal integer stepping from 10. It checks *every* result for a power of ten,
compares the complete log to independent trial division and the predicted
step indices, and checks each candidate boundary through 127. The second
reconstructs the winning branch of the search. Neither is a Rocq proof.

| Output exponent | [Baseline](../../../programs/primegame/proof.html) | New |
|---:|---:|---:|
| 2 | 15 | 15 |
| 3 | 105 | 54 |
| 5 | 500 | 144 |
| 7 | 1,311 | 318 |
| 11 | 3,773 | 810 |
| 13 | 6,546 | 1,368 |
| 31 | 59,163 | 11,862 |
| 61 | 344,828 | 69,864 |
| 97 | 1,085,416 | 221,592 |
| 127 | 2,244,931 | 461,634 |

## Finding the program

There are two distinct savings compared with the [previous five-row
core](../../../programs/prime-search/EIGHT.md):

1. **Keep one bit when erasing a success.** Remove pairs from the divisor
   register A, not single units. Its parity is the parity of the candidate,
   since the least divisor of an even candidate is 2 and all divisors of an
   odd candidate are odd. The seed already has the right bit. Incrementing
   the effective divisor by 1 now gives either 2 (even candidate) or 1
   (odd candidate). Route the 1 to a *synthetic failure*, not a test by 1.
   The failure row can then always add **2**, including on the first odd
   trial. With the new core, the even branch doesn't have to divide at all.
2. **Use the oddness in the inner loop too.** A reload now only occurs for
   odd d. Arrange to move d+1 units back in pairs. The old synthesis used
   unit transfers costing 2 steps to count, 5 to reload and 7 to prepare.
   This walk costs 2, **1** and **3** respectively, amortized over the long
   parts of the loops. Boundary costs are included below.

I explored two-counter walks, changing the cycle targets in the spirit of
[the original synthesis](../../../programs/prime-search/synthesize.py).
In the selected walk, the three independent return counts on the controls
X,Y are `51`, `23` and `412`. Their desired effects are

```text
51    A + B − F − 3D       count
23    2F − 2A              reload two
412   3D − B               prepare
```

These are unusually short: with five distinct nonzero control jumps, two
independent two-step cycles use four distinct jumps (two opposite pairs),
so a third independent cycle cannot also have length two. This observation
only concerns this control-walk model, not arbitrary programs.

[synthesize.py](synthesize.py) fixes the selected jumps, the above cycle
sums, and the choice that rows 1–3 drain one A without changing B. It solves
for data changes in −4…4 with row 5 consuming D alone, giving 375 cores.
The independent cycle sums imply changes in A+F and 3B+D are linear in
control displacement. Resolving (x,y) as x times jump 2 plus (x+y)/2 times
jump 5 lets us synthesize entries that change the effective divisor and
candidate by (+2,0) and (+1,+1), respectively. The search bounds x+y by 4
and 6, takes one F on failure, and bounds the B changes by −3…2 and −1…2.
The restart tests use n=2…13. The advance tests use odd n=3…19 and odd
d=3…n, skipping d>3 when d−2 divides n. Each run has a 20n step cap.
These endpoint tests leave 492 listings before prime assignment.
Lexicographically minimizing the two sampled totals (advance including
the following trial, then restart) leaves two at (3830,150);
minimizing the largest side over both orders of 2,5 and permutations of
3,7,11,13 gives the listing above. This is a reconstruction, not an
exhaustive study or a correctness test for all survivors.

## Proof of the orbit

Use the exponents `(A,B,F,D,X,Y)` of **`(5,2,7,3,11,13)`**. The columns
of the first two primes are swapped compared with the baseline. The first
row preserving nonnegative entries wins:

```text
    A   B   F   D   X   Y
1  -1   0  -1  -1   0  -2
2  -1   0   0   0   1  -1
3  -1   0   2   0  -1   1
4   2  -1   1   4  -1   3
5   2   1   0  -2   0   2
6   3  -3  -1  11   4   0
7  -2   0   0   0   0   0
8   0   2   5   0   2   4
```

Rows 1–5 conserve `A+F−Y` and `3B+D−(X+Y)/2`. A word lists one-based
rows in execution order. To verify priority, [check.py](check.py) gives
for each word a minimum input and the coordinates that may independently
increase. At each step the chosen row works at the minimum and every
earlier row fails on a **fixed** coordinate. Thus the increments are
carried unchanged, by induction. At every strict interior state at least
one of F,D,X,Y is positive at the minimum, ruling out any hidden power.
These finite checks apply to the unbounded families below.

### Start a candidate

For n ≥ 2 the start and counting checkpoints are

```text
S(n)   = ((n−1) mod 2, n−1, 0, 0, 0, 0)
T(a,b) = (a, b, d−a, 3(n−b), 0, 0)   for the current n,d.
```

The seed is S(2). If n is even, `82(411)^3` takes S(n) to
`(0,n−2,2,6,0,0)`, i.e. T(0,n−2) for d=2. **Two** applications of `51`
reach `(2,n,0,0,0,0)`. This works even at n=2.

If n is odd, `8(411)^2 511` gives `(0,n,1,0,0,0)`. This is the synthetic
failure, with previous divisor 1 and r=0. Use the following advance to try
3, then 5,7,… after each genuine failure.

### Advance and prepare an odd divisor d

The previous failure is `(r,n,d−2−r,0,0,0)` with at least one F. Row 6
gives `(r+3,n−3,d−3−r,11,4,0)`. Apply `32` as many times as possible
while A ≥ 2, then `3` if A=1. This consumes r+3 steps. The result depends
on the parity of r:

* Odd r: `(0,n−3,d,11,4,0)`. Set q=2.
* Even r: `(0,n−3,d+1,11,3,1)`. For n ≥ 5 use `411` to reach
  `(0,n−4,d,13,2,0)` and set q=1. For n=3 the only possibility is the
  synthetic failure; `512412` takes `(0,0,4,11,3,1)` to `(0,0,3,11,4,0)`.
  Set q=2 in this exceptional case.

Now repeat `412` once per remaining B, giving `(0,0,d,3n+q,2q,0)`.
Each `513411` removes two X and one D, so q repetitions give T(0,0).
The cost from failure to T(0,0), including row 6, is

```text
3n + r + 1 + 6 [r odd] + 12 [n=3].
```

### Count and reload

For a < d and b < n, `51` takes T(a,b) to T(a+1,b+1). At T(d,b), b < n,
the absence of F blocks row 1 after row 5. Reload as follows:

```text
52               → (d+1,b+1,0,3(n−b)−2,1,1)
(23)^((d+1)/2)  → (0,b+1,d+1,3(n−b)−2,1,1)
411              → T(0,b).
```

The exponent is integral because d is odd. A reload costs d+6 steps.
Counting terminates at T(a,n) with `a=1+((n−1) mod d)`. Failure means
`a=n mod d` and F>0, so the next advance applies. Success means d divides
n. The first such odd divisor is the least divisor f>1; n itself cannot
fail. Including the even branch, success is always `(f,n,0,0,0,0)`.

### Observations and continuation

A success is a positive power of ten exactly for f=n, i.e. n prime.
Row 7 applies `floor(f/2)` times, strictly decreasing A below B without
changing B, and leaves S(n+1) by the parity property. The only S with
positive A=B is the excluded seed. At all other boundaries outside success
and erasure, a positive F,D,X or Y excludes equality with any power of ten
(or A is zero). In particular the synthetic failure still has one F. The
word checks cover the interiors. Each inner loop above has a finite repeat
count, each count increases b by one, a reload always enables a count,
and failed trials increase d by 2 up to at most n. Thus the program reaches every S(n), with
exactly the required infinite log.

## Exact logical cost

Count from S(n) to S(n+1). Even n cost `11+4+1=16`. For odd n let

```text
k = (f−1)/2
Q = sum floor((n−1)/d)   for d = 3,5,…,f
R = number of d in 3,5,…,f−2 with (n mod d) odd.
```

Starting costs 10 and clearing costs k. Add the advance cost above for
each d, and `2n+(d+6) floor((n−1)/d)` for the count and reloads. For
each failed trial, d times its reload count plus the remainder used on
the next advance sums to n. The final divisor contributes n−f instead;
the first advance has r=0. Therefore the exact odd cost is

```text
C(n) = 9 + 3n(f−1) + 6(Q+R) + 12 [n=3].
```

The step index for prime p is `sum_{n=2}^p C(n) − floor(p/2)`. For the
baseline, the same cancellation in its [cost formula](../../../programs/primegame/proof.html#cost)
gives `C₀(n)=14n(f−1)+5f−22+14Q₀`, with Q₀ summing over **all** d=2,…,f,
and index `1 + sum C₀(n) − p`. For even n, C₀ ≥ 16. For odd n, using
Q₀ ≥ Q and R ≤ (f−3)/2 gives C₀−C ≥ `11n(f−1)+2f−22−12[n=3]`, greater
than n. Thus the first hit ties and all subsequent hits are earlier.

For primes, Q and Q₀ are O(n log n) by the harmonic sum; R is O(n).
The leading costs are 3n² and 14n². For composites f ≤ √n so both costs
are O(n^(3/2)), contributing at most O(p^(5/2)) through p. By partial
summation and the prime number theorem, the sum of prime squares through
p is asymptotic to p³/(3 log p). This gives the stated cumulative ratio,
a constant improvement, **not** a change of asymptotic class for the whole
stream. Even candidates alone improve from linear to constant time.
