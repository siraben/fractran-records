# Eight fractions for the primes

Start at 10, and read every positive power of 10 after the seed:

```text
27/1886500 26950/9 507/26950 5/39039 42/13 766584/1375 1/2 4719/1
```

The first hits are at steps 15, 105, 500, 1311, 3773, 6546, with
exponents 2, 3, 5, 7, 11, 13. The final fraction is an integer; it is
always eligible but has last priority. No filtering or decoding is needed.

`python3 programs/prime-search/eight.py` checks the listing, the transition
families below, and the first million steps by literal integer arithmetic.

## Proof

Write a state as `(A,B,F,D,X,Y)`, the exponents of `(2,5,11,13,7,3)`.
The signed changes are the rows of `ROWS` in [eight.py](eight.py). A digit
in a word is a one-based row number: `54` means apply row 5 then row 4.
`check_words` verifies each word on an entire box of inputs: the chosen
row succeeds at the coordinate minima, and each earlier row fails on a
fixed coordinate. Free input increments are added unchanged at every step.
It also checks that a coordinate other than A or B stays positive strictly
inside each word, ruling out hidden outputs.

**Prepare a trial.** For candidate n and divisor d with 2 ≤ d ≤ n, enter

```text
P(k) = (0, n-k, d, 3k-2, 0, 1),   1 ≤ k ≤ n.
```

At `(0,n-1,0,0,0,0)`, row 8 gives P(1) with d = 2. From P(k), k < n,
`5212323` gives P(k+1). At P(n), `5234` produces

```text
T(1,1) = (1,1,d-1,3(n-1),0,0).
```

**Divide.** In general let `T(a,b) = (a,b,d-a,3(n-b),0,0)`. When b < n
and a < d, `54` gives T(a+1,b+1). At T(d,b) with b < n, b ≥ d ≥ 2,
the following reloads the divisor without changing b:

```text
552121      → (d,b-2,0,3(n-b)-2,0,4)
(22121)^d   → (0,b-2,d,3(n-b)-2,0,4)
22123234    → T(0,b)
```

Each `22121` moves one A into F. Thus the trial ends at T(a,n) where
`a = 1 + ((n-1) mod d)`. In particular F is zero exactly if d divides n.

**Try the next divisor.** On failure at T(a,n) we have d < n, n ≥ 3,
1 ≤ a < d. Row 6 produces `(a+3,n-3,d-a-1,2,1,4)`. Move each A into F
with `21221` when n > 3, or `22121` when n = 3. This leaves
`(0,n-3,d+2,2,1,4)`. The word `221232345323` now gives P(3) for the
same n with divisor **d+1**.

**Observe and restart.** Success is `(d,n,0,0,0,0)`. This is a power of 10
exactly when d = n, i.e. n is prime because we stopped at the first divisor
≥ 2. Row 7 drains A, never creating a new equality, then row 8 starts n+1.
The seed uses rows 7 and 8 to start n = 2. At all other word boundaries
one of F,D,X,Y is positive or A is zero. The loops above terminate by
increasing k, b, or d to n or draining A, so every n is reached.

## How the five-rule core was found

The search kept Kilminster's ascending trial divisors but discarded its
control structure. In the interior where A,B,F,D are large, the first five
rows act as a deterministic walk in the nonnegative X,Y plane. I enumerated
small signed jumps, looked for three independent cycle counts on the same
lattice, then assigned data changes to make those cycles do these jobs:

| Word | Net change |
|---|---|
| `54` | A + B − F − 3D |
| `22121` | F − A |
| `5212323` | 3D − B |

I tested the resulting walks with **finite** A,F,D to find ones that
switch cycles at the right boundaries, then synthesized entries from new
candidates and failed trials. The core conserves `A+F-X` and `3B+D-X+2Y`.
The same `22121` works in two different regions of the plane; the two
possible next-divisor paths need not represent a single fixed logical
transition. The earlier [fixed-word exclusion](README.md) does not cover
this machine.

[The reconstruction script](synthesize.py) starts with the selected five
control jumps, **not** with the data columns or entry rules. Run
`python3 programs/prime-search/synthesize.py`. Searching data changes in
−3…3 with those cycle sums and only D consumed by row 5 gives 216 cores.
The script uses linear conservation to propose next-trial and next-candidate
entries with X+Y ≤ 5. It screens them on small division problems (n ≤ 13,
d ≤ 8, step cap 40n), giving 27 programs. Of the 1,296 listings after
prime assignment, the one above minimizes the maximum side. This is a
reconstruction of the successful branch, not a repeat of the wider control
search or a claim that all 27 programs work indefinitely.

If an integer last row is undesirable, replace it by `10367643/5`.
This consumes one B and makes two F, four D and one Y, entering P(2)
instead of P(1); n ≥ 2, so the same proof applies.

## Trying for seven

Keeping these five rows and adding just two cannot implement these trial
checkpoints. Project onto `(A+F-X, 3B+D-X+2Y)`; the core has no effect.
A failed trial requires a net change `(1,0)`, and going from the successful
trial at prime p to the first trial at p+1 requires `(2-p,3)`. Two further
rows would have to span the plane. In their basis `(1,0)` has nonnegative
coordinates, at least one positive, because the coordinates count rule
applications. But `(2-p,3) = (2,3) - p(1,0)` would then have a negative
coordinate for large p. This obstruction applies even if the two extra
rules are interleaved arbitrarily with the core.

I also tried absorbing the erase and divisor-advance operations into a new
**six**-rule core with one extra rule for candidate growth. An exploratory
screen tested 77,802,768 ordered two-counter walks with jumps in −3…3,
five consuming jumps and one nonnegative jump (up to axis symmetry and
some priority pruning). It looked for independent return counts from
small starts, then tried bounded data changes matching unit transfer
cycles and a reset from A alone. No seven-rule solution emerged. This
was heuristic: bounded paths, required intermediate states and particular
transfer scales can all miss solutions. Seven or fewer remains open here.
