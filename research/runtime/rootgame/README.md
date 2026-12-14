# ROOTGAME in Θ(10ⁿ) steps with 12 fractions

The key is to **scale only the remainder and the trial root**. When an odd
subtraction fails, it has split the root counter into two parts, one of
which is exactly the remainder. Don't undo that split: use it directly to
set up the next digit. Two other tricks make this fit: share the refill
with conversion to output, and use the scaling exit itself to initialize.

[Exact decimal listings](listings.json) (all reduced, 12 rows each):

* **digits**: the simplest construction. Input `173 * 2^n`, halt at `2^d`
  with `d = floor(sqrt(2) * 10^n) mod 10`, including `n = 0` and `d = 0`.
* **compact**: the same contract and asymptotics with all numerators and
  denominators below 2³¹. It trades some scale steps for much smaller rows.
* **batch**: share a restoration between two refill steps. This improves
  the upper bound and many actual counts but doesn't win for every digit.

The existing [12-row program](../../../programs/rootgame/program.json) costs
`(280/33) * 100^n + O(10^n)` steps. Each new listing is strictly faster
for every `n` (see below). No precomputed input, observer, or new halt test.

## The recurrence

Let `M_j = 2 * 100^j`, `q_j = isqrt(M_j)`, `r_j = M_j - q_j²` and
`q_{-1} = 0`. Stage `j` starts trial root `x = 10 q_{j-1}` with budget
`w = M_j - x²`. This is 2 at the start, and `100 r_{j-1}` thereafter.
While `w >= 2x+1`, subtract `2x+1` and increase `x` by one. There are
`d_j = q_j - 10 q_{j-1}` successes, exactly the next digit (0 to 9), since
`q_j = floor(10^j sqrt(2))`. This leaves `x = q_j`, `w = r_j`.

Two strict inequalities pay for two guards:

* `r_j > 0`, since `M_j` has odd 2-adic valuation.
* `r_j < 2q_j`. Equality would give `(q_j+1)² = M_j+1`, impossible since
  `100 = 1 mod 9` and 3 is not a square mod 9. The old program uses this
  same strict bound.

## digits: implementation and priority proof

A letter denotes a prime; its lowercase version denotes its exponent. The
following are **fractions**, in priority order. `N=2, W=3, U=5, B=7,
H=11, T=13, C=173`. Juxtaposition denotes multiplication, not concatenation.

```text
 1   C / H                     restore
 2   H² U W^100 / (C² T)       scale the paired part
 3   H² U / (C² B)             scale the unpaired part
 4   H B / (C T)               refill
 5   1 / (C B)                 refill exit
 6   W² / C                    initialize or exit scale
 7   B^10 / U                  expand new countdown
 8   T / (W B)                 pair
 9   C B³ / W                  successful subtraction
10   C² U W^96 / (N T)         advance a digit
11   N C / B                   convert to output
12   1 / N^10                  reduce mod 10
```

At the start of a trial the **whole integer** is
`N^(n-j) W^(M_j-x²) B^(2x)`. Row 6 alone sets this up from the seed:
rows 1–5 fail, and row 12 cannot steal any of the index even when `n >= 10`.
During a trial there is no control prime until a branch is taken.

**Success.** Row 8 runs `2x` times, leaving at least one W. Row 9 spends
one W and sets `c=1, b=3`. Row 4 followed by row 1 moves each T back to B;
row 5 spends **one B** on exit. Thus `b=2x+2`, `w=M_j-(x+1)²`. All earlier
rows are disabled at the appropriate boundaries: in particular the two-C
rows never fire with only one C. This trial costs `6x+2` steps.

**Failure.** Write `q=q_j, r=r_j`. Row 8 now runs `r` times, costing `r`,
with `w=0, t=r, b=2q-r`. Both `t,b` are positive. If `j<n`, row 10 consumes
one N and one T. The two-C mode takes priority: rows 2 and 3 each need two
restorations, producing a total of `u=2q` including the unit from row 10.
Now `b=t=0`, so row 6 fires twice, even when only one C remains. Thus
`w=96+100(r-1)+4=100r`. Row 7 runs `2q` times producing `b=20q` before any
pairing. This is exactly the next stage. From row 10 through row 7 the cost
is `1+3(2q-1)+2+2q=8q`.

**Final conversion.** If `j=n`, there are no N's. Row 11 consumes one B
and produces one N and a refill control. Despite the new N, the controlled
refill runs **before** row 10, draining all T. After the exit `b=2q-2`.
Repeat row 11 followed by row 5 until `b=0`: each pair consumes two B's
and issues one N. The exit always has a B, even if the first row 11 took
the very last unpaired B (`r>0` refills it). The cost after pairing is
`2q+2r` before row 12. Only now is the integer a pure power of two, `2^q`;
row 12 applies `floor(q/10)` times and the machine halts. As in the original,
it is **halt**, not the first intermediate power of two, that gives the digit.

All loops just described drain finite counters, increase `x` up to `q_j`,
or advance `j` up to `n`. This proves termination as well as the value.

## compact: spend extra steps only on scaling

Use `N=2, W=3, T=5, B=7, H=11, U=13, C=173`. Represent one logical B
by B² and one logical T by T¹⁰. Make exactly these substitutions throughout
`digits` except for rows 2, 3, 7 and 10, which instead use **physical** units:

```text
 2   H² U W^10 / (C² T)
 3   H² U^5 / (C² B)
 7   B² / U
10   C² U W^6 / (N T)
```

At a nonfinal failure the physical counts are `t=10r`, `b=4q-2r`. The
first T in row 10 and the remaining T's in row 2 give `10r` U's and
`100r-4` W's. Row 3 supplies the remaining `20q-10r` U's. Both sources
empty, so row 6 again supplies four W's, and row 7 makes `40q` physical
B's. All other steps preserve the logical encoding exactly. The replacement
for the `8q` scale cost is `1+3(10r-1+4q-2r)+2+20q=32q+24r`.

## batch: half as many refill restorations

Use the same primes as `digits`, with two physical B's per logical B.

```text
 1   C² / H²
 2   H^4 U W^100 / (C^4 T)
 3   H^4 U / (C^4 B²)
 4   H B² / (C T)
 5   1 / (C B)
 6   W² / C
 7   B^20 / U
 8   T / (W B²)
 9   C² B^6 / W
10   C^4 U W^92 / (N T)
11   N C H / B²
12   1 / N^10
```

On success the `2x` pairs leave an **even** number of T's. Row 9 issues two
C's; each pair of row 4 transfers converts both to H, then row 1 restores
both. Row 5 fires twice, leaving `4x+4` B's. Cost: `2x+1+3x+2=5x+3`.
Nonfinal failure works as in `digits`, but with four C's. Each scale transfer
still takes two restorations, the four exits add eight W's to `100r-8`,
and the total scale cost is `8q+2`.

On final failure row 11 spends two B's and issues one C **and one H**.
The first row 4 thus enables row 1 immediately. Thereafter row 4 can run
until all `r` T's have been transferred: when C runs out, row 1 has priority.
No four-C test can pass. It remains to check cleanup with a possible lone H.

After `i` calls to row 11 (`1 <= i <= q`), all T's have been refilled,
and after draining C via row 5, the predicted counts are

```text
h = (r+i) mod 2,      b = 4(q-i)+h,      n_exponent = i.
```

Indeed each call issues two control units in total, row 1 conserves that
total, and each exit takes one control and one B. The T's contribute `2r`
B's once, restoring the original total to `4q` before the costs of calls
and exits. The parity formula counts H production minus pairs restored.
The predicted `b` is nonnegative, so every exit really has a B; before each
call after the first, `b>=4`, and before the first `b>=2`. The control total
before exits is at most three, so no scaling. Finally `r ≡ q (mod 2)` since
`M_j` is even: at `i=q` both `h` and `b` are zero. This also handles `n=0`.
Cost after final pairing: `q` calls, `r` transfers, `(q+r)/2` restorations,
`2q` exits, i.e. `(7q+3r)/2` before row 12.

## Exact runtime and comparison

Put `k=q_n`, `D=sum(d_j, j=0..n)`, `L=floor(k/10)`. Every sum below runs
from `j=0` to `n-1`. One step means one successful multiplication.

```text
digits   7 + 2k - D + L       + sum( 8q_j + 298r_j)
compact  7 + 2k - D + L       + sum(32q_j + 322r_j)
batch    6 + (7k + D)/2 + L   + sum( 8q_j + 2 + 497r_j/2)
```

To derive these, the total budget spent on **successful** subtractions is
`A = 2 + sum(100r_j) - sum(r_j, j=0..n)`. Sum `6x+2=3(2x+1)-1` or
`5x+3=(5(2x+1)+1)/2` to get `3A-D` or `(5A+D)/2`. Add one initialization,
all failed pairings (including the last), nonfinal scale costs, final
conversion and `L`. This counts every restoration, including the last one.

Since `sum q_j < sqrt(2) * 10^n / 9`, `r_j < 2q_j`, `D <= 9(n+1)`, the
three respective upper bounds are `7+98*10^n`, `7+110*10^n` and
`11+85*10^n+7n`. For `n>=2` even these are below the old lower bound
`8*100^n`; see the table for `n=0,1`. Conversion alone needs at least `2k`
steps. All three runtimes are **Θ(10ⁿ)**; the multipliers depend on digits
and remainders, not a claimed limiting constant. More generally, any fixed
listing that materializes a unary exponent of order `10^n` needs at least
that order of time, since a step adds at most a constant to an exponent.
That is not a lower bound for all ways to compute one digit.

| n | d | original | digits | compact | batch |
|--:|--:|--:|--:|--:|--:|
|0|1|11|8|8|10|
|1|4|882|337|385|317|
|2|1|85,153|1,907|2,387|1,883|
|3|4|8,487,830|41,166|47,886|37,169|
|4|2|848,514,563|259,197|314,349|244,399|
|5|1|84,848,781,853|1,782,746|2,269,370|1,768,988|
|13|0|848,484,848,484,878,183,333,294,734|154,971,662,664,010|201,760,726,928,506|157,464,166,984,454|

From the repository root:

```sh
python3 research/runtime/rootgame/check.py
node research/runtime/rootgame/zero.cjs
```

The Python script checks reduced rows, ordered literal integer execution
through `n=2` (old) and `3` (new), and a separate **unaccelerated** ordered
exponent implementation through `n=3` (old) and `5` (new). It compares whole
halt integers against integer square roots and times against the formulas.
The bigger table entries are from the formulas; the Node check independently
runs all new listings at index 13 with the repository's guarded accelerator,
checking halt at 1 and the exact logical counts. No Rocq proof or unrestricted
minimality claim is made here.
