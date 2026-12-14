# Linear GCD in seven or eight fractions

Use the gallery convention unchanged: start at `2^a 3^b` and halt at
**exactly** `5^g`, where `g = gcd(a,b)`, including `gcd(0,0) = 0`.
Ordered reduced listings:

```
Seven: 77/26, 13/11, 7/13, 2/35, 3/7, 5/3, 13/2
Eight: 5/3, 26/77, 11/13, 2/11, 7/10, 17/2, 5/17, 11/7
Batch: 63412811/3328, 77/26, 13/11, 7/13, 2/35, 3/7, 5/3, 13/2
```

| Program | Exact logical steps | Sharp bound at maximum exponent N |
|---|---:|---:|
| Gallery eight (`9fa68c3`) | See gallery recurrence | `3N(N+1)/2 + 1` if N > 0, else 0 |
| Seven | `7a + 4b - 3g` | `max(8N, 11N - 7)` |
| Eight | `5a + 4b - 3g` | `max(6N, 9N - 7)` |
| Batch (eight rules) | Seven minus batch savings below | `7.5N + 21.5` (tight infinitely often) |

The key is to **leave the difference in the output register**. Do not
reload it for the next subtraction. Reload only the minimum, which can be
charged to the decrease in the sum of the operands. Seven also reuses both
input registers in the loop. The gallery's restricted lower bound requires
a full reload to `2^minimum 3^difference`, so it does not apply. No global
fraction-count minimum or optimal leading constant is claimed.

## Execution of Seven and Eight

Write `O = 5`. Each letter stands for a prime, and a token means one unit
of its exponent. The common ordered kernel is:

```
               K   M   L   H   J
Seven          2   7   3  13  11
Eight          7   2  17  11  13

K H -> M J
  J -> H
  H -> M
M O -> K
  M -> L
  L -> O
  K -> H
```

Eight prepends `3 -> O`, executing `b` times to prepare `M^a O^b`.
No rule ever makes a 3 in Eight. Seven starts at `K^a L^b`: `L -> O`
runs `b` times before the last rule can fire, then the following reload
prepares the same `M^a O^b` in `2a` additional steps.

**Reload.** At `K^k O^d`, if `k=0` there is nothing to do. Otherwise
`K -> H` reserves one unit. With this marker present, the top two rules
alternate `k-1` times, transferring one `K` to `M` per cycle. Then `H -> M`
returns the reserved unit. Cost `1 + 2(k-1) + 1 = 2k`, ending at `M^k O^d`.
The priority of these three rows prevents premature comparison or parking.

**Round.** At `M^u O^v` let `k=min(u,v)`, `x=u-k`, `y=v-k`. First
`M O -> K` runs `k` times. If `x>0`, then `y=0`, so all `x` leftover
`M`s move to `L` before **any** of them move to `O`. This detour prevents
restarting the match against the excess itself. If `x=0`, the `y` leftover
`O`s stay put for free. In either case `K^k O^(x+y)` is ready for reload.
This gives `(u,v) -> (k,x+y)` in `3k+2x` steps. The gcd is unchanged,
and if `k>0` the sum drops by `k`. At `k=0` this same round takes `2u`
steps and leaves `O^(u+v)`, including immediate halt if `u=0`. No fraction
applies to any pure power of five, so an earlier such observation cannot
occur. This covers both axes, including the seed 1.

**Cost.** The potential `5u+3v` drops by exactly `3k+2x` per round.
At halt it is `3g`. Adding setup proves the exact times above. For fixed
maximum `N`, equality of the operands gives the first term in each maximum.
Off the diagonal, one operand is at most `N-1` and `g>=1`, so the second
term bounds the time and is attained at `(N,N-1)` for `N>=1`. The linear
order is best possible: for any fixed correct finite listing, a step can
increase the exponent of 5 by only a bounded constant, and `(N,N)` requires
an increase of `N`.

## A faster worst case with the eighth row

Instead of bypassing the initial reload as in Eight, **Batch** accelerates
all long reloads. Fix an integer `B >= 4` once for the entire listing.
Prepend this rule to Seven:

```
K^B H -> M^B J        (11 * 7^B) / (13 * 2^B)
```

For example `B=4` uses `26411/208`; `B=8` gives the displayed Batch.
This is an ordinary FRACTRAN fraction, not a runtime shortcut. It can only
fire within a reload. Each firing and the following `J -> H` replace `B`
copy/reset cycles by one. The marker still reserves one unit, and the
original copy row still handles any tail. A reload of `n` therefore saves

```
s(n) = 2(B-1) floor(max(n-1,0)/B).
```

The exact time is `7a + 4b - 3g - s(a) - sum_i s(k_i)`, where `k_i` are
all the successive minima in the round recurrence above. This improves
Seven whenever a reload has size greater than `B`, but does not always beat
Eight. Increasing `B` trades larger fractions and a later crossover for a
smaller worst-case leading constant. It need not help a fixed input.

### Sharp affine bound

Let `N=max(a,b)`, `m=min(a,b)`, `c=2-2/B` and `D=2(B-1)`. Then
`d(n)=cn-s(n)` is zero at zero, and otherwise cycles through `c,2c,...,D`.
Counting only the setup and first round savings gives

```
T <= 7a + 4b - 3g - c(a+m) + d(a) + d(m)
  <= (7 + 4/B)N + 4B - 10 - 4/B.
```

For the second inequality, write `e=N-m` and subtract the leading term
`(11-2c)N` from the first bound:

* If `b>a`, the remainder is at most `2D - 3 - (7-2c)e`, giving the
  claimed constant at `e=1`.
* If `a>b`, it is at most `2D - 3 - (4-c)e`, enough for `e>=2`.
  At `e=1` consecutive values of `d` sum to at most `2D-c`, so the
  remainder is at most `2D-7 = 4B-11`, also enough for `B>=4`.
* If `a=b`, it is at most `2D-3N`, enough for `N>=3`. For `N<=2` use
  the exact time `8N` directly.

At `(Bt,Bt+1)` for every positive `t`, both deficits are `D`, the gcd
is one and all later minima are at most one. Both inequalities are equalities.
Also `(N,N-1)` for `N>=1` has no later savings and takes at least
`(7+4/B)N - 7` steps. Thus the worst case is `(7+4/B)N + O(1)` for each
fixed `B`. The coefficient approaches 7; this is not a single listing
with coefficient 7 or a claim of optimality.

## Verification and comparisons

[Linear.v](Linear.v) proves `linear_gcd` for Seven and Eight using the
repository's integer `guest` semantics. It checks all earlier failed rows,
exact elapsed time, full final integer and failure of every row at halt.
It also proves `batch_gcd` for the literal `B=8` list, checking the full
integer halt and `2T <= 15N+43`. The exact maxima for Seven and Eight and
the general batch family analysis are mathematical derivations above.
To check in a Rocq 9.0.1 environment with Stdlib (from the repository root):

```sh
mkdir -p .auto/proof .auto/gcd
cp proof/{Semantics,Simulation,Timed,Monomial}.v .auto/proof/
cp research/runtime/gcd/Linear.v .auto/gcd/
(
  set -e
  cd .auto
  for f in Semantics Simulation Timed Monomial; do
    rocq compile -Q proof Fractran proof/$f.v
  done
  rocq compile -Q proof Fractran -Q gcd LinearGCD gcd/Linear.v
  rocqchk -silent -Q proof Fractran -Q gcd LinearGCD LinearGCD.Linear
)
```

`python3 research/runtime/gcd/compare.py` independently runs literal
integer multiplication and division on all four lists from the original
seed. It checks exact answers, times and worst-case claims on the `0..64`
square, plus batch widths 4, 5, 7 and 16 on `0..2B+1` squares, then checks
the following cases. The speedup is not pointwise: the gallery wins on
e.g. equal positive inputs and the positive horizontal axis.

```
    a     b   baseline     seven     eight     batch
    6     4         38        52        40        52
    0  1024       1024      1024      1024      1024
 1024     0       1024      4096      2048      2318
 1024  1024       4096      8192      6144      4636
  987   610       7747      9346      7372      4922
  768   512       4864      6656      5120      3576
  255    17       6137      1802      1292       948
    1   512     393985      2052      2050      2052
  512     1     393985      3585      2561      2703
  512   511     393985      5625      4601      3861
```
