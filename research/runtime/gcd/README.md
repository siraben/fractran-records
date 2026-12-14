# Linear GCD in seven or eight fractions

Use the gallery convention unchanged: start at `2^a 3^b` and halt at
**exactly** `5^g`, where `g = gcd(a,b)`, including `gcd(0,0) = 0`.
Ordered reduced listings:

```
Seven: 77/26, 13/11, 7/13, 2/35, 3/7, 5/3, 13/2
Eight: 5/3, 26/77, 11/13, 2/11, 7/10, 17/2, 5/17, 11/7
```

| Program | Exact logical steps | Sharp worst at maximum exponent N |
|---|---:|---:|
| Gallery eight | See gallery recurrence | `3N(N+1)/2 + 1` if N > 0, else 0 |
| Seven | `7a + 4b - 3g` | `max(8N, 11N - 7)` |
| Eight | `5a + 4b - 3g` | `max(6N, 9N - 7)` |

The key is to **leave the difference in the output register**. Do not
reload it for the next subtraction. Reload only the minimum, which can be
charged to the decrease in the sum of the operands. Seven also reuses both
input registers in the loop. The gallery's restricted lower bound requires
a full reload to `2^minimum 3^difference`, so it does not apply. No global
fraction-count minimum or optimal leading constant is claimed.

## Execution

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

## Verification and comparisons

[Linear.v](Linear.v) proves `linear_gcd` for both literal lists using the
repository's integer `guest` semantics. It checks all earlier failed rows,
exact elapsed time, full final integer and failure of every row at halt.
The sharp maxima above are derived on paper from these exact costs.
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
integer multiplication and division on all three lists from the original
seed. It checks exact answers, times and worst cases on the `0..64` square,
then checks the following cases. The speedup is not pointwise: the gallery
wins on e.g. equal inputs and the horizontal axis.

```
    a     b   baseline     seven     eight
    6     4         38        52        40
    0  1024       1024      1024      1024
 1024     0       1024      4096      2048
 1024  1024       4096      8192      6144
  987   610       7747      9346      7372
  768   512       4864      6656      5120
  255    17       6137      1802      1292
    1   512     393985      2052      2050
  512     1     393985      3585      2561
  512   511     393985      5625      4601
```
