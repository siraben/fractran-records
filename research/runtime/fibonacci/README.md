# Fibonacci: save the threes, not the twos

Six reduced fractions, in order:

```
7844067/500000, 500/1617, 1/210, 441/250, 11/3, 5250000/1
```

The next integer supported on 2 and 3 after `2^a 3^b` is `2^b 3^(a+b)`
for every `a,b >= 0`. It costs **`3a + 3b + 5`** multiplications, saving
`2b` from the [original six](../../../programs/fibonacci/program.json).
No observation or restoration is skipped. The largest operand decreases
from 8,859,375 to 7,844,067.

## Why the order of the transfers matters

The old schedule stored `a`, spent three steps per `b` copying it to two
places, then spent two steps per unit of `a+b` returning the sum. Instead,
store `b`, spend three steps per `a` moving it to the now empty second
register, and distribute `b` to both registers during the return. The
three-step loop now needs no net change to temporary storage. Its two resets
still double as the return instruction. Both algorithms use five fixed
steps per round, even with empty loops.

Write `D(x,y,z) = 2^x 3^y 11^z`, and define the fixed multipliers

```
P = 2^4 3   5^6 7   = 5250000        Q = 2^3 5^5 = 25000
A =     3^4     7^5 = 1361367        H = 210^2   = 44100
B = 2^2 3^3 5^3 7^3 = 4630500
```

1. At `D(a,b,0)` rows 1–4 lack 5 or 7. Each row 5 swaps one 3 for
   one 11. At `D(a,0,b)` row 6 gives `P D(a,0,b)`.
2. At `P D(x,y,z)` row 1 needs a fifth 2, so it wins exactly for `x>0`.
   The successive rows and states are

   ```
   1    A D(x-1,y,z+2)
   2    B D(x-1,y,z+1)
   2    P D(x-1,y+1,z)
   ```

   At `A` and `B` row 1 lacks `5^6`, but `3·7²·11` is available including
   the displayed temporary data. After `a` iterations row 1 fails and row 2
   lacks a second 7. Row 3 gives `Q D(0,a,b)`.
3. At `Q D(x,y,z)` row 1 lacks `5^6`, and rows 2 and 3 lack 7.
   Row 4 gives `H D(x,y,z)`; row 1 still lacks `5^6`. For `z>0`, row 2
   gives `Q D(x+1,y+1,z-1)`. When `z=0` row 2 lacks 11. Row 3 runs twice,
   stripping `H` via 210 and leaving `D(b,a+b,0)`.

Thus the entire row word is `5^b 6 (1 2 2)^a 3 (4 2)^b 4 3 3`. Every
strictly intermediate state has an 11 from storing, or a 5 or 7 from a
multiplier. This includes the empty-input case: `1 -> P -> Q -> H -> 210 -> 1`.
From seed 3, observing time zero and every subsequent supported integer
therefore gives exactly `(F_n,F_{n+1})`, with no halt. The times increase by
at least five and cover all finite times between successive observations.

## Time and lower bounds

For **any fixed finite listing**, let `K` be its maximum absolute change
in either output exponent in one step. A correct listing has `K>0`.
A return changes the exponents by `(b-a,a)`, so

```
T >= max(1, max(|b-a|,a)/K) >= max(1, (a+b)/(3K)).
```

Through observation `n` from 3, the second exponent alone grows by
`F_{n+1}-1`, costing at least `(F_{n+1}-1)/K`. These arguments do not
require any transfer schedule or limit on the number of auxiliary primes.
Thus linear round cost and exponential time in the observation index are
asymptotically tight for a fixed machine. Specifically, the new time is

```
t_n = sum_{i=0}^{n-1} (3 F_{i+2} + 5) = 3 F_{n+3} + 5n - 6,
old_t_n - t_n = 2(F_{n+2} - 1).
```

Both sums telescope. Relative to `3 F_{n+1} + 5 F_{n+2} + 5n - 8`, the
limiting ratio is `3φ/(3/φ+5) ≈ 0.708204`, about **29.18% fewer steps**.

`K` is not a uniform constant when operands can grow. [Lower bounds](LOWER.md)
proves an actual minimum leading coefficient of 3 (relative to `a+b`, both
worst direction and Fibonacci direction) for a six-row three-transfer class
including both orders, arbitrary batch sizes and shared controls, with a
fixed number of default steps. It also explains a discreteness result for
bounded edge cost and what remains open outside the restrictions.

## Validation

From the repository root:

```sh
python3 research/runtime/fibonacci/check.py
# Optional, with z3-solver 4.16.0:
python3 -B research/runtime/fibonacci/search.py
```

`check.py` compares both listings by literal integer multiplication and
`divmod`, stopping at the first actual observation, not at a predicted time.
It checks a 41 by 41 grid, larger cases, and 18 consecutive returns from 3.

| Input or target | Original | New |
|---|---:|---:|
| (0,0) | 5 | 5 |
| (0,1) | 10 | 8 |
| (1000,0) | 3005 | 3005 |
| (0,1000) | 5005 | 3005 |
| (999,1001) | 8007 | 6005 |
| (2584,4181) | 28662 | 20300 |
| Return 18 from 3, reaching (2584,4181) | 46450 | 32922 |

[Faster.v](Faster.v) adapts the [original proof](../../../programs/fibonacci/Proof.v)
using the same ordered integer `guest` semantics. It checks the listing,
`round`, `tick_closed`, `time_saved` (arithmetic comparison), `never_stops`
and `fibonacci_outputs`, not the searches or lower bounds. With Rocq 9.0.1
and Stdlib 9.0.0, compile in a clean scratch directory, e.g.:

```sh
mkdir -p .auto/fib-proof
cp proof/Semantics.v research/runtime/fibonacci/Faster.v .auto/fib-proof/
(cd .auto/fib-proof && rocq compile -Q . Fractran Semantics.v &&
 rocq compile -Q . Fractran Faster.v && rocqchk -silent -Q . Fractran Fractran.Faster)
```

`search.py` reuses the [schedule solver](../../../programs/fibonacci/synthesize.py)
with the new deltas. It tests the `(1,3,2)` unit loops, rows 5 and 6 as store
and default, two control primes, fixed offsets and positive fixed gaps. In
this model the four gap triples totaling 3 or 4 are unsatisfiable. Of six
totaling 5, only `(1,1,3)` and `(1,2,2)` fit. Neither admits a maximum operand
below 7,844,067 in the solver check over all six assignments of 5,7,11 to
the temporary and two controls. Larger primes cannot help: replace each by
a smaller unused prime. These are template-specific computational exclusions,
not unrestricted minima.
