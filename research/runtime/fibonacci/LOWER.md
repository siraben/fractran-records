# When does operand growth help?

The [output-growth argument](README.md#time-and-lower-bounds) is universal,
but its constant depends on the listing. This note treats **actual** leading
costs, not just that bound. For a cost `A a + B b + O(1)` compare the worst
direction `max(A,B)` and the Fibonacci direction `(A + φ B)/(1 + φ)`; both
are normalized by `a+b`. The latter is also the limiting ratio of cumulative
cost to `sum (F_i + F_{i+1})`.

* With bounded integer operands and six rules the search space is finite.
  Even with **unbounded** operands, among listings with **exact affine** cost
  on all pairs there is a minimum for either objective: differences at
  adjacent inputs make `A,B` integers, and the growth bound makes them
  positive. Only finitely many pairs can beat the exhibited `(3,3)`.
  This does not by itself identify the best pair.
* The theorem below gives the minimum **3** for both objectives in a
  transfer class, without postulating affine cost or unit batches. It also
  covers the baseline. Unrestricted six-rule programs with residue-dependent
  times need not satisfy the hypotheses. No global minimum or zero-infimum
  claim for those programs follows from letting the largest operand grow.

## Three transfers and their row counts

Require the first-return law on all pairs. Use three data exponents
`(x,y,z)` (2, 3, temporary); all other exponents are controls. Consider six
rows with three fixed nonempty words, store, convert and return, repeated
in that order. Each word restores the controls. There is no prefix before
store. Gaps after each repeated word have bounded length, but can depend on
residues. Each repeating phase admits all three data registers simultaneously
arbitrarily large for a whole iteration. These are ordinary general-pair
transfers, not a promise just along the seed orbit.

Here are the precise bulk changes. Divide each word's count vector and net
change by its fixed positive batch size. The result is the count vector
`s`, `c` or `r` per unit of the amount in parentheses. Each word repeats
that amount divided by its batch size, up to a bounded rounding error. Allow
any positive rational temporary scale `λ` and batch sizes realizing integer
word changes. The table gives changes in `(x,y,z)`.

| Order | Store `s` | Convert `c` | Return `r` | Counts per `a,b` respectively |
|---|---|---|---|---|
| Store twos | `(-1,0,λ)` (a) | `(1,-1,λ)` (b) | `(0,1,-λ)` (a+b) | `s+r, c+r` |
| Store threes | `(0,-1,λ)` (b) | `(-1,1,0)` (a) | `(1,1,-λ)` (b) | `c, s+r` |

Write `u,v` for the last column. The actual row-count vector satisfies
`N(a,b) = a u + b v + O(1)` with bounded vector error. All normalized
counts are nonnegative rationals. Write `|w|` for their sum, so the desired
slopes are `A=|u|, B=|v|`.

**Theorem.** If the default (the first row applicable at 1) fires a fixed
number of times per round, the minimum of both objectives is 3. In fact
`A a+B b >= 3(a+b)` whenever `b>=a`. No bound on operands, number of control
primes, batch sizes or gap lengths across different listings is needed.

## 1. Why batching cannot give fractional slopes here

Let `M` have the signed prime-exponent increments as columns. It has rank at
most 5: `N(0,0)` is a nonzero kernel vector. Its image contains the data
space by the three independent changes in either table row (the two output
changes and the store direction already span it).

When data exponents are sufficiently large, the winner depends only on
controls: take the first control increment keeping all controls nonnegative.
Each repeating word is a cycle of that deterministic walk. If control rank
were zero the same row would always win. At rank one, reachable controls
lie on a ray; one coordinate on that ray serves as a height. In any cycle
subtract its minimum height throughout: chosen steps still work, earlier
rejected steps still fail. Rotate to start at height zero. Determinism there
makes all cycle words powers of the same word up to rotation. This contradicts
independent changes. Thus control rank is at least two, and `rank M = 5`.
This uses the scalar cycle idea of the [original lower bound](../../../programs/fibonacci/proof.html).

The kernel is therefore one-dimensional, spanned by `h=N(0,0)`. Its default
entry `h_D` is positive since the first step at 1 must use the default.
With a fixed default count, the augmented map `w -> (M w, w_D)` is injective
and its value on `N(a,b)` is affine. Consequently `N` itself is affine. Its
slopes `u,v` are **integer vectors** (take adjacent differences). This step
is important: a word consuming many units need not by itself have integral
counts per unit.

## 2. Short control cycles

At zero controls in the saturated store loop the winner `J` is the first
row with componentwise nonnegative control increment. It precedes the
default since the default is used only a bounded number of times. Every
saturated loop uses only rows through `J`. Two distinct rows with equal
control increments cannot both occur in these loops: the earlier always
wins over the later when both have all their data guards satisfied.

**Case I: `J` does not change controls.** The store loop uses only `J`.
Neither other loop can use it, since it would repeat forever at that control
state under saturated data. Thus `s` is disjoint from `r,c`. From `s+r`
integral we obtain `s,r` integral separately, and then `c` integral in either
order. Hence `|s|>=1`, `|c|,|r|>=2`: each of the latter two loops needs at
least two rows to cancel nonzero control increments.

They cannot both have norm 2. If they did, each would use a pair of opposite
control increments. Each pair must be mixed-sign since both rows precede
`J`. The two pairs cannot share a row: its opposite is unique among saturated
winners, and identical pairs would give proportional changes. This uses four
rows before `J`. But for a large target pair the final step must also
precede `J`: the output registers are large already one step before, and
`J` needs only the stored source, since its change is proportional to the
store direction. It cannot be final because it adds temporary data. The
final row must have nonpositive control increment, so it cannot belong to
either mixed pair. Together with `J` and the default that would require at
least seven rows.

For store-twos this gives at least `(3,4)` componentwise. For store-threes
we get at least `(3,3)` or at least `(2,4)`. In the latter case the extra
`b` pays for the missing `a` when `b>=a`.

**Case II: `J` increases controls.** No saturated winner has zero control
increment. Each loop thus uses at least two rows and any two loops together
use at least three distinct rows (otherwise the two cancellations must be
proportional). In fact store and return together use **at least four**.
If they used just three, two independent count vectors cancelling controls
would force those three control increments to have rank at most one. They
include the nonzero nonnegative direction of `J`. Keep just these rows;
both cycles still run since no winning row was deleted. On each parallel
line of motion the feasible region is a half-line in this direction. Measure
scalar height from its lower endpoint. The increments and priority rule are
identical on the two lines, so the minimum-height translation argument again
makes the cycles proportional, a contradiction.

Since the combined counts are integral this gives `|s+r|>=4`, and either
`|c+r|>=3` for store-twos or `|c|>=2` for store-threes. This proves the
claimed inequality in both cases. The [six fractions](README.md) attain
both minima, with one default step. This is a leading-cost argument, not a
lower bound on the additive term.

## 3. Limits of the argument

For **any** six-row program of rank five with bounded (possibly varying)
default counts, even without the three transfers, injectivity gives the exact
identity `N(a,b) = a u + b v + N(a,b)_D h/h_D`, where

```
u = N(1,0) - N(1,0)_D h/h_D,
v = N(0,1) - N(0,1)_D h/h_D.
```

Indeed both sides have the same image under `M` and the same default count.
Thus the slopes exist, and a single default at `(0,0)` suffices for their
integrality (hence also for the minimum-3 proof **in the transfer class**).
With a uniform bound on the cost at `(0,0)` the denominators are bounded
by that cost. Only finitely many such nonnegative slopes can improve on a
given pair for either objective, so there is a minimum in any nonempty such
class. Any rank-five, bounded-default family exploiting arbitrarily fine
denominators must also pay unbounded edge cost. This does not assert that
such a family exists.

There is also a nonzero floor for the common **single-row store** even if
we drop both the fixed default count and the uniform edge bound. In this
case `J` simply stores `p` units of one input, say `m`, per step. It cannot
be the default; it consumes `p>0`. Thus the default never appears in a
saturated loop, so its count is bounded per listing. For large `m` and
large retained input `n`, the default count is independent of `n`:

* At zero controls `J` runs to exhaustion. Immediately afterwards the
  retained register is still `n`, and all other registers depend only on `m`.
* Defaults can only occur in a bounded prefix after that run. Indeed they
  are absent in convert and return iterations, and after conversion the
  stored slot is large (it received `n+O(1)` units). It stays large during
  return and the remaining bounded gaps, so `J` preempts the default.
* During the bounded prefix no guard on `n` can distinguish sufficiently
  large values. This includes the possibility that some initial `J` steps
  were nominally assigned to the first gap.

The count difference for `n -> n+1` is therefore the normalized count
vector for `n` by the identity above, so **that** vector is integral. In
store-threes it is `c` with at least two rows. In store-twos it is `c+r`
with at least three distinct rows (two would force proportional changes).
In particular neither objective can approach zero in this subclass.

These arguments do not settle the unrestricted asymptotic coefficient:
variable default counts, other loop geometries, and programs without
transfer phases are not in general covered by the minimum-3 theorem.
