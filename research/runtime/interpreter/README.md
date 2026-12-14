# A faster 14-fraction interpreter on the identical seed

The two restorers can do more than restore the control. Let one of them also
supply reader units, and **bias the reader by the mode**. A tape extraction
then has to send just one unit through the reload loop instead of two. Two
additional copies of control information make both edges of that loop cost
two multiplications each instead of five. A redundant tape counter lets the
empty reader halt immediately instead of transferring the input away.

For the same halting guest and input, with `old` the [published cost](../../../site/interpreter.html#cost),

- `24 new < 19 old` (the supremum `19/24` is sharp);
- `old ≤ 2 new` for nonempty guests (also sharp);
- the empty guest takes `6n + 10` instead of `17n + 25`.

These are **constant-factor gains**, not a different asymptotic order. There
is also a fixed-seed lower bound for *any* interpreter below. The price of
this design is larger operands (399 decimal digits in all, 15 primes rather
than 12). No claim of minimality; this is research, not a Rocq-checked change.

## Listing

```
49500/161, 343/217968750,
22717684874598501408192000000/86001419,
52929528236389160156250/2599925251,
5240023295402526855468750/98001617,
22183353389739990234375/5779624774,
12679144361447125/372085601097627648,
660247268112927734375/6971884060724352,
526090549722900390625/3538283502289536,
22257411025801203125/3320614507113598464,
797705078125/350080021610871552,
3238694483630515625/9298899992600064,
1127/600210000, 1870171875000/2401
```

Keep the [original input](../../../README.md#input) exactly:
`7^8 · 11 · 17^F · 29^n · 37^(d−1)`, `n>0`. Take the LCM `d` of denominators
as written; `a/b` gives `k=a(d/b)` marks. A field followed by suffix `s`
has tape value `(2s+1)2^k`. The empty list uses `F=0,d=1`. No execution of
the guest goes into this encoding. The contract is halting equivalence,
not equality of final integers.

## How to derive and check the rules

Names denote exponents. Lowercase `u,v` here are restoration tokens.

```
 A  K  H  L   T   Z   C   P   u   Y   v   D   X   R   B
 2  3  5  7  11  13  17  19  23  29  31  37  41  43  47
```

At a decision (both tokens zero), mode `m` means

```
(A,H,Z,L) = (2m,m,m,8−m),    t = T−m,    K = T+4P−1.
```

Only `t` is virtual; **it can be −1**. This matters on a rejection. Rows
1 and 2 have the following changes and priority `U` before `V`:

```
U: u−1 A+2 H+3 L−1 T+1 K+2
V: v−1 A−1 H−8 L+3 K−2
```

In the next table a jump by `j` adds `j*(2,1,1,−1,1,1)` to `(A,H,Z,L,T,K)`.
The data column is additional: a change `dt` in `t` adds `dt` to `T` and
`dt+4dP` to `K`, including the displayed change `dP` of `P`. To get the
**raw** row, take that net vector and *subtract* the indicated restorers.
Positive coordinates give numerator powers, negatives denominator powers.
[interpreter.py](interpreter.py) implements exactly this construction.

|row|modes|j|data|restoration word|T min|K raw/full min|price|
|---:|:---:|---:|:---|:---|---:|---:|---:|
|3|0–2|6|R−1 D+1 C−1 P+1|–|0|0/0|1|
|4|0|0|X−1|VUVV|1|0/0|5|
|5|0|0|C−1 t+2|VUVV|0|0/0|5|
|6|1|0|Y−1 X+1|VUUVV|2|0/0|6|
|7|6|0|Y−1|VUUUVUUUVU|7|8/10|11|
|8|4|0|B−1 X+1 D−1 R+1|VUUUVUUV|5|4/6|9|
|9|4|−2|B−1 X+1 Y+1|VUUUVV|5|2/4|7|
|10|5|0|t−4 C+1 P+1|VUUUVUUUV|10|6/8|10|
|11|5–7|−5|t−2 C+1|VV|7|3/7|3|
|12|5|0|X−1 B+1|VUUUVUUUV|6|6/8|10|
|13|4–8|−1|P−1 t+2|U|0|5/5|2|
|14|0–4|1|–|V|0|0/0|2|

Here is a finite verification procedure for the table. Substitute each
`m=0..8` in the four control coordinates and add the raw row. Nonnegativity
gives exactly the modes shown. For a mode in range, read the restoration
word left to right, checking that its letter is the first applicable
restorer. The most negative partial sum of `K` changes, starting at zero
and including the raw row, gives the full requirement by negation. For
example row 10 needs 6 units itself and the first `V` needs two more;
`UUU` replenishes six before the next `V`. `T` can only increase during
restoration. The other data guards are precisely the displayed decrements
of actual registers, excluding virtual `t`. [check.py](check.py) performs
this check from the decimal fractions. The raw/full distinction matters:
**only** raw minima determine dispatch; below we check the full budgets for
every row that wins. The word consumes all tokens, proving the net changes
and price `1 + length(word)`.

Design choices behind this table:

- In mode 5 the reader has `T=2w+6` for unread tape `w`. Row 10 consumes
  **ten** `T` but gets six back, so it extracts pairs without losing the
  offset. The suffix is held as `P`, not `2P`. The reload adds two `t` per
  `P`. Skipping one reload in the shared rejection path can therefore leave
  `t=−1`; mode 1 encodes that as the legal `T=0`.
- On singleton rows returning to mode `i`, use `i+1` copies of `U` and
  three `V`. This demands `2i−1` units of `A` and `8−i` of `L`, so their
  intersection picks out `i`. The same choice for target 2 after a jump
  from 4 gives row 9. The extra `H` tests `m≥4` in row 13 with just one
  `U`, since the raw row consumes four `H`. `Z` enforces `m≥5` in row 11.
  A single `V` gives the `L≥4` test in row 14. Row 3 needs no restoration.
- `K` starts at zero. At `m=5,T=6`, row 12 must fail if `P=0` and complete
  its restoration if `P≥1`. The values `K=5` versus `K≥9` straddle both
  thresholds. This is an actual divisibility test, not external filtering.

## Dynamics and halting proof

All the following transitions include restoration. The table preserves
`t+2P+2C=2F+1` and `D+R=d−1`. The seed starts in mode 0 with `t=1,C=F,Y=n`.
Row 5 rewinds `C` into `t`, row 6 installs `Y` in `X` in mode 1, and five
uses of 14 bring us to the reader. In general the trial checkpoint is

```
m=5, t=2w+1, C=F−w, X=n, D=d−1, P=Y=B=R=0.
```

**Reading.** For any digit in a trial write `w=2z+b`, `b=0,1` (after the
first digit `Y,R` need not be zero). Row 10 runs `z` times: each time
`T≥10`, hence `K≥9`. It leaves `P=z,T=6+2b`, adding `z` to `C`. For `b=1`,
row 11 wins (`K≥7`), depositing one more `C` and entering mode 0 with
`t=1`. For `b=0,z=0`, nothing applies: in particular `K=5` blocks 12.
This includes the empty guest. For `b=0,z>0`, row 12 has `K≥9` and moves
all `X` to `B`. Row 13 enters mode 4 with `P=z−1,t=3`.

**Counting.** Mode 4 with a nonempty buffer has `T=7,K≥6`. Row 8 wins if
`D>0`; otherwise 9 increments `Y` and enters mode 2, where a carry reset
below restores `R` to zero. Two uses of 14 then return to 4. Both cases move
one `B` to `X` and increase `dY+R` by one, maintaining `0≤R<d` after reset.
This works also at `d=1` (nothing to reset). On emptying `B`, the loop
`4→3→4` (13,14) transfers remaining `P` into `t`, and 14 goes to 5 with
`t=2z+1`. Thus the next unread value is `z`. The separator following `k`
marks finds `X=n` and `nk=dY+R`. Since `k=a(d/b)`, this gives exactly the
integrality test and, on success, the quotient for the original `na/b`.

**Shared reset.** The following are `mode:t`, not `mode:T`:

```
carry unit       2:3  --3--> 8:3   --13--> 7:5 --11--> 2:3
first rejection  0:1  --3--> 6:1   --7*--> 6:1 --11--> 1:−1
drain unit       1:−1 --3--> 7:−1  --13--> 6:1 --11--> 1:−1
```

Row 3 uses one `R`, restores a `D`, borrows a `C` and creates one `P`.
A mark has deposited `z≥1` before any carry; a separator deposits one
before rejection. Row 11 returns the `C`. At `8:3` row 11 is out of range;
at `7:−1`, `T=6` blocks it. At `7:5` it wins (`T=12`); at `6:1` we have
`T=7,P≥1,K≥10`, so row 7 first empties `Y` and 11 then wins. Carries never
visit 6. The first rejection leaves an extra `P` in place of two `t`;
the drain can repeat even with `T=0` in mode 1. All uses of 13 have
`P≥1,T≥3` (including the last reload from mode 4 after rejection), hence
`K≥6`. In particular there is no partially funded restoration.

**Decision.** Let `s` be the suffix after the field. On success `R=0`, so
mode 0 with `T=1` discards `X` and rewinds all `C=F−s`. Mode 1 has `T≥2`
and installs the quotient. On failure the first rejection bypasses mode 0's
discard and rewind, and mode 1 has `Y=0` after the drain. Row 14 advances
to mode 4 and the reload loop empties `P` (`s` on success or `s+1` on
failure). Tape conservation now gives the full tape on success, or suffix
`s` on failure. This proves the checkpoint invariant.

Every inner run is finite by the indicated counter decreases; reading
halves the tape and failures shorten the list. Therefore a scan selects
the first applicable fraction or halts. Each success takes positive time,
including identities. Concatenation proves halting in the forward direction;
determinism forces arbitrarily long prefixes for an infinite guest run.

## Exact cost

Charge every multiplication. Loading costs `5F+6n+10`. For one trial let
`w=(2s+1)2^k` and `nk=dq+r`, `0≤r<d`.

* A mark with next tape `z` costs `10z+10n+2+4(z−1)+2 = 14z+10n`
  outside the division. The `z` sum to `w−(2s+1)` by halving. The
  separator costs `10s+3`.
* Counting adds `9nk+(6d−4)q`: a carry costs `7+6(d−1)+4=6d+5`
  instead of 9. A complete reset unit costs `1+2+3=6`.
* Success costs another `5(n+F−s)+6q+4s+10` for erasure, rewind,
  installation, reload and advances. Rejection costs
  `4+11q+6(r−1)+8+4(s+1)=6r+11q+4s+10`.

Adding and substituting `dq+r=nk`, sum the following over exactly the
fields tried in every scan, **including** the final unsuccessful scan:

```
14(w−s) − 1 + 25nk + { 5(n+F−s) + 2q    if r=0
                     { 7q                otherwise.
```

Add loading once and nothing for the empty reader. The published bill
instead loads for `9F+9n+25`, charges `28(w−s)+4+36nk` per trial plus
`9(n+F−s)` on success, then `8n` at the last empty reader.

For failure `q≤nk/2` since `d≥2`, so the new unit term is at most
`(25+7/2)nk = (19/24)36nk`. For success even `q≤nk` suffices. The other
terms, including loading, strictly improve on this ratio. For sharpness
take single fields `k/2` with odd `k→∞` and odd `n=2^(2k)+1`: the guest
fails immediately and `nk` dominates `F=2^k` and `n`. Conversely, for
nonempty tapes loading costs at least half the original (`F≥2,n≥1`).
Each trial saves at most half its old cost with slack at least `7nk−3`
above half; the last trial covers half the old terminal `8n` as well.
`[1/2]` at 1 attains half (156 versus 78). Hence the same Θ bound as in
the published proof, including its exponential tape term.

## A fixed-seed obstruction independent of this construction

Consider **any fixed finite** listing with this same seed and halting
contract. Let `c` be the largest exponent of 17 in any reduced denominator.
Append `d/d` to any halting guest. This strictly increases `F` without
changing `d` or any other seed coordinate, and makes the guest nonhalting.
Until the original exponent falls below `c`, changing it upward cannot
alter even one first-applicable decision, including a halt test. Each
multiplication decreases it by at most `c`. Thus `c>0` is necessary and
**every halting run costs at least `floor(F/c)`**, since with fewer steps
the larger seed would halt too. For the new listing `c=1`. This explains
why a uniformly sublinear startup-to-halt cost in the tape value is
impossible; it does not force a fresh payment after each guest step.

Likewise let `e` be the largest denominator exponent of 29. If a guest
has any nonhalting input, it has arbitrarily large ones: multiply that
input by powers of a prime coprime to `d`, preserving every divisibility
test along its run. Comparing with such a larger input proves a
`floor(n/e)` bound for every halting input of that guest. Mixed guests
exist, e.g. `[2/3,3/2]` halts on 1 and cycles on 3, so `e>0` is necessary.
Neither argument establishes an unrestricted `Ω(nk)` or `Ω(hF)` bound.

## Reproduction

From the repository root, Python 3.9+ without dependencies:

```sh
python3 research/runtime/interpreter/interpreter.py
python3 research/runtime/interpreter/check.py --article
```

The check compares both decimal listings by literal integer multiplication
and independently factored single-step exponent execution on nine cases,
plus 417 further exponent comparisons, four literal cycles and the first
nine full reader checkpoints of the growing guest `[2/1]` at 1 per listing.
`--article` adds the last line below (exponents only, no batching). Selected
step counts:

|guest|input|published|new|
|---|---:|---:|---:|
|empty|50|875|310|
|2/4|32|6327|4174|
|1/6, 1/3, 1/2|72|40679|21684|
|3/2|16|26275|18573|
|1/2|2048|203667|139681|
|3/2, 1/5|5|21827299|11209325|

Adapted from [the published interpreter](../../../program.py) and
[benrg's control construction](https://codegolf.stackexchange.com/a/246682),
[CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/).
