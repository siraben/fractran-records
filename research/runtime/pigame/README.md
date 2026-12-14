# PIGAME: grow the cutoff on input decrements, not decimal units

**22 fractions**, or **21** with a different expansion. Both reduce the baseline's $\log\log T=\Theta(10^n)$ to **$\Theta(n)$**; $T$ is still doubly exponential. Both are strictly faster at **every** index, counting successful multiplications including restorations. No claim of optimality. From $2^n$ or $89\cdot 2^n$, the first subsequent pure power of two is $2^{\lfloor 10^n\pi\rfloor\bmod 10}$, including 1 for digit zero. The tagged input saves one step. The same rule repeats from every answer.

The [baseline](../../../programs/pigame/proof.html) grows the precision once per unit of decimal scaling work. Here each input decrement buys just 15 precision passes, independently of the size of the decimal scale. The key is to **use division cleanup as the scaling loop**. The last incomplete subtraction can turn every remaining unit of `w` into two of `y` before erasing `y`. This same transfer multiplies the scale by ten in setup. In addition:

* The terminal product exits by the already shared `+2` transition. Both modulo exits shorten the divisor by one; refill now inserts the extra unit. This saves another fraction.
* Start the products directly at `(2·10^n,1)`, halving both division operands. Restore two precision units at a time.
* Integer batches delay fast growth without any branch on an index. The second batch in the 22-row version reduces the cutoff at index 3 from 85,103,119,764 to 4056 and permits a smaller asymptotic base. Both variants use an [effective analytic bound](analytic.md), not a heuristic about runs of nines.

## Ordered fractions

Each letter here is a prime, powers and juxtaposition mean ordinary integer arithmetic. `89` denotes the input tag. These are exact reduced fractions; [pigame.py](pigame.py) also prints both complete decimal lists. The very large operands are a tradeoff, especially $3^{3888}$ (1856 decimal digits); the 21-row variant's largest is $3^{184}$ (88 digits).

```text
Q=2 T=3 E=5 R=7 W=11 A=13 B=17 U=19 V=23 X=29 Y=31

 1  A/U                   2  B/V
 3  X T V^5/(E^2 B^5)     4  Y T V^4/(E^2 B^4)
 5  E^2 U^2/(T A^2)       6  89/(A^4 B R E^4 X Y^2)
 7  W^5 U^4/(Y A^4)       8  89 R^14/(A^4 B Q E X W)
 9  Y T U V^4/(E^2 X A^3 B^2)
10  U^2 B/(E A^3)        11  1/(A^5 W^5 Q^10)
12  1/(A^5 W^5)          13  X^2 V^5/(W^5 A^2 B^3)
14  A^2/B^2              15  T^3888/E^2064
16  T^32/E^56            17  Y/(X W^5)
18  Q Y A^5/X            19  Y^2/W
20  A^4 B E^7 X Y^2/89   21  1/Y
22  89/1
```

For **21 rows**, replace rows 15–16 by the single fraction `T^184/E^96`. Use the same row labels below. The letter `E` in this list is the prime 5, not the mathematical cutoff $E$ below.

## Priority and costs

Lowercase names denote exponents. Normalized control is absent, 89, or $A^m B^{5-m}$ for $0\le m\le5$. Rows 1–2 restore `U,V` to `A,B` before anything else. This is the [interval trick](https://codegolf.stackexchange.com/a/246682) used by the baseline. The table records normalized effects; charged steps include both restoration rows. All decreases are required. Only **reachable uses** are given for the unguarded tail.

| Row | Mode → next | Changes | Steps |
|---|---|---|---:|
|3|0 → 0|e−2, x+1, t+1|6|
|4|0–1 → same|e−2, y+1, t+1 (3 wins in 0)|5|
|5|2–5 → same|t−1, e+2|3|
|6|4 → 89|r−1, e−4, x−1, y−2|1|
|7|4–5 → same|y−1, w+5|5|
|8|4 → 89|q−1, e−1, x−1, w−1, r+14|1|
|9|3 → 1|e−2, x−1, y+1, t+1|6|
|10|3–5 → m−1|e−1 (always absent in 5)|3|
|11,12|5 → off|w−5, also q−10 for 11|1|
|13|2 → 0|w−5, x+2|6|
|14|0–3 → m+2|—|1|
|15–16|89 → 89|e−a, t+b/2 per batch (a,b)|1|
|17|off → off|x−1, w−5, y+1|1|
|18|off → 5|x−1, q+1, y+1|1|
|19|89 or off → same|w−1, y+2|1|
|20|89 → 4|e+7, x+1, y+2|1|
|21|off → off|y−1|1|
|22|off → 89|—|1|

The tail cannot interrupt a numbered mode: 0–3 always have row 14 as a fallback; 4 always has positive `e` and thus row 10; 5 always has a positive block of `w` after refill. With tag 89 or no control, none of rows 1–14 is enabled. Of the tail, only row 22 can touch a pure power of two.

### Setup

From the tagged input row 20 dispatches to 4, then row 7 twice. At this checkpoint, after $i$ decrements, set $z=10^i$. The invariant is

$$q=n-i,\quad x=1,\quad w=10z,\quad e=7+\delta_i,\quad r=t=y=0,\qquad \delta_0=0.$$

If $q>0$, row 8 enters 89 with $e=\delta_i+6$, $x=0$, $r=14$, $w=10z-1$. One pass does the following:

1. Starting with $v=e$, for each batch $(a,b)$ in priority order take $h=\lfloor v/a\rfloor$, leave $v\bmod a$ for the next batch, and put $bh/2$ into `t`. The batches are $(2064,7776),(56,64)$ or just $(96,368)$. Let $F$ return the final residue plus $\sum bh$.
2. Since `x` is empty, rows 17–18 fail. Row 19 moves `w` to twice as much `y` (nonempty only on the first pass). Row 20 adds seven to `e`, one to `x`, two to `y`, and enters mode 4; row 5 restores `t`. Thus `e` is now $7+F(e_{\rm in})$.
3. If `r` remains positive, **before** row 7, row 6 removes the temporary `x,y` increments and sends $F(e_{\rm in})+3$ back as `e`. Otherwise row 7 converts $2(10z-1)+2=20z$ units of `y` to $100z$ of `w`, restoring the checkpoint.

Thus $\delta_{i+1}$ is $F(\delta_i+6)$ followed by fourteen applications of $v\mapsto F(v+3)$. Every $b-a$ is divisible by four and $6+14\cdot3=48$, so all $\delta_i$ are multiples of four. On exhausting `q`, row 8 fails; row 10 enters 3 with $e=2E-2$, for the even cutoff $E=4+\delta_n/2$.

**Exact setup cost.** For the pure seed charge $1+1+10$ initially, then for each decrement $1+(10z-1)$ for rows 8 and 19, 14 for row 6, $100z$ for row 7, and $1+\sum h(1+3b/2)$ per pass for expansion, dispatch and restoration. Finally add 3 for row 10. Subtract one for the tagged seed.

**Growth.** Let $L$ be the first batch's input size and $\rho$ its output/input ratio. Since the optional second ratio lies between 1 and $\rho$,

$$L+\rho(v-L)\le F(v)\le\rho v.$$

Indeed only a remainder below $L$ misses the first ratio. Write $G=\rho^{15}$; $2^{28.7}<G<2^{30}$ by integer powers. We have $\delta_{i+1}\le G(\delta_i+48)$, while $\delta_{i+1}-L\ge G(\delta_i-L)$. Direct recurrence gives $\delta_3>L+2$ in both cases. Therefore $E>2^{28.7(n-3)}$ for $n\ge3$, $E<30\cdot2^{30n}$ for all $n$, and $E=\Theta(G^n)$. In particular, the 22-row version has the smaller $G$: $(162/43)^{15}$ versus $(23/6)^{15}$.

### Products

Count `w` in blocks of five. Write $(s,a,b)$ for mode 3 with $e=2s-2$, $a$ blocks and $x=b$, all other data zero. Initially this is $(E,2\cdot10^n,1)$. At $s\ge2$:

1. Row 9 consumes an `x` and the first pair of `e`. In mode 1, row 4 takes $s-2$ further pairs. Each pair yields a `t` and a `y`. Row 14 returns to 3; row 5 restores `e`. Repeating exhausts `x` with $y=b(s-1)$.
2. Row 10 removes one `e` and enters 2. Row 13 spends a block for two `x` and enters 0, where row 3 takes $s-2$ pairs of `e` (one odd unit left), each yielding `x,t`. Rows 14 and 5 return and restore. Each block therefore gives $s$ units of `x`.
3. With no blocks left row 14 enters 4, where row 7 converts `y` to blocks. Since `r,q` are zero row 10 removes the last odd unit and enters 3. This gives $(s-1,b(s-1),as)$.

Counting the table rows gives the exact descent charge

$$b(13(s-1)+2)+a(9s-11)+7.$$

The first term includes row 7; per `x` the costs are $6+5(s-2)+1+3(s-1)+5(s-1)$. Per block they are $6+6(s-2)+1+3(s-2)$. The fixed term is two uses of row 10 and one of row 14.

Two descents multiply the first accumulator by $s(s-2)$ and the second by $(s-1)^2$. The final descent from 2 swaps roles. At $s=1$ this gives

$$x=N=2\cdot10^n E((E-2)!!)^2,\qquad w/5=D=((E-1)!!)^2.$$

Now `e` vanishes. Neither 9 nor 10 can fire; 13 needs mode 2, **not** 3. Row 14 enters 5 and row 12 spends one block and drops control, at total cost two.

### Division and first observation

Off control, row 17 pairs `x` and blocks into `y`. After $D-1$ pairs, if any `x` remains row 18 spends one more, increments `q` and takes mode 5 with **$D$** units of `y`. Row 7 restores $D$ blocks. Row 11 if $q=10$, otherwise 12, removes the tag and one block, also removing ten `q` if appropriate. Neither exit can see the input. Thus each complete subtraction costs $6D+1$.

For $N=uD+v$, $0\le v<D$, the last pairing exhausts `x` after $v$ pairs. Row 19 converts the $5(D-1-v)$ remaining `w` to twice as many `y`; row 21 erases all `y`. This costs $2v+15(D-1-v)$ including pairing. This also handles exact multiples. Every state before cleanup has an odd tag or positive odd-prime data, including pending restorations; even the final pairing creates `y`. As $E\ge4$, $D\ge9$. The first subsequent power therefore has exponent $u\bmod10$. [The analytic proof](analytic.md) identifies $u$ with $\lfloor10^n\pi\rfloor$. Row 22 always prevents halting.

## Runtime and comparison

Setup is $O(E+10^n)$: over all batches $\sum h(b-a)\le\delta_n$, and $b\le8(b-a)$. In fact setup is at most $15+29n+123\cdot10^n+20\delta_n$. Each descent costs at most 22 times the new sum of accumulators. That sum at least doubles until the final descent, where it does not decrease. Hence total descent cost is at most $66(N+D)$. Since $N>D$ by the integral bound, $N\ge2\cdot10^n E$, and division consumes `x` one at a time, these estimates give $N\le T<500N$. Counting factors as in the baseline yields $\log T=\Theta(E\log E)=\Theta(nG^n)$ as $n\to\infty$. In particular $\log\log T=n\log G+\log n+O(1)$.

For $n\ge1$ the baseline cutoff exceeds the new one by at least four: at 1 compare 4,893,354 to 28; for $n\ge2$ compare $4\cdot2^{2\cdot10^n}$ to $30\cdot2^{30n}$. Each extra two cutoff units multiplies $N$ by $E(E+2)$, and the baseline also doubles both operands. Thus baseline division alone is longer than the entire new run. At zero compare the exact times below. Both conventions subtract the same one step for tagged seeds.

| Index | Baseline cutoff | New cutoff (22 / 21) | Pure setup steps (22 / 21) | Pure total (22 / 21) |
|---|---:|---:|---:|---:|
|0|4|4|15|868 (baseline 1850)|
|1|4,893,354|28|154|28,787,952,183,403,442,698,873,643,491,701|
|2|223 bits|188|4581 / 1836|1163 bits each|
|3|2223 bits|4056 / 85,103,119,764|51,234 / 346,044,315,161|42,780 bits / not expanded|

A restricted comparison: among positive **even** cutoffs for this Wallis approximation giving the **full scaled floor**, the least cutoffs at indices 0–3 are 4, 28, 188, 3858. Indeed $p_{E+2}/p_E=E(E+2)/(E+1)^2<1$, and `bounds.py` checks the floor and its predecessor at each threshold. Thus the first three cutoffs cannot be decreased under that condition. This does not bound other approximations or programs aiming directly at a residue.

## Reproduce

From this directory, standard Python 3.9+, assertions enabled:

```sh
python3 -B pigame.py  # literal decimal listings
python3 -B bounds.py  # exact analytic certificates
python3 -B check.py   # both seeds, baseline read from programs/pigame/program.json
```

`check.py` runs ordinary integer multiplications at index 0 and on small product tests. Its independent generic exponent walk factors each fraction, tests priorities including both restoration rows, and accelerates only repeated blocks with preserved inequalities. For every multiplication it keeps all winning requirements, a failing requirement per earlier row, a non-power witness and (when checking setup) a non-target witness. Under a translation each slack changes linearly. The minimum slack over repetitions occurs at an endpoint, so the tightest slack per signed coordinate certifies even an enclosing repeated block. This checks **full first observations and step counts at indices 0–2 for both candidates**, setup through index 3 for all three programs (also 10 and 31 for both candidates), and products at common cutoffs. For index 3, `node third.cjs` independently runs the 22 fractions from both 8 and 712 using the gallery’s guarded accelerator, without a trace buffer. It verifies that the first subsequent power is 2 in both cases and that the full 12,879-digit step count from 8 agrees with the recurrence (one fewer step from 712). The simulator is given neither the digit nor the expected step count. No new Rocq verification; the production proofs apply only to the production listing.
