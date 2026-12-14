# Hamming weight in five fractions and 5n − 2H(n) steps

**Asymptotic bound.** For any fixed correct listing let D be the maximum
exponent of 2 in a reduced denominator. D is positive (input 2 must move).
One multiplication can remove at most D twos. None remain at halt, so
T(n) ≥ ⌈n/D⌉, even if the program sometimes restores twos. Thus the existing
linear order in the input exponent is unavoidable. This is not a uniform
leading constant over all listings.

**New ordered listing**, in lowest terms:

```
234/175, 1/30, 250/39, 105/2, 26/7
```

Starting at 2^n it halts at exactly 13^H(n), where H counts binary ones,
in **5n − 2H(n)** multiplications. It saves n + H(n) steps over the
[existing five rules](../../../programs/hamming/proof.html), strictly for
every positive n. The limiting steps per input unit drop from 6 to 5.
Zero is the empty run. [Proof.v](Proof.v) proves the exact integer theorem
and 3n ≤ T(n) ≤ 5n in Rocq, adapting the existing proof's integer tactics,
step composition and induction on binary digits. No simulation shortcuts.

## Borrow an output to start copying

Use the exponents of 2 and 7 as input and quotient. The two factors of
15 = 3·5 mark an unfinished pair. In priority order:

| Name | Fraction | Role |
|---|---|---|
| A | 2·13·3² / (7·5²) | transfer a quotient unit, restore a 13 |
| B | 1 / (2·3·5) | close a pair, also drain the copy loop |
| C | 2·5³ / (3·13) | borrow a 13 to copy |
| D | 3·5·7 / 2 | start a pair |
| E | 2·13 / 7 | count a bit, also start a marked round |

**Initial division.** For n = 2q + b, b ∈ {0,1}, each `D B` consumes two
2s and makes a 7. D wins with no 3 or 5 and at least one 2. After D, one 5
is not enough for A; B wins if a 2 remains. For b = 1, one last D reaches
15·7^(q+1). Neither B nor D has a 2 and C has no 13. Now `E B` leaves
7^q·13. Including this odd exit costs 2q + 3b steps to

```
Q(q,b) = 7^q · 13^b.
```

In general `Q(m,h) = 7^m · 13^h` halts for m = 0. Otherwise `E D`
necessarily reaches `M(m,h) = 15 · 7^m · 13^(h+1)`. This counts the next
one in advance, as in the existing program, but now the 13 itself permits
copying. We may temporarily consume it; the marker 15 alone is not enough.

**Copy one less.** From M(m,h), m > 0, reach 2^(m−1)·13^(h+1) in 3m+1
steps. To see the priority tests, track the part supported on 3 and 5 alone:

* `C A` takes 15 → 625 → 225. C wins since A lacks 5² and B lacks 2;
  C uses the prepaid 13 and A restores it. There are now two 2s and m−1
  sevens. If m = 1, `B B` goes 225 → 15 → 1, consuming both twos.
* If m ≥ 2, A wins again: 225 → 81. There are three 2s, m−2 sevens and
  h+2 thirteens. With a 7 remaining, `C A B` takes
  81 → 3375 → 1215 → 81. At 81 neither A nor B has a 5. At 3375 = 15³,
  A wins even though B is enabled. At 1215 = 3⁵·5, B wins since A needs
  5². Each triple replaces one 7 by a 2, net, and preserves the 13 count.
* When the sevens run out, `C B B B` takes 81 → 3375 → 225 → 15 → 1.
  A is now disabled. This drain costs one 13 and two 2s net. It starts
  with m+1 twos, so every B is enabled. The total is 3 + 3(m−2) + 4.

**Next boundary.** Divide the m−1 twos using `D B` again. If m = 2k+1,
this reaches Q(k,h+1). If m = 2k, a final D reaches M(k,h), *not* the
initial odd exit: this time C has a 13. Both cases cost m−1 steps after
copying. Thus a marked round costs exactly 4m and halves the remaining
argument. The promised final exponent h+H(m) is preserved on either kind of
boundary by H(2k+b) = H(k)+b. Reaching Q(0,h) leaves no other factors and
no enabled rule. In particular, no pure power of 13 can be a false early
result.

**Cost.** From Q(q,b), the positive arguments of marked rounds sum to
2q−H(q) by summing the successive floor halvings of each set bit. `E D`
is needed once per one bit of q. Including the initial division:

```
T(2q+b) = 2q + 3b + 4(2q − H(q)) + 2H(q) = 5n − 2H(n).
```

## Comparisons and limits

* A simpler intermediate win is to change **only** the existing last rule
  to 273/2. The old `65/2, 18/5, 7/6` are forced consecutively whenever
  the first of them wins: no 5, 7 or marker is then present on the existing
  unmarked boundaries, and the second rule restores the consumed 2.
  Their product is 273/2. Replacing each such triple saves 2H(n), giving
  6n−3H(n). This misses the leading-constant gain.
* The earlier **six** fractions `14/15, 5/7, 2/5, 3/4, 13/2, 5/3` still win
  on speed by 2n. The split costs q+b and restoring q costs 2q (reserve
  one, copy q−1 by pairs, release; zero takes no steps). Summing 3q+b
  across divisions gives 3n−2H(n). The [copy obstruction](../../../programs/hamming/proof.html)
  requires four non-division rules if the `3/4, 13/2` block is fixed,
  rules above it require a marker, and the non-division rules leave 13
  alone, never consume 2 or make 3, and restore 3^q to 2^q without
  re-entering the block for every q > 0. Here there is no such block:
  B serves both phases, consumes a 2 even during copying, and C actually
  spends a 13. Thus that restricted result does not prohibit this program.
* Why not simply remove B from the repeated copy triple to reach slope 4?
  Here is an obstruction for that design, even with large operands. Keep
  order `A B C D E`, with B = 1/(2L), D = 7L/2, E = 26/7, L > 1 coprime
  to 2·7·13. Require that `D B` still does the initial paired division on
  n = 2,4. Suppose C still consumes a 13 and is enabled on 7·13·L,
  neither consumes nor produces a 7, and A·C = 2/7 (one transfer in two
  instructions). Then A consumes exactly one 7 and produces a 13. A was
  disabled at 2·7·L on n = 2. Hence it is disabled on 7^i·13^j·L and
  2·7^i·13^j·L for i ≥ 1: more 7s and 13s cannot help. C must require
  a factor of L since otherwise pure 13 would not halt. On n = 4 we now
  have the forced path

  ```
  7² →[E D] 7²·13·L →[C A B] 7·13 →[E D] 7·13²·L →[C A B] 13².
  ```

  A is enabled immediately after C because the product A·C is applicable.
  This gives the wrong answer at 4. This argument rules out only that
  particular shortcut.

## How the listing was found

[synthesize.cpp](synthesize.cpp) searches **firing counts first** instead of
bounding the sizes of whole fractions. A row gives the five changes of
one prime exponent, in rule-index order. Let f(n) be the five firing counts.
Rows for scratch primes (all but 2 and 13) annihilate f(n). The runs on 1
and 2 give independent vectors, since their net changes at 2 and 13 are
(−1,1) and (−2,1). Thus scratch rank is at most three. When it is three,
the two counts span the common kernel, and necessarily

```
v = f(1),  u = f(2) − f(1),  f(n) = (n−H(n))u + H(n)v.
```

Every u entry is nonnegative by considering arbitrarily large powers of
two. The sum of u is the limiting cost per unit; the sum of v is T(1).
For five **used** rules, no column has both entries zero. Sort the five
pairs (u_i,v_i) without fixing priority. Enumerate the input and output
rows x,y by their dot products with (u,v), respectively (−1,−1) and (0,1).
Enumerate all possible primitive scratch rows orthogonal to both vectors.
Positive multiples and duplicate rows add no tests. There is no bound on
the number of distinct scratch primes in this model.

For n = 1 through 16 the search chooses a trace using exactly the required
counts. At every prefix it keeps **all** scratch rows nonnegative on every
prefix so far, since extra such rows can only block rivals, not the chosen
steps. If a row becomes negative on the proposed next step, discard it;
if all remaining rows then vanish on that prefix, rank three is impossible.
Reject a rule that could fire on some pure power of 13. For every chosen
winner, any rival applicable even with *all* retained rows forces a priority
edge. Check old steps again when rows are lost and reject cycles by transitive
closure. Thus no step cutoff or finite scratch-prime allocation is needed.
The final greedy row simplification only affects printing, not pruning.

Run from this directory (C++17):

```sh
c++ -O3 -std=c++17 synthesize.cpp -o synthesize && ./synthesize
c++ -O3 -std=c++17 -DWIDE synthesize.cpp -o wide && ./wide
```

Both runs allow temporary output consumption and absolute changes up to 2
for each of 2 and 13. The default bounds the sum of u by 5, sum of v by 3,
and absolute change per scratch prime by 3. From 57,569 starting choices of
(u,v,x,y) it finds six surviving traces through 16, all with sums (5,3).
These are not six inequivalent programs. For the third trace take index
order `1,4,2,3,0` by decreasing number of set bits in the priority masks,
and read the printed scratch rows as 7,3,5. This gives the listing above.
In priority order the counts are `(n−H, 2n−H, n−H, n, H)`. The three
scratch rows are independent. Up to index permutations, the other printed
variants split two factors of 2 in A·C differently; the even split keeps
the maximum operand at 250.

`-DWIDE` tests slopes at most 4, allowing entry cost up to 6 and scratch
changes up to 4. Of 171,216 starts, 2,448 traces reach the right answers
through 15; **none** survive 16. Together these searches give computational
evidence against a lower slope within those wide bounds, or a lower entry
cost at slope 5 within the default bounds. They do not address smaller
scratch rank, unused rules, or arbitrary exponents and entry costs. In
particular, neither global runtime nor global rule-count optimality is
claimed. Rocq checks the new listing, not the synthesis or exclusions.

## Reproduction

```sh
python3 check.py
# From the repository root, with Rocq 9.0.1 and Stdlib:
rocq compile -Q proof Fractran proof/Semantics.v
rocq compile -Q proof Fractran -Q research/runtime/hamming Research research/runtime/hamming/Proof.v
rocqchk -silent -Q proof Fractran -Q research/runtime/hamming Research Research.Proof
```

[check.py](check.py) cross-checks the Rocq listing, runs the four integer
programs and separately steps the new exponent rules on 271 inputs, including
zero and numbers adjacent to powers of two. Selected step counts:

| n | H | Original five | Fused five | New five | Prior six |
|---:|---:|---:|---:|---:|---:|
| 0 | 0 | 0 | 0 | 0 | 0 |
| 1 | 1 | 5 | 3 | 3 | 1 |
| 13 | 3 | 75 | 69 | 59 | 33 |
| 1023 | 10 | 6128 | 6108 | 5095 | 3049 |
| 1024 | 1 | 6143 | 6141 | 5118 | 3070 |
| 12345 | 6 | 74064 | 74052 | 61713 | 37023 |
