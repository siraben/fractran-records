# Seventeen fractions with unary fields: paired reader

This is a separate self-interpreter with **ordinary halting**. It uses a
binary tape of unary fields, not the positional binary fields of the
[19-fraction program](README.md). The [challenge](https://codegolf.stackexchange.com/q/204779)
allows a choice of base but does not explicitly settle whether unary counts
as base 1. The listing below therefore makes no claim to replace the 19-rule
result under the positional interpretation.

[UnaryTheorem.v](proof/UnaryTheorem.v) proves `unary_self_interpretation`
for the exact 17 fractions below, including ordinary halting for an empty
program. Run `nix flake check` to recheck it. The [direct reader](quasi/README.md)
uses the same tape but a different input number and a separate proof.

## Encoding and listing

Encode a positive integer k as k zeroes. Separate fields with ones, prepend a
one, reverse the order of the fractions, and put each numerator before its
denominator. Read the result as a binary integer F. For example `[3/2, 1/5]`
gives `1|0|1|00000|1|000|1|00`, or 20548. Set F=0 for the empty list.
For guest input N>0, use

```
11^F · 37^N · 2 · 5^16 · 13 · 19^2
```

The [factored listing](unary.py) expands via `python3 unary.py` to:

```
2/3, 5/7, 132847743598947/11735839843750, 33232930569601/4425048828125,
1640558367/75776000, 68857385392465803/5800000000,
403769830209921/3899920000000, 104825867472510219/2320000000,
86341979241/2310400000, 31473140088159/182790400000,
20249803175063/354764800, 83979615549381727/28228759765625,
16849095798787707/3356933593750, 18312022966923/82080078125000,
677544849776151/1416015625000, 1393119/15872, 151263/78125
```

The cost of this saving is tape length. A field of value k needs k marks,
not about log₂(k) digits. Its contribution to the size of F can be enormous.

## The simplification

For positional fields we needed to distinguish zero and one bits, double
weights, and save the guest input for later. Unary has only **one kind of
mark**. Every denominator mark contributes 1; every numerator mark
contributes N. In particular the weight still equals N after reading the
numerator. It *is* the saved input. No separate X register is needed.

## Proof of halting equivalence

As in the [main construction](CONTROL.md), data registers are prime exponents.
The first two fractions restore the control primes to `2^m 5^(17−m)`.
A tuple `(l,h,j,ops)` in the source denotes the data changes `ops` times
`3^(l+j) 7^(17−h−j) / (2^l 5^(17−h))`. Thus it matches modes l through h
and shifts m by j. Numbers in the following paths are modes, not fractions.

### Loading and digit dispatch

The tape registers P, T and C are exponents of 31, 13 and 11. Direct
substitution gives `P+T+2C=2F+1` throughout. Initially m=1, C=F, T=1,
Y=N, A=2, and all other data registers are zero. In mode 1 each C becomes
two T. The fallback adds 2 to the mode until 11 is reached. At the start
of each fraction with remaining tape U the invariant is

```
m=11, T=2U+1, C=F−U, Y=N, A=2, P=B=D=R=0.
```

At mode 11 (denominator) or 12 (numerator) write e=0 or 1 respectively.
A holds `2w+e` with weight w. Pairs of A are transferred to B, giving
B=w and A=e. For `U=2q+t`, remove groups of four T, adding one C and
two P each. That leaves `P=2q, T=2t+1`.

* A **separator** leaves T=3. Consume two T into one C and jump back 11
  modes. This also removes one D and adds one A, justified below.
* A **mark** leaves T=1. If U>0 then q>0, so the load rule transfers one
  P to T and moves to 9/10. There each B returns two A, restoring w.
  After B is exhausted, loading the remaining P visits 7/8 and returns
  by the fallback each time. No mark is counted twice. Once P=0 the
  fallback reaches the reader with T=2q+1.
* At U=0 there is no P. With T=1 and the weight already transferred, no
  rule applies at 11. This includes the empty program.

### Arithmetic

Mode 9 also adds two D for each mark (w=1). Thus D=2d at the denominator
separator for d>0. That separator leaves D=2d−1, A=1, B=1. Mode 0 drops B
and converts each Y into two A. The odd register `A=2N+1` seeds weight N.
The fallback reaches mode 12 after loading P; intermediate modes see R=B=0.

In mode 10 each unit of B adds one to the running product. When D≥2,
convert two D to one R. Otherwise D=1: increment Y and jump to 4, where
each R becomes two D by the reset below. The fallback returns via 6 and 8.
Consequently, after processing s units, `dY+R=s`, `0≤R<d`, and
`D=2(d−1−R)+1`. This includes d=1. After a numerator marks, `s=Na`.
The numerator separator is enabled since D is odd and positive. It restores
A=2 and leaves even D and **B=N**.

### One reset rule, three paths

Fraction 3 consumes one R, borrows one C and one A, and adds three D,
one T and one P. The separator returns C and A and subtracts one D. The
starting T and the *upper bound* of the separator guard determine the path:

| Purpose | Mode : T | Effect besides R−1, D+2 |
|---|---|---|
| First rejection | 1:1 → 14:2 → 3:0 | Erase Y, move one T to P |
| Remaining rejection | 3:0 → 16:1 → 14:2 → 3:0 | Y already zero |
| Carry | 4:2 → 17:3 → 15:4 → 4:2 | Preserve Y |

At 16 and 17 the separator is **out of range** even when T≥2. The newly
added P therefore forces a load back two modes. At 14 and 15 the separator
has priority over the load, after mode 14 clears Y. The real separator
already supplied a C, and A≥1 after a carry or at rejection. Each trip is
therefore possible, preserves C and P+T, and consumes one R.

### Commit or roll back

If R=0, mode 1 discards B and rewinds C into T. If R>0, fraction 3 fires
**before** that discard and enters the rejection path. In mode 3 after
reset, B=N and Y=0 on failure, B=0 and Y=Na/d on success. Clear even D
and transfer B to Y. The two cases now agree on a single continuation:
load P into T and reach mode 11 with the required guest state. The tape
invariant gives U=F on success and U=q on failure.

All local loops consume finite counters. Each decoded field is finite and
each failure advances to a shorter suffix. Thus one scan either halts or
simulates the first applicable guest fraction in finitely many positive
steps. Exactly infinite guest executions produce infinite interpreter runs.

Run `python3 -m unittest -v test_unary` for raw integer execution, exact
state checkpoints and 885 comparisons with a direct guest evaluator.
Adapted from the same [benrg answer](https://codegolf.stackexchange.com/a/246682)
as the main construction; [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/).
