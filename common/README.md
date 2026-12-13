# A common divisor for all trials

Let d be the LCM of the guest denominators (1 for an empty program).
For each fraction a/b write one followed by a(d/b) zero bits. Concatenate
these strings in reverse list order to get F, with F=0 for the empty list.
For example, [3/2,1/5] gives d=10 and the tape `1001000000000000000`.
The initial integer is `7^8 · 11 · 13^F · 29^N · 37^(d−1)`.

## The program

```
2/3, 7/5, 5637357/47412547, 390625/98001617, 47265625/74942413,
3984375/47765494, 18225/90944, 26679375/32692016, 69328125/883568,
142549875/160699616, 203125/27104, 698625/186592, 1485/304, 375/2401
```

At each trial boundary (mode 5), `T=2U+1`, `C=F−U`, `X=N`, `D=d−1`,
and P,Y,B,R are zero. U encodes the remaining trials. The denominator does
not need a field or a cleanup loop because `D+R=d−1` throughout the run.
After s units, `dY+R=s` with `0≤R<d`. Each zero bit contributes N units.
The next one tests `N·a(d/b)` for divisibility by d, equivalent to testing
whether `Na/b` is integral. Its quotient on success is exactly `Na/b`.

A carry visits 2→8→7→2 to restore D, avoiding mode 6. A rejection visits
0→6→1 to discard Y and restore the first unit of R, then 1→7→6→1 for each
remaining unit. Success stays in mode 0 to discard X and rewind C before
installing Y in mode 1. At U=0 the reader moves X to B but cannot leave
mode 5 because P=0. The empty list thus halts too.

This is a different input convention. Large coprime denominators can make
the unary tape impractical. No contest eligibility or minimality is assumed.
The interval controls adapt [benrg's construction](https://codegolf.stackexchange.com/a/246682)
under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/).
