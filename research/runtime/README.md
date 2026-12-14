# Runtime at fixed fraction count

[Run the experiments](https://siraben.github.io/fractran-records/runtime.html) · [Gallery baselines](../../README.md#runtime-bounds)

Each first alternative uses exactly as many fractions as the corresponding gallery listing. The seeds, first-applicable rule, output test and halting requirements are unchanged. One step is a successful multiplication, including restoration. Larger numerator and denominator powers are allowed. These are upper bounds on what can be achieved, not claims of global optimality.

| Program | Rows | Gallery → alternative | Example: gallery → alternative steps |
|---|---:|---|---|
| [GCD](gcd/) | 8 | Quadratic worst case → linear, at most $(15M+43)/2$ for $M=\max(a,b)$ | $(512,511)$: 393,985 → 3,861 |
| [ROOTGAME](rootgame/) | 12 | $\Theta(100^n)$ → $\Theta(10^n)$ | Index 5: 84,848,781,853 → 1,768,988 |
| [PIGAME](pigame/) | 22 | $\log\log T$ drops from $\Theta(10^n)$ to $\Theta(n)$ | Index 0: 1,850 → 868 |
| [PRIMEGAME](primegame/) | 8 | Even candidate: linear → 16 steps. Prime candidate: leading term $14n^2$ → $3n^2$ | Through 127: 2,244,931 → 461,634 |
| [Interpreter](interpreter/) | 14 | Same tape and guest input; less than $19/24$ of the original cost for every halting run | `[3/2, 1/5]` on 5: 21,827,299 → 11,209,325 |
| [Fibonacci](fibonacci/) | 6 | $3a+5b+5$ → $3a+3b+5$ per return | 18 returns: 46,450 → 32,922 |
| [Hamming weight](hamming/) | 5 | $6n-H(n)$ → $5n-2H(n)$ | $n=13$: 75 → 59 |

## Shorter listings and tradeoffs

* GCD also works in **seven** fractions in $7a+4b-3\gcd(a,b)$ steps. An unbatched eight does it in $5a+4b-3\gcd(a,b)$. Batching has the better worst-case leading coefficient but not the best cost on every input. The original eight win for equal positive inputs.
* PIGAME also works in **21** fractions with operands of at most 88 digits. But at digit index 3 the 22-rule cutoff is 4,056 versus 85,103,119,764 for 21. The 22-rule listing uses a 1,856-digit operand. Both retain doubly exponential runtime; neither is a practical general-purpose π algorithm.
* ROOTGAME has three variants. The compact one uses only operands below $2^{31}$. The batched one wins at index 5 but loses to the simpler one at index 13. All have the same asymptotic complexity.
* For GCD, Hamming weight and the Fibonacci stream, changing a given exponent by only a bounded amount per step forces the new growth order for every fixed listing. The interpreter's fixed seed also imposes a lower bound linear in the tape value on halting runs. These bounds do not settle the minimum constants or fraction counts.

## Evidence

The GCD, Hamming-weight and Fibonacci alternatives have Rocq proofs checked by `make check`. The other four are research constructions with mathematical derivations and executable checks, not Rocq theorems. In particular see the [PIGAME analytic argument](pigame/analytic.md) and the [independent index-3 run](pigame/third.cjs). The galleries and experiments use different listings; the original proofs do not certify the new programs.

From the repository root, `make research` runs the additional execution checks and analytic certificates. `node test_experiments.cjs` checks the actual listings in the generated comparison page. Its simulator uses the same guard-preserving accelerator as the gallery but stores only current registers and bounded loop history, not a rewind timeline. A paused result is not an output.
