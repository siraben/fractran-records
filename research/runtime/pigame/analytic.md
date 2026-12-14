# Why the smaller cutoffs still get every digit

This part does **not** treat an asymptotic irrationality measure as an effective one. We give the constants, including a finite certificate in [bounds.py](bounds.py). The integral uses the symmetric poles and endpoints of the Salikhov approach to approximating π (compare [Zeilberger and Zudilin, Part I](https://arxiv.org/pdf/1912.06345), with different powers). We derive what we need here; in particular we use three moments, not a numerical assertion that an oscillating integral is nonzero.

For the quotient in [README.md](README.md), put $p_E=N/(10^n D)$. Integration by parts in $I_j=\int_0^{\pi/2}\sin^j x\,dx$ gives $I_0=\pi/2$, $I_1=1$, $I_j=(j-1)I_{j-2}/j$. Consequently $p_E/\pi=I_{E-1}/I_E$, and $I_{E-1}>I_E>I_{E+1}=E I_{E-1}/(E+1)$. In particular

$$0<p_E-\pi<4/E.$$

Our task is to exclude a rational $p/10^n$ in this short interval. Below, all logs are natural. We use only $E>2^{28.7(n-3)}$ for $n\ge 3$ in the large-index argument.

## Three small linear forms

Write $u=z^2$, $P=u^2+6u+25$, $R=25-u$, $f=uP/R^2$. For integers $m\ge0$, $j=0,1,2$, set

$$J_{m,j}=\frac1i\int_{-1-2i}^{-1+2i} u^j f^m\frac{dz}{R}.$$

Integrate inside $|z|<5$. We prove the following, with $L_h=\operatorname{lcm}(1,\ldots,h)$ and $H=20L_{2m+3}$:

1. $J_{m,j}=a_j\pi+b_j$, with $H a_j,H b_j$ integers. The three pairs span $\mathbb Q^2$ for each $m$.
2. $|J_{m,j}|\le10(0.0524)^m$, $|a_j|\le2187\cdot183^m$.

### Denominators

Substitute $X=(z+5)/10$, so $C=(2+i)/5$ is the upper endpoint and the lower is its conjugate. Then

$$f=\frac{(2X-1)^2(5X^2-4X+1)(5X^2-6X+2)}{X^2(1-X)^2}.$$

The differential before division by $i$ becomes $25^j/10$ times

$$G(X)dX=\frac{(2X-1)^{2m+2j}(5X^2-4X+1)^m(5X^2-6X+2)^m}{X^{2m+1}(1-X)^{2m+1}}dX.$$

Its partial fractions have integer coefficients: expand at zero, at one (by symmetry), and at infinity. The two simple poles together contribute their common partial-fraction coefficient times the change in $\log(X/(1-X))$. This log change is $i\pi/2$ since $\arctan(1/2)+\arctan(1/3)=\pi/4$. For all other terms the integration divisor $k$ is at most $2m+3$:

* In $X^{-k-1}$ or $(1-X)^{-k-1}$, $1\le k\le 2m$, the coefficient is divisible by $2^{\lceil k/2\rceil}$. At zero take degree $2m-k$ in the regular numerator times $(1-X)^{-2m-1}$. At least $\lceil k/2\rceil$ factors in $(5X^2-6X+2)^m$ use a lower-degree, even term. This clears the Gaussian denominators of $C^{-k}$ and $(1-C)^{-k}$: the bases are $2-i$ and $(3+i)/2$, and $1+i$ divides $3+i$.
* The coefficient of $X^{k-1}$ in the polynomial part, $k\ge1$, comes from numerator degrees at least $4m+1+k$. Without selecting a quadratic term from either quadratic, the degree is at most $4m+2j$. Thus after multiplication by $25^j$ this coefficient is divisible by $5^k$, enough to evaluate $C^k$. The numerator degree is $6m+2j$, so $k\le 2m+2j-1$.

Taking conjugate differences and dividing by $i$ proves the integrality claim, including the prefactor and the log.

### Rank, to prevent simultaneous cancellation

Let $S=\mathbb Q[u,1/R]$. Mod out by the **vector space** of total derivatives: in the integral with weight $f^m dz/R$, the following map to zero for every $h\in S$:

$$B_m h=(h+2u h')PR+2u h P'R+2m h(PR+uP'R+2uP).$$

Indeed the weighted differential is $d(z h P f^m)$, whose primitive vanishes at both endpoints since $P=0$. The quotient $S/B_m S$ has basis $1,u,u^2$:

* If $h$ has pole order $d>0$ at 25, $B_m h$ has the same order, since its leading part there is $(2d+4m)uP h$. This permits eliminating poles one order at a time.
* On a polynomial of degree $d$ the degree increases by three and the leading coefficient is multiplied by $-(5+2d+2m)$. This permits eliminating all higher degrees and also proves independence.

Multiplication by $f$ maps the quotient at $m+1$ to that at $m$ because $f B_{m+1} h=B_m(fh)$. It is injective: if $f g=B_m h$, then at zero the value of $B_m h$ is $(1+2m)PR h$, and at either root of $P$ it is $2(1+m)uP'R h$. All three multipliers of $h$ are nonzero there, so $h$ vanishes at all three points. Hence $h/f\in S$ and $g=B_{m+1}(h/f)$. Equal dimensions give surjectivity too. Thus the rational span of the three integrals is the same at every $m$. At $m=0$ the first two are $\pi/20$ and $25\pi/20-4$. By irrationality of π the coefficient pairs therefore have rank two.

### Magnitudes

Use the path from 0 to $(-3+8i)/5$ to $-1+2i$ and its conjugate (reversed on the lower half). Total length is below 5, $|u|\le5$, $|R|\ge20$. On each segment $|f|<131/2500=0.0524$. This last rational inequality has a short exact certificate: `contour()` subdivides each segment into 32, and for a piece with endpoints $a,b$ writes $z=(a+bs)/(1+s)$ for $s\ge0$. After clearing denominators, $131^2|R|^4-2500^2|uP|^2$ is a polynomial of degree at most 12 with **all** coefficients positive on each such parametrization. The code recovers them by integer forward differences from 13 values; the leading coefficient covers the endpoint at infinity. This proves the bound on $J$.

The log coefficient $a_j$ is half the residue of $u^j f^m/R$ at $z=-5$. On $|z+5|=4$, let $v=|z|^2\le81$. Then $|R|^2=16(2v+34)$, $|R|\ge24$ and

$$|f|\le\frac{v(v^2+6v+25)}{16(2v+34)}\le\frac{81(81^2+6\cdot81+25)}{16(2\cdot81+34)}<183.$$

The contour bound for the residue gives $|a_j|\le 4\cdot81^2\cdot183^m/24$, as claimed (even without halving).

## Effective comparison

We use $\log L_h=\psi(h)\le1.001h+125$. For $h\ge2\,000\,000$, [Dusart, *Estimates of some functions over primes without R.H.*, Propositions 3.2 and 5.1](https://arxiv.org/pdf/1002.0442) give

$$\psi(h)<(1+1/36260)h+1.00007\sqrt h+1.78 h^{1/3}<1.001h.$$

Below that, `prime_powers()` sieves every prime power, multiplying a lower bound for $10^{54}(2.721)^h/L_h$ by $2721/1000$ and dividing by $p$ for each jump $h=p^k$. The lower bound stays at least one; $54\log 10<125$, $2.721<e^{1.001}$. `exp_bounds()` checks the exponential roundings here and below using a Taylor sum with geometric tail.

For $n\ge25000$ take $q=10^n$, $m=\lceil2.432n\rceil+140$. If $|\pi-p/q|\le4/E$, one of the three integers $H(a_j p+b_j q)$ is nonzero by rank. Yet its absolute value is bounded by

$$q H\left(10(0.0524)^m+2187\cdot183^m\cdot4/E\right)<1.$$

In detail the log of the first summand including $qH$ is at most

$$2.30259 n+\log 200+3.003+125-0.94684 m<-1,$$

since $-\log(0.0524)>2.94884$. The corresponding log for the second is at most

$$2.30259 n+\log(20\cdot2187\cdot4)+3.003+125+7.212 m-28.7(n-3)\cdot0.69314<-1.$$

Here $\log183<5.210$; substituting $m\le 2.432n+141$ gives slope less than $-0.0509$ and intercept below 1218. This contradiction proves the comparison.

## Initial indices

`small_indices()` encloses π by Machin's identity $16\arctan(1/5)-4\arctan(1/239)$ (by the tangent addition formula), with alternating remainders and all rounding errors included. This is a **proof check**, not input to the listings.

* At 0,1,2 both cutoffs give exact floors 3,31,314 by direct products. At 3 the 22-row product gives 3141 directly; for 21 rows use $\pi+4/E<3.142$.
* At 4 the interval plus $4/2^{28}$ stays below 3.1416. At 5 through 24999 there is no run of ten nines in the certified prefix through place 25010. Thus the upward distance to the next boundary is greater than $10^{-n-10}$, while $4/2^{28(n-3)}<10^{-n-10}$ starting at 5 and continuing by the ratio.

This proves $\lfloor N/D\rfloor=\lfloor10^n\pi\rfloor$ for every natural index.
