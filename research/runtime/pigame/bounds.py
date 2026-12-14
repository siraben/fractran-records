"""Exact finite certificates used in the analytic estimate. No pi library."""

from fractions import Fraction as F
from math import factorial, prod

from pigame import BATCHES, setup


def contour():
    # On each piece z=(a+b*s)/(5*k*(1+s)), s>=0. Values of the
    # degree <=12 polynomial after clearing the positive denominator.
    def value(a, b, k, s):
        x, y = (ai + bi*s for ai, bi in zip(a, b))
        d = 5*k*(1+s)
        # u=(v+iw)/d^2
        v, w = x*x-y*y, 2*x*y
        p = v*v-w*w + 6*v*d**2 + 25*d**4
        q = 2*v*w + 6*w*d**2
        r = (25*d**2-v)**2 + w*w
        return 131**2*d**4*r**2 - 2500**2*(v*v+w*w)*(p*p+q*q)

    k = 32
    for left, right in [((0, 0), (-3, 8)), ((-3, 8), (-5, 10))]:
        def point(j):
            return tuple((k-j)*a+j*b for a, b in zip(left, right))
        for j in range(k):
            vals = [value(point(j), point(j+1), k, s) for s in range(13)]
            # Newton forward differences, in the monomial basis, times 12!
            coeff = [0]*13
            basis = [1]
            for order in range(13):
                for i, c in enumerate(basis):
                    coeff[i] += vals[0]*c*(factorial(12)//factorial(order))
                vals = [b-a for a, b in zip(vals, vals[1:])]
                basis = [a-order*b for a, b in zip([0]+basis, basis+[0])]
            assert min(coeff) > 0


def exp_bounds():
    def exp(x):
        x = F(x)
        terms = [x**k/factorial(k) for k in range(51)]
        lo = sum(terms)
        return lo, lo + terms[-1]*x/(51-x)

    assert exp('1.001')[0] > F('2.721')
    assert exp('0.69314')[1] < 2
    assert exp('2.30259')[0] > 10
    assert exp('2.94884')[1]*131 < 2500
    assert exp('5.210')[0] > 183
    assert exp('5.3')[0] > 200
    assert exp('13')[0] > 20*2187*4

    # Slopes and worst-case intercepts of the two log bounds.
    first = F('2.30259') - F('2.432')*F('0.94684')
    second = F('2.30259') + F('2.432')*F('7.212') - F('28.7')*F('0.69314')
    assert first < 0 and second < F('-0.0509')
    assert first*25000 + F('5.3') + F('3.003') + 125 - 140*F('0.94684') < -1
    assert 13 + F('3.003') + 125 + 141*F('7.212') + 3*F('28.7')*F('0.69314') < 1218
    assert second*25000 + 1218 < -1


def prime_powers():
    # psi(t)<=1.001*t+125 for integer 1<=t<=2,000,000. Maintain a
    # rounded-down multiple of 10^54*(2.721)^t/lcm(1,...,t).
    end = 2_000_000
    jump = [1]*(end+1)
    prime = bytearray([1])*(end+1)
    for p in range(2, end+1):
        if prime[p]:
            for j in range(p*p, end+1, p):
                prime[j] = 0
            k = p
            while k <= end:
                jump[k] = p
                k *= p
    unit = 10**20
    ratio = (10**54)*unit
    for factor in jump[1:]:
        ratio = ratio*2721//(1000*factor)
        assert ratio >= unit


def pi_interval(scale):
    # Machin's identity. Each summand costs <1 unit in rounding and
    # after the first zero the alternating tail is also <1 unit.
    def atan(p):
        term = scale//p
        acc = k = 0
        while term:
            acc += (-1)**k * (term//(2*k+1))
            term //= p*p
            k += 1
        return acc, k+1

    a, da = atan(5)
    b, db = atan(239)
    mid, radius = 16*a-4*b, 16*da+4*db
    return mid-radius, mid+radius


def small_indices():
    scale = 10**25020
    lo, hi = pi_interval(scale)
    assert 3141*scale < 1000*lo < 1000*hi < 3142*scale
    def floor_at(n, e):
        num = 2*10**n*e*prod(range(2, e, 2))**2
        den = prod(range(1, e, 2))**2
        return num//den

    # Minimum even cutoff for an exact full scaled floor in this family.
    for n, e in enumerate((4, 28, 188, 3858)):
        assert floor_at(n, e-2) > floor_at(n, e) == lo*10**n//scale == hi*10**n//scale
    for size, batches in BATCHES.items():
        a, b = batches[0]
        assert (1 << 287)*a**150 < b**150 < (1 << 300)*a**150
        for n in range(4):
            e, _ = setup(n, size)
            assert e == ([4, 28, 188, 4056] if size == 22 else [4, 28, 188, 85103119764])[n]
            if e < 5000:
                assert floor_at(n, e) == lo*10**n//scale == hi*10**n//scale
            else:
                assert hi*e + 4*scale < 3142*scale*e//1000
    assert 31415*scale < lo*10000 < hi*10000
    assert (hi*(1 << 28) + 4*scale)*10000 < 31416*scale*(1 << 28)
    # From n=5, ten further places suffice (no run of ten nines).
    assert (1 << 56) > 4*10**15
    prefix = lo//10**10
    assert prefix == hi//10**10
    nines = 0
    while prefix:
        prefix, digit = divmod(prefix, 10)
        nines = nines+1 if digit == 9 else 0
        assert nines < 10


if __name__ == '__main__':
    contour()
    exp_bounds()
    prime_powers()
    small_indices()
    print('contour, exponentials, prime powers, cutoffs and 25000 initial indices OK')
