"""Two faster PIGAME listings, and exact phase costs (Python 3.9+)."""

from math import prod

# Registers are named by lowercase letters in the proof. A,B are the mode
# primes, U,V their pending copies. Integers in this section are primes.
Q, T, E, R, W, A, B, U, V, X, Y, TAG = 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 89
BATCHES = {22: [(2064, 7776), (56, 64)], 21: [(96, 368)]}


def listing(size):
    return [
        (A, U),
        (B, V),
        (X*T*V**5, E**2*B**5),
        (Y*T*V**4, E**2*B**4),
        (E**2*U**2, T*A**2),
        (TAG, A**4*B*R*E**4*X*Y**2),
        (W**5*U**4, Y*A**4),
        (TAG*R**14, A**4*B*Q*E*X*W),
        (Y*T*U*V**4, E**2*X*A**3*B**2),
        (U**2*B, E*A**3),
        (1, A**5*W**5*Q**10),
        (1, A**5*W**5),
        (X**2*V**5, W**5*A**2*B**3),
        (A**2, B**2),
        *((T**(b//2), E**a) for a, b in BATCHES[size]),
        (Y, X*W**5),
        (Q*Y*A**5, X),
        (Y**2, W),
        (A**4*B*E**7*X*Y**2, TAG),
        (1, Y),
        (TAG, 1),
    ]


def setup(n, size):
    """Cutoff and exact steps from 2^n to the first normalized mode 3."""
    cost, delta, z = 1 + 1 + 10, 0, 1
    for _ in range(n):
        cost += 1 + (10*z - 1)  # row 8, then w -> 2y
        delta += 6
        for j in range(15):
            if j:
                delta += 3
                cost += 1  # row 6
            carry = 0
            for a, b in BATCHES[size]:
                count, delta = divmod(delta, a)
                carry += count*b
                cost += count
            delta += carry
            cost += 1 + 3*(carry//2)  # tag dispatch and t restoration
        z *= 10
        cost += 10*z  # row 7
    assert delta % 4 == 0
    return 4 + delta//2, cost + 3


def baseline_setup(n):
    h = (10**(n+1) - 10)//9
    cutoff = (14*4**h - 2)//3
    # Sum e_i=7(4^i-1)/3 over the H+1 visits, before each expansion.
    total_e = 7*((4**(h+1)-1)//3 - (h+1))//3
    cost = 1 + 13*total_e + 22*(h+1) + h + (n+1) + 24*(h+1) + 7*n + 6
    return cutoff, cost


def products(n, cutoff, size):
    """Exact division operands and time from mode 3 until first output."""
    mult = 2 if size == 'baseline' else 1
    a, b = mult*2*10**n, mult
    cost = 0
    for s in range(cutoff, 1, -1):
        if size == 'baseline':
            cost += b*(19*(s-1)+1) + a*(13*s-24) + 13
        else:
            cost += b*(13*(s-1)+2) + a*(9*s-11) + 7
        a, b = b*(s-1), a*s
    assert a == mult*prod(range(1, cutoff, 2))**2
    assert b == mult*2*10**n*cutoff*prod(range(2, cutoff, 2))**2
    q, r = divmod(b, a)
    if size == 'baseline':
        cost += 1 + q*(7*a-5) + a-1+r
    else:
        cost += 2 + q*(6*a+1) + 2*r + 15*(a-1-r)
    return b, a, cost


if __name__ == '__main__':
    for length in (22, 21):
        for i, (num, den) in enumerate(listing(length), 1):
            print(f'{length} [{i}] {num}/{den}')
