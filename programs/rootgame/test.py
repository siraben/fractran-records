"""Independent literal and exponent traces for ROOTGAME."""
import json
from math import gcd, isqrt, prod
from pathlib import Path
import re

HERE = Path(__file__).parent
card = json.loads((HERE/'program.json').read_text())
rows = [tuple(map(int,f.split('/'))) for f in card['fractions']]
listing = (HERE/'Proof.v').read_text().split('Definition rootgame : program :=')[1].split(']%positive')[0]
assert rows == [tuple(map(int,m)) for m in re.findall(r'\((\d+),(\d+)\)',listing)]
assert len(rows)==12 and all(gcd(a,b)==1 for a,b in rows)
assert int(card['seed']) == 173*2


def expected(n):
    m = 2*100**n
    k = isqrt(m)
    r = m-k*k
    assert 0 <= r < 2*k
    # Includes each 173/7 restoration, the last partial subtraction and cleanup.
    steps = sum(48*100**j+4 for j in range(n)) + 1
    steps += 4*k*(k-1)+2*k + 4*k+4*r + k//10
    return steps, 2**(k%10)


def literal(n):
    x = 173 << n
    for step in range(1000):
        for a,b in rows:
            if x*a % b == 0:
                x = x*a//b
                break
        else:
            return step,x
    raise AssertionError('literal step limit')


basis = [2,3,5,7,11,173]
def vector(value):
    result = []
    for p in basis:
        e = 0
        while value%p == 0:
            value //= p
            e += 1
        result.append(e)
    assert value==1
    return result


ops = []
for a,b in rows:
    delta = [u-v for u,v in zip(vector(a),vector(b))]
    ops.append(([(i,-e) for i,e in enumerate(delta) if e<0],
                [(i,e) for i,e in enumerate(delta) if e]))


def run(n):
    x = vector(173 << n)
    for steps in range(100000):
        for guards,updates in ops:
            if any(x[i]<v for i,v in guards):
                continue
            for i,e in updates:
                x[i]+=e
            break
        else:
            return steps,prod(p**e for p,e in zip(basis,x))
    raise AssertionError('exponent trace limit')


for n in range(2):
    assert literal(n)==expected(n)
for n in range(3):
    assert run(n)==expected(n)
assert ''.join(str(expected(n)[1].bit_length()-1) for n in range(20))=='14142135623730950488'
print('ROOTGAME: checked literal steps, exponent traces, timing and integer square roots')
