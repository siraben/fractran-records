import unittest
from itertools import permutations, product
from math import gcd
from pathlib import Path

from accelerator import run
from compact import measure, optimize, rename
from program import code, encode, fractions, primes, reader, rules
from verify import check, simulate, table


def literal(program,n):
    """Execute only integer multiplication and divisibility, without batching."""
    listing = [tuple(map(int,f.split('/'))) for f in fractions()]
    x = 2 * 7**13 * 19 * 17**encode(program) * 31**n
    anchor = None
    for step in range(500000):
        if x == anchor:
            return False
        if step & (step-1) == 0:
            anchor = x
        for a,d in listing:
            if x%d == 0:
                x = x//d*a
                break
        else:
            return True
    raise TimeoutError((program,n))


class Interpreter(unittest.TestCase):
    def test_listing(self):
        text = Path(__file__).with_name('README.md').read_text()
        listing = text.split('## The program')[1].split('```')[1]
        self.assertEqual(listing.replace(',', ' ').split(),list(fractions()))
        self.assertEqual(len(set(fractions())),16)
        for f in fractions():
            self.assertEqual(gcd(*map(int,f.split('/'))),1)

    def test_prime_search(self):
        self.assertEqual(measure(code),(3294226353838,281,13858939357004))
        self.assertEqual(measure(rename(code,optimize(code))),measure(code))
        # Check pruning independently on a smaller instance.
        small = code[:2] + [code[3]]
        roles = sorted(set().union(*small))
        brute = min(measure(rename(small,dict(zip(roles,perm))))
                    for perm in permutations([2,3,5,7,11]))
        self.assertEqual(measure(rename(small,optimize(small))),brute)

    def test_literal(self):
        for program,n,halts in [([],1,True), ([(1,1)],1,False),
                                ([(1,2)],4,True), ([(2,2)],1,False),
                                ([(3,2)],5,True), ([(1,2),(1,1)],3,False)]:
            with self.subTest(program=program,n=n):
                self.assertEqual(literal(program,n),halts)
                self.assertEqual(simulate(program,n),halts)

    def test_reference(self):
        self.assertEqual(check(),771)

    def test_division(self):
        for a,d,n in product(range(1,8), range(1,8), (1,2,5,12)):
            program = [(a,d), (1,2)]
            initial = dict(T=2*encode(program)+1, X=n)
            state = [initial.get(k,0) for k in primes]
            # At entry to mode 1, before any rejection or commit.
            result = run(table,reader,state,10000,lambda values: True,1)
            self.assertIsNone(result)
            q,r = divmod(n*a,d)
            suffix = encode(program[1:])
            self.assertEqual(dict(zip(primes,state)),
                dict(P=2*suffix,T=1,C=encode(program)-suffix,X=n,Y=q,B=0,D=2*(d-1-r),R=r))

    def test_shared_reset(self):
        # Start and end at restored control states. Rule numbers include
        # the two restorers, which do not touch the data counters.
        for m,t,path,indices in [(1,1,[1,12,12,3],[3,7,12]),
                                 (3,0,[3,14,12,3],[3,15,12]),
                                 (2,2,[2,13,11,2],[3,15,12])]:
            x = dict.fromkeys(primes,0)
            x.update(T=t,C=1,Y=int(m!=3),R=1)
            visited = [m]
            for expected in indices:
                for i,(lo,hi,j,ops) in enumerate(rules,3):
                    changes = {op[0]:int(op[1:]) for op in ops.split()}
                    if lo<=m<=hi and all(x[p]+v>=0 for p,v in changes.items()):
                        self.assertEqual(i,expected)
                        for p,v in changes.items(): x[p]+=v
                        m+=j
                        visited.append(m)
                        break
                else:
                    self.fail('unexpected halt')
            self.assertEqual(visited,path)
            self.assertEqual((x['R'],x['D'],x['C'],x['Y']),(0,2,1,int(m==2)))
            self.assertEqual(x['T']+x['P'],t)

    def test_guest_states(self):
        for program,n in [([(2,1)],1), ([(1,3),(5,2),(1,7)],28),
                          ([(3,2),(1,5)],2**10), ([(1,2)],63),
                          ([(7,4),(1,2)],16), ([(6,4)],12)]:
            expected = [n]
            while len(expected)<10:
                for a,b in program:
                    if n*a % b == 0:
                        n = n*a//b
                        expected.append(n)
                        break
                else:
                    break
            actual = []
            simulate(program,expected[0],actual,limit=1_000_000)
            self.assertEqual(actual,expected)
