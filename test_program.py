import unittest
from itertools import permutations, product
from math import gcd
from pathlib import Path

from accelerator import run
from compact import measure, optimize, rename
from program import code, encode, fractions, primes, reader
from verify import check, simulate, table


def literal(program,n):
    """Execute only integer multiplication and divisibility, without batching."""
    listing = [tuple(map(int,f.split('/'))) for f in fractions()]
    x = 3**12 * 5 * 11**encode(program) * 19**n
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
        self.assertEqual(len(set(fractions())),17)
        for f in fractions():
            self.assertEqual(gcd(*map(int,f.split('/'))),1)

    def test_prime_search(self):
        self.assertEqual(measure(code),(87002376692,259,248099691800))
        self.assertEqual(measure(rename(code,optimize(code))),measure(code))
        # Check pruning independently on a smaller instance.
        small = code[:2] + [code[2]]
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
            initial = dict(T=encode(program), X=n)
            state = [initial.get(k,0) for k in primes]
            # At entry to mode 2, before any rejection or commit.
            result = run(table,reader,state,10000,lambda values: True,2)
            self.assertIsNone(result)
            q,r = divmod(n*a,d)
            suffix = encode(program[1:])
            self.assertEqual(dict(zip(primes,state)),
                dict(P=suffix,T=0,C=encode(program)-suffix,X=n,Y=q,B=0,D=2*(d-1-r),R=r))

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
