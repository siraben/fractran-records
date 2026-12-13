"""Tests for the separate unary-field interpreter, not the formal theorem."""
import unittest
from itertools import product
from math import gcd
from pathlib import Path

import unary
from verify import fractions, reference


def literal(program, n):
    code = [tuple(map(int, f.split('/'))) for f in fractions(unary.code)]
    x = 11**unary.encode(program) * 37**n * 2 * 5**16 * 13 * 19**2
    checkpoint = None
    for step in range(200000):
        if x == checkpoint:
            return False
        if step & (step-1) == 0:
            checkpoint = x
        for a,d in code:
            if x%d == 0:
                x = x//d*a
                break
        else:
            return True
    raise TimeoutError((program, n))


class Unary(unittest.TestCase):
    def test_listing(self):
        code = list(fractions(unary.code))
        listing = Path(__file__).with_name('UNARY.md').read_text().split('```')[3]
        self.assertEqual(listing.replace(',', ' ').split(),code)
        self.assertEqual(len(code), 17)
        self.assertEqual(len(set(code)), 17)
        for f in code:
            self.assertEqual(gcd(*map(int, f.split('/'))),1)
        self.assertEqual(unary.encode([]),0)
        self.assertEqual(unary.encode([(3,2),(1,5)]),0b101000001000100)

    def test_raw(self):
        for g,n in [([],1), ([(1,1)],1), ([(2,2)],1), ([(1,2)],4),
                    ([(3,2)],1), ([(1,2),(1,1)],3), ([(1,2),(1,2)],3)]:
            with self.subTest(g=g,n=n):
                self.assertEqual(literal(g,n),reference(g,n))

    def test_reference(self):
        cases = [([(a,d)],n) for a,d,n in product(range(1,10), repeat=3)]
        pairs = list(product(range(1,4), repeat=2))
        cases += [([a,b],n) for a,b,n in product(pairs,pairs,range(1,6))]
        checked = 0
        for g,n in cases:
            want = reference(g,n)
            if want is not None:
                self.assertEqual(unary.simulate(g,n),want,(g,n))
                checked += 1
        self.assertEqual(checked,885)

    def test_guest_checkpoints(self):
        for g,n in [([(2,1)],3), ([(3,2),(1,5)],5), ([(1,3),(2,2)],3),
                    ([(31,2),(1,7)],7), ([(1,2),(3,5),(1,3)],45)]:
            state = dict(C=unary.encode(g), T=1, Y=n, A=2)
            seen = []
            def observe(data):
                x = dict(zip(unary.primes,data))
                if x['C']==x['P']==x['B']==0 and x['A']==2:
                    self.assertEqual(x['T'], 2*unary.encode(g)+1)
                    self.assertEqual((x['D'],x['R']),(0,0))
                    seen.append(x['Y'])
                    return len(seen)==7
            halted = unary.run(unary.table,1,[state.get(k,0) for k in unary.primes],
                               100000,observe,unary.reader)
            expected=[n]
            while len(expected)<7:
                for a,d in g:
                    if n*a%d==0:
                        n=n*a//d
                        expected.append(n)
                        break
                else:
                    break
            self.assertEqual(seen,expected)
            self.assertEqual(halted,True if len(expected)<7 else None)
