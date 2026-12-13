import unittest
from itertools import product

from accelerator import dispatch, run
from verify import reference
from .program import code, encode, fractions, primes, reader, width


# Stopping immediately before the distinguished fraction is equivalent to
# running the prefix. This lets the accelerator distinguish cycles from signals.
prefix = dispatch(code[:-1], width, primes.values())


def simulate(program, n, trace=None):
    initial = dict(T=encode(program), X=n)
    state = [initial.get(k, 0) for k in primes]

    def observe(values):
        regs = dict(zip(primes, values))
        if regs['P'] == regs['C'] == 0:
            trace.append(regs['X'])
            return len(trace) == 10

    return run(prefix, reader, state, 100_000, observe if trace is not None else None, reader)


class Unary(unittest.TestCase):
    def test_encoding(self):
        self.assertEqual(encode([]), 0)
        self.assertEqual(encode([(3,2), (1,5)]), int('101000001000100', 2))

    def test_literal(self):
        listing = list(fractions())
        self.assertEqual(len(listing), 18)

        def step(x):
            for i,(a,b) in enumerate(listing, 1):
                if x % b == 0:
                    return i, x // b * a
            self.fail('unexpected halt')

        for program,n,signals in [([],1,True), ([(1,1)],1,False), ([(1,2)],4,True),
                                  ([(2,2)],1,False), ([(3,2)],1,True),
                                  ([(1,3),(1,2)],2,True)]:
            with self.subTest(program=program,n=n):
                x = 2**12 * 5 * 13**encode(program) * 17**n
                seen = set()
                for _ in range(500_000):
                    if x in seen:
                        self.assertFalse(signals)
                        break
                    seen.add(x)
                    anchor = x
                    i, x = step(x)
                    if i == 18:
                        self.assertTrue(signals)
                        for expected in [1]*10 + [2]*3 + [17] + [1]*3:
                            j, x = step(x)
                            self.assertEqual(j, expected)
                        self.assertEqual(x, anchor)
                        break
                else:
                    self.fail('step budget exhausted')

    def test_division(self):
        # Observe the actual registers just after the numerator separator,
        # before rejection can destroy the quotient and remainder.
        for a,d,n in product(range(1,8), range(1,8), (1,2,5,12)):
            program = [(a,d), (1,2)]
            initial = dict(T=encode(program), X=n)
            state = [initial.get(k, 0) for k in primes]
            result = run(prefix, reader, state, 10_000, lambda values: True, 2)
            self.assertIsNone(result)
            q,r = divmod(n*a, d)
            suffix = encode(program[1:])
            self.assertEqual(dict(zip(primes,state)),
                             dict(P=suffix, T=0, C=encode(program)-suffix,
                                  X=n, Y=q, B=0, D=2*(d-1-r), R=r))

    def test_reference(self):
        cases = [([(a,b)],n) for a,b,n in product(range(1,8),range(1,10),range(1,10))]
        pairs = list(product(range(1,4),repeat=2))
        cases += [([a,b],n) for a,b,n in product(pairs,pairs,range(1,6))]
        cases += [([(1,2),(3,5),(1,3)],45), ([(2,3),(3,2)],3)]
        checked = 0
        for program,n in cases:
            expected = reference(program,n)
            if expected is not None:
                self.assertEqual(simulate(program,n), expected, (program,n))
                checked += 1
        self.assertEqual(checked, 771)

    def test_guest_states(self):
        for program,n in [([(2,1)],1), ([(1,3),(5,2),(1,7)],28),
                          ([(3,2),(1,5)],2**10), ([(1,2)],63),
                          ([(7,4),(1,2)],16), ([(6,4)],12)]:
            expected = [n]
            while len(expected) < 10:
                for a,b in program:
                    if n*a % b == 0:
                        n = n*a//b
                        expected.append(n)
                        break
                else:
                    break
            actual = []
            simulate(program,expected[0],actual)
            self.assertEqual(actual,expected)
