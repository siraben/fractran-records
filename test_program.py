import unittest
from pathlib import Path
from verify import encode, fractions, simulate, table
from program import primes


def literal(program, n):
    """Run the printed fractions on one integer, with no batching or factoring."""
    code = [tuple(map(int, f.split('/'))) for f in fractions()]
    x = 11**encode(program) * 37**n * 2 * 5**14 * 13 * 19**2
    seen = set()
    for _ in range(500_000):
        if x in seen:
            return False
        seen.add(x)
        for a,b in code:
            if x % b == 0:
                x = x // b * a
                break
        else:
            return True
    raise TimeoutError((program,n))


class Interpreter(unittest.TestCase):
    def test_listing(self):
        text = Path(__file__).with_name('README.md').read_text()
        listing = text.split('## The program')[1].split('```')[1]
        self.assertEqual(listing.replace(',', ' ').split(), list(fractions()))

    def test_literal(self):
        self.assertEqual(encode([(1,1)]), int('2121',3))
        for program,n,halts in [([],1,True), ([(1,1)],1,False),
                                ([(1,2)],4,True), ([(2,2)],1,False),
                                ([(3,2)],1,True)]:
            with self.subTest(program=program,n=n):
                self.assertEqual(literal(program,n),halts)
                self.assertEqual(simulate(program,n),halts)

    def test_paired_separator(self):
        # Single-step complete guest scans, without cycle acceleration.
        self.assertEqual(len(list(fractions())), 20)
        for a in range(1, 6):
            for d in range(1, 6):
                f = encode([(a,d)])
                for n in (1, 2, 7, 12):
                    mode = 9
                    x = dict.fromkeys(primes, 0)
                    x.update(T=2*f+1, Y=n, A=2)
                    field = 0
                    for _ in range(20000):
                        parity = field ^ (mode in (13,15))
                        self.assertEqual((x['A']%2, x['D']%2), (parity, parity))
                        self.assertEqual(x['T']+x['P']+2*x['C'], 2*f+1)
                        if mode == 0:
                            self.assertEqual(x['D'], 2*d-1)
                        if mode == 1:
                            q, r = divmod(n*a, d)
                            self.assertEqual((x['Y'], x['R'], x['D'], x['A']),
                                             (q, r, 2*(d-1-r), 2))
                            break
                        vals = list(x.values())
                        for need, change, dest in table[mode]:
                            if all(vals[i] >= v for i,v in need):
                                for i,v in change.items():
                                    vals[i] += v
                                x = dict(zip(primes, vals))
                                if dest != mode and dest in (0,1):
                                    field ^= 1
                                mode = dest
                                break
                        else:
                            self.fail('halt before numerator separator')
                    else:
                        self.fail((a,d,n))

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
