import json
import re
import unittest
from pathlib import Path


HERE = Path(__file__).parent
CARD = json.loads((HERE / 'program.json').read_text())
PROGRAM = [tuple(map(int, f.split('/'))) for f in CARD['fractions']]
# Wikipedia contributors, “FRACTRAN”, Other examples (see proof.html).
BASELINE = [(33, 20), (5, 11), (13, 10), (1, 5), (2, 3), (10, 7), (7, 2)]


def execute(program, value, limit):
    for steps in range(limit + 1):
        for a, d in program:
            quotient, remainder = divmod(value * a, d)
            if remainder == 0:
                value = quotient
                break
        else:
            return value, steps
    raise TimeoutError(f'No halt within {limit} steps')


class HammingWeight(unittest.TestCase):
    def test_rocq_listing(self):
        proof = (HERE / 'Proof.v').read_text()
        listing = proof.split('Definition hamming : program :=')[1].split('%positive.')[0]
        pairs = [f'({a},{d})' for a, d in PROGRAM]
        self.assertEqual(re.sub(r'\s+', '', listing), '[' + ';'.join(pairs) + ']')

    def test_example(self):
        self.assertEqual(int(CARD['seed']), 2**13)
        self.assertEqual(execute(PROGRAM, int(CARD['seed']), 33), (13**3, 33))

    def test_binary_weight_and_steps(self):
        cases = set(range(257))
        cases.update(2**k + delta for k in range(8, 13) for delta in (-1, 0, 1))
        for n in sorted(cases):
            with self.subTest(n=n):
                h = n.bit_count()
                expected = 13**h, 3*n - 2*h
                self.assertEqual(execute(PROGRAM, 2**n, 3*n), expected)

    def test_baseline(self):
        for n in range(129):
            with self.subTest(n=n):
                value, _ = execute(BASELINE, 2**n, 6*n)
                self.assertEqual(value, 13**n.bit_count())


if __name__ == '__main__':
    unittest.main()
