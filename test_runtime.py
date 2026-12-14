"""Cross-check the public cost formulas against the gallery's step counts."""
import json
from math import gcd, isqrt, prod
from pathlib import Path
import subprocess
from unittest import TestCase

from program import encode


def interpreter_steps(guest, n):
    f, d = encode(guest)
    fields = [a * (d // b) for a, b in guest]
    total = 9 * (f + n) + 25
    volume = 0
    while True:
        u = f
        volume += f + n
        for k in fields:
            s = u >> (k + 1)
            total += 28 * (u - s) + 4 + 36 * n * k
            volume += n * k
            q, r = divmod(n * k, d)
            if not r:
                total += 9 * (n + f - s)
                n = q
                break
            u = s
        else:
            return total + 8 * n, volume


def candidate(n):
    f = next(d for d in range(2, n + 1) if n % d == 0)
    pairs = sum(2 * (n - 1) + (14 + 5 * d) * ((n - 1) // d) for d in range(2, f + 1))
    retry = sum(7 * n + 5 * (n % d) + 11 for d in range(2, f))
    return f, 7 * n - 2 + pairs + retry + f


class Runtime(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tables = json.loads(subprocess.check_output(
            ['node', 'step_counts.cjs'], cwd=Path(__file__).parent))

    def rows(self, slug):
        for a, b, t in self.tables[slug]:
            yield a, b, int(t.replace(',', ''))

    def test_interpreter(self):
        for n, _, steps in self.rows('interpreter'):
            t, v = interpreter_steps([(3, 2), (1, 5)], n)
            self.assertEqual(t, steps)
            self.assertTrue(8 * v <= t <= 74 * v)
        self.assertEqual(interpreter_steps([], 9)[0], 17 * 9 + 25)

    def test_candidate(self):
        total = 1  # seed 10 to 5
        for n in range(2, 30):
            f, cost = candidate(n)
            self.assertTrue(n * f <= cost <= 32 * n * f)
            total += cost
            if n == f:
                self.assertEqual(total - n, next(t for _, p, t in self.rows('primegame') if int(p) == n))

    def test_fibonacci(self):
        a, b = 0, 1
        for n, _, t in self.rows('fibonacci'):
            a, b = b, a + b
            self.assertEqual(t, 3 * b + 5 * (a + b) + 5 * n - 8)

    def test_hamming(self):
        for n, _, t in self.rows('hamming'):
            self.assertEqual(t, 6 * n - n.bit_count())

    def test_gcd(self):
        for pair, result, t in self.rows('gcd'):
            a, b = map(int, pair[1:-1].split(','))
            self.assertEqual(gcd(a, b), int(result))
            m = max(a, b)
            worst = 3 * m * (m + 1) // 2 + 1
            self.assertTrue(m <= t <= worst)
            if min(a, b) == 1:
                self.assertEqual(t, worst)

    def test_root(self):
        for n, _, t in self.rows('rootgame'):
            k = isqrt(2 * 100 ** n)
            self.assertEqual(t, 1 + 48 * (100 ** n - 1) // 99 + 4 * n
                             + 8 * 100 ** n + 2 * k + k // 10)

    def test_pi(self):
        # At index zero the entire product and the literal run both fit.
        e, a, b = 4, 4, 2
        cost = 54
        for s in range(e, 1, -1):
            cost += b * (19 * (s - 1) + 1) + a * (13 * s - 24) + 13
            a, b = b * (s - 1), a * s
        self.assertEqual(b, 4 * e * prod(range(2, e, 2)) ** 2)
        q, r = divmod(b, a)
        cost += 1 + q * (7 * a - 5) + a - 1 + r
        self.assertEqual(cost, next(self.rows('pigame'))[2])
