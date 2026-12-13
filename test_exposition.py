"""Keep the public proof's factored listing in sync with the verified one."""
import json
import re
import unittest
from pathlib import Path
from program import rules, encode, code
from compact import measure, optimize, rename, vectors


class Exposition(unittest.TestCase):
    def test_html_listing(self):
        html = Path(__file__).with_name('docs').joinpath('interpreter.html').read_text()
        rows = re.findall(r'<tr><td>(\d+)</td><td>([\d–]+)</td><td>([+\d-]+)</td><td>([^<]+)</td></tr>', html)
        self.assertEqual(len(rows), len(rules))
        for i, (idx, modes, jump, ops) in enumerate(rows):
            bounds = modes.split('–')
            row = (int(bounds[0]), int(bounds[-1]), int(jump), '' if ops == '—' else ops)
            self.assertEqual((int(idx), row), (i+3, rules[i]))

    def test_pigame_assignment(self):
        path = Path(__file__).parent / 'programs/pigame/program.json'
        rows = list(vectors(json.loads(path.read_text())['fractions']))
        expected = (8408717260453125, 227, 8409196257899413)
        self.assertEqual(measure(rows), expected)
        # Start from a non-optimal assignment with the same two external primes.
        swap = {p:{13:23,23:13}.get(p,p) for row in rows for p in row}
        other = rename(rows,swap)
        chosen = optimize(other,fixed=(2,89))
        self.assertEqual((chosen[2],chosen[89]), (2,89))
        self.assertEqual(measure(rename(other,chosen)), expected)

    def test_browser_listing(self):
        js = Path(__file__).with_name('docs').joinpath('machine.js').read_text()
        primes = json.loads(js.split('const primes = ')[1].split(';')[0])
        rows = json.loads(js.split('const rows = ')[1].split(',\n].map')[0] + ']')
        self.assertEqual(len(set(primes)), len(primes))
        self.assertTrue(all(len(r) == len(primes) for r in rows))
        self.assertEqual([{p:k for p,k in zip(primes,row) if k} for row in rows], code)

    def test_worked_example(self):
        f,d = encode([(3,2),(1,5)])
        self.assertEqual((f,d), (294912,10))
        self.assertEqual(f, 0b1001000000000000000)
        self.assertEqual(f % (1 << 16), 1 << 15)
        self.assertEqual(f >> 16, 1 << 2)
        self.assertEqual(encode([]), (0,1))
        self.assertEqual(encode([(2,4),(1,6)]), (0b1001000000,12))
