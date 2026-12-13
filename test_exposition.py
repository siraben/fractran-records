"""Keep the public proof's factored listing in sync with the verified one."""
import json
import re
import unittest
from pathlib import Path
from program import rules, encode, code


class Exposition(unittest.TestCase):
    def test_tex_listing(self):
        tex = Path(__file__).with_name('docs').joinpath('fractran-proof.tex').read_text()
        rows = re.findall(r'^(\d+) & ([\d$-]+) & \$([+\d-]+)\$ & (.*?)\\\\', tex, re.M)
        self.assertEqual(len(rows), len(rules))
        for i, (idx, modes, jump, ops) in enumerate(rows):
            bounds = modes.replace('$', '').split('--')
            data = '' if ops == 'none' else ops.strip('$').replace(',\\ ', ' ')
            row = (int(bounds[0]), int(bounds[-1]), int(jump), data)
            self.assertEqual((int(idx), row), (i+3, rules[i]))

    def test_browser_listing(self):
        js = Path(__file__).with_name('docs').joinpath('machine.js').read_text()
        primes = json.loads(js.split('const primes = ')[1].split(';')[0])
        rows = json.loads(js.split('const rows = ')[1].split(',\n].map')[0] + ']')
        self.assertEqual(len(set(primes)), len(primes))
        self.assertTrue(all(len(r) == len(primes) for r in rows))
        self.assertEqual([{p:k for p,k in zip(primes,row) if k} for row in rows], code)

    def test_worked_example(self):
        f = encode([(3,2),(1,5)])
        self.assertEqual(f, 0b101000001000100)
        self.assertEqual(f, 20548)
        self.assertEqual(f % 128, encode([(3,2)]))
        self.assertEqual(f % 128, 68)
        self.assertEqual(f // 128, encode([(1,5)]))
        self.assertEqual(f // 128, 160)
