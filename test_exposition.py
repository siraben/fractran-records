"""Keep the public proof's factored listing in sync with the verified one."""
import re
import unittest
from pathlib import Path
from program import rules
from verify import encode


class Exposition(unittest.TestCase):
    def test_tex_listing(self):
        tex = Path(__file__).with_name('docs').joinpath('fractran-proof.tex').read_text()
        rows = re.findall(r'^(\d+) & ([\d$-]+) & \$([+\d-]+)\$ && \$(.*?)\$', tex, re.M)
        self.assertEqual(len(rows), len(rules))
        for i, (idx, modes, jump, ops) in enumerate(rows):
            bounds = modes.replace('$', '').split('--')
            row = (int(bounds[0]), int(bounds[-1]), int(jump), ops.replace(',\\ ', ' '))
            self.assertEqual((int(idx), row), (i+3, rules[i]))

    def test_worked_example(self):
        f = encode([(3,2),(1,5)])
        self.assertEqual(f, int('212101211210', 3))
        self.assertEqual(f, 460614)
        self.assertEqual(f // 3**6, encode([(1,5)]))
        self.assertEqual(f // 3**6, 631)
