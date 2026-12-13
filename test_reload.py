"""Count raw fraction applications without using the fast simulator."""
import unittest
from verify import code, encode


def to_reader(rows, registers):
    x = [0]*42
    for p,n in registers.items():
        x[p] = n
    for steps in range(2_000_000):
        if x[2] == 30 and x[5] == 11:
            return steps, x
        for row in rows:
            if all(x[p] >= -v for p,v in row.items() if v < 0):
                for p,v in row.items():
                    x[p] += v
                break
        else:
            raise AssertionError('unexpected halt')
    raise TimeoutError


class Reload(unittest.TestCase):
    def test_success(self):
        old = [r.copy() for r in code]
        rewind = next(r for r in old if r.get(11) == -1)
        rewind[31] = rewind.pop(13)
        for suffix in (0, encode([(1,1)])):
            f = encode([(1,1)]) if not suffix else encode([(1,1),(1,1)])
            regs = {2:10,5:31,11:f-suffix,31:suffix,19:2,37:3,17:3,29:6}
            before, first = to_reader(old,regs)
            after, second = to_reader(code,regs)
            self.assertEqual(first,second)
            self.assertEqual(second[13],f)
            self.assertEqual(before-after,52*(f-suffix)-(75 if suffix==0 else 0))

    def test_load(self):
        f, n = encode([(1,1)]), 3
        steps, x = to_reader(code,{5:41,19:2,31:f,17:n})
        self.assertEqual(steps,52*f-60+42*n)
        self.assertEqual({p:v for p,v in enumerate(x) if v},
                         {2:30,5:11,19:2,13:f,37:n})
