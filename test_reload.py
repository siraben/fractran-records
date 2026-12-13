"""Check each transition of the two X-transfer paths, including restoration."""
import unittest
from verify import code, encode


def to_reader(registers):
    x = [0]*42
    for p,n in registers.items():
        x[p] = n
    visited = []
    for steps in range(1_000_000):
        if not x[3] and not x[7]:
            if not visited or visited[-1] != x[2]:
                visited.append(x[2])
            if x[2] == 22:
                return steps, {p:v for p,v in enumerate(x) if v}, visited
        for row in code:
            if all(x[p] >= -v for p,v in row.items() if v < 0):
                for p,v in row.items():
                    x[p] += v
                break
        else:
            raise AssertionError('unexpected halt')
    raise TimeoutError


class Reload(unittest.TestCase):
    def test_success(self):
        for suffix in (0, encode([(1,1)])):
            f = encode([(1,1)]) if not suffix else encode([(1,1),(1,1)])
            regs = {2:2,5:36,11:f-suffix,31:4*suffix,13:5,19:2,37:3,17:3,29:6}
            steps, x, path = to_reader(regs)
            self.assertEqual(x, {2:22,5:16,13:28*f+25,19:2,37:3})
            self.assertEqual(path.count(0),3)
            # Drop B; cancel three X via mode 0; rewind; load; advance.
            self.assertEqual(steps, 6*36 + 3*(35+33+18) + (f-suffix)*39
                             + 4*suffix*(19+2*18) + 10*18)

    def test_failure(self):
        # Include zero quotient, multiple resets, and a quotient much larger
        # than N. The spent weight must still suffice for cancellation.
        for a,d,n in [(1,2,5),(1,3,5),(1,7,5),(31,2,5),(3,2,1)]:
            for suffix in (0, encode([(1,1)])):
                f = encode([(a,d)] + ([(1,1)] if suffix else []))
                q,r = divmod(n*a,d)
                regs = {2:2,5:36,11:f-suffix,31:4*suffix,13:5,19:2,37:q,17:n,
                        29:n*2**a.bit_length(),41:2*(d-1-r),23:r}
                _, x, path = to_reader(regs)
                expected = {2:22,5:16,19:2,37:n,11:f-suffix,13:28*suffix+25}
                self.assertEqual(x, expected)
                self.assertEqual(path[:3], [2,27,6])
                self.assertEqual(path.count(31), r-1)
                self.assertEqual(path.count(27), r)
                self.assertEqual(path.count(4),n)

    def test_load(self):
        f, n = encode([(1,1)]), 3
        steps, x, path = to_reader({2:2,5:36,19:2,13:5,11:f,37:n})
        self.assertEqual(steps,39*f+180)
        self.assertEqual(path,list(range(2,23,2)))
        self.assertEqual(x,{2:22,5:16,19:2,13:28*f+25,37:n})
