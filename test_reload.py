"""Exercise the ordered fractions, including mode restoration, without batching."""
import unittest
from verify import code, encode


def to_reader(registers):
    x = [0]*42
    for p,n in registers.items():
        x[p] = n
    visited = []
    for steps in range(500_000):
        if not x[3] and not x[7]:
            if not visited or visited[-1] != x[2]:
                visited.append(x[2])
            if x[2] == 9:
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
            regs = {2:1,5:14,11:f-suffix,31:2*suffix,13:1,19:2,37:3,17:3,29:6}
            steps, x, _ = to_reader(regs)
            self.assertEqual(x, {2:9,5:6,13:2*f+1,19:2,37:3})
            # Drop 6 B, restore C, drop 3 X, load suffix, four fallthroughs.
            self.assertEqual(steps, 6*15 + (f-suffix+3)*16 + 32*suffix + 32)

    def test_failure(self):
        # n=5, guest fraction 1/d. Check both zero and nonzero quotient,
        # including D=0 and a nontrivial remainder. C must stay unchanged.
        for d in (2,3,7):
            for suffix in (0, encode([(1,1)])):
                f = encode([(1,d)] + ([(1,1)] if suffix else []))
                q,r = divmod(5,d)
                regs = {2:1,5:14,11:f-suffix,31:2*suffix,13:1,19:2,37:q,17:5,
                        29:10,41:2*(d-1-r),23:r}
                _, x, path = to_reader(regs)
                expected = {2:9,5:6,19:2,37:5,11:f-suffix,13:2*suffix+1}
                self.assertEqual(x, expected)
                self.assertEqual(path[:3], [1,12,3])
                self.assertEqual(path.count(14), r-1)
                self.assertEqual(path.count(12), r)

    def test_load(self):
        f, n = encode([(1,1)]), 3
        steps, x, path = to_reader({2:1,5:14,19:2,13:1,11:f,37:n})
        self.assertEqual(steps,16*f+32)
        self.assertEqual(path,[1,3,5,7,9])
        self.assertEqual(x,{2:9,5:6,19:2,13:2*f+1,37:n})
