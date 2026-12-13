"""Exercise the actual ordered fractions, including mode restoration."""
import unittest
from verify import code, encode


def to_reader(registers):
    x = [0]*42
    for p,n in registers.items():
        x[p] = n
    for steps in range(500_000):
        if x[2] == 9 and x[5] == 3:
            return steps, {p:v for p,v in enumerate(x) if v}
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
            regs = {2:1,5:11,11:f-suffix,31:suffix,19:2,37:3,17:3,29:6}
            steps, x = to_reader(regs)
            self.assertEqual(x, {2:9,5:3,13:f,19:2,37:3})
            # Drop 6 B, restore C, drop 3 X, load suffix, four fallthroughs.
            self.assertEqual(steps, 6*12 + (f-suffix+3)*13 + 15*suffix + 20)

    def test_failure(self):
        # n=5, guest fraction 1/d. Check both zero and nonzero quotient,
        # including D=0 and a nontrivial remainder. C must stay unchanged.
        for d in (2,3,7):
            for suffix in (0, encode([(1,1)])):
                f = encode([(1,d)] + ([(1,1)] if suffix else []))
                q,r = divmod(5,d)
                regs = {2:1,5:11,11:f-suffix,31:suffix,19:2,37:q,17:5,
                        29:10,41:2*(d-1-r),23:r}
                _, x = to_reader(regs)
                expected = {2:9,5:3,19:2,37:5,11:f-suffix}
                if suffix:
                    expected[13] = suffix
                self.assertEqual(x, expected)

    def test_load(self):
        f, n = encode([(1,1)]), 3
        steps, x = to_reader({2:3,5:9,19:2,31:f,17:n})
        self.assertEqual(steps,15*f+15+13*n)
        self.assertEqual(x,{2:9,5:3,19:2,13:f,37:n})
