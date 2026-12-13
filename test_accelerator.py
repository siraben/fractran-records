import unittest
from random import Random
from accelerator import run


def slow(table, mode, state):
    seen = set()
    for _ in range(500):
        key = (mode, tuple(state))
        if key in seen:
            return False
        seen.add(key)
        for need, change, dest in table[mode]:
            if all(state[i] >= n for i, n in need):
                for i, v in change.items():
                    state[i] += v
                mode = dest
                break
        else:
            return True
    return None


class Accelerator(unittest.TestCase):
    def test_priority_boundary(self):
        # A three-mode cycle, with an earlier rule enabled by a growing counter.
        n = 10**40
        table = [[([], {}, 1)],
                 [([(1, n)], {1: -n}, 3), ([(0, 1)], {0: -1, 1: 1}, 2)],
                 [([], {}, 0)], []]
        state = [2*n, 0]
        self.assertTrue(run(table, 0, state, 10))
        self.assertEqual(state, [n, 0])

    def test_unbounded(self):
        self.assertFalse(run([[([], {0: 1}, 1)], [([], {}, 0)]], 0, [0], 5))

    def test_random_machines(self):
        rng = Random(17)
        for _ in range(1000):
            table = [[] for _ in range(5)]
            for rows in table[:-1]:
                for _ in range(3):
                    change = {i: rng.randrange(-2, 3) for i in range(3)}
                    need = [(i, -v) for i, v in change.items() if v < 0]
                    rows.append((need, change, rng.randrange(5)))
            state = [rng.randrange(12) for _ in range(3)]
            expected = state.copy()
            result = slow(table, 0, expected)
            if result is not None:
                self.assertEqual(run(table, 0, state, 1000), result)
                if result:
                    self.assertEqual(state, expected)
