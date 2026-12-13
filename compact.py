"""Exact branch-and-bound search for smaller integer FRACTRAN listings."""
from functools import lru_cache
from math import prod
from argparse import ArgumentParser

from program import code, fractions, control, primes

basis_primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


def sides(code):
    return [{p: s*v for p,v in row.items() if s*v > 0}
            for row in code for s in (1, -1)]


def rename(code, mapping):
    return [{mapping[p]:v for p,v in row.items()} for row in code]


def size(values):
    return max(values), sum(len(str(n)) for n in values), sum(values)


def measure(code):
    return size([prod(p**v for p,v in side.items()) for side in sides(code)])


def optimize(code, digits_first=False, basis=basis_primes):
    terms = sides(code)
    used = sorted(set().union(*terms))
    available = tuple(sorted(basis)[:len(used)])
    assert len(available) == len(used) == len(set(available))
    # Fix high powers first. Ordering affects speed only, not correctness.
    order = sorted(used, key=lambda p: (max(t.get(p,0) for t in terms),
                                       sum(t.get(p,0) for t in terms)), reverse=True)
    def score(values):
        largest, digits, total = size(values)
        return (digits, largest, total) if digits_first else (largest, digits, total)

    # For each side, independently pair the greatest unassigned powers
    # with the smallest unused primes. Every completion is >= this product.
    @lru_cache(None)
    def factors(left):
        unassigned = order[len(order)-len(left):] if left else []
        return [prod(p**e for p,e in zip(left,sorted(
                    (term[q] for q in unassigned if q in term),reverse=True)))
                for term in terms]

    updates = [{p:[(j,p**t[q]) for j,t in enumerate(terms) if q in t]
                for p in available} for q in order]
    best, solution = None, None
    partial = [1]*len(terms)
    def visit(left, chosen):
        nonlocal best, solution
        bound = [n*scale for n,scale in zip(partial,factors(left))]
        if best is not None:
            if not digits_first and max(bound)>best[0]:
                return
            if score(bound)>=best:
                return
        if not left:
            best, solution = score(partial), dict(zip(order,chosen))
            return
        choices = updates[len(chosen)]
        for i,p in enumerate(left):
            for j,f in choices[p]: partial[j] *= f
            visit(left[:i]+left[i+1:], chosen+(p,))
            for j,f in choices[p]: partial[j] //= f
    visit(available, ())
    return dict(sorted(solution.items()))


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--digits-first', action='store_true', help='minimize total decimal digits before maximum integer')
    args = parser.parse_args()
    mapping = optimize(code,args.digits_first)
    small = rename(code,mapping)
    print('Control:', tuple(mapping[p] for p in control))
    print('Data:', {k:mapping[p] for k,p in primes.items()})
    print('Maximum, digits, sum:',measure(small))
    print(', '.join(fractions(small)))
