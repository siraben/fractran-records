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


def factor(n):
    """Prime exponents of a positive gallery operand (all are smooth)."""
    if n < 1:
        raise ValueError('positive integer required')
    result = {}
    p = 2
    while p*p <= n:
        while n % p == 0:
            result[p] = result.get(p, 0) + 1
            n //= p
        p = 3 if p == 2 else p+2
    if n > 1:
        result[n] = 1
    return result


def vectors(listing):
    for f in listing:
        num, den = (factor(int(s)) for s in f.split('/'))
        if num.keys() & den.keys():
            raise ValueError('listing must be reduced')
        yield num | {p:-e for p,e in den.items()}


def optimize(code, digits_first=False, basis=basis_primes, fixed=()):
    terms = sides(code)
    fixed = set(fixed)
    used = sorted(set().union(*terms) - fixed)
    available = tuple(sorted(set(basis) - fixed)[:len(used)])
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
    partial = [prod(p**e for p,e in term.items() if p in fixed) for term in terms]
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
    solution.update({p:p for p in fixed})
    return dict(sorted(solution.items()))


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--digits-first', action='store_true', help='minimize total decimal digits before maximum integer')
    parser.add_argument('--pigame',action='store_true',help='optimize PIGAME with 2 and 89 fixed')
    args = parser.parse_args()
    if args.pigame:
        import json
        from pathlib import Path
        path = Path(__file__).parent/'programs/pigame/program.json'
        code = list(vectors(json.loads(path.read_text())['fractions']))
    mapping = optimize(code,args.digits_first,fixed=(2,89) if args.pigame else ())
    small = rename(code,mapping)
    if args.pigame:
        print('Prime assignment:', mapping)
    else:
        print('Control:', tuple(mapping[p] for p in control))
        print('Data:', {k:mapping[p] for k,p in primes.items()})
    print('Maximum, digits, sum:',measure(small))
    print(', '.join(fractions(small)))
