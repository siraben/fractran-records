"""Compare the 14-fraction interpreter with ordinary guest execution."""
from itertools import product
from accelerator import dispatch, run
from program import code, encode, fractions, primes, reader, start, width

table = dispatch(code, width, primes.values())


def reference(program, n):
    seen = set()
    while n not in seen:
        seen.add(n)
        for a,b in program:
            q,r = divmod(n*a,b)
            if not r:
                n = q
                break
        else:
            return True
        if n > 100 or len(seen)>30:
            return None
    return False


def simulate(program,n, checkpoints=None, limit=100000):
    if n <= 0:
        raise ValueError('positive input required')
    f,d = encode(program)
    initial = dict(T=1, C=f, Y=n, D=d-1)
    state = [initial.get(k, 0) for k in primes]

    def observe(values):
        regs = dict(zip(primes, values))
        if regs['P']==regs['C']==0:
            checkpoints.append(regs['X'])
            return len(checkpoints)==10

    try:
        return run(table, start, state, limit, observe if checkpoints is not None else None, reader)
    except TimeoutError as exc:
        raise TimeoutError((program,n)) from exc


def check():
    cases = [([(a,b)],n) for a,b,n in product(range(1,10),range(1,10),range(1,10))]
    pairs = list(product(range(1,4),repeat=2))
    cases += [([a,b],n) for a,b,n in product(pairs,pairs,range(1,6))]
    cases += [([],1), ([(1,2),(3,5),(1,3)],45), ([(2,3),(3,2)],3)]
    tested = 0
    for program,n in cases:
        expected = reference(program,n)
        if expected is not None:
            assert simulate(program,n)==expected, (program,n,expected)
            tested += 1
    print('Checked',tested,'halting or cyclic cases')
    print('METRIC fractions='+str(len(code)))
    return tested


if __name__ == '__main__':
    print(', '.join(fractions()))
    check()
