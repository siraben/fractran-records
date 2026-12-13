"""Compile the rules and test their actual prime-exponent transitions."""
from itertools import product
from math import prod
from program import rules, primes, width, start, mode


def compile_rules():
    yield {2:1, 3:-1}
    yield {5:1, 7:-1}
    for lo, hi, jump, ops in rules:
        assert 0 <= lo <= hi <= width and 0 <= lo+jump <= hi+jump <= width
        delta = {2:-lo, 5:hi-width, 3:lo+jump, 7:width-hi-jump}
        for op in ops.split():
            p = primes[op[0]]
            assert p not in delta
            delta[p] = int(op[1:])
        yield {p:v for p,v in delta.items() if v}


code = list(compile_rules())


def fractions():
    for row in code:
        yield '/'.join(str(prod(p**(s*v) for p,v in row.items() if s*v>0)) for s in (1,-1))


def encode(program):
    if not program:
        return 0
    digits = '2' + '2'.join(f'{a:b}2{b:b}' for a,b in reversed(program))
    return int(digits,3)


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


# Fold the first two fractions into each subsequent step: they always
# exhaust 3 and 7 before another rule can fire. Batch stationary loops.
def prepare():
    for row in code[2:]:
        need = [(p,-v) for p,v in row.items() if v<0]
        change = row.copy()
        for p,q in ((2,3),(5,7)):
            change[p] = change.get(p,0) + change.pop(q,0)
        yield need, [(p,v) for p,v in change.items() if v], change[2]==0


fast = list(prepare())


def returns_immediately(m, jump):
    """Prove the next rule undoes only the mode change, for any data."""
    after = {2:m+jump, 5:width-m-jump}
    for need,change,_ in fast:
        if any(p in after and after[p]<v for p,v in need):
            continue
        return (all(p in after for p,_ in need) and
                dict(change) == {2:-jump, 5:jump})
    return False


round_trips = {(i,m) for i,(_,change,stationary) in enumerate(fast)
               if not stationary for m in range(width+1)
               if returns_immediately(m,dict(change)[2])}


def simulate(program,n, checkpoints=None, limit=20000):
    state = [0]*42
    state[2],state[5] = mode,width-mode
    for k,v in dict(start,P=encode(program),X=n).items():
        state[primes[k]] = v
    seen = set()
    for _ in range(limit):
        if checkpoints is not None and state[2]==30 and state[31]==state[11]==0:
            # At the start of a full scan, T is the whole program, Y the guest.
            if state[19]==1 and not state[29]:
                checkpoints.append(state[37])
                if len(checkpoints)==10:
                    return None
        if checkpoints is None:
            key = tuple(state)
            if key in seen:
                return False
            seen.add(key)
        for i,(need,change,stationary) in enumerate(fast):
            if all(state[p]>=v for p,v in need):
                count = 1
                if stationary or (i,state[2]) in round_trips:
                    # Batch complete round trips except for the last outward
                    # jump. All guards below are evaluated at the source mode.
                    count = min((state[p]//v for p,v in need if p not in (2,5)),default=1)
                    # Stop before a higher-priority guard could become true.
                    if count > 1:
                        gains = dict(change)
                        for earlier,_,_ in fast[:i]:
                            for p,v in earlier:
                                if state[p] < v:
                                    gain = 0 if p in (2,5) else gains.get(p,0)
                                    if gain > 0:
                                        count = min(count,(v-state[p]+gain-1)//gain)
                                    break
                for p,v in change:
                    state[p] += v*(1 if p in (2,5) else count)
                break
        else:
            return True
    raise TimeoutError((program,n))


def check():
    cases = [([(a,b)],n) for a,b,n in product(range(1,8),range(1,10),range(1,10))]
    pairs = list(product(range(1,4),repeat=2))
    cases += [([a,b],n) for a,b,n in product(pairs,pairs,range(1,6))]
    cases += [([(1,2),(3,5),(1,3)],45), ([(2,3),(3,2)],3)]
    tested = 0
    for program,n in cases:
        expected = reference(program,n)
        if expected is not None:
            assert simulate(program,n)==expected, (program,n,expected)
            tested += 1
    print('Checked',tested,'halting or cyclic cases')
    print('METRIC fractions='+str(len(code)))


if __name__ == '__main__':
    print(', '.join(fractions()))
    check()
