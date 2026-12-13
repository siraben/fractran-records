"""Shared reset study. Run python3 sixteen.py to check and print the listing."""
from math import prod
import program
from accelerator import dispatch, run
from verify import reference

# Column order matches the abstract vector machine, before prime renaming.
control = (2,3,7,5)
primes = dict(P=37,T=19,C=17,X=13,Y=31,B=23,D=11,R=29)
width = 14
rules = [
    (1,3,11,'R-1 D+3 T+1 P+1 C-1'),
    (1,1,0,'X-1'),
    (1,1,0,'C-1 T+2'),
    (3,3,0,'Y-1 X+1'),
    (12,12,0,'Y-1'),
    (3,3,0,'D-2'),
    (8,8,0,'B-1 X+1 D-2 R+1'),
    (8,8,-6,'B-1 X+1 Y+1'),
    (9,10,0,'T-4 C+1 P+2'),
    (9,12,-9,'T-2 C+1 D-1'),
    (9,9,-2,'P-1 T+1 D+2'),
    (10,10,0,'X-1 B+1'),
    (7,14,-2,'P-1 T+1'),
    (0,8,2,''),
]


def vectors():
    yield (1,-1,0,0)+(0,)*8
    yield (0,0,1,-1)+(0,)*8
    for lo,hi,j,ops in rules:
        assert 0<=lo<=hi<=width and 0<=lo+j<=hi+j<=width
        reg = {op[0]:int(op[1:]) for op in ops.split()}
        yield (-lo,lo+j,hi-width,width-hi-j)+tuple(reg.get(name,0) for name in primes)


def assign(basis):
    return [{p:k for p,k in zip(basis,row) if k} for row in vectors()]


code = assign((*control,*primes.values()))
# The accelerator has fixed control names, so rename those four coordinates only.
table = dispatch(assign((3,2,5,7,*primes.values())),width,primes.values())


def simulate(g,n):
    initial = dict(T=1,C=program.encode(g),Y=n)
    return run(table,1,[initial.get(k,0) for k in primes],100000)


def literal(g,n):
    x = 2*7**13*19*17**program.encode(g)*31**n
    fs = [tuple(map(int,f.split('/'))) for f in program.fractions(code)]
    anchor = None
    for i in range(500000):
        if x==anchor: return False
        if i&(i-1)==0: anchor=x
        for a,d in fs:
            if x%d==0:
                x=x//d*a
                break
        else: return True
    raise TimeoutError((g,n))


if __name__=='__main__':
    from itertools import product
    from compact import optimize, measure, rename
    print(', '.join(program.fractions(code)))
    assert measure(rename(code,optimize(code)))==measure(code)
    cases=[([(a,b)],n) for a,b,n in product(range(1,10),repeat=3)]
    pairs=list(product(range(1,4),repeat=2))
    cases += [([a,b],n) for a,b,n in product(pairs,pairs,range(1,6))]
    cases += [([],1), ([(1,2),(3,5),(1,3)],45), ([(2,3),(3,2)],3)]
    tested=0
    for g,n in cases:
        want=reference(g,n)
        if want is not None:
            assert simulate(g,n)==want,(g,n,want)
            tested+=1
    print(len(code),'fractions passed',tested,'reference cases')
    for g,n in [([],1), ([(1,1)],1), ([(2,2)],1), ([(1,2)],4), ([(3,2)],5), ([(1,2),(1,1)],3)]:
        assert literal(g,n)==reference(g,n)
    print('Literal integer checks passed')
