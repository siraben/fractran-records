"""Base 2 adaptation of benrg's https://codegolf.stackexchange.com/a/246682
CC BY-SA 4.0 https://creativecommons.org/licenses/by-sa/4.0/
Each row: inclusive mode bounds, relative jump, register changes.
P unread, T scratch, C consumed, X saved, Y quotient, A/B place,
D divisor complement, R remainder.
"""
primes = dict(P=31,T=13,C=11,X=17,Y=37,A=19,B=29,D=41,R=23)
rules = [
    (0,1,0, 'R-1 D+1'),
    (0,0,0, 'Y-1'),
    (0,0,10,'P-1 T+1'),
    (2,2,0, 'B-1 A+1 D+1'),
    (3,3,0, 'B-1 A+1 D-1 R+1'),
    (3,3,-2,'B-1 A+1 Y+1'),
    (4,5,0, 'A-1 B+1'),
    (4,5,0, 'T-3 C+2 P+1'),
    (4,4,9, 'T-2 C+2 D-1'),
    (5,5,7, 'T-2 C+2 A+1'),
    (4,5,-2,'T-1 C+1'),
    (8,9,0, 'B-1 A+2'),
    (8,9,0, 'P-1 T+1'),
    (12,13,0,'B-1'),
    (13,13,0,'Y-1 X+1 A+1'),
    (12,12,-12,'R-1'),
    (12,12,0,'C-1 P+1'),
    (12,12,0,'X-1'),
    (10,12,0,'D-1'),
    (10,10,0,'X-1 Y+1'),
    (1,7,2,''),
    (8,13,-4,''),
]
width = 13
start = dict(A=1)
mode = 0
