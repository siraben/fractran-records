"""Base 2 adaptation of benrg's https://codegolf.stackexchange.com/a/246682
CC BY-SA 4.0 https://creativecommons.org/licenses/by-sa/4.0/
Each row: inclusive mode bounds, relative jump, register changes.
P unread, T scratch, C consumed, X saved, Y quotient, A/B place,
D divisor complement, R remainder.
"""
primes = dict(P=31,T=13,C=11,X=17,Y=37,A=19,B=29,D=41,R=23)
rules = [
    (9,10,0, 'B-1'),
    (10,10,-10,'R-1'),
    (0,13,0, 'R-1 D+1'),
    (0,0,0, 'Y-1'),
    (24,24,0, 'B-1 A+2 D+1'),
    (25,25,0, 'B-1 A+2 D-1 R+1'),
    (25,25,-12,'B-1 A+2 Y+1'),
    (30,31,0, 'A-1 B+1'),
    (30,31,0, 'T-3 C+2 P+1'),
    (30,30,-21,'T-2 C+2 D-1'),
    (31,31,-21,'T-2 C+2 A+1'),
    (30,31,-6,'T-1 C+1'),
    (28,29,0, 'B-1 A+2'),
    (9,9,0, 'Y-1 X+1 A+1'),
    (10,10,0,'C-1 T+1'),  # Restore directly into the digit reader.
    (10,10,0,'X-1'),
    (10,12,0,'D-1'),
    (12,12,0,'X-1 Y+1'),
    (0,29,12,'P-1 T+1'),
    (1,37,2,''),
    (38,41,-12,''),
]
width = 41
start = dict(A=1)
mode = 0
