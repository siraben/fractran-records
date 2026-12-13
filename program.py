"""19-fraction adaptation of benrg's https://codegolf.stackexchange.com/a/246682
CC BY-SA 4.0 https://creativecommons.org/licenses/by-sa/4.0/
Each row: inclusive mode bounds, relative jump, register changes.
P unread, T scratch, C consumed, X saved, Y quotient, A/B place,
D divisor complement, R remainder.
"""
primes = dict(P=31,T=13,C=11,X=17,Y=37,A=19,B=29,D=41,R=23)
width = 38
start = dict(A=2,T=5)
mode = 2
reader = 22
rules = [
    (2,13, 25, 'R-1 T+74 P+1 C-2 A-1 D+3'),
    (1, 4,  0, 'B-1'),
    (0, 6,  0, 'Y-1 B-1'),
    (2, 6, -2, 'X-1 Y+1 B+1 T-2'),
    (2, 2,  0, 'C-1 T+28'),
    (6, 6,  0, 'D-2'),
    (7, 7,  0, 'Y-1 X+1 A+2'),
    (14,14, 0, 'B-1 A+4 D+2'),
    (15,15, 0, 'B-1 A+4 D-2 R+1'),
    (15,15,-2, 'B-1 A+4 Y+1 T-2'),
    (22,23, 0, 'A-2 B+1'),
    (22,23, 0, 'T-84 C+2 P+4'),
    (22,38,-21,'T-77 C+2 D-1 A+1'),
    (22,23,-8, 'T-50 C+1 P+2'),
    (18,19, 0, 'B-1 A+4'),
    (18,38,-4, 'P-1 T+3'),
    (0,21,  2, 'T+2'),
]
