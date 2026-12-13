"""21-fraction adaptation of benrg's https://codegolf.stackexchange.com/a/246682
CC BY-SA 4.0 https://creativecommons.org/licenses/by-sa/4.0/
Each row: inclusive mode bounds, relative jump, register changes.
P unread, T scratch, C consumed, X saved, Y quotient, A/B place,
D divisor complement, R remainder.
"""
primes = dict(P=31,T=13,C=11,X=17,Y=37,A=19,B=29,D=41,R=23)
width = 12
start = dict(A=2)
reader = 9
rules = [
    (0, 1,  0, 'B-1'),
    (1, 1, 11, 'R-1 T+2 C-2 A-1 D+1'),  # Borrow a separator for the return.
    (3, 4,  0, 'R-1 D+2'),
    (12,12, 0, 'Y-1'),
    (5, 5,  0, 'B-1 A+4 D+2'),
    (6, 6,  0, 'B-1 A+4 D-2 R+1'),
    (6, 6, -2, 'B-1 A+4 Y+1'),
    (9,10,  0, 'A-2 B+1'),
    (9,10,  0, 'T-3 C+2 P+1'),
    (9,12, -9, 'T-2 C+2 D-1 A+1'),  # 9→0, 10→1, or 12→3.
    (9,10, -4, 'T-1 C+1'),
    (7, 8,  0, 'B-1 A+4'),
    (0, 0,  0, 'Y-1 X+1 A+2'),
    (1, 1,  0, 'C-1 T+1'),
    (1, 1,  0, 'X-1'),
    (3, 3,  0, 'D-2'),
    (3, 3,  0, 'X-1 Y+1'),
    (7,10, -2, 'P-1 T+1'),
    (0, 8,  2, ''),
]
