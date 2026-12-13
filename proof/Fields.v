From Fractran Require Export Paths.
Import ListNotations.

(* Encoded fields, least significant bit first at the low end of U.
   [field s a u] prepends the digits of a and a separator to suffix s. *)
Inductive field (s:Z) : Z -> Z -> Prop :=
| endf : field s 0 (3*s+2)
| bit0 : forall a u, field s a u -> field s (2*a) (3*u)
| bit1 : forall a u, field s a u -> field s (2*a+1) (3*u+1).

Fixpoint put (a:positive) (s:Z) : Z :=
  match a with
  | xH => 3*(3*s+2)+1
  | xO b => 3*put b s
  | xI b => 3*put b s+1
  end.
Lemma put_ok a s : field s (Z.pos a) (put a s).
Proof.
  induction a; cbn [put].
  - replace (Z.pos a~1) with (2*Z.pos a+1) by lia. now constructor.
  - replace (Z.pos a~0) with (2*Z.pos a) by lia. now constructor.
  - exact (bit1 s 0 _ (endf s)).
Qed.
Lemma bounds s a u : field s a u -> 0<=s -> 0<=a /\ s+2<=u.
Proof. induction 1; lia. Qed.

Definition den u c n w z := St 22 0 (28*u+25) c 0 n (2*w) 0 z 0.
Definition num u c n w d y r := St 23 0 (28*u+26) c n y (2*w+1) 0 (2*(d-1-r)+1) r.

Lemma denominator s a u : field s a u -> 0<=s -> forall c n w z,
  0<w -> 0<=z -> 0<z+2*w*a ->
  exists b, 0<=b /\ path (den u c n w z)
    (St 1 (4*s) 4 (c+u-s) 0 n 1 b (z+2*w*a-1) 0).
Proof.
  intros E S. induction E as [|a u E IH|a u E IH]; intros c n w z W Z0 D; unfold den in *.
  - exists w. split; [lia|]. via (weight0 w (28*(3*s+2)+25) c n 0 z).
    via (trit0 s 0 81 c n w z). tick. agree.
  - pose proof (bounds _ _ _ E S).
    destruct (IH (c+2*u) n (2*w) z ltac:(lia) ltac:(lia) ltac:(nia)) as (b&B&K).
    exists b. split; [lia|]. via (weight0 w (28*(3*u)+25) c n 0 z).
    via (trit0 u 0 25 c n w z). tick.
    via (double0 w (4*u-1) 28 (c+2*u) 0 n 0 z 0).
    via (fill0 (4*u-1) 28 (c+2*u) 0 n (4*w) z 0). via K. agree.
  - pose proof (bounds _ _ _ E S).
    destruct (IH (c+2*u+1) n (2*w) (z+2*w) ltac:(lia) ltac:(lia) ltac:(nia)) as (b&B&K).
    exists b. split; [lia|]. via (weight0 w (28*(3*u+1)+25) c n 0 z).
    via (trit0 u 0 53 c n w z). tick.
    via (addD w (4*u+2) (c+2*u+1) n 0 z). tick. tick.
    via (fill0 (4*u+2) 7 (c+2*u+1) 0 n (4*w) (z+2*w) 0). via K. agree.
Qed.

Lemma numerator s a u : field s a u -> 0<=s -> forall c n w d y r,
  2<=c -> 0<w -> 0<=r<d ->
  exists b q v, w*(a+1)<=b /\ 0<=v<d /\ d*q+v=d*y+r+w*a /\
  path (num u c n w d y r)
    (St 2 (4*s) 5 (c+u-s) n q 2 b (2*(d-1-v)) v).
Proof.
  intros E S. induction E as [|a u E IH|a u E IH]; intros c n w d y r C W R; unfold num in *.
  - exists w,y,r. repeat split; try lia.
    via (weight1 w (28*(3*s+2)+26) c n y 0 (2*(d-1-r)+1) r).
    via (trit1 s 0 82 c n y w (2*(d-1-r)+1) r). tick. agree.
  - pose proof (bounds _ _ _ E S).
    destruct (IH (c+2*u) n (2*w) d y r ltac:(lia) ltac:(lia) R) as (b&q&v&B&V&Eq&K).
    exists b,q,v. repeat split; try nia.
    via (weight1 w (28*(3*u)+26) c n y 0 (2*(d-1-r)+1) r).
    via (trit1 u 0 26 c n y w (2*(d-1-r)+1) r). tick.
    via (double1 w (4*u-1) 29 (c+2*u) n y 1 (2*(d-1-r)+1) r).
    via (fill1 (4*u-1) 29 (c+2*u) n y (4*w+1) (2*(d-1-r)+1) r). via K. agree.
  - pose proof (bounds _ _ _ E S).
    destruct (addN w (4*u+2) (c+2*u+1) n y 1 d r ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) R)
      as (y'&r'&V'&Eq'&K').
    destruct (IH (c+2*u+1) n (2*w) d y' r' ltac:(lia) ltac:(lia) V') as (b&q&v&B&V&Eq&K).
    exists b,q,v. repeat split; try nia.
    via (weight1 w (28*(3*u+1)+26) c n y 0 (2*(d-1-r)+1) r).
    via (trit1 u 0 54 c n y w (2*(d-1-r)+1) r). tick. via K'. tick. tick.
    via (fill1 (4*u+2) 8 (c+2*u+1) n y' (1+4*w) (2*(d-1-r')+1) r'). via K. agree.
Qed.
