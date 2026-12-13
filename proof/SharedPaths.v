From Fractran Require Export Loops SharedMachine.
Notation SR := (runs shared_next).

Lemma load_d p t c x z : 0<=p ->
  SR (St 7 p t c x 0 0 0 z 0) (St 9 0 (t+p) c x 0 0 0 z 0).
Proof. intros H. loop H body 2 exit 1 add 1 to t. Qed.
Lemma load_n p t c x y z r : 0<=p ->
  SR (St 8 p t c x y 0 0 z r) (St 10 0 (t+p) c x y 0 0 z r).
Proof. intros H. loop H body 2 exit 1 add 1 to t. Qed.
Lemma digit_d q p t c x z : 0<=q -> 0<=t ->
  SR (St 9 p (4*q+t) c x 0 0 0 z 0) (St 9 (p+2*q) t (c+q) x 0 0 0 z 0).
Proof. intros H T. loop H body 1 exit 0 add 2 to p and 1 to c. Qed.
Lemma digit_n q p t c x y z r : 0<=q -> 0<=t ->
  SR (St 10 p (4*q+t) c x y 0 0 z r) (St 10 (p+2*q) t (c+q) x y 0 0 z r).
Proof. intros H T. loop H body 1 exit 0 add 2 to p and 1 to c. Qed.
Lemma to_buffer x p c y b z r : 0<=x ->
  SR (St 10 p 1 c x y 0 b z r) (St 10 p 1 c 0 y 0 (b+x) z r).
Proof. intros H. loop H body 1 exit 0 add 1 to b. Qed.

(* 2 -> 13 -> 11 -> 2. The separator is disabled at 13 regardless of T. *)
Lemma restore_divisor r p c x y b z : 0<=p -> 1<=c -> 0<=r -> 0<=z ->
  SR (St 2 p 2 c x y 0 b z r) (St 8 p 2 c x y 0 b (z+2*r) 0).
Proof. intros P C H. loop H body 3 exit 3 add 2 to z. Qed.
Lemma count_units b p c x y d r : 0<=p -> 1<=c -> 0<=b -> 0<=r<d ->
  exists q v, 0<=v<d /\ d*q+v=d*y+r+b /\
    SR (St 8 p 2 c x y 0 b (2*(d-1-r)+1) r)
       (St 8 p 2 c (x+b) q 0 0 (2*(d-1-v)+1) v).
Proof.
  intros P C H R. count_at (fun i j k s => St 8 p 2 c i j 0 k (2*(d-1-s)+1) s).
  - intros. tick. matchU.
  - intros i j k s L A E. tick. useU (restore_divisor s p c (i+1) (j+1) k 1). matchU.
Qed.

Definition sharedD u c n z := St 9 0 (2*u+1) c n 0 0 0 z 0.
Definition sharedN u c n d y r := St 10 0 (2*u+1) c n y 0 0 (2*(d-1-r)+1) r.
Lemma field_d k s : 0<=s -> 0<=k -> forall c n z, 0<z+2*k ->
  SR (sharedD (marks k s) c n z)
     (St 0 (2*s) 1 (c+marks k s-s) n 0 0 0 (z+2*k-1) 0).
Proof.
  intros S K. pattern k. apply natlike_ind; [intros|intros i L IH c n z D|exact K].
  - rewrite marks_zero. unfold sharedD. useU (digit_d s 0 3 c n z). tick. matchU.
  - rewrite marks_more by lia. pose proof (marks_gt i s S L). set (u:=marks i s) in *.
    unfold sharedD in *. useU (digit_d u 0 1 c n z). tick.
    useU (load_d (2*u-1) 2 (c+u) n (z+2)). useU (IH (c+u) n (z+2)). matchU.
Qed.
Lemma enter_n s c n d : 0<=s ->
  SR (St 0 (2*s) 1 c n 0 0 0 (2*d-1) 0) (sharedN s c n d 0 0).
Proof.
  intros. unfold sharedN. do 4 tick. useU (load_n (2*s) 1 c n 0 (2*d-1) 0). matchU.
Qed.
Lemma field_n k s n d : 0<=s -> 0<n -> 0<=k -> forall c y r,
  1<=c -> 0<=r<d -> exists q v, 0<=v<d /\ d*q+v=d*y+r+n*k /\
  SR (sharedN (marks k s) c n d y r)
     (St 1 (2*s) 1 (c+marks k s-s) n q 0 0 (2*(d-1-v)) v).
Proof.
  intros S N K. pattern k. apply natlike_ind;
    [intros c y r C R|intros i L IH c y r C R|exact K].
  - exists y,r. split; [lia|]. split; [lia|]. rewrite marks_zero. unfold sharedN.
    useU (digit_n s 0 3 c n y (2*(d-1-r)+1) r). tick. matchU.
  - rewrite marks_more by lia. pose proof (marks_gt i s S L). set (u:=marks i s) in *.
    destruct (count_units n (2*u-1) (c+u) 0 y d r ltac:(lia) ltac:(lia) ltac:(lia) R)
      as (y'&r'&R'&E'&M).
    destruct (IH (c+u) y' r' ltac:(lia) R') as (q&v&V&E&J).
    exists q,v. split; [lia|]. split; [nia|]. unfold sharedN in *.
    useU (digit_n u 0 1 c n y (2*(d-1-r)+1) r).
    useU (to_buffer n (2*u) (c+u) y 0 (2*(d-1-r)+1) r). tick. useU M.
    useU (load_n (2*u-1) 2 (c+u) n y' (2*(d-1-r')+1) r'). useU J. matchU.
Qed.
