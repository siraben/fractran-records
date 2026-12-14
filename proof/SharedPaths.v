From Fractran Require Export Loops SharedMachine.
Notation SR := (paid shared_next shared_price).

Lemma load_n p t c x y z r : 0<=p ->
  SR (St 4 p t c x y 0 0 z r) (St 5 0 (t+p) c x y 0 0 z r) (10*p+5).
Proof. intros H. loop H body 2 exit 1 add 1 to t. Qed.
Lemma digit_n q p t c x y z r : 0<=q -> 0<=t ->
  SR (St 5 p (4*q+t) c x y 0 0 z r) (St 5 (p+2*q) t (c+q) x y 0 0 z r) (8*q).
Proof. intros H T. loop H body 1 exit 0 add 2 to p and 1 to c. Qed.
Lemma to_buffer x p c y b z r : 0<=x ->
  SR (St 5 p 1 c x y 0 b z r) (St 5 p 1 c 0 y 0 (b+x) z r) (8*x).
Proof. intros H. loop H body 1 exit 0 add 1 to b. Qed.

(* A carry follows 2 -> 8 -> 7 -> 2, avoiding the erasure in 6. *)
Lemma restore_divisor r p c x y b z : 0<=p -> 1<=c -> 0<=r ->
  SR (St 2 p 2 c x y 0 b z r) (St 4 p 2 c x y 0 b (z+r) 0) (19*r+10).
Proof. intros P C H. loop H body 3 exit 2 add 1 to z. Qed.
Lemma count_units b p c x y d r : 0<=p -> 1<=c -> 0<=b -> 0<=r<d ->
  exists q v, 0<=v<d /\ d*q+v=d*y+r+b /\
    SR (St 4 p 2 c x y 0 b (d-1-r) r) (St 4 p 2 c (x+b) q 0 0 (d-1-v) v) (9*b+(19*d-9)*(q-y)).
Proof.
  intros P C H R. count_at (fun i j k s => St 4 p 2 c i j 0 k (d-1-s) s).
  - intros. eapply reprice; [tick; matchU|lia].
  - intros i j k s L A E. eapply reprice.
    + tick. useU (restore_divisor s p c (i+1) (j+1) k 0). matchU.
    + lia.
Qed.

Definition sharedN u c n d y r := St 5 0 (2*u+1) c n y 0 0 (d-1-r) r.
Lemma field_n k s n d : 0<=s -> 0<n -> 0<=k -> forall c y r,
  0<=c -> 0<=r<d -> exists q v, 0<=v<d /\ d*q+v=d*y+r+n*k /\
  SR (sharedN (marks k s) c n d y r)
     (St 0 (2*s) 1 (c+marks k s-s) n q 0 0 (d-1-v) v)
     (28*(marks k s-(2*s+1))+8*s+7+17*n*k+(19*d-9)*(q-y)).
Proof.
  intros S N K. pattern k. apply natlike_ind;
    [intros c y r C R|intros i L IH c y r C R|exact K].
  - exists y,r. split; [lia|]. split; [lia|]. rewrite marks_zero. unfold sharedN.
    eapply reprice; [useU (digit_n s 0 3 c n y (d-1-r) r); tick; matchU|ring].
  - rewrite marks_more by lia. pose proof (marks_gt i s S L). set (u:=marks i s) in *.
    destruct (count_units n (2*u-1) (c+u) 0 y d r ltac:(lia) ltac:(lia) ltac:(lia) R)
      as (y'&r'&R'&E'&M).
    destruct (IH (c+u) y' r' ltac:(lia) R') as (q&v&V&E&J).
    exists q,v. split; [lia|]. split; [nia|]. unfold sharedN in *. eapply reprice.
    useU (digit_n u 0 1 c n y (d-1-r) r).
    useU (to_buffer n (2*u) (c+u) y 0 (d-1-r) r). tick. useU M.
    useU (load_n (2*u-1) 2 (c+u) n y' (d-1-r') r'). useU J. matchU.
    nia.
Qed.
