From Fractran Require Export UnaryTape SharedMachine.
Notation SR := (runs shared_next).
Ltac stepS := eapply more; [decide_for shared_next|].

Lemma load_d p t c x z : 0<=p ->
  SR (St 7 p t c x 0 0 0 z 0) (St 9 0 (t+p) c x 0 0 0 z 0).
Proof.
  intros H; revert t. pattern p; apply natlike_ind; [intros|intros k L IH t|exact H].
  - stepS. matchU.
  - do 2 stepS. useU (IH (t+1)). matchU.
Qed.
Lemma load_n p t c x y z r : 0<=p ->
  SR (St 8 p t c x y 0 0 z r) (St 10 0 (t+p) c x y 0 0 z r).
Proof.
  intros H; revert t. pattern p; apply natlike_ind; [intros|intros k L IH t|exact H].
  - stepS. matchU.
  - do 2 stepS. useU (IH (t+1)). matchU.
Qed.
Lemma digit_d q p t c x z : 0<=q -> 0<=t ->
  SR (St 9 p (4*q+t) c x 0 0 0 z 0) (St 9 (p+2*q) t (c+q) x 0 0 0 z 0).
Proof.
  intros H T; revert p c. pattern q; apply natlike_ind; [intros|intros k L IH p c|exact H].
  - matchU.
  - stepS. useU (IH (p+2) (c+1)). matchU.
Qed.
Lemma digit_n q p t c x y z r : 0<=q -> 0<=t ->
  SR (St 10 p (4*q+t) c x y 0 0 z r) (St 10 (p+2*q) t (c+q) x y 0 0 z r).
Proof.
  intros H T; revert p c. pattern q; apply natlike_ind; [intros|intros k L IH p c|exact H].
  - matchU.
  - stepS. useU (IH (p+2) (c+1)). matchU.
Qed.
Lemma to_buffer x p c y b z r : 0<=x ->
  SR (St 10 p 1 c x y 0 b z r) (St 10 p 1 c 0 y 0 (b+x) z r).
Proof.
  intros H; revert b. pattern x; apply natlike_ind; [intros|intros k L IH b|exact H].
  - matchU.
  - stepS. useU (IH (b+1)). matchU.
Qed.

(* R>0 forces 2 -> 13 -> 11 -> 2. Mode 13 is outside the separator
   interval, so the loader, not the separator, must fire there. *)
Lemma restore_divisor r p c x y b z : 0<=p -> 1<=c -> 0<=r -> 0<=z ->
  SR (St 2 p 2 c x y 0 b z r) (St 8 p 2 c x y 0 b (z+2*r) 0).
Proof.
  intros P C H; revert z. pattern r; apply natlike_ind; [intros|intros k L IH z Z0|exact H].
  - do 3 stepS. matchU.
  - do 3 stepS. useU (IH (z+2)). matchU.
Qed.
Lemma count_units b p c x y d r : 0<=p -> 1<=c -> 0<=b -> 0<=r<d ->
  exists q v, 0<=v<d /\ d*q+v=d*y+r+b /\
    SR (St 8 p 2 c x y 0 b (2*(d-1-r)+1) r)
       (St 8 p 2 c (x+b) q 0 0 (2*(d-1-v)+1) v).
Proof.
  intros P C H; revert x y r. pattern b; apply natlike_ind;
    [intros x y r R|intros k L IH x y r R|exact H].
  - exists y,r. split; [lia|]. split; [lia|matchU].
  - destruct (Z_lt_ge_dec (r+1) d).
    + destruct (IH (x+1) y (r+1) ltac:(lia)) as (q&v&V&E&K).
      exists q,v. split; [lia|]. split; [lia|]. stepS. useU K. matchU.
    + destruct (IH (x+1) (y+1) 0 ltac:(lia)) as (q&v&V&E&K).
      exists q,v. split; [lia|]. split; [nia|]. stepS.
      useU (restore_divisor r p c (x+1) (y+1) k 1). useU K. matchU.
Qed.

Definition sharedD u c n z := St 9 0 (2*u+1) c n 0 0 0 z 0.
Definition sharedN u c n d y r := St 10 0 (2*u+1) c n y 0 0 (2*(d-1-r)+1) r.
Lemma field_d k s : 0<=s -> 0<=k -> forall c n z, 0<z+2*k ->
  SR (sharedD (marks k s) c n z)
     (St 0 (2*s) 1 (c+marks k s-s) n 0 0 0 (z+2*k-1) 0).
Proof.
  intros S K. pattern k. apply natlike_ind; [intros|intros i L IH c n z D|exact K].
  - rewrite marks_zero. unfold sharedD. useU (digit_d s 0 3 c n z). stepS. matchU.
  - rewrite marks_more by lia. pose proof (marks_gt i s S L). set (u:=marks i s) in *.
    unfold sharedD in *. useU (digit_d u 0 1 c n z). stepS.
    useU (load_d (2*u-1) 2 (c+u) n (z+2)). useU (IH (c+u) n (z+2)). matchU.
Qed.
Lemma enter_n s c n d : 0<=s ->
  SR (St 0 (2*s) 1 c n 0 0 0 (2*d-1) 0) (sharedN s c n d 0 0).
Proof.
  intros. unfold sharedN. do 4 stepS. useU (load_n (2*s) 1 c n 0 (2*d-1) 0). matchU.
Qed.
Lemma field_n k s n d : 0<=s -> 0<n -> 0<=k -> forall c y r,
  1<=c -> 0<=r<d -> exists q v, 0<=v<d /\ d*q+v=d*y+r+n*k /\
  SR (sharedN (marks k s) c n d y r)
     (St 1 (2*s) 1 (c+marks k s-s) n q 0 0 (2*(d-1-v)) v).
Proof.
  intros S N K. pattern k. apply natlike_ind;
    [intros c y r C R|intros i L IH c y r C R|exact K].
  - exists y,r. split; [lia|]. split; [lia|]. rewrite marks_zero. unfold sharedN.
    useU (digit_n s 0 3 c n y (2*(d-1-r)+1) r). stepS. matchU.
  - rewrite marks_more by lia. pose proof (marks_gt i s S L). set (u:=marks i s) in *.
    destruct (count_units n (2*u-1) (c+u) 0 y d r ltac:(lia) ltac:(lia) ltac:(lia) R)
      as (y'&r'&R'&E'&M).
    destruct (IH (c+u) y' r' ltac:(lia) R') as (q&v&V&E&J).
    exists q,v. split; [lia|]. split; [nia|]. unfold sharedN in *.
    useU (digit_n u 0 1 c n y (2*(d-1-r)+1) r).
    useU (to_buffer n (2*u) (c+u) y 0 (2*(d-1-r)+1) r). stepS. useU M.
    useU (load_n (2*u-1) 2 (c+u) n y' (2*(d-1-r')+1) r'). useU J. matchU.
Qed.
