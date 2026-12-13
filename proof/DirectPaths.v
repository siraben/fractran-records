From Fractran Require Export UnaryTape DirectMachine.

(* The direct reader starts with F in T and N in X. Unlike the paired
   reader, it never uses the A register or an extra reader token. *)
Notation DR := (runs direct_next).
Ltac stepD := eapply more; [decide_for direct_next|].

Lemma even_load p t c x z : 0<=p ->
  DR (St 10 p t c x 0 0 0 z 0) (St 12 0 (t+p) c x 0 0 0 z 0).
Proof.
  intros H; revert t. pattern p; apply natlike_ind; [intros|intros k L IH t|exact H].
  - stepD. matchU.
  - stepD. stepD. useU (IH (t+1)). matchU.
Qed.
Lemma odd_load p t c x y z r : 0<=p ->
  DR (St 11 p t c x y 0 0 z r) (St 13 0 (t+p) c x y 0 0 z r).
Proof.
  intros H; revert t. pattern p; apply natlike_ind; [intros|intros k L IH t|exact H].
  - stepD. matchU.
  - stepD. stepD. useU (IH (t+1)). matchU.
Qed.
Lemma even_digit q p t c x z : 0<=q -> 0<=t ->
  DR (St 12 p (2*q+t) c x 0 0 0 z 0) (St 12 (p+q) t (c+q) x 0 0 0 z 0).
Proof.
  intros H T; revert p c. pattern q; apply natlike_ind; [intros|intros k L IH p c|exact H].
  - matchU.
  - stepD. useU (IH (p+1) (c+1)). matchU.
Qed.
Lemma odd_digit q p t c x y z r : 0<=q -> 0<=t ->
  DR (St 13 p (2*q+t) c x y 0 0 z r) (St 13 (p+q) t (c+q) x y 0 0 z r).
Proof.
  intros H T; revert p c. pattern q; apply natlike_ind; [intros|intros k L IH p c|exact H].
  - matchU.
  - stepD. useU (IH (p+1) (c+1)). matchU.
Qed.

(* A numerator mark transfers X to B, then counts exactly B units while
   returning them to X. Only a carry visits 7; an ordinary load visits 9. *)
Lemma transfer x p c y b z r : 0<=x ->
  DR (St 13 p 0 c x y 0 b z r) (St 13 p 0 c 0 y 0 (b+x) z r).
Proof.
  intros H; revert b. pattern x; apply natlike_ind; [intros|intros k L IH b|exact H].
  - matchU.
  - stepD. useU (IH (b+1)). matchU.
Qed.
Lemma odd_reset r p c x y b z : 0<=r ->
  DR (St 7 p 1 c x y 0 b z r) (St 11 p 1 c x y 0 b (z+2*r) 0).
Proof.
  intros H; revert z. pattern r; apply natlike_ind; [intros|intros k L IH z|exact H].
  - stepD. stepD. matchU.
  - stepD. useU (IH (z+2)). matchU.
Qed.
Lemma add_units b p c x y d r : 0<=b -> 0<=r<d ->
  exists q v, 0<=v<d /\ d*q+v=d*y+r+b /\
    DR (St 11 p 1 c x y 0 b (2*(d-1-r)+1) r)
       (St 11 p 1 c (x+b) q 0 0 (2*(d-1-v)+1) v).
Proof.
  intros H; revert x y r. pattern b; apply natlike_ind;
    [intros x y r R|intros k L IH x y r R|exact H].
  - exists y,r. split; [lia|]. split; [lia|matchU].
  - destruct (Z_lt_ge_dec (r+1) d).
    + destruct (IH (x+1) y (r+1) ltac:(lia)) as (q&v&V&E&K).
      exists q,v. split; [lia|]. split; [lia|]. stepD. useU K. matchU.
    + destruct (IH (x+1) (y+1) 0 ltac:(lia)) as (q&v&V&E&K).
      exists q,v. split; [lia|]. split; [nia|]. stepD.
      useU (odd_reset r p c (x+1) (y+1) k 1). useU K. matchU.
Qed.

Definition directD u c n z := St 12 0 u c n 0 0 0 z 0.
Definition directN u c n d y r := St 13 0 u c n y 0 0 (2*(d-1-r)+1) r.

Lemma even_field k s : 0<=s -> 0<=k -> forall c n z, 0<z+2*k ->
  DR (directD (marks k s) c n z)
     (St 1 s 0 (c+marks k s-s) n 0 0 0 (z+2*k-1) 0).
Proof.
  intros S K. pattern k. apply natlike_ind; [intros|intros i L IH c n z D|exact K].
  - rewrite marks_zero. unfold directD. useU (even_digit s 0 1 c n z). stepD. matchU.
  - rewrite marks_more by lia. pose proof (marks_gt i s S L). set (u:=marks i s) in *.
    unfold directD in *. useU (even_digit u 0 0 c n z). stepD.
    useU (even_load (u-1) 1 (c+u) n (z+2)). useU (IH (c+u) n (z+2)). matchU.
Qed.
Lemma odd_enter s c n d : 0<=s ->
  DR (St 1 s 0 c n 0 0 0 (2*d-1) 0) (directN s c n d 0 0).
Proof.
  intros. unfold directN. do 5 stepD. useU (odd_load s 0 c n 0 (2*d-1) 0). matchU.
Qed.
Lemma odd_field k s n d : 0<=s -> 0<n -> 0<=k -> forall c y r,
  0<=r<d -> exists q v, 0<=v<d /\ d*q+v=d*y+r+n*k /\
  DR (directN (marks k s) c n d y r)
     (St 2 s 0 (c+marks k s-s) n q 0 0 (2*(d-1-v)) v).
Proof.
  intros S N K. pattern k. apply natlike_ind;
    [intros c y r R|intros i L IH c y r R|exact K].
  - exists y,r. split; [lia|]. split; [lia|]. rewrite marks_zero. unfold directN.
    useU (odd_digit s 0 1 c n y (2*(d-1-r)+1) r). stepD. matchU.
  - rewrite marks_more by lia. pose proof (marks_gt i s S L). set (u:=marks i s) in *.
    destruct (add_units n (u-1) (c+u) 0 y d r ltac:(lia) R) as (y'&r'&R'&E'&M).
    destruct (IH (c+u) y' r' R') as (q&v&V&E&J).
    exists q,v. split; [lia|]. split; [nia|]. unfold directN in *.
    useU (odd_digit u 0 0 c n y (2*(d-1-r)+1) r).
    useU (transfer n u (c+u) y 0 (2*(d-1-r)+1) r). stepD. useU M.
    useU (odd_load (u-1) 1 (c+u) n y' (2*(d-1-r')+1) r'). useU J. matchU.
Qed.
