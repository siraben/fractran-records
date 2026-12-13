From Fractran Require Export UnaryTape UnaryMachine.

(* X is the unused exponent of 17, kept zero to share the vector semantics. *)
Notation U := (runs unary_next).
Ltac udecide := decide_for unary_next.
Ltac stepU := eapply more; [udecide|].

(* Processing a mark returns two A per B. At B=0, load the rest of P. *)
Lemma loadD p t c y d : 0<=p ->
  U (St 9 p t c 0 y 2 0 d 0) (St 11 0 (t+p) c 0 y 2 0 d 0).
Proof.
  intros H; revert t. pattern p; apply natlike_ind; [intros|intros k L IH t|exact H].
  - stepU. matchU.
  - stepU. stepU. useU (IH (t+1)). matchU.
Qed.
Lemma loadN p t c y a d r : 0<=p ->
  U (St 10 p t c 0 y a 0 d r) (St 12 0 (t+p) c 0 y a 0 d r).
Proof.
  intros H; revert t. pattern p; apply natlike_ind; [intros|intros k L IH t|exact H].
  - stepU. matchU.
  - stepU. stepU. useU (IH (t+1)). matchU.
Qed.

(* In mode 17 T=3 would pay for a separator, but the interval ends at
   mode 15. Thus the load really fires first and the extra P is consumed. *)
Lemma resetU r p c y a b d : 0<=p -> 1<=c -> 1<=a -> 0<=r -> 0<=d ->
  U (St 4 p 2 c 0 y a b d r) (St 10 p 2 c 0 y a b (d+2*r) 0).
Proof.
  intros P C A H; revert d. pattern r; apply natlike_ind; [intros|intros k L IH d D|exact H].
  - do 3 stepU. matchU.
  - do 3 stepU. useU (IH (d+2)). matchU.
Qed.
Lemma units b p c y a d r : 0<=p -> 1<=c -> 0<=b -> 1<=a -> 0<=r<d ->
  exists q v, 0<=v<d /\ d*q+v=d*y+r+b /\
    U (St 10 p 2 c 0 y a b (2*(d-1-r)+1) r)
      (St 10 p 2 c 0 q (a+2*b) 0 (2*(d-1-v)+1) v).
Proof.
  intros P C H; revert y a r. pattern b; apply natlike_ind;
    [intros y a r A R|intros k L IH y a r A R|exact H].
  - exists y,r. split; [lia|]. split; [lia|matchU].
  - destruct (Z_lt_ge_dec (r+1) d).
    + destruct (IH y (a+2) (r+1) ltac:(lia) ltac:(lia)) as (q&v&V&E&K).
      exists q,v. split; [lia|]. split; [lia|]. stepU. useU K. matchU.
    + destruct (IH (y+1) (a+2) 0 ltac:(lia) ltac:(lia)) as (q&v&V&E&K).
      exists q,v. split; [lia|]. split; [nia|]. stepU.
      useU (resetU r p c (y+1) (a+2) k 1). useU K. matchU.
Qed.

Lemma weightU w t c y b d r : 0<=w ->
  U (St 12 0 t c 0 y (2*w+1) b d r) (St 12 0 t c 0 y 1 (b+w) d r).
Proof.
  intros H; revert b. pattern w; apply natlike_ind; [intros|intros k L IH b|exact H].
  - matchU.
  - stepU. useU (IH (b+1)). matchU.
Qed.
Lemma splitD q p t c y d : 0<=q -> 0<=t ->
  U (St 11 p (4*q+t) c 0 y 0 1 d 0) (St 11 (p+2*q) t (c+q) 0 y 0 1 d 0).
Proof.
  intros H T; revert p c. pattern q; apply natlike_ind; [intros|intros k L IH p c|exact H].
  - matchU.
  - stepU. useU (IH (p+2) (c+1)). matchU.
Qed.
Lemma splitN q p t c y b d r : 0<=q -> 0<=t ->
  U (St 12 p (4*q+t) c 0 y 1 b d r) (St 12 (p+2*q) t (c+q) 0 y 1 b d r).
Proof.
  intros H T; revert p c. pattern q; apply natlike_ind; [intros|intros k L IH p c|exact H].
  - matchU.
  - stepU. useU (IH (p+2) (c+1)). matchU.
Qed.
