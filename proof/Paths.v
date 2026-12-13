From Fractran Require Export Machine.

(* Finite paths of the deterministic restored-mode machine. *)
Inductive path : state -> state -> Prop :=
| stay : forall s, path s s
| hop : forall s u v, next s = Some u -> path u v -> path s v.
Lemma join s t u : path s t -> path t u -> path s u.
Proof. intros H K. induction H; eauto using path. Qed.
Lemma same s t : s=t -> path s t.
Proof. intros ->; constructor. Qed.

(* Evaluate the priority chain only until its first enabled row. *)
Ltac decide_row :=
  cbv beta iota delta [next]; repeat rewrite Bool.andb_true_r;
  repeat lazymatch goal with
  | |- (if ?b then _ else _) = _ =>
    let H := fresh in
    first [assert (H:b=true) by (repeat rewrite Bool.andb_true_iff;
              repeat rewrite Z.leb_le; lia)
          |assert (H:b=false) by (repeat rewrite Bool.andb_false_iff;
              repeat rewrite Z.leb_gt; lia)]; rewrite H; clear H
  end; reflexivity.
Ltac tick := eapply hop; [decide_row|].
Ltac agree := apply same; f_equal; first [lia | nia].
Ltac via K :=
  let H := fresh in pose proof K as H;
  repeat match type of H with
         | ?P -> _ => let L := fresh in assert (L:P) by (first [lia|nia]); specialize (H L); clear L
         end;
  lazymatch type of H with path ?s ?dst =>
    eapply join with (t:=s); [agree|]; eapply join; [exact H|clear H]
  end.

Lemma fill0 p t c x y a d r : 0<=p ->
  path (St 18 p t c x y a 0 d r) (St 22 0 (t+7*p+4) c x y a 0 d r).
Proof.
  intros Hp; revert t. pattern p; apply natlike_ind; [intros|intros k H IHp t|exact Hp].
  - tick. tick. agree.
  - tick. tick. tick. via (IHp (t+7)). agree.
Qed.

Lemma fill1 p t c x y a d r : 0<=p ->
  path (St 19 p t c x y a 0 d r) (St 23 0 (t+7*p+4) c x y a 0 d r).
Proof.
  intros Hp; revert t. pattern p; apply natlike_ind; [intros|intros k H IH t|exact Hp].
  - tick. tick. agree.
  - tick. tick. tick. via (IH (t+7)). agree.
Qed.

(* One zero bit doubles the weight; one set denominator bit also adds it. *)
Lemma double0 b p t c x y a d r : 0<=b ->
  path (St 18 p t c x y a b d r) (St 18 p t c x y (a+4*b) 0 d r).
Proof.
  intros H; revert a. pattern b; apply natlike_ind; [intros|intros k L IH a|exact H].
  - agree.
  - tick. via (IH (a+4)). agree.
Qed.
Lemma double1 b p t c x y a d r : 0<=b ->
  path (St 19 p t c x y a b d r) (St 19 p t c x y (a+4*b) 0 d r).
Proof.
  intros H; revert a. pattern b; apply natlike_ind; [intros|intros k L IH a|exact H].
  - agree.
  - tick. via (IH (a+4)). agree.
Qed.
Lemma addD b p c y a d : 0<=b ->
  path (St 14 p 3 c 0 y a b d 0) (St 14 p 3 c 0 y (a+4*b) 0 (d+2*b) 0).
Proof.
  intros H; revert a d. pattern b; apply natlike_ind; [intros|intros k L IH a d|exact H].
  - agree.
  - tick. via (IH (a+4) (d+2)). agree.
Qed.

(* A carry borrows a separator once per remainder unit. *)
Lemma carry r p c x y a b d : 0<=p -> 0<=r -> 2<=c -> 1<=a -> 0<=d ->
  path (St 13 p 2 c x y a b d r) (St 15 p 4 c x y a b (d+2*r) 0).
Proof.
  intros P H C A; revert d. pattern r; apply natlike_ind; [intros|intros k L IH d D|exact H].
  - tick. agree.
  - tick. tick. tick. via (IH (d+2)). agree.
Qed.

(* Increment the product b times, maintaining quotient and remainder. *)
Lemma addN b p c x y a d r : 0<=p -> 0<=b -> 2<=c -> 1<=a -> 0<=r<d ->
  exists q s, 0<=s<d /\ d*q+s=d*y+r+b /\
    path (St 15 p 4 c x y a b (2*(d-1-r)+1) r)
         (St 15 p 4 c x q (a+4*b) 0 (2*(d-1-s)+1) s).
Proof.
  intros P H C. revert y a r. pattern b; apply natlike_ind;
    [intros y a r A R|intros k L IH y a r A R|exact H].
  - exists y,r. split; [lia|]. split; [lia|agree].
  - destruct (Z_lt_ge_dec (r+1) d).
    + destruct (IH y (a+4) (r+1) ltac:(lia) ltac:(lia)) as (q&s&U&E&K).
      exists q,s. split; [lia|]. split; [lia|]. tick. via K. agree.
    + destruct (IH (y+1) (a+4) 0 ltac:(lia) ltac:(lia)) as (q&s&U&E&K).
      exists q,s. split; [lia|]. split; [nia|]. tick.
      via (carry r p c x (y+1) (a+4) k 1). via K. agree.
Qed.

(* Preprocessing at each reader: move the weight, then extract a trit. *)
Lemma weight0 w u c y b d : 0<=w ->
  path (St 22 0 u c 0 y (2*w) b d 0) (St 22 0 u c 0 y 0 (b+w) d 0).
Proof.
  intros H; revert b. pattern w; apply natlike_ind; [intros|intros k L IH b|exact H].
  - agree.
  - tick. via (IH (b+1)). agree.
Qed.
Lemma weight1 w u c x y b d r : 0<=w ->
  path (St 23 0 u c x y (2*w+1) b d r) (St 23 0 u c x y 1 (b+w) d r).
Proof.
  intros H; revert b. pattern w; apply natlike_ind; [intros|intros k L IH b|exact H].
  - agree.
  - tick. via (IH (b+1)). agree.
Qed.
Lemma trit0 q p t c y b d : 0<=q -> 0<=t ->
  path (St 22 p (84*q+t) c 0 y 0 b d 0) (St 22 (p+4*q) t (c+2*q) 0 y 0 b d 0).
Proof.
  intros H T; revert p c. pattern q; apply natlike_ind; [intros|intros k L IH p c|exact H].
  - agree.
  - tick. via (IH (p+4) (c+2)). agree.
Qed.
Lemma trit1 q p t c x y b d r : 0<=q -> 0<=t ->
  path (St 23 p (84*q+t) c x y 1 b d r) (St 23 (p+4*q) t (c+2*q) x y 1 b d r).
Proof.
  intros H T; revert p c. pattern q; apply natlike_ind; [intros|intros k L IH p c|exact H].
  - agree.
  - tick. via (IH (p+4) (c+2)). agree.
Qed.
