From Fractran Require Export DirectPaths.

Lemma erase_old x p c y z : 0<=x ->
  DR (St 2 p 0 c x y 0 0 z 0) (St 2 p 0 c 0 y 0 0 z 0).
Proof.
  intros H. pattern x; apply natlike_ind; [|intros k L IH|exact H].
  - matchU.
  - stepD. useU IH. matchU.
Qed.
Lemma direct_rewind c p t y z : 0<=c ->
  DR (St 2 p t c 0 y 0 0 z 0) (St 4 p (t+c) 0 0 y 0 0 z 0).
Proof.
  intros H; revert t. pattern c; apply natlike_ind; [intros|intros k L IH t|exact H].
  - stepD. matchU.
  - stepD. useU (IH (t+1)). matchU.
Qed.
Lemma commit_y y p t x z : 0<=y ->
  DR (St 4 p t 0 x y 0 0 z 0) (St 6 p t 0 (x+y) 0 0 0 z 0).
Proof.
  intros H; revert x. pattern y; apply natlike_ind; [intros|intros k L IH x|exact H].
  - stepD. matchU.
  - stepD. useU (IH (x+1)). matchU.
Qed.
Lemma erase_new y p c x z r : 0<=y ->
  DR (St 6 p 0 c x y 0 0 z r) (St 6 p 0 c x 0 0 0 z r).
Proof.
  intros H. pattern y; apply natlike_ind; [|intros k L IH|exact H].
  - matchU.
  - stepD. useU IH. matchU.
Qed.
Lemma even_reset r p c x z : 0<=r ->
  DR (St 6 p 0 c x 0 0 0 z r) (St 6 p 0 c x 0 0 0 (z+2*r) 0).
Proof.
  intros H; revert z. pattern r; apply natlike_ind; [intros|intros k L IH z|exact H].
  - matchU.
  - stepD. useU (IH (z+2)). matchU.
Qed.
Lemma erase_divisor z p t c x : 0<=z ->
  DR (St 6 p t c x 0 0 0 (2*z) 0) (St 10 p t c x 0 0 0 0 0).
Proof.
  intros H. pattern z; apply natlike_ind; [|intros k L IH|exact H].
  - stepD. stepD. matchU.
  - stepD. useU IH. matchU.
Qed.
Definition direct_entry f n := directD f 0 n 0.
Lemma direct_success f s n q z : 0<=s<=f -> 0<=n -> 0<=q -> 0<=z ->
  DR (St 2 s 0 (f-s) n q 0 0 (2*z) 0) (direct_entry f q).
Proof.
  intros. unfold direct_entry,directD. useU (erase_old n s (f-s) q (2*z)).
  useU (direct_rewind (f-s) s 0 q (2*z)). useU (commit_y q s (f-s) 0 (2*z)).
  useU (erase_divisor z s (f-s) 0 q). useU (even_load s (f-s) 0 q 0). matchU.
Qed.
Lemma direct_failure f s n q d r : 0<=s -> 0<=q -> 0<r<d ->
  DR (St 2 s 0 (f-s) n q 0 0 (2*(d-1-r)) r) (directD s (f-s) n 0).
Proof.
  intros. unfold directD. stepD.
  useU (erase_new q s (f-s) n (2*(d-1-r)) (r-1)).
  useU (even_reset (r-1) s (f-s) n (2*(d-1-r))).
  useU (erase_divisor (d-2) s 0 (f-s) n). useU (even_load s 0 (f-s) n 0). matchU.
Qed.

Theorem direct_scan g f n : 0<n -> tape g<=f ->
  matches direct_next (fun v => 0<v) (direct_entry f) (directD (tape g) (f-tape g) n 0) (guest g n).
Proof.
  intros N. induction g as [|[a d] g IH]; intros F.
  - cbn [guest matches tape]. unfold directD. eexists. split; [apply zero|decide_for direct_next].
  - cbn [tape guest] in *. pose proof (tape_pos g) as G.
    pose proof (marks_gt (Z.pos a) _ G ltac:(lia)) as A.
    pose proof (marks_gt (Z.pos d) (marks (Z.pos a) (tape g)) ltac:(lia) ltac:(lia)) as D.
    set (s:=tape g) in *. set (v:=marks (Z.pos a) s) in *. set (u:=marks (Z.pos d) v) in *.
    pose proof (even_field (Z.pos d) v ltac:(lia) ltac:(lia) (f-u) n 0 ltac:(lia)) as K.
    fold u in K.
    destruct (odd_field (Z.pos a) s n (Z.pos d) G N ltac:(lia) (f-v) 0 0 ltac:(lia))
      as (q&r&R&E&L). fold v in L.
    assert (M : n*Z.pos a mod Z.pos d = r).
    { symmetry. eapply Z.mod_unique with (q:=q); [left; lia|nia]. }
    assert (Q : n*Z.pos a / Z.pos d = q).
    { symmetry. eapply Z.div_unique with (r:=r); [left; lia|nia]. }
    rewrite M,Q. destruct (r =? 0) eqn:T.
    + apply Z.eqb_eq in T; subst r. split; [nia|]. eapply nonempty; [exact K|discriminate|].
      useU (odd_enter v (f-v) n (Z.pos d)). useU L.
      useU (direct_success f s n q (Z.pos d-1)). matchU.
    + apply Z.eqb_neq in T. eapply prepend_runs; [|apply IH; lia].
      useU K. useU (odd_enter v (f-v) n (Z.pos d)). useU L.
      useU (direct_failure f s n q (Z.pos d) r). matchU.
Qed.
Lemma direct_machine_correct g n : 0<n ->
  (halts direct_next (direct_entry (tape g) n) <-> halts (guest g) n).
Proof.
  intros N. apply (simulation (guest g) direct_next (fun v=>0<v) (direct_entry (tape g))); [|exact N].
  intros a A. pose proof (direct_scan g (tape g) a A ltac:(lia)) as K. rewrite Z.sub_diag in K. exact K.
Qed.
