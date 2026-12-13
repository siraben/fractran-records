From Fractran Require Export DirectPaths Scan.

Lemma erase_old x p c y z : 0<=x ->
  DR (St 2 p 0 c x y 0 0 z 0) (St 2 p 0 c 0 y 0 0 z 0).
Proof. intros H. loop H body 1 exit 0. Qed.
Lemma direct_rewind c p t y z : 0<=c ->
  DR (St 2 p t c 0 y 0 0 z 0) (St 4 p (t+c) 0 0 y 0 0 z 0).
Proof. intros H. loop H body 1 exit 1 add 1 to t. Qed.
Lemma commit_y y p t x z : 0<=y ->
  DR (St 4 p t 0 x y 0 0 z 0) (St 6 p t 0 (x+y) 0 0 0 z 0).
Proof. intros H. loop H body 1 exit 1 add 1 to x. Qed.
Lemma erase_new y p c x z r : 0<=y ->
  DR (St 6 p 0 c x y 0 0 z r) (St 6 p 0 c x 0 0 0 z r).
Proof. intros H. loop H body 1 exit 0. Qed.
Lemma even_reset r p c x z : 0<=r ->
  DR (St 6 p 0 c x 0 0 0 z r) (St 6 p 0 c x 0 0 0 (z+2*r) 0).
Proof. intros H. loop H body 1 exit 0 add 2 to z. Qed.
Lemma erase_divisor z p t c x : 0<=z ->
  DR (St 6 p t c x 0 0 0 (2*z) 0) (St 10 p t c x 0 0 0 0 0).
Proof. intros H. loop H body 1 exit 2. Qed.

Definition direct_checkpoint u c n := directD u c n 0.
Definition direct_entry := full direct_checkpoint.
Lemma direct_success f s n q z : 0<=s<=f -> 0<=n -> 0<=q -> 0<=z ->
  DR (St 2 s 0 (f-s) n q 0 0 (2*z) 0) (direct_entry f q).
Proof.
  intros. unfold direct_entry,full,direct_checkpoint,directD.
  useU (erase_old n s (f-s) q (2*z)). useU (direct_rewind (f-s) s 0 q (2*z)).
  useU (commit_y q s (f-s) 0 (2*z)). useU (erase_divisor z s (f-s) 0 q).
  useU (even_load s (f-s) 0 q 0). matchU.
Qed.
Lemma direct_failure f s n q d r : 0<=s -> 0<=q -> 0<r<d ->
  DR (St 2 s 0 (f-s) n q 0 0 (2*(d-1-r)) r) (directD s (f-s) n 0).
Proof.
  intros. unfold directD. tick.
  useU (erase_new q s (f-s) n (2*(d-1-r)) (r-1)).
  useU (even_reset (r-1) s (f-s) n (2*(d-1-r))).
  useU (erase_divisor (d-2) s 0 (f-s) n). useU (even_load s 0 (f-s) n 0). matchU.
Qed.

Lemma direct_trial : trial direct_next direct_checkpoint.
Proof.
  intros a d s f n v u S F N.
  pose proof (marks_gt (Z.pos a) _ S ltac:(lia)) as A. fold v in A.
  pose proof (marks_gt (Z.pos d) v ltac:(lia) ltac:(lia)) as D. fold u in D.
  pose proof (even_field (Z.pos d) v ltac:(lia) ltac:(lia) (f-u) n 0 ltac:(lia)) as K.
  fold u in K.
  destruct (odd_field (Z.pos a) s n (Z.pos d) S N ltac:(lia) (f-v) 0 0 ltac:(lia))
    as (q&r&R&E&L). fold v in L.
  exists q,r. finish_trial K (odd_enter v (f-v) n (Z.pos d)) L.
  - useU (direct_success f s n q (Z.pos d-1)). constructor.
  - useU (direct_failure f s n q (Z.pos d) r). constructor.
Qed.
Lemma exhausted c n : direct_next (direct_checkpoint 0 c n)=None.
Proof. reflexivity. Qed.
Definition direct_scan := scan direct_next direct_checkpoint exhausted direct_trial.
Definition direct_machine_correct := scan_correct direct_next direct_checkpoint exhausted direct_trial.
