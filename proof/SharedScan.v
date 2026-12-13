From Fractran Require Export SharedPaths Scan.

Lemma old_input x p c y z : 0<=x ->
  SR (St 1 p 1 c x y 0 0 z 0) (St 1 p 1 c 0 y 0 0 z 0).
Proof. intros H. loop H body 1 exit 0. Qed.
Lemma shared_rewind c p t y z : 0<=c ->
  SR (St 1 p t c 0 y 0 0 z 0) (St 3 p (t+2*c) 0 0 y 0 0 z 0).
Proof. intros H. loop H body 1 exit 1 add 2 to t. Qed.
Lemma install y p t x z : 0<=y ->
  SR (St 3 p t 0 x y 0 0 z 0) (St 3 p t 0 (x+y) 0 0 0 z 0).
Proof. intros H. loop H body 1 exit 0 add 1 to x. Qed.
Lemma rejected y p c x z r : 0<=y ->
  SR (St 12 p 2 c x y 0 0 z r) (St 12 p 2 c x 0 0 0 z r).
Proof. intros H. loop H body 1 exit 0. Qed.
(* 3 -> 14 -> 12 -> 3. The first rejection has already emptied Y. *)
Lemma drain r p c x z : 0<=p -> 1<=c -> 0<=r -> 0<=z ->
  SR (St 3 p 0 c x 0 0 0 z r) (St 3 p 0 c x 0 0 0 (z+2*r) 0).
Proof. intros P C H. loop H body 3 exit 0 add 2 to z. Qed.
Lemma clear_divisor z p t c x : 0<=z ->
  SR (St 3 p t c x 0 0 0 (2*z) 0) (St 7 p t c x 0 0 0 0 0).
Proof. intros H. loop H body 1 exit 2. Qed.

Definition shared_checkpoint u c n := sharedD u c n 0.
Definition shared_entry := full shared_checkpoint.
Definition start16 f n := St 1 0 1 f 0 n 0 0 0 0.
Lemma shared_boot f n : 0<=f -> 0<n -> SR (start16 f n) (shared_entry f n).
Proof.
  intros. unfold start16,shared_entry,full,shared_checkpoint,sharedD.
  useU (shared_rewind f 0 1 n 0). useU (install n 0 (1+2*f) 0 0). do 3 tick. matchU.
Qed.
Lemma shared_success f s n q z : 0<=s<=f -> 0<=n -> 0<=q -> 0<=z ->
  SR (St 1 (2*s) 1 (f-s) n q 0 0 (2*z) 0) (shared_entry f q).
Proof.
  intros. unfold shared_entry,full,shared_checkpoint,sharedD.
  useU (old_input n (2*s) (f-s) q (2*z)). useU (shared_rewind (f-s) (2*s) 1 q (2*z)).
  useU (install q (2*s) (1+2*(f-s)) 0 (2*z)). useU (clear_divisor z (2*s) (1+2*(f-s)) 0 q).
  useU (load_d (2*s) (1+2*(f-s)) 0 q 0). matchU.
Qed.
Lemma shared_failure f s n q d r : 0<=s<f -> 0<=q -> 0<r<d ->
  SR (St 1 (2*s) 1 (f-s) n q 0 0 (2*(d-1-r)) r) (sharedD s (f-s) n 0).
Proof.
  intros. unfold sharedD. tick.
  useU (rejected q (2*s+1) (f-s-1) n (2*(d-1-r)+3) (r-1)). tick.
  useU (drain (r-1) (2*s+1) (f-s) n (2*(d-r))).
  useU (clear_divisor (d-1) (2*s+1) 0 (f-s) n). useU (load_d (2*s+1) 0 (f-s) n 0). matchU.
Qed.

Lemma shared_trial : trial shared_next shared_checkpoint.
Proof.
  intros a d s f n v u S F N.
  pose proof (marks_gt (Z.pos a) _ S ltac:(lia)) as A. fold v in A.
  pose proof (marks_gt (Z.pos d) v ltac:(lia) ltac:(lia)) as D. fold u in D.
  pose proof (field_d (Z.pos d) v ltac:(lia) ltac:(lia) (f-u) n 0 ltac:(lia)) as K.
  fold u in K.
  destruct (field_n (Z.pos a) s n (Z.pos d) S N ltac:(lia) (f-v) 0 0 ltac:(lia) ltac:(lia))
    as (q&r&R&E&L). fold v in L.
  exists q,r. finish_trial K (enter_n v (f-v) n (Z.pos d)) L.
  - useU (shared_success f s n q (Z.pos d-1)). constructor.
  - useU (shared_failure f s n q (Z.pos d) r). constructor.
Qed.
Lemma shared_empty c n : shared_next (shared_checkpoint 0 c n)=None.
Proof. reflexivity. Qed.
Definition shared_scan := scan shared_next shared_checkpoint shared_empty shared_trial.
Lemma shared_machine_correct g n : 0<n ->
  (halts shared_next (start16 (tape g) n) <-> halts (guest g) n).
Proof.
  intros N. rewrite (prefix_equiv _ _ _ (shared_boot _ _ (tape_pos g) N)).
  exact (scan_correct shared_next shared_checkpoint shared_empty shared_trial g n N).
Qed.
