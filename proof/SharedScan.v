From Fractran Require Export SharedPaths Scan.

Lemma old_input x p c y z : 0<=x ->
  SR (St 0 p 1 c x y 0 0 z 0) (St 0 p 1 c 0 y 0 0 z 0).
Proof. intros H. loop H body 1 exit 0. Qed.
Lemma shared_rewind c p t y z : 0<=c ->
  SR (St 0 p t c 0 y 0 0 z 0) (St 1 p (t+2*c) 0 0 y 0 0 z 0).
Proof. intros H. loop H body 1 exit 1 add 2 to t. Qed.
Lemma install y p t x z : 0<=y ->
  SR (St 1 p t 0 x y 0 0 z 0) (St 1 p t 0 (x+y) 0 0 0 z 0).
Proof. intros H. loop H body 1 exit 0 add 1 to x. Qed.
Lemma rejected y p c x z r : 0<=y ->
  SR (St 6 p 2 c x y 0 0 z r) (St 6 p 2 c x 0 0 0 z r).
Proof. intros H. loop H body 1 exit 0. Qed.
Lemma drain r p c x z : 0<=p -> 1<=c -> 0<=r ->
  SR (St 1 p 0 c x 0 0 0 z r) (St 1 p 0 c x 0 0 0 (z+r) 0).
Proof. intros P C H. loop H body 3 exit 0 add 1 to z. Qed.

Definition shared_checkpoint d u c n := sharedN u c n d 0 0.
Definition shared_entry := full shared_checkpoint.
Definition start14 d f n := St 0 0 1 f 0 n 0 0 (d-1) 0.
Lemma shared_success d f s n q : 0<=s<=f -> 0<=n -> 0<=q ->
  SR (St 0 (2*s) 1 (f-s) n q 0 0 (d-1) 0) (shared_entry d f q).
Proof.
  intros. unfold shared_entry,full,shared_checkpoint,sharedN.
  useU (old_input n (2*s) (f-s) q (d-1)). useU (shared_rewind (f-s) (2*s) 1 q (d-1)).
  useU (install q (2*s) (1+2*(f-s)) 0 (d-1)). do 3 tick.
  useU (load_n (2*s) (1+2*(f-s)) 0 q 0 (d-1) 0). matchU.
Qed.
Lemma shared_failure f s n q d r : 0<=s<f -> 0<=q -> 0<r<d ->
  SR (St 0 (2*s) 1 (f-s) n q 0 0 (d-1-r) r) (shared_checkpoint d s (f-s) n).
Proof.
  intros. unfold shared_checkpoint,sharedN. tick.
  useU (rejected q (2*s+1) (f-s-1) n (d-r) (r-1)). tick.
  useU (drain (r-1) (2*s+1) (f-s) n (d-r)). do 3 tick.
  useU (load_n (2*s+1) 0 (f-s) n 0 (d-1) 0). matchU.
Qed.
Lemma shared_trial : trial shared_next shared_checkpoint.
Proof.
  intros d k s f n u D K S F N. pose proof (marks_gt k s S ltac:(lia)) as G. fold u in G.
  destruct (field_n k s n d S N ltac:(lia) (f-u) 0 0 ltac:(lia) ltac:(lia))
    as (q&r&R&E&L). fold u in L.
  exists q,r. split; [lia|]. split; [lia|]. split; intro H.
  - eapply nonempty; [exact L|discriminate|]. rewrite H. useU (shared_success d f s n q). constructor.
  - eapply Simulation.concat; [exact L|]. useU (shared_failure f s n q d r). constructor.
Qed.
Lemma shared_empty d c n : 0<n -> finishes shared_next (shared_checkpoint d 0 c n).
Proof.
  intros. exists (St 5 0 1 c 0 0 0 (0+n) (d-1-0) 0). split; [apply to_buffer;lia|reflexivity].
Qed.
Lemma shared_machine_correct g n : 0<n ->
  (halts shared_next (start14 (divisor g) (tape (divisor g) g) n) <-> halts (guest g) n).
Proof.
  intros N. pose proof (tape_pos _ g (divisor_pos g)) as F.
  pose proof (shared_success (divisor g) (tape (divisor g) g) 0 0 n ltac:(lia) ltac:(lia) ltac:(lia)) as B.
  rewrite Z.sub_0_r in B. etransitivity; [exact (prefix_equiv _ _ _ B)|].
  exact (scan_correct shared_next shared_checkpoint shared_empty shared_trial g n N).
Qed.
