From Fractran Require Export SharedPaths.

Lemma old_input x p c y z : 0<=x ->
  SR (St 1 p 1 c x y 0 0 z 0) (St 1 p 1 c 0 y 0 0 z 0).
Proof.
  intros H. pattern x; apply natlike_ind; [|intros k L IH|exact H].
  - matchU.
  - stepS. useU IH. matchU.
Qed.
Lemma shared_rewind c p t y z : 0<=c ->
  SR (St 1 p t c 0 y 0 0 z 0) (St 3 p (t+2*c) 0 0 y 0 0 z 0).
Proof.
  intros H; revert t. pattern c; apply natlike_ind; [intros|intros k L IH t|exact H].
  - stepS. matchU.
  - stepS. useU (IH (t+2)). matchU.
Qed.
Lemma install y p t x z : 0<=y ->
  SR (St 3 p t 0 x y 0 0 z 0) (St 3 p t 0 (x+y) 0 0 0 z 0).
Proof.
  intros H; revert x. pattern y; apply natlike_ind; [intros|intros k L IH x|exact H].
  - matchU.
  - stepS. useU (IH (x+1)). matchU.
Qed.
Lemma rejected y p c x z r : 0<=y ->
  SR (St 12 p 2 c x y 0 0 z r) (St 12 p 2 c x 0 0 0 z r).
Proof.
  intros H. pattern y; apply natlike_ind; [|intros k L IH|exact H].
  - matchU.
  - stepS. useU IH. matchU.
Qed.
(* Mode 3 uses 3 -> 14 -> 12 -> 3. Unlike a carry, this visits 12,
   where Y is erased. The first rejection has already emptied it. *)
Lemma drain r p c x z : 0<=p -> 1<=c -> 0<=r -> 0<=z ->
  SR (St 3 p 0 c x 0 0 0 z r) (St 3 p 0 c x 0 0 0 (z+2*r) 0).
Proof.
  intros P C H; revert z. pattern r; apply natlike_ind; [intros|intros k L IH z Z0|exact H].
  - matchU.
  - do 3 stepS. useU (IH (z+2)). matchU.
Qed.
Lemma clear z p t c x : 0<=z ->
  SR (St 3 p t c x 0 0 0 (2*z) 0) (St 7 p t c x 0 0 0 0 0).
Proof.
  intros H. pattern z; apply natlike_ind; [|intros k L IH|exact H].
  - stepS. stepS. matchU.
  - stepS. useU IH. matchU.
Qed.
Definition shared_entry f n := sharedD f 0 n 0.
Definition start16 f n := St 1 0 1 f 0 n 0 0 0 0.
Lemma shared_boot f n : 0<=f -> 0<n -> SR (start16 f n) (shared_entry f n).
Proof.
  intros. unfold start16,shared_entry,sharedD. useU (shared_rewind f 0 1 n 0).
  useU (install n 0 (1+2*f) 0 0). do 3 stepS. matchU.
Qed.
Lemma shared_success f s n q z : 0<=s<=f -> 0<=n -> 0<=q -> 0<=z ->
  SR (St 1 (2*s) 1 (f-s) n q 0 0 (2*z) 0) (shared_entry f q).
Proof.
  intros. unfold shared_entry,sharedD. useU (old_input n (2*s) (f-s) q (2*z)).
  useU (shared_rewind (f-s) (2*s) 1 q (2*z)). useU (install q (2*s) (1+2*(f-s)) 0 (2*z)).
  useU (clear z (2*s) (1+2*(f-s)) 0 q). useU (load_d (2*s) (1+2*(f-s)) 0 q 0). matchU.
Qed.
Lemma shared_failure f s n q d r : 0<=s<f -> 0<=q -> 0<r<d ->
  SR (St 1 (2*s) 1 (f-s) n q 0 0 (2*(d-1-r)) r) (sharedD s (f-s) n 0).
Proof.
  intros. unfold sharedD. stepS.
  useU (rejected q (2*s+1) (f-s-1) n (2*(d-1-r)+3) (r-1)). stepS.
  useU (drain (r-1) (2*s+1) (f-s) n (2*(d-r))).
  useU (clear (d-1) (2*s+1) 0 (f-s) n). useU (load_d (2*s+1) 0 (f-s) n 0). matchU.
Qed.

Theorem shared_scan g f n : 0<n -> tape g<=f ->
  matches shared_next (fun v => 0<v) (shared_entry f) (sharedD (tape g) (f-tape g) n 0) (guest g n).
Proof.
  intros N. induction g as [|[a d] g IH]; intros F.
  - cbn [guest matches tape]. unfold sharedD. eexists. split; [apply zero|decide_for shared_next].
  - cbn [tape guest] in *. pose proof (tape_pos g) as G.
    pose proof (marks_gt (Z.pos a) _ G ltac:(lia)) as A.
    pose proof (marks_gt (Z.pos d) (marks (Z.pos a) (tape g)) ltac:(lia) ltac:(lia)) as D.
    set (s:=tape g) in *. set (v:=marks (Z.pos a) s) in *. set (u:=marks (Z.pos d) v) in *.
    pose proof (field_d (Z.pos d) v ltac:(lia) ltac:(lia) (f-u) n 0 ltac:(lia)) as K.
    fold u in K.
    destruct (field_n (Z.pos a) s n (Z.pos d) G N ltac:(lia) (f-v) 0 0 ltac:(lia) ltac:(lia))
      as (q&r&R&E&L). fold v in L.
    assert (M : n*Z.pos a mod Z.pos d = r).
    { symmetry. eapply Z.mod_unique with (q:=q); [left; lia|nia]. }
    assert (Q : n*Z.pos a / Z.pos d = q).
    { symmetry. eapply Z.div_unique with (r:=r); [left; lia|nia]. }
    rewrite M,Q. destruct (r =? 0) eqn:T.
    + apply Z.eqb_eq in T; subst r. split; [nia|]. eapply nonempty; [exact K|discriminate|].
      useU (enter_n v (f-v) n (Z.pos d)). useU L.
      useU (shared_success f s n q (Z.pos d-1)). matchU.
    + apply Z.eqb_neq in T. eapply prepend_runs; [|apply IH; lia].
      useU K. useU (enter_n v (f-v) n (Z.pos d)). useU L.
      useU (shared_failure f s n q (Z.pos d) r). matchU.
Qed.
Lemma shared_machine_correct g n : 0<n ->
  (halts shared_next (start16 (tape g) n) <-> halts (guest g) n).
Proof.
  intros N. rewrite (prefix_equiv _ _ _ (shared_boot _ _ (tape_pos g) N)).
  apply (simulation (guest g) shared_next (fun v=>0<v) (shared_entry (tape g))); [|exact N].
  intros a A. pose proof (shared_scan g (tape g) a A ltac:(lia)) as K. rewrite Z.sub_diag in K. exact K.
Qed.
