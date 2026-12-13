From Fractran Require Export UnaryFields.

(* Unscaled F enters via C. Successful trials also pass through this loop. *)
Lemma reloadU c p t n z : 0<=c ->
  U (St 1 p t c 0 n 2 0 z 0) (St 3 p (t+2*c) 0 0 n 2 0 z 0).
Proof.
  intros H; revert t. pattern c; apply natlike_ind; [intros|intros k L IH t|exact H].
  - stepU. matchU.
  - stepU. useU (IH (t+2)). matchU.
Qed.
Lemma dropU b p c y z : 0<=b ->
  U (St 1 p 1 c 0 y 2 b z 0) (St 1 p 1 c 0 y 2 0 z 0).
Proof.
  intros H. pattern b; apply natlike_ind; [|intros k L IH|exact H].
  - matchU.
  - stepU. useU IH. matchU.
Qed.
Lemma eraseY y p c n z r : 0<=y ->
  U (St 14 p 2 c 0 y 1 n z r) (St 14 p 2 c 0 0 1 n z r).
Proof.
  intros H. pattern y; apply natlike_ind; [|intros k L IH|exact H].
  - matchU.
  - stepU. useU IH. matchU.
Qed.
Lemma leftover r p c n z : 0<=p -> 1<=c -> 0<=r -> 0<=z ->
  U (St 3 p 0 c 0 0 2 n z r) (St 3 p 0 c 0 0 2 n (z+2*r) 0).
Proof.
  intros P C H; revert z. pattern r; apply natlike_ind; [intros|intros k L IH z Z0|exact H].
  - matchU.
  - do 3 stepU. useU (IH (z+2)). matchU.
Qed.
Lemma clearU z p t c y b : 0<=z ->
  U (St 3 p t c 0 y 2 b (2*z) 0) (St 3 p t c 0 y 2 b 0 0).
Proof.
  intros H. pattern z; apply natlike_ind; [|intros k L IH|exact H].
  - matchU.
  - stepU. useU IH. matchU.
Qed.
Lemma recoverU b p t c y : 0<=b ->
  U (St 3 p t c 0 y 2 b 0 0) (St 9 p t c 0 (y+b) 2 0 0 0).
Proof.
  intros H; revert y. pattern b; apply natlike_ind; [intros|intros k L IH y|exact H].
  - do 3 stepU. matchU.
  - stepU. useU (IH (y+1)). matchU.
Qed.

Definition entryU f n := denom f 0 n 0.
Definition initU f n := St 1 0 1 f 0 n 2 0 0 0.
Lemma bootU f n : 0<=f -> U (initU f n) (entryU f n).
Proof.
  intros. unfold initU, entryU, denom. useU (reloadU f 0 1 n 0).
  do 4 stepU. matchU.
Qed.
Lemma acceptU f s n y z : 0<=s<=f -> 0<=n -> 0<=z ->
  U (St 1 (2*s) 1 (f-s) 0 y 2 n (2*z) 0) (entryU f y).
Proof.
  intros. unfold entryU, denom. useU (dropU n (2*s) (f-s) y (2*z)).
  useU (reloadU (f-s) (2*s) 1 y (2*z)). useU (clearU z (2*s) (1+2*(f-s)) 0 y 0).
  do 3 stepU. useU (loadD (2*s) (1+2*(f-s)) 0 y 0). matchU.
Qed.
Lemma rejectU f s n y d r : 0<=s<f -> 0<n -> 0<=y -> 0<r<d ->
  U (St 1 (2*s) 1 (f-s) 0 y 2 n (2*(d-1-r)) r) (denom s (f-s) n 0).
Proof.
  intros. unfold denom. stepU.
  useU (eraseY y (2*s+1) (f-s-1) n (2*(d-1-r)+3) (r-1)). stepU.
  useU (leftover (r-1) (2*s+1) (f-s) n (2*(d-r))).
  useU (clearU (d-1) (2*s+1) 0 (f-s) 0 n).
  useU (recoverU n (2*s+1) 0 (f-s) 0). useU (loadD (2*s+1) 0 (f-s) n 0). matchU.
Qed.

Theorem scanU g f n : 0<n -> tape g<=f ->
  matches unary_next (fun v => 0<v) (entryU f) (denom (tape g) (f-tape g) n 0) (guest g n).
Proof.
  intros N. induction g as [|[a d] g IH]; intros F.
  - cbn [guest matches tape]. unfold denom. exists (St 11 0 1 f 0 n 0 1 0 0).
    split; [stepU; matchU|udecide].
  - cbn [tape guest] in *. pose proof (tape_pos g) as G.
    pose proof (marks_gt (Z.pos a) _ G ltac:(lia)) as A.
    pose proof (marks_gt (Z.pos d) (marks (Z.pos a) (tape g)) ltac:(lia) ltac:(lia)) as D.
    set (s:=tape g) in *. set (v:=marks (Z.pos a) s) in *. set (u:=marks (Z.pos d) v) in *.
    pose proof (parseD (Z.pos d) v ltac:(lia) ltac:(lia) (f-u) n 0 ltac:(lia)) as K.
    fold u in K.
    destruct (parseN (Z.pos a) s n (Z.pos d) G N ltac:(lia) (f-v) 0 0 ltac:(lia) ltac:(lia))
      as (q&r&R&E&L). fold v in L.
    assert (M : n*Z.pos a mod Z.pos d = r).
    { symmetry. eapply Z.mod_unique with (q:=q); [left; lia|nia]. }
    assert (Q : n*Z.pos a / Z.pos d = q).
    { symmetry. eapply Z.div_unique with (r:=r); [left; lia|nia]. }
    rewrite M,Q. destruct (r =? 0) eqn:T.
    + apply Z.eqb_eq in T; subst r. split; [nia|]. eapply nonempty; [exact K|discriminate|].
      useU (switch_field v (f-v) n (Z.pos d)). useU L.
      useU (acceptU f s n q (Z.pos d-1)). matchU.
    + apply Z.eqb_neq in T. eapply prepend_runs; [|apply IH; lia].
      useU K. useU (switch_field v (f-v) n (Z.pos d)). useU L.
      useU (rejectU f s n q (Z.pos d) r). matchU.
Qed.
Lemma unary_machine_correct g n : 0<n ->
  (halts unary_next (initU (tape g) n) <-> halts (guest g) n).
Proof.
  intros N. rewrite (prefix_equiv _ _ _ (bootU _ n (tape_pos g))).
  apply (simulation (guest g) unary_next (fun v=>0<v) (entryU (tape g))); [|exact N].
  intros a A. pose proof (scanU g (tape g) a A ltac:(lia)) as K. rewrite Z.sub_diag in K. exact K.
Qed.
