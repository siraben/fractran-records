From Fractran Require Export Loops.

(* A reader-specific proof needs only the exhausted state and one trial.
   At a checkpoint, u is the remaining tape and f-u its counterweight. *)
Section Scan.
Variable step : state -> option state.
Variable checkpoint : Z -> Z -> Z -> state.
Definition full f := fun n => checkpoint f 0 n.
Definition trial := forall (a d:positive) s f n,
  let v := marks (Z.pos a) s in let u := marks (Z.pos d) v in
  0<=s -> u<=f -> 0<n ->
  exists q r, 0<=r<Z.pos d /\ Z.pos d*q+r=n*Z.pos a /\
    (r=0 -> advances step (checkpoint u (f-u) n) (full f q)) /\
    (r<>0 -> runs step (checkpoint u (f-u) n) (checkpoint s (f-s) n)).
Hypothesis empty : forall c n, step (checkpoint 0 c n)=None.
Hypothesis attempt : trial.

Theorem scan g f n : 0<n -> tape g<=f ->
  matches step (fun v=>0<v) (full f) (checkpoint (tape g) (f-tape g) n) (guest g n).
Proof.
  intros N. induction g as [|[a d] g IH]; intros F.
  - cbn [guest matches tape]. eexists. split; [apply zero|apply empty].
  - destruct (attempt a d (tape g) f n (tape_pos g) F N) as (q&r&R&E&yes&no).
    assert (M : n*Z.pos a mod Z.pos d = r).
    { symmetry. eapply Z.mod_unique with (q:=q); [left; lia|nia]. }
    assert (Q : n*Z.pos a / Z.pos d = q).
    { symmetry. eapply Z.div_unique with (r:=r); [left; lia|nia]. }
    cbn [guest]. rewrite M,Q. destruct (r =? 0) eqn:T.
    + apply Z.eqb_eq in T. split; [nia|now apply yes].
    + apply Z.eqb_neq in T. eapply prepend_runs; [apply no;exact T|].
      cbn [tape] in F. pose proof (tape_pos g) as G.
      pose proof (marks_gt (Z.pos a) _ G ltac:(lia)).
      pose proof (marks_gt (Z.pos d) (marks (Z.pos a) (tape g)) ltac:(lia) ltac:(lia)).
      apply IH. lia.
Qed.
Theorem scan_correct g n : 0<n ->
  (halts step (full (tape g) n) <-> halts (guest g) n).
Proof.
  intros N. apply (simulation (guest g) step (fun v=>0<v) (full (tape g))); [|exact N].
  intros a A. pose proof (scan g (tape g) a A ltac:(lia)) as K.
  rewrite Z.sub_diag in K. exact K.
Qed.
End Scan.

(* Package the common prefix once: denominator, handoff, numerator.
   The two remaining goals start exactly at the accept/reject decision. *)
Lemma decide_trial (step:state -> option state) src mid dst yes no d n a q r :
  0<=r<d -> d*q+r=d*0+0+n*a -> runs step src mid -> src<>mid -> runs step mid dst ->
  (r=0 -> runs step dst yes) -> (r<>0 -> runs step dst no) ->
  0<=r<d /\ d*q+r=n*a /\ (r=0 -> advances step src yes) /\ (r<>0 -> runs step src no).
Proof.
  intros R E K diff L Y N. split; [lia|]. split; [lia|]. split; intro H.
  - eapply nonempty; [exact K|exact diff|]. eapply Simulation.concat; eauto.
  - eapply Simulation.concat; [exact K|]. eapply Simulation.concat; eauto.
Qed.

Ltac finish_trial K handoff L :=
  lazymatch type of L with runs _ _ ?decision =>
    eapply decide_trial with (dst:=decision);
    [ eassumption | eassumption | exact K | discriminate
    | useU handoff; useU L; matchU
    | let H := fresh in intro H; rewrite H
    | intros ]
  end.
