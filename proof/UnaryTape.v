From Fractran Require Export Simulation.
Import ListNotations.

(* Appending one separator and k unary marks in binary: s | 1 | 0^k. *)
Definition marks k s := (2*s+1)*2^k.
Fixpoint tape (g:program) : Z :=
  match g with
  | [] => 0
  | (a,d)::tail => marks (Z.pos d) (marks (Z.pos a) (tape tail))
  end.
Lemma marks_zero s : marks 0 s = 2*s+1.
Proof. unfold marks; rewrite Z.pow_0_r; ring. Qed.
Lemma marks_more k s : 0<=k -> marks (Z.succ k) s = 2*marks k s.
Proof. intros. unfold marks; rewrite Z.pow_succ_r by lia. ring. Qed.
Lemma marks_gt k s : 0<=s -> 0<=k -> s<marks k s.
Proof.
  intros S K. pattern k. apply natlike_ind; [rewrite marks_zero;lia| |assumption].
  intros i L IH. rewrite marks_more by lia. lia.
Qed.
Lemma tape_pos g : 0<=tape g.
Proof.
  induction g as [|[a d] g IH]; cbn [tape]; [lia|].
  pose proof (marks_gt (Z.pos a) _ IH ltac:(lia)).
  pose proof (marks_gt (Z.pos d) (marks (Z.pos a) (tape g)) ltac:(lia) ltac:(lia)). lia.
Qed.

(* Symbolic execution, shared by the two independent mode layouts. *)
Ltac decide_for f :=
  cbv beta iota delta [f]; repeat rewrite Bool.andb_true_r;
  repeat lazymatch goal with
  | |- (if ?b then _ else _) = _ =>
    let H := fresh in
    first [assert (H:b=true) by (repeat rewrite Bool.andb_true_iff;
              repeat rewrite Z.leb_le; lia)
          |assert (H:b=false) by (repeat rewrite Bool.andb_false_iff;
              repeat rewrite Z.leb_gt; lia)]; rewrite H; clear H
  end; reflexivity.
Ltac matchU := apply runs_eq; f_equal; first [lia | nia].
Ltac useU K :=
  let H := fresh in pose proof K as H;
  repeat match type of H with
         | ?P -> _ => let L := fresh in assert (L:P) by (first [lia|nia]); specialize (H L); clear L
         end;
  lazymatch type of H with runs _ ?s ?dst =>
    eapply Simulation.concat with (t:=s); [matchU|]; eapply Simulation.concat; [exact H|clear H]
  end.
