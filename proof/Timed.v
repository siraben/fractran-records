From Fractran Require Export Simulation.
Local Open Scope nat_scope.

(* The cost counts successful applications of the original step function,
   not dispatch tests, simulator iterations, or the failed test at halt. *)
Section Timed.
Context {A : Type} (f : A -> option A).
Inductive elapsed : nat -> A -> A -> Prop :=
| instant x : elapsed 0 x x
| next k x y z : f x = Some y -> elapsed k y z -> elapsed (S k) x z.

Lemma append_time a b x y z : elapsed a x y -> elapsed b y z -> elapsed (a+b) x z.
Proof. intros P Q. induction P; eauto using elapsed. Qed.
Lemma timed_join k a b x y z : elapsed a x y -> elapsed b y z -> a+b=k -> elapsed k x z.
Proof. intros P Q <-. eapply append_time; eassumption. Qed.
Lemma retime k a x y : elapsed a x y -> a=k -> elapsed k x y.
Proof. now intros P <-. Qed.
Lemma erase_time k x y : elapsed k x y -> runs f x y.
Proof. induction 1; eauto using runs. Qed.
Lemma stop_time k x y : elapsed k x y -> f y=None -> stops f k x.
Proof. induction 1; eauto using stops. Qed.
End Timed.

(* A decision in a restored-mode machine includes the following restoration
   rows. Z indices let loop invariants use the same arithmetic as registers. *)
Local Open Scope Z_scope.
Section Weighted.
Context {A:Type} (f:A->option A) (price:A->Z).
Inductive paid : A -> A -> Z -> Prop :=
| free s : paid s s 0
| pay s t u c k : f s=Some t -> price s=c -> paid t u k -> paid s u (c+k).
Lemma paid_join s t u a b : paid s t a -> paid t u b -> paid s u (a+b).
Proof.
  intros H K. induction H; [now rewrite Z.add_0_l|].
  rewrite <- Z.add_assoc. eapply pay; eauto.
Qed.
Lemma reprice s t a b : paid s t a -> a=b -> paid s t b.
Proof. now intros H <-. Qed.
Lemma forget_price s t a : paid s t a -> runs f s t.
Proof. induction 1; eauto using runs. Qed.
End Weighted.
