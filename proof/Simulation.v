From Fractran Require Export Semantics.

(* A simulation with finite internal work and no zero-step stuttering.
   The source invariant need only hold on the image of a real execution. *)
Section Paths.
Context {B:Type} (f:B -> option B).
Inductive runs : B -> B -> Prop :=
| zero s : runs s s
| more s t u : f s = Some t -> runs t u -> runs s u.
Lemma concat s t u : runs s t -> runs t u -> runs s u.
Proof. intros H K. induction H; eauto using runs. Qed.
Lemma runs_eq s t : s=t -> runs s t.
Proof. intros ->; constructor. Qed.
Definition advances s t := exists u, f s=Some u /\ runs u t.
Definition finishes s := exists h, runs s h /\ f h=None.
Lemma nonempty s t u : runs s t -> s<>t -> runs t u -> advances s u.
Proof.
  intros H K L. inversion H; subst; [contradiction|].
  eexists; split; [eassumption|]. eapply concat; eassumption.
Qed.
Lemma discard_prefix s t : runs s t -> forall k, stops f k s ->
  exists j, (j<=k)%nat /\ stops f j t.
Proof.
  induction 1; intros k K.
  - exists k; auto.
  - inversion K; subst; [congruence|].
    match goal with H1:f _ = Some ?x,H2:f _ = Some ?y |- _ =>
      assert (x=y) by congruence; subst end.
    destruct (IHruns _ ltac:(eassumption)) as (j&J&L). exists j. split; [lia|exact L].
Qed.
Lemma prefix_equiv s t : runs s t -> (halts f s <-> halts f t).
Proof.
  intros H. split.
  - intros (k&K). destruct (discard_prefix _ _ H k K) as (j&_&L). now exists j.
  - induction H; [auto|]. intros K. destruct (IHruns K) as [k L].
    exists (S k). econstructor; eauto.
Qed.
Lemma discard_positive s t k : advances s t -> stops f k s ->
  exists j, (j<k)%nat /\ stops f j t.
Proof.
  intros (u&E&K) H. inversion H; subst; [congruence|].
  match goal with H1:f _ = Some ?x,H2:f _ = Some ?y |- _ =>
    assert (x=y) by congruence; subst end.
  destruct (discard_prefix _ _ K _ ltac:(eassumption)) as (j&J&L).
  exists j. split; [lia|exact L].
Qed.
End Paths.

Section Simulation.
Context {A B:Type} (source:A -> option A) (target:B -> option B)
        (inv:A -> Prop) (embed:A -> B).
Definition matches (s:B) (answer:option A) :=
  match answer with
  | None => finishes target s
  | Some t => inv t /\ advances target s (embed t)
  end.
Lemma prepend_runs s t o : runs target s t -> matches t o -> matches s o.
Proof.
  intros K. destruct o as [a|]; cbn [matches].
  - intros [I (v&H&L)]. split; [assumption|]. inversion K; subst.
    + exists v; auto.
    + eexists; split; [eassumption|]. eapply concat; [eassumption|].
      eapply more; eassumption.
  - intros (h&P&N). exists h. split; [eapply concat; eassumption|assumption].
Qed.
Hypothesis sim : forall a, inv a -> matches (embed a) (source a).
Lemma lift_finite a : halts source a -> inv a -> halts target (embed a).
Proof.
  intros (k&K). induction K; intros I; pose proof (sim _ I) as M; rewrite H in M.
  - destruct M as (h&P&L). apply (prefix_equiv _ _ _ P). exists 0%nat. now constructor.
  - destruct M as [T [v [L P]]].
    apply (prefix_equiv _ _ _ (more _ _ _ _ L P)). auto.
Qed.
Lemma reflect_finite k : forall a, inv a -> stops target k (embed a) -> halts source a.
Proof.
  induction k as [k IH] using lt_wf_ind. intros a I K.
  pose proof (sim a I) as M. destruct (source a) as [b|] eqn:E.
  - destruct M as [Q P]. destruct (discard_positive _ _ _ _ P K) as (j&J&L).
    destruct (IH j J b Q L) as [i V]. exists (S i). econstructor; eauto.
  - exists 0%nat. now constructor.
Qed.
Theorem simulation a : inv a -> (halts target (embed a) <-> halts source a).
Proof.
  intros I. split; [intros (k&K); exact (reflect_finite k a I K)|]. auto using lift_finite.
Qed.
End Simulation.
