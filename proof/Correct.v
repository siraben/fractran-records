From Fractran Require Export Restart.
Import ListNotations.

(* Ordinary guest FRACTRAN: ordered positive fractions, possibly unreduced. *)
Definition program := list (positive * positive).
Fixpoint encode (g:program) : Z :=
  match g with
  | [] => 0
  | (a,d)::tail => put d (put a (encode tail))
  end.
Fixpoint guest (g:program) (n:Z) : option Z :=
  match g with
  | [] => None
  | (a,d)::tail =>
    let z := n*Z.pos a in
    if z mod Z.pos d =? 0 then Some (z / Z.pos d) else guest tail n
  end.

Lemma nonnegative g : 0<=encode g.
Proof.
  induction g as [|[a d] g IH]; cbn [encode]; [lia|].
  pose proof (bounds _ _ _ (put_ok a _ ) IH).
  pose proof (bounds _ _ _ (put_ok d (put a (encode g))) ltac:(lia)). lia.
Qed.

Definition scan f g n := den (encode g) (f-encode g) n 1 0.
Definition entry f n := den f 0 n 1 0.
Definition positive_path s t := exists u, next s = Some u /\ path u t.
Lemma progress s u v : path s u -> s<>u -> path u v -> positive_path s v.
Proof.
  intros H N K. inversion H; subst; [contradiction|].
  eexists; split; [eassumption|]. eapply join; eassumption.
Qed.
Lemma prefix s t : positive_path s t -> path s t.
Proof. intros (u&H&K); eapply hop; eassumption. Qed.

Definition result f s (o:option Z) : Prop :=
  match o with
  | None => exists h, path s h /\ next h=None
  | Some q => 0<q /\ positive_path s (entry f q)
  end.
Lemma prepend f s u o : path s u -> result f u o -> result f s o.
Proof.
  intros K. destruct o as [q|]; cbn [result].
  - intros [Q L]. split; [assumption|]. inversion K; subst; [exact L|].
    eexists; split; [eassumption|]. eapply join; [eassumption|now apply prefix].
  - intros (h&P&N). exists h. split; [eapply join; eassumption|assumption].
Qed.

(* A complete scan either halts or returns to the full tape with the first
   integral product. There is a strict step even when the guest stutters. *)
Theorem simulate_scan g f n : 0<n -> encode g<=f ->
  result f (scan f g n) (guest g n).
Proof.
  intros N. induction g as [|[a d] g IH]; intros F.
  - unfold scan, den. cbn [guest encode result].
    exists (St 22 0 25 f 0 n 0 1 0 0). split; [tick; agree|decide_row].
  - cbn [encode] in F. pose proof (nonnegative g) as G.
    pose proof (put_ok a (encode g)) as A.
    pose proof (put_ok d (put a (encode g))) as D.
    pose proof (bounds _ _ _ A G) as UA.
    pose proof (bounds _ _ _ D ltac:(lia)) as UD.
    set (s:=encode g) in *. set (v:=put a s) in *. set (u:=put d v) in *.
    destruct (denominator _ _ _ D ltac:(lia) (f-u) n 1 0 ltac:(lia) ltac:(lia) ltac:(lia))
      as (b&B&K).
    destruct (numerator _ _ _ A G (f-v) n n (Z.pos d) 0 0 ltac:(lia) N ltac:(lia))
      as (w&q&r&W&R&E&L).
    assert (M : n*Z.pos a mod Z.pos d = r).
    { symmetry. eapply Z.mod_unique with (q:=q); [left; lia|nia]. }
    assert (Q : n*Z.pos a / Z.pos d = q).
    { symmetry. eapply Z.div_unique with (r:=r); [left; lia|nia]. }
    assert (P : 0<=q<=w) by nia.
    cbn [guest]. rewrite M, Q. destruct (r =? 0) eqn:T.
    + apply Z.eqb_eq in T; subst r. split; [nia|].
      unfold scan. cbn [encode]. fold s v u. eapply progress; [exact K|discriminate|].
      via (handoff b v (f-v) n (Z.pos d)). via L.
      via (success f s n q w (Z.pos d-1)). unfold entry. agree.
    + apply Z.eqb_neq in T. eapply prepend; [|apply IH; lia].
      unfold scan. cbn [encode]. fold s v u. via K.
      via (handoff b v (f-v) n (Z.pos d)). via L.
      via (failure f s n q w (Z.pos d) r). agree.
Qed.

Lemma boot f n : 0<=f -> path (initial f n) (entry f n).
Proof.
  intros. unfold initial, entry, den. via (rewind f 0 5 n 0).
  via (finish 0 (9+28*f) 0 n). agree.
Qed.

(* Halting means that finitely many deterministic steps reach None. *)
Inductive stops {A:Type} (step:A->option A) : nat -> A -> Prop :=
| done : forall s, step s=None -> stops step 0 s
| later : forall k s t, step s=Some t -> stops step k t -> stops step (S k) s.
Definition halts {A:Type} (step:A->option A) (s:A) := exists k, stops step k s.

Lemma before s t : path s t -> halts next t -> halts next s.
Proof.
  induction 1; [auto|]. intros K. destruct (IHpath K) as [k L].
  exists (S k). econstructor; eauto.
Qed.
Lemma after s t : path s t -> forall k, stops next k s ->
  exists j, (j<=k)%nat /\ stops next j t.
Proof.
  induction 1; intros k K.
  - exists k; auto.
  - inversion K; subst; [congruence|].
    match goal with H1 : next _ = Some ?x, H2 : next _ = Some ?y |- _ =>
      assert (x=y) by congruence; subst end.
    destruct (IHpath _ ltac:(eassumption)) as (j&J&L). exists j. split; [lia|exact L].
Qed.
Lemma strictly_after s t k : positive_path s t -> stops next k s ->
  exists j, (j<k)%nat /\ stops next j t.
Proof.
  intros (u&H&L) K. inversion K; subst; [congruence|].
  match goal with H1 : next _ = Some ?x, H2 : next _ = Some ?y |- _ =>
    assert (x=y) by congruence; subst end.
  destruct (after _ _ L _ ltac:(eassumption)) as (j&J&M). exists j. split; [lia|exact M].
Qed.
Lemma one_scan g n : 0<n -> result (encode g) (entry (encode g) n) (guest g n).
Proof.
  intros N. pose proof (simulate_scan g (encode g) n N ltac:(lia)) as K.
  unfold scan in K. rewrite Z.sub_diag in K. exact K.
Qed.
Lemma forward g n : halts (guest g) n -> 0<n -> halts next (entry (encode g) n).
Proof.
  intros (k&K). induction K; intros N; pose proof (one_scan g _ N) as M; rewrite H in M.
  - destruct M as (h&P&L). eapply before; [exact P|]. exists 0%nat. now constructor.
  - destruct M as [T P]. eapply before; [apply prefix; exact P|]. auto.
Qed.
Lemma backward g k : forall n, 0<n -> stops next k (entry (encode g) n) -> halts (guest g) n.
Proof.
  induction k as [k IH] using lt_wf_ind. intros n N K.
  pose proof (one_scan g n N) as M. destruct (guest g n) as [q|] eqn:E.
  - destruct M as [Q P]. destruct (strictly_after _ _ _ P K) as (j&J&L).
    destruct (IH j J q Q L) as [i V]. exists (S i). econstructor; eauto.
  - exists 0%nat. now constructor.
Qed.

Theorem correctness (g:program) (n:Z) : 0<n ->
  (halts next (initial (encode g) n) <-> halts (guest g) n).
Proof.
  intros N. pose proof (boot _ n (nonnegative g)) as H. split.
  - intros [k K]. destruct (after _ _ H k K) as (j&_&L). exact (backward g j n N L).
  - intros K. eapply before; [exact H|]. now apply forward.
Qed.
Print Assumptions correctness.
