From Fractran Require Export Correct Raw.

(* A finite prefix preserves halting and can only shorten the fuel left. *)
Definition leads (v w:vector) :=
  (halts raw w -> halts raw v) /\
  forall k, stops raw k v -> exists j, (j<=k)%nat /\ stops raw j w.
Lemma lead_step v u w : raw v=Some u -> leads u w -> leads v w.
Proof.
  intros E [A B]. split.
  - intros H. destruct (A H) as (i&K). exists (S i). econstructor; eauto.
  - intros k H. inversion H; subst; [congruence|].
    match goal with K : raw _ = Some ?t |- _ => assert (t=u) by congruence; subst end.
    destruct (B _ ltac:(eassumption)) as (j&J&L). exists j. split; [lia|exact L].
Qed.

(* j+l counts the pending 2/3 and 5/7 steps. *)
Lemma restore v : balanced v -> ready (norm v) /\ leads v (pack (norm v)).
Proof.
  destruct v as [i j k l p t c x y a b d r]. cbv [balanced norm pack ready].
  intros H. split; [lia|]. remember (Z.to_nat (j+l)) as fuel.
  revert i j k l H Heqfuel. induction fuel as [|fuel IH]; intros i j k l H E.
  - replace j with 0 by lia. replace l with 0 by lia.
    replace (i+0) with i by lia. replace (38-i) with k by lia.
    split; [auto|]. intros n L. exists n; auto.
  - destruct (Z_lt_ge_dec 0 j).
    + eapply lead_step; [apply restore3; lia|].
      replace (i+j) with (i+1+(j-1)) by lia. apply IH; lia.
    + assert (j=0) by lia. subst j. eapply lead_step; [apply restore7; lia|]. apply IH; lia.
Qed.

Lemma unfold_step s t : ready s -> next s=Some t ->
  exists v, raw (pack s)=Some v /\ ready t /\ leads v (pack t).
Proof.
  intros H K. pose proof (linked _ H) as L. unfold link in L.
  destruct (raw (pack s)) as [v|] eqn:E; [|congruence].
  destruct L as [L B]. rewrite K in L. inversion L; subst. exists v. split; [reflexivity|].
  now apply restore.
Qed.
Lemma unfold_halt s : ready s -> next s=None -> raw (pack s)=None.
Proof.
  intros H K. pose proof (linked _ H) as L. unfold link in L.
  destruct (raw (pack s)); [destruct L; congruence|reflexivity].
Qed.
Lemma expand_run s : halts next s -> ready s -> halts raw (pack s).
Proof.
  intros (k&K). induction K; intros Hs.
  - exists 0%nat. constructor. now apply unfold_halt.
  - destruct (unfold_step _ _ Hs H) as (v&V&T&A&_).
    destruct (A (IHK T)) as [j L]. exists (S j). econstructor; eauto.
Qed.
Lemma fold_run k : forall s, stops raw k (pack s) -> ready s -> halts next s.
Proof.
  induction k as [k IH] using lt_wf_ind. intros s K Hs.
  destruct (next s) as [t|] eqn:E.
  - destruct (unfold_step _ _ Hs E) as (v&V&T&_&B).
    inversion K; subst; [congruence|].
    match goal with L : raw _ = Some ?u |- _ => assert (u=v) by congruence; subst end.
    destruct (B _ ltac:(eassumption)) as (j&J&L).
    destruct (IH j ltac:(lia) t L T) as [i M]. exists (S i). econstructor; eauto.
  - exists 0%nat. now constructor.
Qed.

(* Exponents for 2,3,5,7,31,13,11,17,37,19,29,41,23, respectively. *)
Definition input (f n:Z) := V 2 0 36 0 0 5 f 0 n 2 0 0 0.
Theorem interpreter_correct (g:program) (n:Z) : 0<n ->
  (halts raw (input (encode g) n) <-> halts (guest g) n).
Proof.
  intros N. rewrite <- (correctness g n N).
  change (halts raw (pack (initial (encode g) n)) <-> halts next (initial (encode g) n)).
  assert (H : ready (initial (encode g) n)) by (cbv [ready initial]; lia).
  split; [intros (k&K); exact (fold_run k _ K H)|intros K; now apply expand_run].
Qed.
Print Assumptions interpreter_correct.
