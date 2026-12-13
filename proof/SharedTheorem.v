From Fractran Require Export SharedScan UnaryLink.

Lemma shared_modes : forall s, legal 14 s -> agrees shared_listing 14 shared_next s.
Proof. check_modes shared_listing shared_next. Qed.

Theorem shared_listing_exact : shared_published = List.map literal shared_listing.
Proof. vm_compute. reflexivity. Qed.
Theorem sixteen : length shared_published = 16%nat.
Proof. reflexivity. Qed.

Definition shared_seed f n := 2 * 7^13 * 19 * 17^f * 31^n.
Lemma shared_input f n : 0<=f -> 0<n -> value (packed 14 (start16 f n)) = shared_seed f n.
Proof.
  intros. cbv [value top packed start16 digits prod shared_seed].
  repeat rewrite Z.mul_1_l. repeat rewrite Z.max_r by lia.
  change (14-1) with 13. repeat rewrite Z.pow_0_r. repeat rewrite Z.pow_1_r. ring.
Qed.

Theorem shared_self_interpretation (g:program) (n:Z) : 0<n ->
  (halts (guest shared_published) (shared_seed (tape g) n) <-> halts (guest g) n).
Proof.
  intros N. pose proof (tape_pos g) as F.
  rewrite shared_listing_exact, <- (shared_input _ _ F N), <- (shared_machine_correct g n N).
  apply (integer_bridge shared_listing 14 shared_next eq_refl shared_modes);
    cbv [legal valid packed start16 digits]; repeat constructor; cbn; lia.
Qed.
Print Assumptions shared_self_interpretation.

(* The same rules with both pending updates encoded in base 14 on prime 3.
   Check each restoration literally, keeping the data counters symbolic. *)
Lemma compact_control_modes s : legal 14 s ->
  matches (raw_step compact_control_listing) (legal 14) (packed 14)
    (packed 14 s) (shared_next s).
Proof.
  enough (forall t, legal 14 t ->
    match raw_step compact_control_listing (packed 14 t), shared_next t with
    | None, None => True
    | Some v, Some u => legal 14 u /\ runs (raw_step compact_control_listing) v (packed 14 u)
    | _, _ => False end) as H.
  { intro L. specialize (H s L). unfold matches, finishes, advances.
    destruct (raw_step _ _) as [v|] eqn:E, (shared_next s); try contradiction.
    - destruct H. split; [assumption | exists v; auto].
    - eexists; split; [constructor|exact E]. }
  clear s. each_mode ltac:(fun _ =>
    cbv beta iota delta [packed];
    match goal with |- context[14 - ?m] => let v := eval vm_compute in (14-m) in change (14-m) with v end;
    cbv beta iota zeta delta [shared_next matches advances finishes raw_step select
      compact_control_listing enabled guard control multiply plusZ Z.compare Pos.compare
      Pos.compare_cont andb];
    repeat lazymatch goal with
    | |- match (if ?g then _ else _) with Some _ => _ | None => _ end => destruct g; cbv beta iota
    end;
    first [exact I | split; [cbv [legal]; lia|];
      repeat first [apply runs_eq; reflexivity | eapply more; [reflexivity|]]]).
Qed.

Theorem compact_control_self_interpretation (g:program) (n:Z) : 0<n ->
  (halts (guest (map literal compact_control_listing)) (shared_seed (tape g) n)
   <-> halts (guest g) n).
Proof.
  intros N. pose proof (tape_pos g) as F.
  rewrite <- (shared_input _ _ F N), <- (shared_machine_correct g n N).
  rewrite literal_run by (cbv [valid packed start16 digits]; repeat constructor; cbn; lia).
  apply (simulation shared_next _ (legal 14) (packed 14) compact_control_modes).
  cbv [legal start16]; lia.
Qed.
Print Assumptions compact_control_self_interpretation.
