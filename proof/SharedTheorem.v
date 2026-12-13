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
