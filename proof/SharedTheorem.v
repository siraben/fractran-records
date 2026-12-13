From Fractran Require Export SharedScan UnaryLink.

Lemma shared_modes : forall s, legal 8 s -> agrees shared_listing 8 shared_next s.
Proof. check_modes shared_listing shared_next. Qed.
Theorem shared_listing_exact : shared_published = List.map literal shared_listing.
Proof. vm_compute. reflexivity. Qed.
Theorem fourteen : length shared_published = 14%nat.
Proof. reflexivity. Qed.

Definition shared_seed d f n := 7^8 * 11 * 17^f * 29^n * 37^(d-1).
Lemma shared_input d f n : 0<d -> 0<=f -> 0<n -> value (packed 8 (start14 d f n)) = shared_seed d f n.
Proof.
  intros. cbv [value top packed start14 digits prod shared_seed].
  repeat rewrite Z.mul_1_l. repeat rewrite Z.max_r by lia.
  change (8-0) with 8. repeat rewrite Z.pow_0_r. repeat rewrite Z.pow_1_r. ring.
Qed.
Theorem shared_self_interpretation (g:program) (n:Z) : 0<n ->
  (halts (guest shared_published) (shared_seed (divisor g) (tape (divisor g) g) n)
   <-> halts (guest g) n).
Proof.
  intros N. pose proof (divisor_pos g) as D. pose proof (tape_pos _ g D) as F.
  rewrite shared_listing_exact, <- (shared_input _ _ _ D F N), <- (shared_machine_correct g n N).
  apply (integer_bridge shared_listing 8 shared_next eq_refl shared_modes);
    cbv [legal valid packed start14 digits]; repeat constructor; cbn; lia.
Qed.
Print Assumptions shared_self_interpretation.
