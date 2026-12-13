From Fractran Require Export UnaryScan UnaryLink.

Lemma unary_modes s : legal 17 s -> agrees unary_listing 17 unary_next s.
Proof.
  destruct s as [m p t c x y a b d r]. cbv [legal]. intros H.
  replace m with (Z.of_nat (Z.to_nat m)) by lia.
  remember (Z.to_nat m) as k. assert (k<=17)%nat by lia. clear Heqk H m.
  do 18 (destruct k as [|k]; [cbv [Z.of_nat Pos.of_succ_nat Pos.succ];
    check_mode unary_listing unary_next|]). lia.
Qed.
Theorem unary_listing_exact : unary_published = map literal unary_listing.
Proof. vm_compute. reflexivity. Qed.
Theorem unary_seventeen : length unary_published = 17%nat.
Proof. reflexivity. Qed.
Definition unary_seed f n := 11^f * 37^n * 2 * 5^16 * 13 * 19^2.
Lemma unary_input f n : 0<=f -> 0<n -> value (packed 17 (initU f n)) = unary_seed f n.
Proof.
  intros. cbv [value top packed initU digits prod unary_seed].
  repeat rewrite Z.mul_1_l. repeat rewrite Z.max_r by lia.
  change (17-1) with 16. repeat rewrite Z.pow_0_r. repeat rewrite Z.pow_1_r. ring.
Qed.
Theorem unary_self_interpretation (g:program) (n:Z) : 0<n ->
  (halts (guest unary_published) (unary_seed (tape g) n) <-> halts (guest g) n).
Proof.
  intros N. pose proof (tape_pos g) as F.
  rewrite unary_listing_exact, <- (unary_input _ _ F N), <- (unary_machine_correct g n N).
  apply (integer_bridge unary_listing 17 unary_next eq_refl unary_modes);
    cbv [legal valid packed initU digits]; repeat constructor; cbn; lia.
Qed.
Print Assumptions unary_self_interpretation.
