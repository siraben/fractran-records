From Fractran Require Export DirectScan UnaryLink.

(* Only the ordinary halting prefix. The optional 18th rule is excluded. *)
Lemma direct_modes s : legal 13 s -> agrees direct_listing 13 direct_next s.
Proof.
  destruct s as [m p t c x y a b d r]. cbv [legal]. intros H.
  replace m with (Z.of_nat (Z.to_nat m)) by lia.
  remember (Z.to_nat m) as k. assert (k<=13)%nat by lia. clear Heqk H m.
  do 14 (destruct k as [|k]; [cbv [Z.of_nat Pos.of_succ_nat Pos.succ];
    check_mode direct_listing direct_next|]). lia.
Qed.
Theorem direct_listing_exact : direct_published = map literal direct_listing.
Proof. vm_compute. reflexivity. Qed.
Theorem direct_seventeen : length direct_published = 17%nat.
Proof. reflexivity. Qed.
Definition direct_seed f n := 2^12 * 5 * 13^f * 17^n.
Lemma direct_input f n : 0<=f -> 0<n -> value (packed 13 (direct_entry f n)) = direct_seed f n.
Proof.
  intros. cbv [value top packed direct_entry directD digits prod direct_seed].
  repeat rewrite Z.mul_1_l. repeat rewrite Z.max_r by lia.
  change (13-12) with 1. repeat rewrite Z.pow_0_r. repeat rewrite Z.pow_1_r. ring.
Qed.
Theorem direct_self_interpretation (g:program) (n:Z) : 0<n ->
  (halts (guest direct_published) (direct_seed (tape g) n) <-> halts (guest g) n).
Proof.
  intros N. pose proof (tape_pos g) as F.
  rewrite direct_listing_exact, <- (direct_input _ _ F N), <- (direct_machine_correct g n N).
  apply (integer_bridge direct_listing 13 direct_next eq_refl direct_modes);
    cbv [legal valid packed direct_entry directD digits]; repeat constructor; cbn; lia.
Qed.
Print Assumptions direct_self_interpretation.
