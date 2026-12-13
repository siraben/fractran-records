From Fractran Require Export SharedScan UnaryLink.

Lemma shared_modes s : legal 14 s -> agrees shared_listing 14 shared_next s.
Proof.
  destruct s as [m p t c x y a b d r]. cbv [legal]. intros H.
  replace m with (Z.of_nat (Z.to_nat m)) by lia.
  remember (Z.to_nat m) as k. assert (k<=14)%nat by lia. clear Heqk H m.
  do 15 (destruct k as [|k]; [cbv [Z.of_nat Pos.of_succ_nat Pos.succ];
    check_mode shared_listing shared_next|]). lia.
Qed.

(* Place the abstract coordinates on the compact prime basis. *)
Definition perm v := match v with
  V i j k l p t c x y a b d r => V j i l k p d c t r a b x y end.
Lemma perm_valid s : valid (perm s) <-> valid s.
Proof.
  destruct s. cbv [valid perm digits]. repeat rewrite Forall_cons_iff. cbn [snd]. tauto.
Qed.
Lemma perm_mul s f : multiply (perm s) (perm f)=perm (multiply s f).
Proof. destruct s,f; reflexivity. Qed.
Lemma perm_select s fs : valid s ->
  select (perm s) (List.map perm fs) = option_map perm (select s fs).
Proof.
  intros H. induction fs as [|f fs IH]; [reflexivity|]. cbn [List.map select].
  assert (E : enabled (perm s) (perm f)=enabled s f).
  { apply Bool.eq_true_iff_eq. rewrite enabled_ok by (apply perm_valid;auto).
    rewrite enabled_ok by auto. rewrite perm_mul,perm_valid. reflexivity. }
  rewrite E,perm_mul. destruct (enabled s f); auto.
Qed.
Lemma rename_halts fs s : valid s ->
  (halts (guest (List.map literal (List.map perm fs))) (value (perm s)) <->
   halts (guest (List.map literal fs)) (value s)).
Proof.
  intros V0. transitivity (halts (raw_step fs) s).
  - apply (simulation (raw_step fs) _ valid (fun t => value (perm t))); [|exact V0].
    intros t T. pose proof (integer_step (perm t) (List.map perm fs) (proj2 (perm_valid t) T)) as E.
    rewrite perm_select in E by auto. unfold raw_step.
    destruct (select t fs) as [v|] eqn:K; cbn [option_map] in E.
    + split; [exact (preserves _ _ _ T K)|]. exists (value (perm v)). split; [exact E|constructor].
    + exists (value (perm t)). split; [constructor|exact E].
  - symmetry. apply (simulation (raw_step fs) _ valid value); [|exact V0].
    intros t T. pose proof (integer_step t fs T) as E. unfold raw_step.
    destruct (select t fs) as [v|] eqn:K; cbn [option_map] in E.
    + split; [exact (preserves _ _ _ T K)|]. exists (value v). split; [exact E|constructor].
    + exists (value t). split; [constructor|exact E].
Qed.
Theorem shared_listing_exact : shared_published = List.map literal (List.map perm shared_listing).
Proof. vm_compute. reflexivity. Qed.
Theorem sixteen : length shared_published = 16%nat.
Proof. reflexivity. Qed.
Definition shared_seed f n := 2 * 7^13 * 19 * 17^f * 31^n.
Lemma shared_input f n : 0<=f -> 0<n -> value (perm (packed 14 (start16 f n))) = shared_seed f n.
Proof.
  intros. cbv [value top perm packed start16 digits prod shared_seed].
  repeat rewrite Z.mul_1_l. repeat rewrite Z.max_r by lia.
  change (14-1) with 13. repeat rewrite Z.pow_0_r. repeat rewrite Z.pow_1_r. ring.
Qed.
Theorem shared_self_interpretation (g:program) (n:Z) : 0<n ->
  (halts (guest shared_published) (shared_seed (tape g) n) <-> halts (guest g) n).
Proof.
  intros N. pose proof (tape_pos g) as F.
  rewrite shared_listing_exact, <- (shared_input _ _ F N), <- (shared_machine_correct g n N).
  assert (H : valid (packed 14 (start16 (tape g) n))) by
    (cbv [valid packed start16 digits]; repeat constructor; cbn; lia).
  rewrite rename_halts by exact H.
  apply (integer_bridge shared_listing 14 shared_next eq_refl shared_modes);
    [cbv [legal start16];lia|exact H].
Qed.
Print Assumptions shared_self_interpretation.
