From Fractran Require Export Product.
From Stdlib Require Import Znumtheory.
Import ListNotations.

(* The self-interpreter and its guests now use the very same integer
   FRACTRAN semantics, with no exponent machine in the statement. *)
Definition literal v := (Z.to_pos (value v),Z.to_pos (bot (digits v))).
Definition interpreter : program := map literal listing.
Definition seed_number (f n:Z) := 11^f * 37^n * 2^2 * 5^36 * 13^5 * 19^2.

Lemma quotient s f : valid s ->
  let a := value s * value f in
  let b := bot (digits f) in
  ((a mod b = 0 <-> enabled s f=true) /\
   (enabled s f=true -> a/b=value (multiply s f))).
Proof.
  intros H a b.
  pose proof (product_law _ _ _ (sums_ok s f)) as E.
  rewrite (proj2 (whole _ (bases s)) H), Z.mul_1_r in E.
  set (t:=multiply s f) in *.
  change (a * bot (digits t) = value t * b) in E.
  assert (B : 0<b) by (apply prod_pos; apply bases).
  assert (D : 0<bot (digits t)) by (apply prod_pos; apply bases).
  assert (G : Z.gcd (value t) (bot (digits t))=1)
    by (apply Zgcd_1_rel_prime; apply reduced; apply bases).
  assert (W : enabled s f=true <-> bot (digits t)=1).
  { rewrite (enabled_ok s f H), (whole _ (bases t)). reflexivity. }
  split.
  - rewrite Z.mod_divide by lia. rewrite W. split.
    + intros [k K]. rewrite K in E.
      assert (V : value t=k*bot (digits t)).
      { apply Z.mul_reg_r with b; [lia|]. rewrite <-E. ring. }
      rewrite V, Z.gcd_comm, (Z.mul_comm k), Z.gcd_mul_diag_l in G by lia. exact G.
    + intros U. rewrite U in E. exists (value t). lia.
  - intros K. apply W in K. rewrite K in E. symmetry. apply Z.div_unique_exact;[lia|nia].
Qed.

Lemma integer_step s fs : valid s ->
  guest (map literal fs) (value s) = option_map value (select s fs).
Proof.
  intros H. induction fs as [|f fs IH]; [reflexivity|].
  cbn [map literal guest select].
  rewrite !Z2Pos.id by (apply prod_pos; apply bases).
  destruct (quotient s f H) as [G V]. destruct (enabled s f) eqn:E.
  - rewrite (proj2 (Z.eqb_eq _ _) (proj2 G eq_refl)). cbn [option_map]. now rewrite (V eq_refl).
  - destruct (_ =? 0) eqn:M; [apply Z.eqb_eq in M; apply G in M;discriminate|assumption].
Qed.
Lemma preserves s fs t : valid s -> select s fs=Some t -> valid t.
Proof.
  intros H. induction fs as [|f fs IH]; [discriminate|]. cbn [select].
  destruct (enabled s f) eqn:E; [|apply IH].
  intros L. inversion L; subst. now apply (enabled_ok s f H).
Qed.
Lemma same_steps k : forall s, valid s ->
  (stops (guest interpreter) k (value s) <-> stops raw k s).
Proof.
  induction k as [|k IH]; intros s H;
    pose proof (integer_step s listing H) as E; fold interpreter (raw s) in E;
    destruct (raw s) as [t|] eqn:L; cbn [option_map] in E.
  - split; intros K; inversion K; congruence.
  - split; intros; constructor; assumption.
  - pose proof (preserves s listing t H L) as T. split; intros K; inversion K; subst.
    + eapply later; [exact L|]. apply (IH t T).
      match goal with U : guest _ _ = Some ?v |- _ => assert (v=value t) by congruence; subst end.
      assumption.
    + eapply later; [exact E|]. apply (IH t T).
      match goal with U : raw _ = Some ?v |- _ => assert (v=t) by congruence; subst end.
      assumption.
  - split; intros K; inversion K; congruence.
Qed.
Lemma seed_value f n : 0<=f -> 0<n -> value (input f n)=seed_number f n.
Proof.
  intros. cbv [value top input digits prod seed_number].
  repeat rewrite Z.mul_1_l. repeat rewrite Z.max_r by lia.
  repeat rewrite Z.pow_0_r. ring.
Qed.
Theorem exact_listing : published = interpreter.
Proof. vm_compute. reflexivity. Qed.
Theorem nineteen : length published = 19%nat.
Proof. reflexivity. Qed.
Theorem fractran_self_interpretation (g:program) (n:Z) : 0<n ->
  (halts (guest published) (seed_number (encode g) n) <-> halts (guest g) n).
Proof.
  intros N. rewrite exact_listing. pose proof (nonnegative g) as F.
  assert (V : valid (input (encode g) n)) by
    (cbv [valid input digits]; repeat constructor; cbn; lia).
  rewrite <- (interpreter_correct g n N), <- (seed_value _ _ F N).
  split; intros (k&H); exists k; [apply (same_steps k _ V)|apply (same_steps k _ V)]; assumption.
Qed.
Print Assumptions fractran_self_interpretation.
