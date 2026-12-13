From Fractran Require Import Semantics.
From Stdlib Require Import Znumtheory.
Import ListNotations.
Open Scope Z_scope.

Definition hamming : program :=
  [(14,15); (5,7); (2,5); (3,4); (13,2); (5,3)]%positive.
Definition step := guest hamming.

(* x is the current input, q the quotient so far, h the output so far. *)
Definition power (p : Z) (e : nat) := p ^ Z.of_nat e.
Definition R x q h := power 2 x * power 3 q * power 13 h.

Lemma power_zero p : power p 0 = 1.
Proof. reflexivity. Qed.
Lemma power_succ p k : power p (S k) = p * power p k.
Proof. unfold power. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. reflexivity. Qed.
Lemma coprime_power p b k : rel_prime p b -> rel_prime p (power b k).
Proof.
  intros H. induction k.
  - rewrite power_zero. apply rel_prime_sym, rel_prime_1.
  - rewrite power_succ. now apply rel_prime_mult.
Qed.

(* Reject a fraction by a factor p of its denominator. All but the
   constant c in the dividend is coprime to p. *)
Lemma miss p c z d : d <> 0 -> p <> 0 -> d mod p = 0 -> c mod p <> 0 ->
  forall r, rel_prime p r -> z = r*c -> (z mod d =? 0) = false.
Proof.
  intros D P M C r H ->. apply Z.eqb_neq. intro E. apply C.
  apply Z.mod_divide in E, M; try assumption.
  apply Z.mod_divide; [assumption|]. apply Z.gauss with r.
  - eapply Z.divide_trans; eassumption.
  - now apply Zgcd_1_rel_prime.
Qed.
Lemma hit z d y (tail : option Z) : d <> 0 -> z = y*d ->
  (if z mod d =? 0 then Some (z/d) else tail) = Some y.
Proof. intros D ->. now rewrite Z.mod_mul, Z.eqb_refl, Z.div_mul by assumption. Qed.

Ltac coprime :=
  repeat first [apply rel_prime_mult | apply coprime_power];
  apply Zgcd_1_rel_prime; reflexivity.
Ltac skip_using p c r :=
  match goal with
  | |- (if ?z mod ?d =? 0 then _ else _) = _ =>
    rewrite (miss p c z d ltac:(discriminate) ltac:(discriminate)
      ltac:(reflexivity) ltac:(discriminate) r ltac:(coprime) ltac:(ring))
  end.
Ltac skip p :=
  match goal with
  | |- (if ?n * ?a mod _ =? 0 then _ else _) = _ => skip_using p a n
  end.
Ltac expose := unfold step, hamming; cbn [guest]; unfold R; rewrite ?power_zero.
Ltac take := apply hit; [discriminate | rewrite ?power_succ, ?power_zero; ring].

Lemma pair_step x q h : step (R (S (S x)) q h) = Some (R x (S q) h).
Proof. expose. skip 5. skip 7. skip 5. take. Qed.

Lemma bit_step q h : step (R 1 q h) = Some (R 0 q (S h)).
Proof.
  expose. skip 5. skip 7. skip 5. rewrite power_succ, power_zero.
  skip_using 4 6 (power 3 q * power 13 h). take.
Qed.

Lemma start_step q h : step (R 0 (S q) h) = Some (5 * R 0 q h).
Proof. expose. skip 5. skip 7. skip 5. skip 4. skip 2. take. Qed.

Lemma move_step x q h : step (5 * R x (S q) h) = Some (7 * R (S x) q h).
Proof. expose. take. Qed.

Lemma reset_step x q h : step (7 * R x q h) = Some (5 * R x q h).
Proof. expose. skip 5. take. Qed.

Lemma release_step x h : step (5 * R x 0 h) = Some (R (S x) 0 h).
Proof. expose. skip 3. skip 7. take. Qed.

Lemma halt h : step (R 0 0 h) = None.
Proof. expose. skip 5. skip 7. skip 5. skip 4. skip 2. skip 3. reflexivity. Qed.

(* Exactly k successful steps; a premature halt yields None. *)
Fixpoint after (k : nat) (z : Z) : option Z :=
  match k with
  | O => Some z
  | S j => match step z with Some t => after j t | None => None end
  end.
Lemma chain i j s t u : after i s = Some t -> after j t = Some u ->
  after (i+j) s = Some u.
Proof.
  revert s. induction i; intros s; cbn [Nat.add after].
  - intros E. now injection E as ->.
  - destruct (step s); [apply IHi|discriminate].
Qed.

Open Scope nat_scope.
Lemma compress k b q h : after k (R (2*k+b) q h) = Some (R b (q+k) h).
Proof.
  revert q. induction k; intros q.
  - replace (q+0) with q by lia. reflexivity.
  - replace (2*S k+b) with (S (S (2*k+b))) by lia.
    cbn [after]. rewrite pair_step, IHk. f_equal. f_equal. lia.
Qed.

(* The 5 marker holds one unit in reserve, returned on the last step. *)
Lemma marked q x h :
  after (2*q+1) (5 * R x q h)%Z = Some (R (S (x+q)) 0 h).
Proof.
  revert x. induction q; intros x.
  - rewrite Nat.add_0_r. cbn [Nat.mul Nat.add after]. now rewrite release_step.
  - replace (2*S q+1) with (S (S (2*q+1))) by lia.
    cbn [after]. rewrite move_step, reset_step, IHq.
    replace (S x+q) with (x+S q) by lia. reflexivity.
Qed.
Lemma restore q h : after (2*q) (R 0 q h) = Some (R q 0 h).
Proof.
  destruct q; [reflexivity|]. replace (2*S q) with (S (2*q+1)) by lia.
  cbn [after]. rewrite start_step. apply marked.
Qed.
Lemma round q b h : b <= 1 ->
  after (3*q+b) (R (2*q+b) 0 h) = Some (R q 0 (h+b)).
Proof.
  intros B. replace (3*q+b) with (q+(b+2*q)) by lia.
  eapply chain; [apply compress|]. eapply chain; [|apply restore].
  destruct b as [|[|b]]; [rewrite Nat.add_0_r|rewrite Nat.add_1_r|lia].
  - reflexivity.
  - cbn [after]. now rewrite bit_step.
Qed.

(* Count the low one bits (xI) and the leading one (xH). *)
Fixpoint ones (p : positive) : nat :=
  match p with
  | xH => 1
  | xO t => ones t
  | xI t => S (ones t)
  end.
Definition weight (n : N) := match n with N0 => 0 | Npos p => ones p end.

Definition computes n w := forall h, exists k,
  k+2*w = 3*n /\ after k (R n 0 h) = Some (R 0 0 (h+w)).
Lemma prepend q b w : b <= 1 -> computes q w -> computes (2*q+b) (b+w).
Proof.
  intros B IH h. destruct (IH (h+b)) as (k & T & E).
  exists (3*q+b+k). split; [lia|]. rewrite Nat.add_assoc.
  eapply chain; [now apply round|exact E].
Qed.
Lemma computes_zero : computes 0 0.
Proof. intros h. exists 0. rewrite !Nat.add_0_r. split; reflexivity. Qed.
Lemma computes_positive p : computes (Pos.to_nat p) (ones p).
Proof.
  induction p; cbn [ones].
  - rewrite Pos2Nat.inj_xI, <- Nat.add_1_r. apply (prepend _ 1); [lia|assumption].
  - rewrite Pos2Nat.inj_xO. rewrite <- (Nat.add_0_r (2*Pos.to_nat p)).
    apply (prepend _ 0); [lia|assumption].
  - apply (prepend 0 1 0); [lia|exact computes_zero].
Qed.

Theorem hamming_correct (n : N) :
  let input := (2 ^ Z.of_N n)%Z in
  let output := (13 ^ Z.of_nat (weight n))%Z in
  after (3*N.to_nat n - 2*weight n) input = Some output /\
  guest hamming output = None.
Proof.
  assert (H : computes (N.to_nat n) (weight n)).
  { destruct n; [exact computes_zero|apply computes_positive]. }
  destruct (H 0) as (k & T & E). pose proof (halt (weight n)) as F.
  unfold R in E, F.
  rewrite !power_zero in E, F.
  rewrite !Z.mul_1_r, !Z.mul_1_l in E. rewrite !Z.mul_1_l in F.
  unfold power in E. rewrite N_nat_Z in E.
  replace (3*N.to_nat n - 2*weight n) with k by lia. split; assumption.
Qed.
Print Assumptions hamming_correct.
