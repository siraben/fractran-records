From Fractran Require Import Semantics.
From Stdlib Require Import Znumtheory.
Import ListNotations.
Open Scope Z_scope.

Definition hamming : program :=
  [(1,45); (7,6); (15,7); (18,5); (65,2)]%positive.
Definition step := guest hamming.

(* x is the current input, q the copy register, h the output so far. *)
Definition power (p : Z) (e : nat) := p ^ Z.of_nat e.
Definition R x q h := power 2 x * power 5 q * power 13 h.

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

Lemma emit x h : step (R (S x) 0 h) = Some (R x 1 (S h)).
Proof. expose. skip 3. skip 3. skip 7. skip 5. take. Qed.

Lemma expand x q h : step (R x (S q) h) = Some (9 * R (S x) q h).
Proof. expose. skip 3. skip 3. skip 7. take. Qed.

Lemma cancel x q h : step (9 * R x (S q) h) = Some (R x q h).
Proof. expose. take. Qed.

Lemma start_copy x h : step (9 * R (S x) 0 h) = Some (21 * R x 0 h).
Proof. expose. skip 5. take. Qed.

(* A single factor of 3 does not suffice for the first denominator, 45. *)
Lemma push x q h : step (21 * R (S x) q h) = Some (49 * R x q h).
Proof. expose. skip_using 9 21 (power 2 (S x) * power 5 q * power 13 h). take. Qed.

Lemma pop x q h : step (49 * R x q h) = Some (21 * R x (S q) h).
Proof. expose. skip 3. skip 3. take. Qed.

Lemma end_copy q h : step (21 * R 0 q h) = Some (9 * R 0 (S q) h).
Proof.
  expose. skip_using 9 21 (power 5 q * power 13 h). skip 2. take.
Qed.

Lemma halt h : step (R 0 0 h) = None.
Proof. expose. skip 3. skip 3. skip 7. skip 5. skip 2. reflexivity. Qed.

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
(* At 21 the first transfer step is complete and one factor of 7
   remains pending. Each further pair moves one 2 to the 5 register. *)
Lemma pending x q h :
  after (2*x+2) (21 * R x q h)%Z = Some (R 0 (x+q) h).
Proof.
  revert q. induction x; intros q.
  - cbn [Nat.mul Nat.add after]. now rewrite end_copy, cancel.
  - replace (2*S x+2) with (S (S (2*x+2))) by lia.
    cbn [after]. rewrite push, pop, IHx. replace (x+S q) with (S x+q) by lia.
    reflexivity.
Qed.
Lemma copy x h : after (2*S x+1) (9 * R (S x) 0 h)%Z = Some (R 0 x h).
Proof.
  replace (2*S x+1) with (S (2*x+2)) by lia.
  cbn [after]. now rewrite start_copy, pending, Nat.add_0_r.
Qed.

Lemma halve k x b h : after (2*k) (R x (2*k+b) h) = Some (R (x+k) b h).
Proof.
  revert x. induction k; intros x.
  - rewrite Nat.add_0_r. reflexivity.
  - replace (2*S k) with (S (S (2*k))) by lia.
    cbn [after Nat.add]. rewrite expand, cancel, IHk.
    replace (S x+k) with (x+S k) by lia. reflexivity.
Qed.

(* The marked state already includes one provisional output unit. *)
Definition marked n h := (9 * R n 0 (S h))%Z.
Lemma enter n h : after 2 (R (S n) 0 h) = Some (marked (S n) h).
Proof. cbn [after]. now rewrite emit, expand. Qed.
Lemma odd_round q h :
  after (3*S (2*q)) (marked (S (2*q)) h) = Some (R q 0 (S h)).
Proof.
  unfold marked. replace (3*S (2*q)) with (2*S (2*q)+1 + 2*q) by lia.
  eapply chain; [apply copy|]. rewrite <- (Nat.add_0_r (2*q)) at 2. apply halve.
Qed.
Lemma even_round q h :
  after (3*(2*S q)) (marked (2*S q) h) = Some (marked (S q) h).
Proof.
  unfold marked. replace (2*S q) with (S (2*q+1)) by lia.
  replace (3*S (2*q+1)) with (2*S (2*q+1)+1 + (2*q + 1)) by lia.
  eapply chain; [apply copy|]. eapply chain; [apply halve|].
  cbn [after Nat.add]. now rewrite expand.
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
  k+w = 6*n /\ after k (R n 0 h) = Some (R 0 0 (h+w)).
Definition prepaid n w := forall h, exists k,
  k+2+w = 6*n /\ after k (marked n h) = Some (R 0 0 (h+w)).
Lemma unmark n w : prepaid (S n) w -> computes (S n) w.
Proof.
  intros H h. destruct (H h) as (k & T & E).
  exists (2+k). split; [lia|]. eapply chain; [apply enter|exact E].
Qed.
Lemma odd_case q w : computes q w -> prepaid (S (2*q)) (S w).
Proof.
  intros H h. destruct (H (S h)) as (k & T & E).
  exists (3*S (2*q)+k). split; [lia|]. replace (h+S w) with (S h+w) by lia.
  eapply chain; [apply odd_round|exact E].
Qed.
Lemma even_case q w : prepaid (S q) w -> prepaid (2*S q) w.
Proof.
  intros H h. destruct (H h) as (k & T & E).
  exists (3*(2*S q)+k). split; [lia|]. eapply chain; [apply even_round|exact E].
Qed.
Lemma computes_zero : computes 0 0.
Proof. intros h. exists 0. rewrite !Nat.add_0_r. split; reflexivity. Qed.
Lemma prepaid_positive p : prepaid (Pos.to_nat p) (ones p).
Proof.
  induction p; cbn [ones].
  - rewrite Pos2Nat.inj_xI. apply odd_case. destruct (Pos.to_nat p) eqn:E.
    + pose proof (Pos2Nat.is_pos p). lia.
    + now apply unmark.
  - rewrite Pos2Nat.inj_xO. destruct (Pos.to_nat p) eqn:E.
    + pose proof (Pos2Nat.is_pos p). lia.
    + now apply even_case.
  - exact (odd_case 0 0 computes_zero).
Qed.
Lemma computes_positive p : computes (Pos.to_nat p) (ones p).
Proof.
  pose proof (prepaid_positive p) as H. destruct (Pos.to_nat p) eqn:E.
  - pose proof (Pos2Nat.is_pos p). lia.
  - now apply unmark.
Qed.

Theorem hamming_correct (n : N) :
  let input := (2 ^ Z.of_N n)%Z in
  let output := (13 ^ Z.of_nat (weight n))%Z in
  after (6*N.to_nat n - weight n) input = Some output /\
  guest hamming output = None.
Proof.
  assert (H : computes (N.to_nat n) (weight n)).
  { destruct n; [exact computes_zero|apply computes_positive]. }
  destruct (H 0) as (k & T & E). pose proof (halt (weight n)) as F.
  unfold R in E, F.
  rewrite !power_zero in E, F.
  rewrite !Z.mul_1_r, !Z.mul_1_l in E. rewrite !Z.mul_1_l in F.
  unfold power in E. rewrite N_nat_Z in E.
  replace (6*N.to_nat n - weight n) with k by lia. split; assumption.
Qed.
Print Assumptions hamming_correct.

Theorem hamming_runtime n :
  5*N.to_nat n <= 6*N.to_nat n - weight n <= 6*N.to_nat n.
Proof.
  assert (weight n <= N.to_nat n).
  { destruct n as [|p]; [reflexivity|]. change (ones p <= Pos.to_nat p).
    induction p; cbn [ones]; rewrite ?Pos2Nat.inj_xI, ?Pos2Nat.inj_xO; lia. }
  lia.
Qed.
Print Assumptions hamming_runtime.
