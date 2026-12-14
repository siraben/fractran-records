From Fractran Require Import Semantics.
From Stdlib Require Import Znumtheory.
Import ListNotations.
Open Scope Z_scope.

Definition hamming : program :=
  [(234,175); (1,30); (250,39); (105,2); (26,7)]%positive.
Definition step := guest hamming.

(* x is the current input, q the quotient register, h the output so far. *)
Definition power (p : Z) (e : nat) := p ^ Z.of_nat e.
Definition R x q h := power 2 x * power 7 q * power 13 h.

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

(* 15 carries the odd remainder. A 13 already present when we reach
   this remainder switches us into the copy loop. *)
Lemma split_one x q h : step (R (S x) q h) = Some (15 * R x (S q) h).
Proof. expose. skip 5. skip 5. skip 3. take. Qed.
Lemma split_two x q h : step (15 * R (S x) q h) = Some (R x q h).
Proof. expose. skip_using 25 (15*234) (power 2 (S x)*power 7 q*power 13 h). take. Qed.
Lemma mark q h : step (R 0 (S q) h) = Some (R 1 q (S h)).
Proof. expose. skip 5. skip 5. skip 3. skip 2. take. Qed.
Lemma first_odd q : step (15 * R 0 (S q) 0) = Some (15 * R 1 q 1).
Proof. expose. skip_using 25 (15*234) (power 7 (S q)). skip 2. skip 13. skip 2. take. Qed.
Lemma halt h : step (R 0 0 h) = None.
Proof. expose. skip 5. skip 5. skip 3. skip 2. skip 7. reflexivity. Qed.

(* Copy initialization, repeated transfer and final drain. *)
Lemma start q h : step (15 * R 0 (S q) (S h)) = Some (625 * R 1 (S q) h).
Proof. expose. skip_using 25 (15*234) (power 7 (S q)*power 13 (S h)). skip 2. take. Qed.
Lemma first x q h : step (625 * R x (S q) h) = Some (225 * R (S x) q (S h)).
Proof. expose. take. Qed.
Lemma second x q h : step (225 * R x (S q) h) = Some (81 * R (S x) q (S h)).
Proof. expose. take. Qed.
Lemma borrow x q h : step (81 * R x q (S h)) = Some (3375 * R (S x) q h).
Proof. expose. skip 5. skip 5. take. Qed.
Lemma restore x q h : step (3375 * R x (S q) h) = Some (1215 * R (S x) q (S h)).
Proof. expose. take. Qed.
Lemma drop_pair x q h : step (1215 * R (S x) q h) = Some (81 * R x q h).
Proof. expose. skip_using 25 (1215*234) (power 2 (S x)*power 7 q*power 13 h). take. Qed.
Lemma drain3 x h : step (3375 * R (S x) 0 h) = Some (225 * R x 0 h).
Proof. expose. skip 7. take. Qed.
Lemma drain2 x h : step (225 * R (S x) 0 h) = Some (15 * R x 0 h).
Proof. expose. skip 7. take. Qed.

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

Lemma halve k b q h :
  after (2*k) (R (2*k+b) q h) = Some (R b (q+k) h).
Proof.
  revert q. induction k; intros q.
  - now rewrite Nat.add_0_r.
  - replace (2*S k) with (S (S (2*k))) by lia.
    cbn [after Nat.add]. rewrite split_one, split_two, IHk.
    replace (S q+k) with (q+S k) by lia. reflexivity.
Qed.

Lemma divide k b h : after (2*k) (R (2*k+b) 0 h) = Some (R b k h).
Proof. exact (halve k b 0 h). Qed.

Lemma transfer x q h :
  after (3*q+4) (81 * R (S (S x)) q (S h))%Z = Some (R (x+q) 0 h).
Proof.
  revert x. induction q; intros x.
  - cbn [after Nat.add Nat.mul]. now rewrite borrow, drain3, drain2, split_two, Nat.add_0_r.
  - replace (3*S q+4) with (S (S (S (3*q+4)))) by lia.
    cbn [after]. rewrite borrow, restore, drop_pair, IHq.
    replace (S x+q) with (x+S q) by lia. reflexivity.
Qed.

Definition marked n h := (15 * R 0 n (S h))%Z.
Lemma copy q h : after (3*S q+1) (marked (S q) h) = Some (R q 0 (S h)).
Proof.
  unfold marked. destruct q as [|q].
  - cbn [after Nat.mul Nat.add]. now rewrite start, first, drain2, split_two.
  - replace (3*S (S q)+1) with (S (S (S (3*q+4)))) by lia.
    cbn [after]. rewrite start, first, second. exact (transfer 1 q (S h)).
Qed.
Lemma enter q h : after 2 (R 0 (S q) h) = Some (marked (S q) h).
Proof. cbn [after]. now rewrite mark, split_one. Qed.
Lemma odd_round q h :
  after (4*S (2*q)) (marked (S (2*q)) h) = Some (R 0 q (S h)).
Proof.
  replace (4*S (2*q)) with (3*S (2*q)+1 + 2*q) by lia.
  eapply chain; [apply copy|]. pose proof (divide q 0 (S h)) as E.
  now rewrite Nat.add_0_r in E.
Qed.
Lemma even_round q h :
  after (4*(2*S q)) (marked (2*S q) h) = Some (marked (S q) h).
Proof.
  replace (2*S q) with (S (2*q+1)) by lia.
  replace (4*S (2*q+1)) with (3*S (2*q+1)+1 + (2*q + 1)) by lia.
  eapply chain; [apply copy|]. eapply chain; [apply divide|].
  cbn [after]. now rewrite split_one.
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
  k+2*w = 8*n /\ after k (R 0 n h) = Some (R 0 0 (h+w)).
Definition prepaid n w := forall h, exists k,
  k+2+2*w = 8*n /\ after k (marked n h) = Some (R 0 0 (h+w)).
Lemma unmark n w : prepaid (S n) w -> computes (S n) w.
Proof.
  intros H h. destruct (H h) as (k & T & E).
  exists (2+k). split; [lia|]. eapply chain; [apply enter|exact E].
Qed.
Lemma odd_case q w : computes q w -> prepaid (S (2*q)) (S w).
Proof.
  intros H h. destruct (H (S h)) as (k & T & E).
  exists (4*S (2*q)+k). split; [lia|]. replace (h+S w) with (S h+w) by lia.
  eapply chain; [apply odd_round|exact E].
Qed.
Lemma even_case q w : prepaid (S q) w -> prepaid (2*S q) w.
Proof.
  intros H h. destruct (H h) as (k & T & E).
  exists (4*(2*S q)+k). split; [lia|]. eapply chain; [apply even_round|exact E].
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

(* Before any 13 is present the first division uses a different odd exit. *)
Lemma initial q b w : b <= 1 -> computes q w -> exists k,
  k+2*(w+b) = 5*(2*q+b) /\ after k (R (2*q+b) 0 0) = Some (R 0 0 (w+b)).
Proof.
  intros H C. destruct (C b) as (k & T & E).
  exists (2*q+(3*b+k)). split; [lia|]. eapply chain; [apply divide|].
  rewrite (Nat.add_comm w b). destruct b as [|[|b]]; try lia.
  - exact E.
  - cbn [Nat.mul Nat.add after]. now rewrite split_one, first_odd, split_two.
Qed.
Lemma from_seed n : exists k,
  k+2*weight n = 5*N.to_nat n /\
  after k (R (N.to_nat n) 0 0) = Some (R 0 0 (weight n)).
Proof.
  destruct n as [|[p|p|]]; cbn [N.to_nat weight ones].
  - exists 0. split; reflexivity.
  - rewrite Pos2Nat.inj_xI.
    replace (S (2*Pos.to_nat p)) with (2*Pos.to_nat p+1) by lia.
    replace (S (ones p)) with (ones p+1) by lia.
    exact (initial _ 1 _ ltac:(lia) (computes_positive p)).
  - rewrite Pos2Nat.inj_xO.
    pose proof (initial _ 0 _ ltac:(lia) (computes_positive p)) as H.
    now rewrite !Nat.add_0_r in H.
  - exact (initial _ 1 _ ltac:(lia) computes_zero).
Qed.

Theorem hamming_correct (n : N) :
  let input := (2 ^ Z.of_N n)%Z in
  let output := (13 ^ Z.of_nat (weight n))%Z in
  after (5*N.to_nat n - 2*weight n) input = Some output /\
  guest hamming output = None.
Proof.
  destruct (from_seed n) as (k & T & E). pose proof (halt (weight n)) as F.
  unfold R in E, F. rewrite !power_zero in E, F.
  rewrite !Z.mul_1_r in E. rewrite !Z.mul_1_l in E, F.
  unfold power in E. rewrite N_nat_Z in E.
  replace (5*N.to_nat n - 2*weight n) with k by lia. split; assumption.
Qed.
Print Assumptions hamming_correct.

Theorem hamming_runtime n :
  3*N.to_nat n <= 5*N.to_nat n - 2*weight n <= 5*N.to_nat n.
Proof.
  assert (weight n <= N.to_nat n).
  { destruct n as [|p]; [reflexivity|]. change (ones p <= Pos.to_nat p).
    induction p; cbn [ones]; rewrite ?Pos2Nat.inj_xI, ?Pos2Nat.inj_xO; lia. }
  lia.
Qed.
Print Assumptions hamming_runtime.
