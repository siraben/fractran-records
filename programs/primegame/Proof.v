From Fractran Require Import Semantics.
From Stdlib Require Import Znumtheory.
Import ListNotations.
Open Scope Z_scope.

Definition kilminster : program :=
  [(3,11); (847,45); (143,6); (7,3); (10,91);
   (3,7); (36,325); (1,2); (36,5)]%positive.
Definition step := guest kilminster.

(* Log the positive powers at the sources of steps. The final integer of
   a path is the first integer not yet inspected. *)
Definition quiet x := forall e, 0 < e -> x <> 10^e.
Inductive path : Z -> list Z -> Z -> Prop :=
| stay x : path x [] x
| skip x y z l : quiet x -> step x = Some y -> path y l z -> path x l z
| emit e y z l : 0 < e -> step (10^e) = Some y -> path y l z ->
                 path (10^e) (e::l) z.

Lemma join x y z l m : path x l y -> path y m z -> path x (l++m) z.
Proof. induction 1; cbn; eauto using path. Qed.
Lemma prefix x y z l : path x [] y -> path y l z -> path x l z.
Proof. apply (join _ _ _ [] l). Qed.

Lemma missing p x : 1 < p -> rel_prime p x -> ~(p | x).
Proof.
  intros P G D. apply Zgcd_1_rel_prime in G.
  assert (p | 1) by (rewrite <-G; apply Z.gcd_greatest; auto using Z.divide_refl).
  apply Z.divide_1_r in H. lia.
Qed.

(* A denominator can be ruled out by a single missing factor. *)
Lemma pass a d rest x y p : 1 < p -> (p | Z.pos d) ->
  rel_prime p (x * Z.pos a) -> guest rest x = Some y ->
  guest ((a,d)::rest) x = Some y.
Proof.
  cbn [guest]. intros P D G H. destruct (_ =? 0) eqn:E; [|exact H].
  apply Z.eqb_eq, Z.mod_divide in E; [|lia].
  exfalso. apply (missing _ _ P G). eapply Z.divide_trans; eassumption.
Qed.

Lemma take a d rest x y : x * Z.pos a = Z.pos d * y ->
  guest ((a,d)::rest) x = Some y.
Proof.
  cbn [guest]. intros H. assert (x * Z.pos a mod Z.pos d = 0).
  { apply Z.mod_divide; [lia|]. rewrite H. apply Z.divide_factor_l. }
  rewrite H0, Z.eqb_refl. f_equal. symmetry. apply Z.div_unique_exact; lia.
Qed.

Lemma rp_pow p a b : rel_prime p a -> 0 <= b -> rel_prime p (a^b).
Proof.
  intros H B. pattern b. apply natlike_ind; [|intros k K IH|exact B].
  - now apply rel_prime_sym, rel_prime_1.
  - rewrite Z.pow_succ_r by lia. now apply rel_prime_mult.
Qed.

Lemma marked p x : 1 < p -> (p | x) -> rel_prime p 10 -> quiet x.
Proof.
  intros P D H e E F. rewrite F in D.
  exact (missing _ _ P (rp_pow _ _ e H ltac:(lia)) D).
Qed.

(* With exactly one 3, the denominator 45 fails even with many 5s. *)
Lemma pass45 rest x y : rel_prime 3 (x*847) -> guest rest (3*x) = Some y ->
  guest ((847,45)%positive::rest) (3*x) = Some y.
Proof.
  cbn [guest]. intros G H. destruct (_ =? 0) eqn:E; [|exact H].
  apply Z.eqb_eq, Z.mod_divide in E; [|lia].
  destruct E as [k K]. exfalso. apply (missing 3 _ ltac:(lia) G). exists (5*k). lia.
Qed.

(* No control factors: a = trial register, b = candidate register,
   c = remaining dividend, r = remaining divisor. *)
Definition W a b c r := 2^a * 5^b * 7^c * 13^r.
Ltac coprime :=
  try unfold W; repeat rewrite Z.pow_0_r;
  repeat first [apply rel_prime_mult | apply rp_pow; [|lia] | apply Zgcd_1_rel_prime; reflexivity].
Ltac miss q := apply pass with (p:=q); [lia|apply Z.mod_divide; [lia|reflexivity]|coprime|].
Ltac take_step := apply take; unfold W; repeat rewrite Z.pow_add_r by lia; ring.
Ltac tag q := apply marked with (p:=q);
  [lia|apply Z.divide_mul_l; apply Z.mod_divide; [lia|reflexivity]|coprime].

Lemma move5 a b c r : 0<=a -> 0<=b -> 0<=c -> 0<=r ->
  path (9*W a (b+1) c r) [] (9*W a b (c+1) r).
Proof.
  intros. eapply skip with (y:=121*W a b (c+1) r).
  - tag 3.
  - unfold step, kilminster. miss 11. take_step.
  - eapply skip with (y:=33*W a b (c+1) r); [tag 11|unfold step,kilminster; take_step|].
    eapply skip; [tag 11| |apply stay]. unfold step,kilminster. take_step.
Qed.

Lemma move2 k a b c r : k=3 \/ (k=9 /\ b=0) ->
  0<=a -> 0<=b -> 0<=c -> 0<=r ->
  path (k*W (a+1) b c r) [] (k*W a b c (r+1)).
Proof.
  intros [->|[-> ->]] A B C R.
  - eapply skip with (y:=11*W a b c (r+1)); [tag 3| |].
    + unfold step,kilminster. miss 11. apply pass45; [coprime|take_step].
    + eapply skip; [tag 11| |apply stay]. unfold step,kilminster. take_step.
  - eapply skip with (y:=33*W a 0 c (r+1)); [tag 3| |].
    + unfold step,kilminster. miss 11. miss 5. take_step.
    + eapply skip; [tag 11| |apply stay]. unfold step,kilminster. take_step.
Qed.

Lemma drop3 b c r : 0<=b -> 0<=c -> 0<=r ->
  path (3*W 0 b c r) [] (W 0 b (c+1) r).
Proof.
  intros. eapply skip; [tag 3| |apply stay].
  unfold step,kilminster. miss 11. apply pass45; [coprime|]. miss 2. take_step.
Qed.
Lemma drop9 c r : 0<=c -> 0<=r ->
  path (9*W 0 0 c r) [] (W 0 0 (c+2) r).
Proof.
  intros. eapply skip with (y:=3*W 0 0 (c+1) r); [tag 3| |].
  - unfold step,kilminster. miss 11. miss 5. miss 2. take_step.
  - replace (c+2) with (c+1+1) by lia. apply drop3; lia.
Qed.

Lemma markC a b c r : 0<=c -> quiet (W a b (c+1) r).
Proof.
  intros. apply marked with (p:=7); [lia| |coprime].
  unfold W. rewrite Z.pow_add_r by lia. apply Z.divide_mul_l, Z.divide_mul_r, Z.divide_factor_r.
Qed.
Lemma markR a b r : 0<=r -> quiet (W a b 0 (r+1)).
Proof.
  intros. apply marked with (p:=13); [lia| |coprime].
  unfold W. rewrite Z.pow_add_r by lia. apply Z.divide_mul_r, Z.divide_factor_r.
Qed.
Ltac untagged := unfold step,kilminster; miss 11; miss 3; miss 3; miss 3.
Lemma pair a b c r : 0<=a -> 0<=b -> 0<=c -> 0<=r ->
  path (W a b (c+1) (r+1)) [] (W (a+1) (b+1) c r).
Proof.
  intros. eapply skip; [apply markC; lia| |apply stay]. untagged. take_step.
Qed.
Lemma repeat_trial a b c : 0<=a -> 0<=b -> 0<=c ->
  path (W a b (c+1) 0) [] (3*W a b c 0).
Proof.
  intros. eapply skip; [apply markC; lia| |apply stay]. untagged. miss 13. take_step.
Qed.
Lemma increment a b r : 0<=a -> 0<=b -> 0<=r ->
  path (W a (b+2) 0 (r+1)) [] (9*W (a+2) b 0 r).
Proof.
  intros. eapply skip; [apply markR; lia| |apply stay]. untagged. miss 7. miss 7. take_step.
Qed.

Definition answer a b := W a b 0 0.
Lemma clear_step a b : 0<=a -> 0<=b -> step (answer (a+1) b) = Some (answer a b).
Proof.
  intros. unfold answer. untagged. miss 7. miss 7. miss 13. take_step.
Qed.
Lemma start_step b : 0<=b -> step (answer 0 (b+1)) = Some (9*W 2 b 0 0).
Proof.
  intros. unfold answer. untagged. miss 7. miss 7. miss 13. miss 2. take_step.
Qed.

Lemma load5 a b c r : 0<=a -> 0<=b -> 0<=c -> 0<=r ->
  path (9*W a b c r) [] (9*W a 0 (b+c) r).
Proof.
  intros A B. revert c. pattern b. apply natlike_ind; [|intros i I IH|exact B].
  - intros. rewrite Z.add_0_l. apply stay.
  - intros. unfold Z.succ. eapply prefix; [apply move5; lia|].
    replace (i+1+c) with (i+(c+1)) by lia. apply IH; lia.
Qed.
Lemma load2 k a b c r : k=3 \/ (k=9 /\ b=0) ->
  0<=a -> 0<=b -> 0<=c -> 0<=r ->
  path (k*W a b c r) [] (k*W 0 b c (a+r)).
Proof.
  intros K A B C. revert r. pattern a. apply natlike_ind; [|intros i I IH|exact A].
  - intros. rewrite Z.add_0_l. apply stay.
  - intros. unfold Z.succ. eapply prefix; [apply move2; [exact K|lia..]|].
    replace (i+1+r) with (i+(r+1)) by lia. apply IH; lia.
Qed.
Lemma pairs m a b c r : 0<=m /\ 0<=a /\ 0<=b /\ 0<=c /\ 0<=r ->
  path (W a b (c+m) (r+m)) [] (W (a+m) (b+m) c r).
Proof.
  intros [M B]. revert a b B. pattern m. apply natlike_ind; [|intros i I IH|exact M].
  - intros. rewrite !Z.add_0_r. apply stay.
  - intros. unfold Z.succ. rewrite !Z.add_assoc. eapply prefix; [apply pair; lia|].
    replace (a+i+1) with (a+1+i) by lia. replace (b+i+1) with (b+1+i) by lia.
    apply IH; lia.
Qed.

(* A fresh trial of divisor d against the candidate n. *)
Definition trial n d := W 0 0 n d.
Lemma prepare a b r : 0<=a -> 0<=b -> 0<=r ->
  path (9*W a b 0 r) [] (trial (b+2) (a+r)).
Proof.
  intros. eapply prefix; [apply load5; lia|]. rewrite Z.add_0_r.
  eapply prefix; [apply load2; [right;auto|lia..]|]. apply drop9; lia.
Qed.

(* v is the part of n still to divide by d. A shortage of dividend
   starts the very next trial; exact exhaustion leaves the answer. *)
Definition round n d v := W 0 (n-v) v d.
Lemma full_chunk n d v : 2<=d -> d<=v<=n ->
  path (round n d v) [] (W d (n-(v-d)) (v-d) 0).
Proof.
  intros D V. pose proof (pairs d 0 (n-v) (v-d) 0 ltac:(lia)) as H.
  rewrite !Z.add_0_l, Z.sub_add in H. replace (n-(v-d)) with (n-v+d) by lia. exact H.
Qed.
Lemma partial_chunk n d v : 2<=d<=n -> 0<v<d ->
  path (round n d v) [] (trial n (d+1)).
Proof.
  intros D V. pose proof (pairs v 0 (n-v) 0 (d-v) ltac:(lia)) as H.
  rewrite !Z.add_0_l, !Z.sub_add in H. eapply prefix; [exact H|].
  replace (W v n 0 (d-v)) with (W v (n-2+2) 0 (d-v-1+1)) by (f_equal;lia).
  eapply prefix; [apply increment; lia|].
  replace n with (n-2+2) at 2 by lia.
  replace (d+1) with (v+2+(d-v-1)) by lia. apply prepare; lia.
Qed.
Lemma continue_chunk n d v : 2<=d -> d<v<=n ->
  path (round n d v) [] (round n d (v-d)).
Proof.
  intros. eapply prefix; [apply full_chunk; lia|].
  replace (W d (n-(v-d)) (v-d) 0) with (W d (n-(v-d)) (v-d-1+1) 0) by (f_equal;lia).
  eapply prefix; [apply repeat_trial;lia|]. eapply prefix; [apply load2; [left;auto|lia..]|].
  rewrite Z.add_0_r. eapply prefix; [apply drop3;lia|]. rewrite Z.sub_add. apply stay.
Qed.
Lemma division n d v : 2<=d<=n -> 0<v<=n ->
  ((d | v) /\ path (round n d v) [] (answer d n)) \/
  (~(d | v) /\ path (round n d v) [] (trial n (d+1))).
Proof.
  intros D. induction v as [v IH] using (well_founded_ind (Z.lt_wf 1)). intros V.
  destruct (Z.lt_trichotomy v d) as [L|[->|G]].
  - right. split; [intros K; apply Z.divide_pos_le in K; lia|apply partial_chunk;lia].
  - left. split; [apply Z.divide_refl|]. eapply prefix; [apply full_chunk; lia|].
    rewrite Z.sub_diag, Z.sub_0_r. apply stay.
  - destruct (IH (v-d) ltac:(lia) ltac:(lia)) as [[K H]|[K H]].
    + left. split.
      * replace v with (v-d+d) by lia. auto using Z.divide_add_r, Z.divide_refl.
      * eapply prefix; [apply continue_chunk;lia|exact H].
    + right. split.
      * intros J. apply K. auto using Z.divide_sub_r, Z.divide_refl.
      * eapply prefix; [apply continue_chunk;lia|exact H].
Qed.

Lemma search n d fuel : 2<=d<=n -> fuel=n-d ->
  (forall k, 1<k<d -> ~(k | n)) ->
  exists f, d<=f<=n /\ (f | n) /\ (forall k, 1<k<f -> ~(k | n)) /\
    path (trial n d) [] (answer f n).
Proof.
  revert d. induction fuel as [fuel IH] using (well_founded_ind (Z.lt_wf 0)).
  intros d D F L. destruct (division n d n D ltac:(lia)) as [[K H]|[K H]];
    unfold round in H; rewrite Z.sub_diag in H.
  - exists d. split; [lia|auto].
  - assert (d<>n) by (intros ->; apply K,Z.divide_refl).
    assert (N : forall k, 1<k<d+1 -> ~(k | n)).
    { intros k G. destruct (Z.eq_dec k d) as [->|E]; [assumption|apply L; lia]. }
    destruct (IH (fuel-1) ltac:(lia) (d+1) ltac:(lia) ltac:(lia) N) as (f&B&P&M&T).
    exists f. split; [lia|]. split; [assumption|]. split; [assumption|].
    eapply prefix; eassumption.
Qed.

Lemma diagonal n : answer n n = 10^n.
Proof.
  unfold answer,W. rewrite !Z.pow_0_r, !Z.mul_1_r, <- Z.pow_mul_l. reflexivity.
Qed.
Lemma off_diagonal a n : 0<=a<n -> quiet (answer a n).
Proof.
  intros A e E K. unfold answer,W in K. rewrite !Z.pow_0_r, !Z.mul_1_r in K.
  destruct (Z_le_gt_dec e a) as [L|G].
  - assert (10^e <= 10^a) by (apply Z.pow_le_mono_r;lia).
    rewrite <-K in H. change (2^a * 5^n <= (2*5)^a) in H. rewrite Z.pow_mul_l in H.
    assert (5^a < 5^n) by (apply Z.pow_lt_mono_r;lia).
    assert (0<2^a) by (apply Z.pow_pos_nonneg;lia). nia.
  - change (2^a * 5^n = (2*5)^e) in K. rewrite Z.pow_mul_l in K.
    replace (2^e) with (2^a * (2*2^(e-a-1))) in K.
    + rewrite <-Z.mul_assoc in K. apply Z.mul_reg_l in K; [|pose proof (Z.pow_pos_nonneg 2 a); lia].
      apply (missing 2 (5^n)); [lia|coprime|].
      rewrite K. apply Z.divide_mul_l, Z.divide_factor_l.
    + change (2^a * (2^1*2^(e-a-1)) = 2^e).
      rewrite <- !Z.pow_add_r by lia. f_equal. lia.
Qed.

Lemma cleared n : answer 0 n = 5^n.
Proof. unfold answer,W. rewrite !Z.pow_0_r. ring. Qed.
Lemma clear a n : 0<=a<n -> path (answer a n) [] (5^n).
Proof.
  induction a as [a IH] using (well_founded_ind (Z.lt_wf 0)). intros A.
  destruct (Z.eq_dec a 0) as [->|G]; [rewrite cleared; apply stay|].
  replace a with (a-1+1) at 1 by lia. eapply skip.
  - apply off_diagonal; lia.
  - apply clear_step; lia.
  - apply IH; lia.
Qed.
Lemma start n : 2<=n -> path (5^(n-1)) [] (trial n 2).
Proof.
  intros. rewrite <-cleared. replace (n-1) with (n-2+1) by lia.
  eapply skip; [apply off_diagonal;lia|apply start_step;lia|].
  eapply prefix; [apply prepare;lia|]. rewrite Z.sub_add. apply stay.
Qed.
Definition is_prime n := if prime_dec n then true else false.
Lemma candidate n : 2<=n -> path (5^(n-1)) (filter is_prime [n]) (5^n).
Proof.
  intros N. eapply prefix; [apply start;lia|].
  destruct (search n 2 (n-2) ltac:(lia) eq_refl ltac:(intros;lia)) as (f&B&F&L&H).
  eapply prefix; [exact H|]. cbn [filter]. unfold is_prime. destruct (prime_dec n) as [P|P].
  - destruct (prime_divisors n P f F) as [E|[E|[E|E]]]; try lia.
    subst f. rewrite diagonal. eapply emit with (y:=answer (n-1) n); [lia| |apply clear;lia].
    rewrite <-diagonal. replace n with (n-1+1) at 1 by lia. apply clear_step; lia.
  - assert (f<>n).
    { intros ->. apply P, prime_alt. split; [lia|assumption]. }
    apply clear; lia.
Qed.

Theorem primegame m : step 10 = Some 5 /\
  path 5 (filter is_prime (map Z.of_nat (seq 2 m))) (5^(1+Z.of_nat m)).
Proof.
  split; [reflexivity|]. induction m as [|m IH]; [apply stay|].
  rewrite seq_S, map_app, filter_app. eapply join; [exact IH|].
  cbn [map]. replace (1+Z.of_nat (S m)) with (Z.of_nat (2+m)) by lia.
  replace (1+Z.of_nat m) with (Z.of_nat (2+m)-1) by lia. apply candidate;lia.
Qed.

Lemma bounded k x : stops step k x -> exists b, forall l y, path x l y -> y <= b.
Proof.
  induction 1 as [x H|k x t H S [b B]].
  - exists x. intros l y P. inversion P; subst; first [lia|congruence].
  - exists (Z.max x b). intros l y P. inversion P; subst; [lia| |];
    match goal with
    | J: path ?u ?s y |- _ => assert (u=t) by congruence; subst u; specialize (B s y J); lia
    end.
Qed.
Theorem infinite : ~ halts step 10.
Proof.
  intros [k H]. destruct (bounded k 10 H) as [b B].
  destruct (primegame (Z.to_nat b)) as [E P].
  pose proof (B _ _ (emit 1 _ _ _ ltac:(lia) E P)).
  pose proof (Z.pow_gt_lin_r 5 (1+Z.of_nat (Z.to_nat b)) ltac:(lia) ltac:(lia)). lia.
Qed.

Print Assumptions primegame.
Print Assumptions infinite.
