(* Literal integer FRACTRAN steps and runtime bounds for three linear GCDs. *)
From Fractran Require Import Timed Monomial.
Import ListNotations.
Open Scope Z_scope.

Inductive version := Seven | Eight | Batch.
Definition listing (v : version) : program :=
  match v with
  | Seven => [(77,26); (13,11); (7,13); (2,35); (3,7); (5,3); (13,2)]%positive
  | Eight => [(5,3); (26,77); (11,13); (2,11); (7,10); (17,2); (5,17); (11,7)]%positive
  | Batch => [(63412811,3328); (77,26); (13,11); (7,13); (2,35); (3,7); (5,3); (13,2)]%positive
  end.
Definition step v := guest (listing v).
Definition seed a b := pw 2 a * pw 3 b.

(* A failed test on a pure output can be witnessed by a missing prime. *)
Lemma miss a d tail o p : Z.pos d mod p = 0 -> 1 < p ->
  Z.gcd p 5 = 1 -> Z.gcd p (Z.pos a) = 1 ->
  guest ((a,d)::tail) (pw 5 o) = guest tail (pw 5 o).
Proof.
  intros D P F G. cbn [guest]. destruct (_ =? 0) eqn:E; [|reflexivity].
  apply Z.eqb_eq, Z.mod_divide in E; [|lia]. apply Z.mod_divide in D; [|lia].
  assert (p | 1) as Q.
  { eapply Gauss; [rewrite Z.mul_1_r; eapply Z.divide_trans; eassumption|].
    apply rel_prime_mult; [apply (sup_pow 5 5 o ltac:(lia) eq_refl); exact F|].
    now apply Zgcd_1_rel_prime. }
  apply Z.divide_1_r_nonneg in Q; lia.
Qed.
Ltac skip p := rewrite (miss _ _ _ _ p) by (first [reflexivity | lia]).
Lemma halt v o : step v (pw 5 o) = None.
Proof.
  destruct v; unfold step,listing.
  - skip 2. skip 11. skip 13. skip 7. skip 7. skip 3. skip 2. reflexivity.
  - skip 3. skip 7. skip 13. skip 11. skip 2. skip 2. skip 17. skip 7. reflexivity.
  - skip 2. skip 2. skip 11. skip 13. skip 7. skip 7. skip 3. skip 2. reflexivity.
Qed.

Section Engine.
Variable v : version.
Definition K := match v with Seven | Batch => 2 | Eight => 7 end.
Definition M := match v with Seven | Batch => 7 | Eight => 2 end.
Definition L := match v with Seven | Batch => 3 | Eight => 17 end.
Definition H := match v with Seven | Batch => 13 | Eight => 11 end.
Definition J := match v with Seven | Batch => 11 | Eight => 13 end.
Definition reg k m l o := pw K k * pw M m * pw L l * pw 5 o.

(* Split the literal multiplier from the arbitrary powers as in ROOTGAME. *)
Ltac single :=
  rewrite ?pw_succ, ?pw_zero;
  lazymatch goal with |- guest _ ?s = Some ?t =>
    let src := parts s in let dst := parts t in
    lazymatch src with (?a,?m,?l) => lazymatch dst with (?d,_,_) =>
      let b := eval vm_compute in a in let c := eval vm_compute in d in
      let k := eval vm_compute in l in
      replace s with (m*b)%Z by ring; replace t with (m*c)%Z by ring;
      certify_step k
    end end
  end.
Lemma first_eight a b o : step Eight (pw 2 a * pw 3 (S b) * pw 5 o) =
                          Some (pw 2 a * pw 3 b * pw 5 (S o)).
Proof. unfold step. single. Qed.
Ltac tick := unfold step,reg,K,M,L,H,J; destruct v; single.
Lemma match_pair k m o : step v (reg k (S m) 0 (S o)) = Some (reg (S k) m 0 o).
Proof. tick. Qed.
Lemma park k m l : step v (reg k (S m) l 0) = Some (reg k m (S l) 0).
Proof. tick. Qed.
Lemma drain k l o : step v (reg k 0 (S l) o) = Some (reg k 0 l (S o)).
Proof. tick. Qed.
Lemma trigger k o : step v (reg (S k) 0 0 o) = Some (H * reg k 0 0 o).
Proof. tick. Qed.
Lemma load k m o : (v=Batch -> (S k < 8)%nat) ->
  step v (H * reg (S k) m 0 o) = Some (J * reg k (S m) 0 o).
Proof.
  intro B. unfold step,reg,K,M,L,H,J. destruct v; [single|single|].
  specialize (B eq_refl). do 7 (destruct k as [|k]; [single|]). lia.
Qed.
Lemma load_eight k m o : v=Batch ->
  step v (H * reg (8+k)%nat m 0 o) = Some (J * reg k (8+m)%nat 0 o).
Proof. intro E. unfold step,reg,K,M,L,H,J. rewrite E. cbn [Nat.add]. single. Qed.
Lemma reset k m o : step v (J * reg k m 0 o) = Some (H * reg k m 0 o).
Proof. tick. Qed.
Lemma release m o : step v (H * reg 0 m 0 o) = Some (reg 0 (S m) 0 o).
Proof. tick. Qed.

Open Scope nat_scope.
Local Notation "c ⋅ x" := (Z.mul c x) (at level 40, left associativity).
Lemma pair_all n k m o :
  elapsed (step v) n (reg k (n+m) 0 (n+o)) (reg (n+k) m 0 o).
Proof.
  revert k. induction n; intro k; [constructor|].
  replace (S n+k) with (n+S k) by lia.
  eapply next; [apply match_pair|apply IHn].
Qed.
Lemma park_all k m l : elapsed (step v) m (reg k m l 0) (reg k 0 (m+l) 0).
Proof.
  revert l. induction m; intro l; [constructor|].
  replace (S m+l) with (m+S l) by lia.
  eapply next; [apply park|apply IHm].
Qed.
Lemma drain_all k l o : elapsed (step v) l (reg k 0 l o) (reg k 0 0 (l+o)).
Proof.
  revert o. induction l; intro o; [constructor|].
  replace (S l+o) with (l+S o) by lia.
  eapply next; [apply drain|apply IHl].
Qed.
(* Each batch replaces eight copies and eight resets by one of each. *)
Definition saved n := match v with Batch => 14*((n-1)/8) | _ => 0 end.
Lemma div_eight n : 8*(n/8) <= n < 8*(n/8)+8.
Proof.
  pose proof (Nat.div_mod n 8 ltac:(lia)). pose proof (Nat.mod_upper_bound n 8 ltac:(lia)). lia.
Qed.
Lemma saved_bound n : saved n <= 2*n.
Proof. pose proof (div_eight (n-1)). unfold saved. destruct v; lia. Qed.
Lemma reload_loop k m o :
  elapsed (step v) (2*k+1-saved (S k)) (H ⋅ reg k m 0 o) (reg 0 (S (k+m)) 0 o).
Proof.
  revert m. induction k as [k IH] using lt_wf_ind. intro m.
  assert (Cases : (v=Batch /\ 8<=k) \/ (v=Batch -> k<8)).
  { destruct v; [right; discriminate|right; discriminate|].
    destruct (Nat.lt_ge_cases k 8); auto. }
  destruct Cases as [[B Big]|Small].
  - set (r := k-8). assert (E : k=8+r) by (unfold r; lia).
    pose proof (div_eight (S k-1)). pose proof (div_eight (S r-1)).
    replace (2*k+1-saved (S k)) with (S (S (2*r+1-saved (S r)))) by
      (unfold saved; rewrite B; lia).
    replace (k+m) with (r+(8+m)) by lia. rewrite E.
    eapply next; [apply load_eight; exact B|]. eapply next; [apply reset|apply IH; lia].
  - destruct k as [|k].
    + replace (2*0+1-saved 1) with 1 by (unfold saved; destruct v; reflexivity).
      eapply next; [apply release|constructor].
    + replace (S k+m) with (k+S m) by lia.
      replace (2*S k+1-saved (S (S k))) with (S (S (2*k+1-saved (S k)))).
      * eapply next; [apply load; exact Small|]. eapply next; [apply reset|apply IH; lia].
      * unfold saved. destruct v; [lia|lia|]. specialize (Small eq_refl).
        rewrite !Nat.div_small by lia. lia.
Qed.
Lemma reload k o : elapsed (step v) (2*k-saved k) (reg k 0 0 o) (reg 0 k 0 o).
Proof.
  destruct k; [constructor|].
  pose proof (div_eight (S k-1)).
  replace (2*S k-saved (S k)) with (S (2*k+1-saved (S k))) by
    (unfold saved; destruct v; lia).
  eapply next; [apply trigger|]. pose proof (reload_loop k 0 o) as R.
  now rewrite Nat.add_0_r in R.
Qed.
Lemma excess k x y : x=0 \/ y=0 ->
  elapsed (step v) (2*x) (reg k x 0 y) (reg k 0 0 (x+y)).
Proof.
  intros [->| ->]; [constructor|]. pose proof (park_all k x 0) as P.
  rewrite Nat.add_0_r in P. eapply timed_join; [exact P|apply drain_all|lia].
Qed.

(* Three per pair and two per excess M, minus any batch savings. *)
Lemma round k x y : x=0 \/ y=0 ->
  elapsed (step v) (3*k+2*x-saved k) (reg 0 (k+x) 0 (k+y)) (reg 0 k 0 (x+y)).
Proof.
  intro Z. pose proof (pair_all k 0 x y) as P. rewrite Nat.add_0_r in P.
  eapply timed_join; [exact P| |].
  - eapply append_time; [apply excess; exact Z|apply reload].
  - pose proof (saved_bound k). lia.
Qed.

(* Charge 5a+3b-3g; for the upper bound we need only the first reload savings. *)
Lemma euclid a b : exists t,
  t+3*Nat.gcd a b+saved (Nat.min a b) <= 5*a+3*b /\
  (v<>Batch -> t+3*Nat.gcd a b=5*a+3*b) /\
  elapsed (step v) t (reg 0 a 0 b) (pw 5 (Nat.gcd a b)).
Proof.
  remember (a+b) as n. revert a b Heqn. induction n as [n IH] using lt_wf_ind.
  intros a b E. set (k := Nat.min a b). set (x := a-k). set (y := b-k).
  assert (A : a=k+x) by (unfold k,x; lia).
  assert (B : b=k+y) by (unfold k,y; lia).
  assert (Z : x=0 \/ y=0) by (unfold k,x,y; lia).
  assert (G : Nat.gcd a b = Nat.gcd k (x+y)).
  { rewrite A, B. destruct Z as [->| ->].
    - rewrite Nat.add_0_r, (Nat.add_comm k y). apply Nat.gcd_add_diag_r.
    - rewrite !Nat.add_0_r, (Nat.add_comm k x), Nat.gcd_comm. apply Nat.gcd_add_diag_r. }
  pose proof (round k x y Z) as R. rewrite <- A, <- B in R. rewrite G.
  fold k. pose proof (saved_bound k) as D. clearbody k x y. destruct k as [|k].
  - rewrite Nat.gcd_0_l. exists (3*0+2*x). split; [lia|]. split; [lia|].
    replace (pw 5 (x+y)) with (reg 0 0 0 (x+y)) by (unfold reg; rewrite !pw_zero; ring).
    replace (saved 0) with 0 in R by (unfold saved; destruct v; reflexivity).
    now rewrite Nat.sub_0_r in R.
  - destruct (IH (S k+(x+y)) ltac:(lia) (S k) (x+y) eq_refl) as (t&C&A0&T).
    exists (3*S k+2*x-saved (S k)+t). split; [lia|]. split.
    + intro F. specialize (A0 F). unfold saved. destruct v; try contradiction; lia.
    + eapply append_time; eassumption.
Qed.
End Engine.

Open Scope nat_scope.
Definition setup v (a b : nat) :=
  match v with Eight => b | _ => 2*a-saved v a+b end.
Lemma prepare v a b : elapsed (step v) (setup v a b) (seed a b) (reg v 0 a 0 b).
Proof.
  assert (P : v<>Eight -> elapsed (step v) (2*a-saved v a+b) (seed a b) (reg v 0 a 0 b)).
  { intro E. replace (seed a b) with (reg v a 0 b 0) by
      (unfold seed,reg,K,L; destruct v; try contradiction; rewrite !pw_zero; ring).
    pose proof (drain_all v a b 0) as D. rewrite Nat.add_0_r in D.
    eapply timed_join; [exact D|apply reload|lia]. }
  destruct v; [apply P; discriminate| |apply P; discriminate].
  unfold setup. assert (I : forall t o, elapsed (step Eight) t
      (pw 2 a * pw 3 t * pw 5 o)%Z (reg Eight 0 a 0 (t+o))).
  { intro t. induction t; intro o.
    - unfold reg,M. rewrite !pw_zero, Z.mul_1_l. constructor.
    - replace (S t+o) with (t+S o) by lia.
      eapply next; [apply first_eight|apply IHt]. }
  specialize (I b 0). now rewrite pw_zero, Z.mul_1_r, Nat.add_0_r in I.
Qed.
Definition unbatched_cost v a b :=
  (match v with Eight => 5 | _ => 7 end)*a + 4*b - 3*Nat.gcd a b.
Theorem linear_gcd v a b : v<>Batch ->
  elapsed (step v) (unbatched_cost v a b) (seed a b) (pw 5 (Nat.gcd a b)) /\
  step v (pw 5 (Nat.gcd a b)) = None.
Proof.
  intro D. split; [|apply halt]. destruct (euclid v a b) as (t&_&C&T).
  specialize (C D). eapply timed_join; [apply prepare|exact T|].
  unfold unbatched_cost, setup, saved. destruct v; try contradiction; lia.
Qed.
Print Assumptions linear_gcd.

Theorem batch_gcd a b : exists t,
  2*t <= 15*Nat.max a b+43 /\
  elapsed (step Batch) t (seed a b) (pw 5 (Nat.gcd a b)) /\
  step Batch (pw 5 (Nat.gcd a b)) = None.
Proof.
  destruct (euclid Batch a b) as (t&C&_&T).
  exists (setup Batch a b+t). split.
  - pose proof (div_eight (a-1)). pose proof (div_eight (Nat.min a b-1)).
    unfold setup, saved in *. destruct (Nat.eq_dec a b) as [E|D].
    + subst b. rewrite Nat.gcd_diag in C. lia.
    + assert (Nat.gcd a b <> 0) by (intro Z; apply Nat.gcd_eq_0 in Z; lia).
      lia.
  - split; [eapply append_time; [apply prepare|exact T]|apply halt].
Qed.
Print Assumptions batch_gcd.
