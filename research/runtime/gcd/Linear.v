(* Literal integer FRACTRAN steps and exact costs for both linear GCDs. *)
From Fractran Require Import Timed Monomial.
Import ListNotations.
Open Scope Z_scope.

Inductive version := Seven | Eight.
Definition listing (v : version) : program :=
  match v with
  | Seven => [(77,26); (13,11); (7,13); (2,35); (3,7); (5,3); (13,2)]%positive
  | Eight => [(5,3); (26,77); (11,13); (2,11); (7,10); (17,2); (5,17); (11,7)]%positive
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
Qed.

Section Engine.
Variable v : version.
Definition K := match v with Seven => 2 | Eight => 7 end.
Definition M := match v with Seven => 7 | Eight => 2 end.
Definition L := match v with Seven => 3 | Eight => 17 end.
Definition H := match v with Seven => 13 | Eight => 11 end.
Definition J := match v with Seven => 11 | Eight => 13 end.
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
Lemma load k m o : step v (H * reg (S k) m 0 o) = Some (J * reg k (S m) 0 o).
Proof. tick. Qed.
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
Lemma reload_loop k m o :
  elapsed (step v) (2*k+1) (H ⋅ reg k m 0 o) (reg 0 (S (k+m)) 0 o).
Proof.
  revert m. induction k; intro m.
  - eapply next; [apply release|constructor].
  - replace (S k+m) with (k+S m) by lia.
    replace (2*S k+1) with (S (S (2*k+1))) by lia.
    eapply next; [apply load|]. eapply next; [apply reset|apply IHk].
Qed.
Lemma reload k o : elapsed (step v) (2*k) (reg k 0 0 o) (reg 0 k 0 o).
Proof.
  destruct k; [constructor|].
  replace (2*S k) with (S (2*k+1)) by lia.
  eapply next; [apply trigger|]. pose proof (reload_loop k 0 o) as R.
  now rewrite Nat.add_0_r in R.
Qed.
Lemma excess k x y : x=0 \/ y=0 ->
  elapsed (step v) (2*x) (reg k x 0 y) (reg k 0 0 (x+y)).
Proof.
  intros [->| ->]; [constructor|]. pose proof (park_all k x 0) as P.
  rewrite Nat.add_0_r in P. eapply timed_join; [exact P|apply drain_all|lia].
Qed.

(* A round pays three per matched pair and two per excess M. *)
Lemma round k x y : x=0 \/ y=0 ->
  elapsed (step v) (3*k+2*x) (reg 0 (k+x) 0 (k+y)) (reg 0 k 0 (x+y)).
Proof.
  intro Z. pose proof (pair_all k 0 x y) as P. rewrite Nat.add_0_r in P.
  eapply timed_join; [exact P| |].
  - eapply append_time; [apply excess; exact Z|apply reload].
  - lia.
Qed.

Lemma euclid a b : exists t, t+3*Nat.gcd a b=5*a+3*b /\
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
  clearbody k x y. destruct k as [|k].
  - rewrite Nat.gcd_0_l. exists (3*0+2*x). split; [lia|].
    replace (pw 5 (x+y)) with (reg 0 0 0 (x+y)) by (unfold reg; rewrite !pw_zero; ring). exact R.
  - destruct (IH (S k+(x+y)) ltac:(lia) (S k) (x+y) eq_refl) as (t&C&T).
    exists (3*S k+2*x+t). split; [lia|]. eapply append_time; eassumption.
Qed.
End Engine.

Open Scope nat_scope.
Definition setup v (a b : nat) := match v with Seven => 2*a+b | Eight => b end.
Lemma prepare v a b : elapsed (step v) (setup v a b) (seed a b) (reg v 0 a 0 b).
Proof.
  unfold setup. destruct v.
  - replace (seed a b) with (reg Seven a 0 b 0) by
      (unfold seed,reg,K,L; rewrite !pw_zero; ring).
    pose proof (drain_all Seven a b 0) as D. rewrite Nat.add_0_r in D.
    eapply timed_join; [exact D|apply reload|lia].
  - assert (I : forall t o, elapsed (step Eight) t
        (pw 2 a * pw 3 t * pw 5 o)%Z (reg Eight 0 a 0 (t+o))).
    { intro t. induction t; intro o.
      - unfold reg,M. rewrite !pw_zero, Z.mul_1_l. constructor.
      - replace (S t+o) with (t+S o) by lia.
        eapply next; [apply first_eight|apply IHt]. }
    specialize (I b 0). now rewrite pw_zero, Z.mul_1_r, Nat.add_0_r in I.
Qed.
Definition cost v a b :=
  (match v with Seven => 7 | Eight => 5 end)*a + 4*b - 3*Nat.gcd a b.
Theorem linear_gcd v a b :
  elapsed (step v) (cost v a b) (seed a b) (pw 5 (Nat.gcd a b)) /\
  step v (pw 5 (Nat.gcd a b)) = None.
Proof.
  split; [|apply halt]. destruct (euclid v a b) as (t&C&T).
  eapply timed_join; [apply prepare|exact T|]. unfold cost, setup. destruct v; lia.
Qed.
Print Assumptions linear_gcd.
