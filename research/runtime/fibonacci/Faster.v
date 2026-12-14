(* Research variant of programs/fibonacci/Proof.v using the same integer semantics. *)
From Fractran Require Import Semantics.
From Stdlib Require Import Znumtheory.
Import ListNotations.
Open Scope Z_scope.

Definition listing : program :=
  [(7844067,500000); (500,1617); (1,210); (441,250); (11,3); (5250000,1)]%positive.
Definition step := guest listing.
Definition pair a b := Zpower_nat 2 a * Zpower_nat 3 b.
Definition data a b c := pair a b * Zpower_nat 11 c.
Definition hidden x := forall a b, x <> pair a b.

(* A failed guard can be witnessed by just a factor p of the denominator.
   Even if p=49, we can put a single available 7 in k. *)
Lemma miss a d tail x p k z :
  Z.pos d mod p = 0 -> p <> 0 -> k mod p <> 0 ->
  x * Z.pos a = z * k -> rel_prime p z ->
  guest ((a,d)::tail) x = guest tail x.
Proof.
  intros D P K E G. cbn [guest]. destruct (_ =? 0) eqn:H; [|reflexivity].
  apply Z.eqb_eq, Z.mod_divide in H; [|lia].
  apply Z.mod_divide in D; [|assumption]. rewrite E in H.
  exfalso. apply K, Z.mod_divide; [assumption|].
  eapply Gauss; [eapply Z.divide_trans; eassumption|assumption].
Qed.

Lemma hit a d tail x y : x * Z.pos a = y * Z.pos d ->
  guest ((a,d)::tail) x = Some y.
Proof.
  intros E. cbn [guest]. rewrite E, Z.mod_mul, Z.div_mul by lia. reflexivity.
Qed.

Lemma coprime_power p q n : rel_prime p q -> rel_prime p (Zpower_nat q n).
Proof.
  intros H. induction n as [|n IH].
  - rewrite Zpower_nat_0_r. apply Zgcd_1_rel_prime, Z.gcd_1_r.
  - rewrite Zpower_nat_succ_r. now apply rel_prime_mult.
Qed.

Ltac coprime :=
  unfold data, pair; repeat rewrite Zpower_nat_0_r;
  repeat first [apply rel_prime_mult | apply coprime_power];
  apply Zgcd_1_rel_prime; reflexivity.
Ltac skip_factor p k x :=
  match goal with
  | |- guest ((?a,_)::_) _ = _ =>
    rewrite (miss _ _ _ _ p k (x * Z.pos a)) by
      first [reflexivity | discriminate | solve [ring] | coprime]
  end.
Ltac skip p := match goal with |- guest _ ?x = _ => skip_factor p 1 x end.
Ltac skip_at p :=
  match goal with |- guest _ (?k * ?x) = _ => skip_factor p k x end.
Ltac fire := apply hit; unfold data, pair;
  repeat rewrite Zpower_nat_succ_r; repeat rewrite Zpower_nat_0_r; ring.

(* Store the threes. The first loop copies twos into threes;
   only the last loop increments both output registers. *)
Lemma store_unit a b c : step (data a (S b) c) = Some (data a b (S c)).
Proof. unfold step, listing. skip 5. skip 7. skip 5. skip 5. fire. Qed.
Lemma start_copy a c : step (data a 0 c) = Some (5250000 * data a 0 c).
Proof. unfold step, listing. skip 5. skip 7. skip 5. skip 5. skip 3. fire. Qed.

Lemma copy_unit a b c :
  step (5250000 * data (S a) b c) = Some (1361367 * data a b (S (S c))).
Proof. unfold step, listing. fire. Qed.
Lemma reset_first a b c : step (1361367 * data a b (S c)) = Some (4630500 * data a b c).
Proof. unfold step, listing. skip_at 15625. fire. Qed.
Lemma reset_second a b c : step (4630500 * data a b (S c)) = Some (5250000 * data a (S b) c).
Proof. unfold step, listing. skip_at 15625. fire. Qed.
Lemma turn b c : step (5250000 * data 0 b c) = Some (25000 * data 0 b c).
Proof. unfold step, listing. skip_at 32. skip_at 49. fire. Qed.

Lemma prepare a b c : step (25000 * data a b c) = Some (44100 * data a b c).
Proof. unfold step, listing. skip_at 15625. skip 7. skip 7. fire. Qed.
Lemma return_unit a b c : step (44100 * data a b (S c)) = Some (25000 * data (S a) (S b) c).
Proof. unfold step, listing. skip_at 15625. fire. Qed.
Lemma drain a b : step (44100 * data a b 0) = Some (210 * data a b 0).
Proof. unfold step, listing. skip_at 15625. skip 11. fire. Qed.
Lemma finish a b : step (210 * data a b 0) = Some (pair a b).
Proof. unfold step, listing. skip_at 15625. skip 11. fire. Qed.

Lemma not_multiple p x : 1 < p -> rel_prime p x -> ~ (p | x).
Proof.
  intros P C D. assert (p | 1).
  { eapply Gauss; [rewrite Z.mul_1_r; exact D|exact C]. }
  apply Z.divide_1_r_nonneg in H; lia.
Qed.

Ltac hide p :=
  intros i j E; apply (not_multiple p (pair i j));
  [lia | coprime | rewrite <- E; apply Z.divide_factor_l].
Lemma marked p k x : 1 < p -> p = 5 \/ p = 7 -> k mod p = 0 -> hidden (k*x).
Proof.
  intros P E D i j H. apply (not_multiple p (pair i j));
    [assumption | destruct E as [->| ->]; coprime |].
  rewrite <- H. apply Z.divide_mul_l, Z.mod_divide; lia.
Qed.
Ltac marker := first [solve [apply (marked 5); [lia|left; reflexivity|reflexivity]]
                     |solve [apply (marked 7); [lia|right; reflexivity|reflexivity]]].
Lemma stored a b c : hidden (data a b (S c)).
Proof.
  unfold data. rewrite Zpower_nat_succ_r, Z.mul_shuffle3. hide 11.
Qed.

(* A nonempty path with no observable state strictly inside. *)
Inductive block : nat -> Z -> Z -> Prop :=
| last x y : step x = Some y -> block 1 x y
| prefix n x y z : step x = Some y -> hidden y -> block n y z -> block (S n) x z.

Lemma join m n x y z : block m x y -> hidden y -> block n y z -> block (m+n) x z.
Proof.
  intros H. induction H; intros Hh Hn; cbn [Nat.add]; econstructor; eauto.
Qed.

Open Scope nat_scope.
Definition cost a b := 3*a + 3*b + 5.
Local Notation "k ⋅ x" := (Z.mul k x) (at level 40, left associativity).

Lemma return_all c a b :
  block (2*c+3) (25000 ⋅ data a b c) (pair (a+c) (b+c)).
Proof.
  revert a b. induction c as [|c IH]; intros a b.
  - rewrite !Nat.add_0_r. eapply prefix; [apply prepare | marker |].
    eapply prefix; [apply drain | marker | apply last, finish].
  - replace (2*S c+3) with (S (S (2*c+3))) by lia.
    replace (a+S c) with (S a+c) by lia. replace (b+S c) with (S b+c) by lia.
    eapply prefix; [apply prepare | marker |].
    eapply prefix; [apply return_unit | marker | apply IH].
Qed.

Lemma copy_all a b c :
  block (3*a+1) (5250000 ⋅ data a b c) (25000 ⋅ data 0 (b+a) c).
Proof.
  revert b. induction a as [|a IH]; intro b.
  - rewrite Nat.add_0_r. apply last, turn.
  - replace (3*S a+1) with (S (S (S (3*a+1)))) by lia.
    replace (b+S a) with (S b+a) by lia.
    eapply prefix; [apply copy_unit | marker |].
    eapply prefix; [apply reset_first | marker |].
    eapply prefix; [apply reset_second | marker | apply IH].
Qed.

Lemma store_all a b c :
  block (b+1) (data a b c) (5250000 ⋅ data a 0 (c+b)).
Proof.
  revert c. induction b as [|b IH]; intro c.
  - rewrite Nat.add_0_r. apply last, start_copy.
  - replace (c+S b) with (S c+b) by lia.
    eapply prefix; [apply store_unit | apply stored | apply IH].
Qed.

Theorem round a b : block (cost a b) (pair a b) (pair b (a+b)).
Proof.
  replace (cost a b) with (b+1 + (3*a+1 + (2*b+3))) by (unfold cost; lia).
  replace (pair a b) with (data a b 0) by (unfold data; rewrite Zpower_nat_0_r; ring).
  eapply join; [apply store_all | marker |].
  eapply join; [apply copy_all | marker | exact (return_all b 0 a)].
Qed.

Lemma pair_injective a b c d : pair a b = pair c d -> a=c /\ b=d.
Proof.
  unfold pair. revert c. induction a as [|a IH]; intros [|c] E;
    repeat rewrite Zpower_nat_succ_r in E; repeat rewrite Zpower_nat_0_r in E;
    repeat rewrite Z.mul_1_l in E.
  - rewrite !Zpower_nat_Z in E. apply Z.pow_inj_r in E; lia.
  - exfalso. apply (not_multiple 2 (Zpower_nat 3 b)); [lia | coprime |].
    rewrite E, <- Z.mul_assoc. apply Z.divide_factor_l.
  - exfalso. apply (not_multiple 2 (Zpower_nat 3 d)); [lia | coprime |].
    rewrite <- E, <- Z.mul_assoc. apply Z.divide_factor_l.
  - rewrite <- !Z.mul_assoc in E. specialize (IH c ltac:(lia)). lia.
Qed.

Fixpoint run (n : nat) (x : Z) : option Z :=
  match n with
  | 0 => Some x
  | S k => match step x with Some y => run k y | None => None end
  end.

Lemma run_add n m x : run (n+m) x =
  match run n x with Some y => run m y | None => None end.
Proof.
  revert x. induction n; intro x; cbn [run Nat.add]; [reflexivity|].
  destruct (step x); auto.
Qed.

Lemma block_runs n x y : block n x y -> run n x = Some y.
Proof. induction 1; cbn [run]; now rewrite H. Qed.

Lemma no_extra n x y : block n x y ->
  forall k, 0 < k < n -> forall a b, run k x <> Some (pair a b).
Proof.
  induction 1; intros [|k] K a b; try lia.
  cbn [run]. rewrite H. destruct k.
  - cbn [run]. intros E. inversion E. eapply H0; eassumption.
  - apply IHblock; lia.
Qed.

Fixpoint fib (n : nat) : nat :=
  match n with
  | 0 => 0
  | 1 => 1
  | S (S k as m) => fib k + fib m
  end.
Fixpoint tick (n : nat) : nat :=
  match n with
  | 0 => 0
  | S k => tick k + cost (fib k) (fib (S k))
  end.

Theorem tick_closed n : tick n + 6 = 3*fib (S (S (S n))) + 5*n.
Proof.
  induction n; [reflexivity|].
  change (tick n + cost (fib n) (fib (S n)) + 6 =
    3*(fib (S (S n))+fib (S (S (S n)))) + 5*S n).
  unfold cost. change (fib (S (S n))) with (fib n+fib (S n)). lia.
Qed.
Print Assumptions tick_closed.
Theorem time_saved n : tick n + 2*fib (S (S n)) + 6 =
    3*fib (S n) + 5*fib (S (S n)) + 5*n.
Proof.
  pose proof (tick_closed n) as H.
  change (fib (S (S (S n)))) with (fib (S n)+fib (S (S n))) in H. lia.
Qed.
Print Assumptions time_saved.

Lemma at_tick n : run (tick n) 3 = Some (pair (fib n) (fib (S n))).
Proof.
  induction n as [|n IH]; [reflexivity|].
  cbn [tick]. rewrite run_add, IH. exact (block_runs _ _ _ (round (fib n) (fib (S n)))).
Qed.

Lemma locate t : exists n, tick n <= t < tick (S n).
Proof.
  induction t as [|t [n K]].
  - exists 0. cbn. lia.
  - destruct (Nat.eq_dec (S t) (tick (S n))) as [->|N].
    + exists (S n). cbn [tick]. unfold cost. lia.
    + exists n. lia.
Qed.

Theorem never_stops t : exists x, run t 3 = Some x.
Proof.
  destruct (locate t) as [n K]. pose proof (at_tick (S n)) as H.
  replace (tick (S n)) with (t + (tick (S n) - t)) in H by lia.
  rewrite run_add in H. destruct (run t 3); [eauto|discriminate].
Qed.

Theorem fibonacci_outputs t a b :
  run t 3 = Some (pair a b) <->
  exists n, t = tick n /\ a = fib n /\ b = fib (S n).
Proof.
  split; [intro E|intros (n & -> & -> & ->); apply at_tick].
  destruct (locate t) as [n K]. destruct (Nat.eq_dec t (tick n)) as [->|N].
  - rewrite at_tick in E. injection E as E. apply pair_injective in E. destruct E as [<- <-]. exists n; repeat split.
  - exfalso. replace t with (tick n + (t - tick n)) in E by lia.
    rewrite run_add, at_tick in E.
    assert (L : 0 < t - tick n < cost (fib n) (fib (S n))) by (cbn [tick] in K; lia).
    exact (no_extra _ _ _ (round (fib n) (fib (S n))) _ L a b E).
Qed.

Print Assumptions round.
Print Assumptions never_stops.
Print Assumptions fibonacci_outputs.
