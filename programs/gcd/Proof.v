From Fractran Require Import Timed.
From Stdlib Require Import Znumtheory Bool.
Import ListNotations.
Open Scope Z_scope.

Definition listing : program :=
  [(26,77); (39,35); (7,13); (2,7); (11,6); (5,2); (5,3); (7,11)]%positive.
Definition step := guest listing.
Definition data x y m d :=
  Zpower_nat 2 x * Zpower_nat 3 y * Zpower_nat 11 m * Zpower_nat 5 d.
Definition seed x y := Zpower_nat 2 x * Zpower_nat 3 y.

(* Divisibility tactics adapted from the Fibonacci entry. *)
Lemma miss a d tail x p : Z.pos d mod p = 0 -> 1 < p ->
  rel_prime p (x * Z.pos a) -> guest ((a,d)::tail) x = guest tail x.
Proof.
  intros D P G. cbn [guest]. destruct (_ =? 0) eqn:H; [|reflexivity].
  apply Z.eqb_eq, Z.mod_divide in H; [|lia].
  apply Z.mod_divide in D; [|lia].
  assert (p | 1) as Q.
  { eapply Gauss; [rewrite Z.mul_1_r; eapply Z.divide_trans; eassumption|assumption]. }
  apply Z.divide_1_r_nonneg in Q; lia.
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
Ltac skip p :=
  rewrite (miss _ _ _ _ p) by
    (first [reflexivity | lia | unfold data; repeat rewrite Zpower_nat_0_r;
      repeat first [apply rel_prime_mult | apply coprime_power];
      apply Zgcd_1_rel_prime; reflexivity]).
Ltac fire := apply hit; unfold data; repeat rewrite Zpower_nat_succ_r;
  repeat rewrite Zpower_nat_0_r; ring.

Lemma match_pair a b m : step (data (S a) (S b) m 0) = Some (data a b (S m) 0).
Proof. unfold step, listing. skip 7. skip 7. skip 13. skip 7. fire. Qed.
Lemma left_unit a m d : step (data (S a) 0 m d) = Some (data a 0 m (S d)).
Proof. unfold step, listing. skip 7. skip 7. skip 13. skip 7. skip 3. fire. Qed.
Lemma right_unit b m d : step (data 0 (S b) m d) = Some (data 0 b m (S d)).
Proof. unfold step, listing. skip 7. skip 7. skip 13. skip 7. skip 2. skip 2. fire. Qed.
Lemma final d : step (data 0 0 0 d) = None.
Proof.
  unfold step, listing. skip 7. skip 7. skip 13. skip 7.
  skip 2. skip 2. skip 3. skip 11. reflexivity.
Qed.
Lemma start m d : step (data 0 0 (S m) d) = Some (7 * data 0 0 m d).
Proof.
  unfold step, listing. skip 7. skip 7. skip 13. skip 7.
  skip 2. skip 2. skip 3. fire.
Qed.
Lemma copy_min a m d : step (7 * data a 0 (S m) d) = Some (13 * data (S a) 0 m d).
Proof. unfold step, listing. fire. Qed.
Lemma copy_diff a b d : step (7 * data a b 0 (S d)) = Some (13 * data a (S b) 0 d).
Proof. unfold step, listing. skip 11. fire. Qed.
Lemma reset a b m d : step (13 * data a b m d) = Some (7 * data a b m d).
Proof. unfold step, listing. skip 7. skip 7. fire. Qed.
Lemma release a b : step (7 * data a b 0 0) = Some (data (S a) b 0 0).
Proof. unfold step, listing. skip 11. skip 5. skip 13. fire. Qed.

Open Scope nat_scope.
Local Notation "k ⋅ x" := (Z.mul k x) (at level 40, left associativity).
Lemma compare_all a b m : a = 0 \/ b = 0 ->
  elapsed step (a+b) (data a b m 0) (data 0 0 m (a+b)).
Proof.
  assert (L : forall x d, elapsed step x (data x 0 m d) (data 0 0 m (x+d))).
  { induction x; intro d; [constructor|]. replace (S x+d) with (x+S d) by lia.
    eapply next; [apply left_unit|apply IHx]. }
  assert (R : forall x d, elapsed step x (data 0 x m d) (data 0 0 m (x+d))).
  { induction x; intro d; [constructor|]. replace (S x+d) with (x+S d) by lia.
    eapply next; [apply right_unit|apply IHx]. }
  intros [->| ->]; eapply retime.
  - replace (0+b) with (b+0) by lia. apply R.
  - lia.
  - apply L.
  - lia.
Qed.
Lemma compare_offset k a b m : a = 0 \/ b = 0 ->
  elapsed step (k+(a+b)) (data (k+a) (k+b) m 0) (data 0 0 (k+m) (a+b)).
Proof.
  intro H. revert m. induction k; intro m; [exact (compare_all a b m H)|].
  replace (S k+m) with (k+S m) by lia.
  eapply next; [apply match_pair|apply IHk].
Qed.
Lemma restore_diff a b d :
  elapsed step (2*d+1) (7 ⋅ data a b 0 d) (data (S a) (d+b) 0 0).
Proof.
  revert b. induction d; intro b.
  - eapply next; [apply release|constructor].
  - replace (S d+b) with (d+S b) by lia. replace (2*S d+1) with (S (S (2*d+1))) by lia.
    eapply next; [apply copy_diff|]. eapply next; [apply reset|apply IHd].
Qed.
Lemma restore_min m d a :
  elapsed step (2*m+(2*d+1)) (7 ⋅ data a 0 m d) (data (S (m+a)) d 0 0).
Proof.
  revert a. induction m; intro a.
  - rewrite <- (Nat.add_0_r d) at 3. apply restore_diff.
  - replace (S m+a) with (m+S a) by lia.
    replace (2*S m+(2*d+1)) with (S (S (2*m+(2*d+1)))) by lia.
    eapply next; [apply copy_min|]. eapply next; [apply reset|apply IHm].
Qed.
(* Twice the sharp worst-case time for a fixed maximum M>0. *)
Definition worst2 m := 3*m*(m+1)+2.
Lemma worst_next p m t : p<m -> 2*t<=worst2 p -> 2*(3*m+t)<=worst2 m.
Proof.
  intros L U. unfold worst2 in *.
  pose proof (Nat.mul_le_mono p (m-1) (p+1) m ltac:(lia) ltac:(lia)).
  destruct m; [lia|]. rewrite Nat.sub_1_r in H. cbn [Nat.pred] in H. nia.
Qed.
Definition bounds a b t :=
  let m := Nat.max a b in (Nat.min a b=0 -> t=m) /\ m<=t /\ 2*t<=worst2 m /\
  (Nat.min a b=1 -> 2*t=worst2 m).
Lemma euclid a b : exists t, bounds a b t /\
  elapsed step t (data a b 0 0) (data 0 0 0 (Nat.gcd a b)).
Proof.
  remember (a+b) as n. revert a b Heqn. induction n as [n IH] using lt_wf_ind.
  intros a b E. set (k := Nat.min a b). set (x := a-k). set (y := b-k).
  assert (A : a=k+x) by (unfold x,k; lia).
  assert (B : b=k+y) by (unfold y,k; lia).
  assert (Z : x=0 \/ y=0) by (unfold x,y,k; lia).
  assert (G : Nat.gcd a b = Nat.gcd k (x+y)).
  { rewrite A, B. destruct Z as [->| ->].
    - rewrite Nat.add_0_r, (Nat.add_comm k y). apply Nat.gcd_add_diag_r.
    - rewrite !Nat.add_0_r, (Nat.add_comm k x), Nat.gcd_comm. apply Nat.gcd_add_diag_r. }
  assert (M : Nat.max a b=k+(x+y)) by lia.
  assert (K : Nat.min a b=k) by reflexivity.
  pose proof (compare_offset k x y 0 Z) as P. rewrite Nat.add_0_r in P.
  rewrite <- A, <- B in P. rewrite G. clearbody x y k. destruct k as [|k].
  - exists (x+y). split.
    + unfold bounds,worst2. rewrite M,K. split; [lia|]. split; [lia|]. split; [nia|lia].
    + rewrite Nat.gcd_0_l. exact P.
  - destruct (IH (S k+(x+y)) ltac:(lia) (S k) (x+y) eq_refl) as (t&L&T).
    exists (3*(S k+(x+y))+t). split.
    + unfold bounds,worst2 in L |- *. rewrite M,K. clear - L. split; [lia|].
      destruct L as [Axis L]. destruct (Nat.eq_dec (x+y) 0) as [D|D].
      * specialize (Axis ltac:(lia)). rewrite D in Axis |- *. rewrite Nat.max_0_r in Axis.
        subst t. split; [lia|]. split; [nia|intros;nia].
      * assert (Nat.max (S k) (x+y) < S k+(x+y)) by lia.
        destruct L as [L [U Sharp]]. split; [lia|]. split; [exact (worst_next _ _ _ H U)|].
        intro J. specialize (Sharp ltac:(lia)).
        replace (Nat.max (S k) (x+y)) with (x+y) in Sharp by lia. nia.
    + eapply timed_join; [exact P| |].
      * eapply next; [apply start|]. eapply append_time.
        -- apply restore_min.
        -- rewrite Nat.add_0_r. exact T.
      * lia.
Qed.
Theorem gcd_correct a b :
  runs step (seed a b) (Zpower_nat 5 (Nat.gcd a b)) /\
  step (Zpower_nat 5 (Nat.gcd a b)) = None.
Proof.
  destruct (euclid a b) as (t&_&R). apply erase_time in R. pose proof (final (Nat.gcd a b)) as F.
  unfold data in R,F. rewrite !Zpower_nat_0_r, !Z.mul_1_r, !Z.mul_1_l in R,F.
  split; assumption.
Qed.
Print Assumptions gcd_correct.
Theorem gcd_runtime a b : exists t, bounds a b t /\ stops step t (seed a b).
Proof.
  destruct (euclid a b) as (t&B&T). exists t. split; [exact B|].
  replace (seed a b) with (data a b 0 0) by (unfold seed,data; rewrite !Zpower_nat_0_r; ring).
  eapply stop_time; [exact T|apply final].
Qed.
Print Assumptions gcd_runtime.

(* Lower bound, part I: the bounded-strip obstruction. In this section the
   machine and its encoding are abstract. No bound on the number or size of
   the instructions is needed. *)
Open Scope Z_scope.
Section Determinism.
Context {S : Type} (f : S -> option S).
Lemma terminal_unique x u v : runs f x u -> runs f x v ->
  f u = None -> f v = None -> u = v.
Proof.
  intro R. revert v. induction R; intros v P N M; inversion P; subst;
    try congruence. eapply IHR; [|exact N|exact M]. congruence.
Qed.
Lemma terminal_prefix x u v : runs f x u -> runs f x v -> f v = None -> runs f u v.
Proof.
  intros R. induction R; intros P N; [assumption|]. inversion P; subst; [congruence|].
  apply IHR; [congruence|assumption].
Qed.
Lemma no_return x u : runs f x u -> f u = None -> ~advances f x x.
Proof.
  intros R N P. assert (halts f x) as [k K].
  { apply (prefix_equiv _ _ _ R). exists 0%nat. constructor. exact N. }
  revert K. induction k as [k IH] using lt_wf_ind. intro K.
  destruct (discard_positive _ _ _ _ P K) as [j [J H]]. eauto.
Qed.
End Determinism.

Lemma small_multiple b d : (b | d) -> Z.abs d < b -> d=0.
Proof.
  intros D B. destruct (Z.eq_dec d 0); [assumption|].
  apply <-Z.divide_abs_r in D. apply <-Z.abs_pos in n.
  pose proof (Z.divide_pos_le _ _ n D). lia.
Qed.

Section Strip.
Context {S : Type} (f : S -> option S) (input : Z -> Z -> S)
        (out : Z -> S) (cell : Z -> Z -> Z -> S).
Variables p q r M K : Z.
Hypotheses (Q : 0 < q) (R : 0 < r) (bound : 0 <= M)
  (inject : forall a b, out a = out b -> a=b)
  (nonfinal : forall x y w g, 0 < x -> cell x y w <> out g)
  (spec : forall a b, 0 <= a -> 0 <= b ->
     runs f (input a b) (out (Z.gcd a b)) /\ f (out (Z.gcd a b))=None).

(* For sufficiently large a, b and a+pb, the state is translated by the
   same offsets, independently of a and b. *)
Record offset := Off { dx : Z; dy : Z; small : Z }.
Definition high n a b := n <= a /\ n <= b /\ n <= a+p*b.
Definition at_off t a b := cell (a+p*b+dx t) (q*b+dy t) (small t).
Definition reached t := 0 <= small t <= M /\ exists n, forall a b,
  high n a b -> runs f (input a (r*b)) (at_off t a b).
Definition after t u := exists n, forall a b,
  high n a b -> advances f (at_off t a b) (at_off u a b).
Definition key t := (small t, dy t mod q).

Lemma lower n m a b : n <= m -> high m a b -> high n a b.
Proof. unfold high. lia. Qed.
Lemma large n D : exists a b, high n a b /\ 0 <= a /\ 0 <= b /\
  (r*b | a) /\ D < r*b.
Proof.
  set (b := Z.abs n + Z.abs D + 1).
  assert (B : n <= b /\ D < b /\ 0 < b) by (unfold b; lia).
  exists ((1+Z.abs p)*(r*b)), b. unfold high. repeat split; try nia.
  exists (1+Z.abs p). reflexivity.
Qed.
Lemma after_trans t u v : after t u -> after u v -> after t v.
Proof.
  intros [n H] [m I]. exists (Z.max n m). intros a b L.
  destruct (H a b (lower _ _ _ _ (Z.le_max_l _ _) L)) as [x [F G]].
  destruct (I a b (lower _ _ _ _ (Z.le_max_r _ _) L)) as [y [J Y]].
  exists x. split; [assumption|]. eapply concat; [exact G|]. eapply more; eassumption.
Qed.

Lemma distinct t u : reached t -> reached u -> after t u -> key t <> key u.
Proof.
  intros [_ [n H]] [_ [m I]] [l J] E.
  unfold key in E. injection E as W V. rewrite !Z.mod_eq in V by lia.
  set (db := dy t / q - dy u / q). set (da := dx t - dx u - p*db).
  assert (Y : q*db = dy t - dy u) by (unfold db; nia).
  set (h := Z.max m 0).
  destruct (large (Z.max (Z.max l n) (Z.max (h-da) (Z.max (h-db) (h-da-p*db))))
                  (Z.abs da+Z.abs (r*db))) as (a&b&L&A&B&D&T).
  assert (H1 : high n a b) by (unfold high in *; lia).
  assert (H2 : high h (a+da) (b+db)).
  { clear -L. unfold high in *. rewrite Z.mul_add_distr_l. lia. }
  assert (H3 : high l a b) by (unfold high in *; lia).
  clear L. specialize (H a b H1). specialize (I _ _ (lower m _ _ _ (Z.le_max_l _ _) H2)).
  assert (C : at_off u (a+da) (b+db) = at_off t a b).
  { unfold at_off. f_equal; [unfold da; ring|nia|symmetry; assumption]. }
  rewrite C in I.
  destruct (spec a (r*b) A ltac:(nia)) as [G N].
  destruct (spec (a+da) (r*(b+db)) ltac:(unfold high, h in H2; lia)
                  ltac:(apply Z.mul_nonneg_nonneg; unfold high, h in H2;lia)) as [G' N'].
  pose proof (terminal_prefix _ _ _ _ H G N) as P.
  pose proof (terminal_prefix _ _ _ _ I G' N') as P'.
  pose proof (inject _ _ (terminal_unique _ _ _ _ P P' N N')) as U.
  destruct D as [d D]. rewrite (Z.gcd_comm a), D, (Z.mul_comm d),
    Z.gcd_mul_diag_l in U by nia.
  rewrite <- (Z.mul_comm d), <- D in U.
  assert (DA : da=0).
  { apply (small_multiple (r*b)); [|lia].
    replace da with (a+da-a) by ring. apply Z.divide_sub_r.
    - rewrite U. apply Z.gcd_divide_l.
    - exists d. assumption. }
  assert (DB : r*db=0).
  { apply (small_multiple (r*b)); [|lia].
    replace (r*db) with (r*(b+db)-r*b) by ring. apply Z.divide_sub_r.
    - rewrite U at 1. apply Z.gcd_divide_r.
    - apply Z.divide_refl. }
  specialize (J a b H3). apply (no_return _ _ _ P N).
  replace (at_off t a b) with (at_off u a b) at 2; [exact J|].
  replace (a+da) with a in C by lia. replace (b+db) with b in C by nia. exact C.
Qed.

Hypothesis stable : forall w, 0 <= w <= M ->
  (forall x y, K <= x -> K <= y -> f (cell x y w) = None) \/
  exists i j z, 0 <= z <= M /\ forall x y, K <= x -> K <= y ->
    f (cell x y w) = Some (cell (x+i) (y+j) z).

Lemma successor t : reached t -> exists u, reached u /\ after t u.
Proof.
  intros [W [n H]]. set (m := Z.max 0 (Z.max n (Z.max (Z.max K 0+1-dx t) (K-dy t)))).
  assert (L : forall a b, high m a b -> high n a b /\ K <= a+p*b+dx t /\
    0 < a+p*b+dx t /\ K <= q*b+dy t).
  { unfold high, m. intros. repeat split; nia. }
  destruct (stable _ W) as [D|(i&j&z&Z0&E)].
  - destruct (large m 0) as (a&b&P&A&B&_).
    destruct (L _ _ P) as (T&X&U&Y). destruct (spec a (r*b) A ltac:(nia)) as [G N].
    exfalso. eapply nonfinal; [exact U|].
    eapply terminal_unique; [apply H; exact T|exact G|apply D; assumption|exact N].
  - exists (Off (dx t+i) (dy t+j) z).
    assert (J : forall a b, high m a b ->
      f (at_off t a b) = Some (at_off (Off (dx t+i) (dy t+j) z) a b)).
    { intros a b P. destruct (L _ _ P) as (_&X&_&Y).
      unfold at_off. cbn [dx dy small]. rewrite !Z.add_assoc. apply E; assumption. }
    split; [split; [exact Z0|]|]; exists m; intros a b P.
    + eapply concat; [apply H; apply L; exact P|]. eapply more; [apply J; assumption|constructor].
    + eexists. split; [apply J; assumption|constructor].
Qed.
Definition key_dec (a b : Z*Z) : {a=b}+{a<>b}.
Proof. decide equality; apply Z.eq_dec. Defined.
Lemma exhaust (l : list (Z*Z)) t : reached t ->
  (forall u, reached u -> after t u -> In (key u) l) -> False.
Proof.
  remember (length l) as n. revert l t Heqn. induction n as [n IH] using lt_wf_ind.
  intros l t N H L. destruct (successor _ H) as (u&U&A).
  eapply (IH (length (remove key_dec (key u) l))) with (l := remove key_dec (key u) l) (t := u);
    [subst n; apply remove_length_lt, L; assumption|reflexivity|exact U|].
  intros v V B. apply in_in_remove.
  - intros E. exact (distinct _ _ U V B (eq_sym E)).
  - apply L; [assumption|eapply after_trans; eassumption].
Qed.
Definition interval n := map Z.of_nat (seq 0 (Z.to_nat n)).
Lemma interval_in x n : 0 <= x < n -> In x (interval n).
Proof.
  intro X. unfold interval. apply in_map_iff. exists (Z.to_nat x). split;
    [lia|apply in_seq; lia].
Qed.
Lemma strip_impossible : reached (Off 0 0 0) -> False.
Proof.
  intro H. eapply exhaust with (l := list_prod (interval (M+1)) (interval q)); [exact H|].
  intros u [W _] _. apply in_prod; apply interval_in; [lia|apply Z.mod_pos_bound; assumption].
Qed.
End Strip.

(* Exponent semantics: one row adds its signed valuations if the result is
   componentwise nonnegative. First consider just the three named primes. *)
Record tri := T { x : Z; y : Z; z : Z }.
Definition plus u v := T (x u+x v) (y u+y v) (z u+z v).
Definition legal u := (0 <=? x u) && (0 <=? y u) && (0 <=? z u).
Fixpoint choose (P : list tri) (s : tri) :=
  match P with
  | [] => None
  | h :: l => if legal (plus s h) then Some (plus s h) else choose l s
  end.
Definition xy u := T (y u) (x u) (z u).
Definition yz u := T (x u) (z u) (y u).
Lemma swap f P s :
  (forall u v, plus (f u) (f v) = f (plus u v)) ->
  (forall u, legal (f u) = legal u) ->
  choose (map f P) (f s) = option_map f (choose P s).
Proof.
  intros A B. induction P as [|h P IH]; [reflexivity|].
  cbn [map choose]. rewrite A,B,IH. destruct (legal _); reflexivity.
Qed.
Definition answer g := T 0 0 g.
Definition correct3 P := forall a b, 0 <= a -> 0 <= b ->
  runs (choose P) (T a b 0) (answer (Z.gcd a b)) /\
  choose P (answer (Z.gcd a b)) = None.
Lemma swap_inputs P : correct3 P -> correct3 (map xy P).
Proof.
  assert (E : forall s, choose (map xy P) (xy s) = option_map xy (choose P s)).
  { intros s. apply swap; [reflexivity|]. intro u. unfold legal, xy; cbn [x y z].
    rewrite (Bool.andb_comm (0 <=? y u)). reflexivity. }
  assert (H : forall s t, runs (choose P) s t -> runs (choose (map xy P)) (xy s) (xy t)).
  { induction 1; [constructor|]. eapply more; [rewrite E,H; reflexivity|exact IHruns]. }
  intros C a b A B. rewrite Z.gcd_comm. destruct (C b a B A) as [J K].
  split; [exact (H _ _ J)|]. specialize (E (answer (Z.gcd b a))). rewrite K in E. exact E.
Qed.
Definition within K h := -K <= x h <= K /\ -K <= y h <= K /\ -K <= z h <= K.
Lemma finite_bounds P : exists K, 0 < K /\ Forall (within K) P.
Proof.
  induction P as [|h P [n [H I]]]; [exists 1; split; [lia|constructor]|].
  exists (n+Z.abs (x h)+Z.abs (y h)+Z.abs (z h)). split; [lia|].
  constructor; [unfold within; lia|]. eapply Forall_impl; [|exact I]. unfold within. intros; lia.
Qed.
Definition uniform (f : tri -> option tri) (cell : Z -> Z -> Z -> tri) K w L :=
  (forall a b, K <= a -> K <= b -> f (cell a b w) = None) \/
  exists i j c, 0 <= c <= L /\ forall a b, K <= a -> K <= b ->
    f (cell a b w) = Some (cell (a+i) (b+j) c).
Lemma uniform_tail P K w : Forall (within K) P ->
  uniform (choose P) T K w (w+K).
Proof.
  intro F. induction F as [|h P H F IH]; [left; reflexivity|].
  unfold within in H. destruct (Z_le_gt_dec 0 (w+z h)) as [C|C].
  - right. exists (x h),(y h),(w+z h). split; [lia|]. intros a b A B.
    cbn [choose]; unfold legal,plus; cbn [x y z]. repeat match goal with |- context [0 <=? ?i] => rewrite (proj2 (Z.leb_le 0 i) ltac:(lia)) end. reflexivity.
  - assert (E : forall a b, choose (h::P) (T a b w) = choose P (T a b w)).
    { intros a b. cbn [choose]; unfold legal,plus; cbn [x y z]. rewrite (proj2 (Z.leb_gt 0 (w+z h)) ltac:(lia)), Bool.andb_false_r.
      reflexivity. }
    unfold uniform in *. setoid_rewrite E. exact IH.
Qed.
Lemma uniform_top h P K w : Forall (within K) (h::P) -> z h <= 0 ->
  0 <= w <= 2*K -> uniform (choose (h::P)) T K w (2*K).
Proof.
  intros F Z0 W. destruct (Z_lt_ge_dec w K).
  - destruct (uniform_tail _ _ w F) as [N|(i&j&c&C&D)]; [left; exact N|].
    right. exists i,j,c. split; [lia|exact D].
  - inversion F; subst. unfold within in *. right. exists (x h),(y h),(w+z h).
    split; [lia|]. intros a b A B. cbn [choose]; unfold legal,plus; cbn [x y z].
    repeat match goal with |- context [0 <=? ?i] => rewrite (proj2 (Z.leb_le 0 i) ltac:(lia)) end. reflexivity.
Qed.
Lemma sweep h P a b d : y h < 0 -> 0 < z h -> 0 <= b -> 0 <= d ->
  0 <= a -> 0 <= a+x h*b ->
  runs (choose (h::P)) (T a (-y h*b) d) (T (a+x h*b) 0 (d+z h*b)).
Proof.
  intros Y Z0 B. revert a d. pattern b. apply Zlt_0_ind; [clear b B; intros b IH B a d D A L | exact B].
  destruct (Z.eq_dec b 0) as [->|N].
  - rewrite !Z.mul_0_r, !Z.add_0_r. constructor.
  - eapply more with (t := T (a+x h) (-y h*(b-1)) (d+z h)).
    + cbn [choose]. unfold legal,plus. cbn [x y z].
      repeat match goal with |- context [0 <=? ?i] => rewrite (proj2 (Z.leb_le 0 i) ltac:(nia)) end.
      replace (-y h*b+y h) with (-y h*(b-1)) by ring. reflexivity.
    + replace (a+x h*b) with ((a+x h)+x h*(b-1)) by ring.
      replace (d+z h*b) with ((d+z h)+z h*(b-1)) by ring. apply IH; nia.
Qed.
Lemma no_down h P : y h < 0 -> ~correct3 (h::P).
Proof.
  intros Y C. destruct (finite_bounds (h::P)) as [K [H F]].
  destruct (Z_le_gt_dec (z h) 0) as [Z0|Z0].
  - eapply (strip_impossible _ (fun a b => T a b 0) answer T 0 1 1 (2*K) K);
      [lia|lia|unfold answer; intros; congruence|unfold answer; intros ? ? ? ? ? E; inversion E; lia|exact C|intros w W; exact (uniform_top _ _ _ _ F Z0 W)|].
    split; [cbn [small];lia|]. exists 0. intros a b _. unfold at_off; cbn [dx dy small].
    rewrite Z.mul_0_l, !Z.mul_1_l, !Z.add_0_r. constructor.
  - eapply (strip_impossible _ (fun a b => T a b 0) answer (fun a b c => T a c b)
             (x h) (z h) (-y h) (2*K) K);
      [lia|lia|unfold answer; intros; congruence|unfold answer; intros ? ? ? ? ? E; inversion E; lia|exact C| |].
    + assert (V : Forall (within K) (yz h::map yz P)).
      { change (Forall (within K) (map yz (h::P))). rewrite Forall_map.
        eapply Forall_impl; [|exact F]. unfold within,yz. cbn [x y z]. intros; lia. }
      assert (E : forall a b c, choose (yz h::map yz P) (T a b c) =
                         option_map yz (choose (h::P) (T a c b))).
      { intros a b c. apply (swap yz (h::P) (T a c b)); [reflexivity|].
        intro u. unfold legal,yz. cbn [x y z]. rewrite <- !andb_assoc, (andb_comm (0 <=? z u)).
        reflexivity. }
      intros w W. destruct (uniform_top _ _ _ _ V ltac:(unfold yz; cbn [z]; lia) W) as [N|(i&j&c&L&D)].
      * left. intros a b A B. specialize (N a b A B). rewrite E in N. destruct (choose _ _); [discriminate|reflexivity].
      * right. exists i,j,c. split; [exact L|]. intros a b A B.
        specialize (D a b A B). rewrite E in D. destruct (choose _ _) as [[a' b' c']|];
          [inversion D; reflexivity|discriminate].
    + split; [cbn [small];lia|]. exists 0. intros a b [A [B D]]. unfold at_off; cbn [dx dy small].
      rewrite !Z.add_0_r. rewrite <- (Z.add_0_l (z h*b)). apply sweep; lia.
Qed.
Theorem scratch_required P : ~correct3 P.
Proof.
  intros C. destruct P as [|h P].
  - destruct (C 1 0 ltac:(lia) ltac:(lia)) as [R _]. inversion R; discriminate.
  - destruct (Z_lt_ge_dec (y h) 0) as [Y|Y]; [exact (no_down _ _ Y C)|].
    destruct (Z_lt_ge_dec (x h) 0) as [X|X].
    + exact (no_down (xy h) _ X (swap_inputs _ C)).
    + destruct (C (Z.abs (z h)) 0 ltac:(lia) ltac:(lia)) as [_ N].
      cbn [choose] in N. unfold legal,plus,answer in N. cbn [x y z] in N.
      rewrite Z.gcd_0_r in N.
      repeat match type of N with context [0 <=? ?i] => rewrite (proj2 (Z.leb_le 0 i) ltac:(lia)) in N end.
      discriminate.
Qed.
Print Assumptions scratch_required.

(* Lower bound, part II: arbitrary scratch primes. A valuation vector is a
   triple for 2,3,5 and an arbitrary sequence for all remaining primes.
   Even infinite support need not be excluded for the lower bound. *)
Record vec := V { main : tri; aux : nat -> Z }.
Definition clean s := forall i, aux s i = 0.
Definition raw a b := V (T a b 0) (fun _ => 0).
Definition enabled s u := legal (plus (main s) (main u)) = true /\
  forall i, 0 <= aux s i + aux u i.
Definition move s u t := main t = plus (main s) (main u) /\
  forall i, aux t i = aux s i + aux u i.
Definition stuck P s := Forall (fun u => ~enabled s u) P.
Inductive computes (P : list vec) (g : Z) : vec -> Prop :=
| stop_at s : main s = answer g -> clean s -> stuck P s -> computes P g s
| take_at s l u r t : P = l ++ u :: r -> stuck l s -> enabled s u -> move s u t ->
    computes P g t -> computes P g s.
Definition solves P := forall a b, 0 <= a -> 0 <= b -> computes P (Z.gcd a b) (raw a b).

Lemma project_skip l r s : Forall clean l -> clean s -> stuck l s ->
  choose (map main (l++r)) (main s) = choose (map main r) (main s).
Proof.
  intros F C. induction F as [|u l U F IH]; [reflexivity|].
  intro S. inversion S as [|? ? N L]; subst. cbn [app map choose].
  destruct (legal _) eqn:E; [|auto]. exfalso. apply N. split; [assumption|].
  intro i. rewrite C,U. lia.
Qed.
Lemma project P s g : Forall clean P -> clean s -> computes P g s ->
  runs (choose (map main P)) (main s) (answer g) /\ choose (map main P) (answer g) = None.
Proof.
  intros F C R. revert C. induction R as [s E _ N|s l u r t E N [H _] [M A] _ IH]; intro C.
  - rewrite <- E. split; [constructor|].
    rewrite <- (app_nil_r P). exact (project_skip _ [] s F C N).
  - rewrite E in F. apply Forall_app in F as [L U]. inversion U; subst.
    destruct IH as [I J].
    + intro i. rewrite A,C. unfold clean in *. rewrite (Forall_inv U i). reflexivity.
    + split; [|exact J]. eapply more; [|exact I]. rewrite (project_skip _ _ _ L C N).
      cbn [map choose]. rewrite H,M. reflexivity.
Qed.
Lemma uses_scratch P : solves P -> ~Forall clean P.
Proof.
  intros S F. apply (scratch_required (map main P)).
  intros a b A B. exact (project P (raw a b) _ F (fun _ => eq_refl) (S a b A B)).
Qed.

Definition dot s t := x s*x t+y s*y t+z s*z t.
Definition cross s t := T (y s*z t-z s*y t) (z s*x t-x s*z t) (x s*y t-y s*x t).
Definition nonzero t := x t<>0 \/ y t<>0 \/ z t<>0.
Lemma perpendicular s t : exists c, nonzero c /\ dot c s=0 /\ dot c t=0.
Proof.
  destruct (Z.eq_dec (x s*y t-y s*x t) 0) as [E|N].
  2: { exists (cross s t). unfold nonzero,dot,cross. cbn [x y z].
       split; [auto|split; ring]. }
  destruct (Z.eq_dec (x s) 0) as [X|X]; destruct (Z.eq_dec (y s) 0) as [Y|Y].
  1: { destruct (Z.eq_dec (x t) 0) as [A|A].
    + exists (T 1 0 0). unfold nonzero,dot. cbn [x y z]. intuition nia.
    + exists (T (y t) (-x t) 0). unfold nonzero,dot. cbn [x y z]. intuition nia. }
  all: exists (T (y s) (-x s) 0); unfold nonzero,dot; cbn [x y z]; intuition nia.
Qed.
Lemma short_perp l : (length l <= 2)%nat -> exists c, nonzero c /\ Forall (fun t => dot c t=0) l.
Proof.
  destruct l as [|s [|t [|u l]]]; cbn; intro B; [| | |lia].
  - exists (T 1 0 0). split; [left; discriminate|constructor].
  - destruct (perpendicular s s) as (c&H&A&_). exists c. split; [assumption|auto].
  - destruct (perpendicular s t) as (c&H&A&B0). exists c. split; [assumption|auto].
Qed.

Definition form c i k s := dot c (main s) + k*aux s i.
Lemma conserved P g s c i k : Forall (fun u => form c i k u=0) P ->
  computes P g s -> form c i k s=z c*g.
Proof.
  intros F D. induction D as [s E C _|s l u r t E _ _ [M A] _ IH].
  - unfold form,dot. rewrite E,C. unfold answer. cbn [x y z]. ring.
  - rewrite E, Forall_forall in F. specialize (F u (in_or_app l (u::r) u (or_intror (or_introl eq_refl)))).
    unfold form,dot in *. rewrite M,A in IH. unfold plus in IH. cbn [x y z] in IH. nia.
Qed.
Lemma no_invariant P c i k : solves P -> Forall (fun u => form c i k u=0) P -> ~nonzero c.
Proof.
  intros S F. pose proof (conserved _ _ _ _ _ _ F (S 1 0 ltac:(lia) ltac:(lia))) as A.
  pose proof (conserved _ _ _ _ _ _ F (S 0 1 ltac:(lia) ltac:(lia))) as B.
  pose proof (conserved _ _ _ _ _ _ F (S 1 1 ltac:(lia) ltac:(lia))) as D.
  unfold form,dot,raw,nonzero in *. cbn [main aux x y z] in *.
  change (Z.gcd 1 1) with 1 in D. change (Z.gcd 1 0) with 1 in A.
  change (Z.gcd 0 1) with 1 in B. nia.
Qed.

(* Three or fewer rows, with three independent projections: no additional
   column that vanishes on every completed word can be nonzero on a row. *)
Section Rank.
Variables (proj : vec -> tri) (extra : vec -> Z).
Definition eliminate h u :=
  T (extra h*x (proj u)-extra u*x (proj h))
    (extra h*y (proj u)-extra u*y (proj h))
    (extra h*z (proj u)-extra u*z (proj h)).
Lemma rigid P : (length P <= 3)%nat ->
  (forall c k, Forall (fun u => dot c (proj u) + k*extra u=0) P -> ~nonzero c) ->
  forall h, In h P -> extra h=0.
Proof.
  intros L S h H. destruct (Z.eq_dec (extra h) 0) as [E|E]; [exact E|].
  apply in_split in H as (l&r&->). rewrite length_app in L. cbn in L.
  destruct (short_perp (map (eliminate h) (l++r)) ltac:(rewrite length_map, length_app; lia))
    as (c&C&D).
  set (w := T (extra h*x c) (extra h*y c) (extra h*z c)).
  exfalso. apply (S w (-dot c (proj h))).
  - rewrite Forall_map, Forall_forall in D. rewrite Forall_forall. intros u U.
    apply in_app_or in U. destruct U as [U|[<-|U]].
    + specialize (D u (in_or_app l r u (or_introl U))).
      unfold eliminate,dot,w in *. cbn [x y z] in *. nia.
    + unfold dot,w. cbn [x y z]. ring.
    + specialize (D u (in_or_app l r u (or_intror U))).
      unfold eliminate,dot,w in *. cbn [x y z] in *. nia.
  - unfold nonzero,w in *. cbn [x y z]. nia.
Qed.
End Rank.
Theorem global_lower_bound P : solves P -> (4 <= length P)%nat.
Proof.
  intros S. destruct (le_lt_dec 4 (length P)) as [L|L]; [exact L|].
  exfalso. apply (uses_scratch P S). rewrite Forall_forall. intros h H i.
  eapply (rigid main (fun u => aux u i) P ltac:(lia)); [|exact H].
  intros c k. apply no_invariant, S.
Qed.
Print Assumptions global_lower_bound.

(* Sharp bound for a comparison followed by a single trigger and a
   higher-priority reload. Only the balance equations of the reload words
   are used. The first resource combines Y and O; the remaining resources
   are arbitrary markers. aux 0 is the comparison counter, not a marker. *)
Definition left u := x (main u).
Definition right u := y (main u).
Definition resource u i := match i with
  | O => right u + z (main u)
  | S j => aux u (S j)
  end.
Fixpoint total (f : vec -> Z) l := match l with
  | [] => 0
  | h::r => f h + total f r
  end.
Definition reload H U := forall m d, 0 < m -> 0 <= d -> exists w,
  Forall (fun u => In u H) w /\ total left w=m-left U /\ total right w=d-right U /\
  forall i, total (fun u => resource u i) w = -resource U i.
Definition costs H := forall u, In u H -> exists j, resource u j < 0.

(* Only the two unit axes and their sum are needed to bound the
   comparison block. The minimum counter drops out of this projection. *)
Definition comparison_word C a b d := exists w,
  Forall (fun u => In u C) w /\ total left w = -a /\ total right w = -b /\
  total (fun u => z (main u)) w = d.
Lemma comparison_balance C a b d c : comparison_word C a b d ->
  Forall (fun t => dot c t=0) (map main C) -> -a*x c - b*y c + d*z c = 0.
Proof.
  intros (w&W&A&B&D) F. rewrite Forall_map, Forall_forall in F.
  rewrite <- A. replace (b*y c) with (-(total right w)*y c) by (rewrite B; ring).
  rewrite <- D. clear A B D. induction W as [|h l H W IH]; cbn [total]; [ring|].
  specialize (F h H). unfold dot in F. unfold left,right in *. nia.
Qed.
Lemma comparison_size C : comparison_word C 1 0 1 -> comparison_word C 0 1 1 ->
  comparison_word C 1 1 0 -> (3 <= length C)%nat.
Proof.
  intros A B D. destruct (le_lt_dec 3 (length C)); [assumption|].
  destruct (short_perp (map main C) ltac:(rewrite length_map; lia)) as (c&N&F).
  pose proof (comparison_balance _ _ _ _ _ A F).
  pose proof (comparison_balance _ _ _ _ _ B F).
  pose proof (comparison_balance _ _ _ _ _ D F). unfold nonzero in N. lia.
Qed.

Section Compare.
Variables (H : list vec) (U : vec) (i : nat).
Hypotheses (R : reload H U) (G : costs H)
           (N : forall j, 0 <= resource U j) (I : 0 < resource U i).
Definition projection u := T (left u) (right u) (resource u i).
Definition imbalance j u := resource U i * resource u j - resource U j * resource u i.
Lemma word_form j c k m d : 0 < m -> 0 <= d ->
  Forall (fun u => dot c (projection u) + k * imbalance j u = 0) H ->
  x c*(m-left U) + y c*(d-right U) - z c*resource U i=0.
Proof.
  intros M D A. destruct (R m d M D) as [w [W [L [B C]]]].
  assert (E : x c*total left w + y c*total right w + z c*total (fun u => resource u i) w +
      k*(resource U i * total (fun u => resource u j) w -
         resource U j * total (fun u => resource u i) w)=0).
  { clear L B C. rewrite Forall_forall in A. induction W as [|h l F W IH].
    - cbn [total]; ring.
    - specialize (A h F). unfold dot,projection,imbalance in A. cbn [x y z] in A.
      cbn [total]. nia. }
  rewrite L,B,!C in E. nia.
Qed.
Lemma proportional : (length H <= 3)%nat -> forall j u, In u H -> imbalance j u=0.
Proof.
  intros L j. apply (rigid projection _ H L).
  intros c k A. pose proof (word_form j c k 1 0 ltac:(lia) ltac:(lia) A).
  pose proof (word_form j c k 2 0 ltac:(lia) ltac:(lia) A).
  pose proof (word_form j c k 1 1 ltac:(lia) ltac:(lia) A). unfold nonzero.
  assert (x c=0) by nia. assert (y c=0) by nia. nia.
Qed.
Lemma reload_size : (4 <= length H)%nat.
Proof.
  destruct (le_lt_dec 4 (length H)) as [L|L]; [lia|].
  assert (E : forall u, In u H -> resource u i < 0).
  { intros u A. destruct (G u A) as [j B].
    pose proof (proportional ltac:(lia) j u A) as P. unfold imbalance in P.
    specialize (N j). nia. }
  assert (F : exists K, 0 <= K /\ forall u, In u H -> left u <= K).
  { clear. induction H as [|h l [k [B J]]].
    - exists 0. split; [lia|contradiction].
    - exists (Z.max k (left h)). split; [lia|].
      intros u [<-|A]; [lia|specialize (J u A); lia]. }
  destruct F as [K [B J]]. set (m := 1+Z.abs (left U)+K*resource U i).
  destruct (R m 0 ltac:(unfold m; nia) ltac:(lia)) as [w [W [A [_ C]]]].
  assert (D : total left w + K*total (fun u => resource u i) w <= 0).
  { clear A C. induction W as [|h l V W IH]; cbn [total]; [lia|].
    specialize (E h V). specialize (J h V). nia. }
  rewrite A,C in D. unfold m in D. nia.
Qed.
Theorem comparison_lower_bound C : comparison_word C 1 0 1 -> comparison_word C 0 1 1 ->
  comparison_word C 1 1 0 -> (8 <= length H + length C + 1)%nat.
Proof.
  intros A B D. pose proof (comparison_size C A B D). pose proof reload_size. lia.
Qed.
End Compare.
Print Assumptions comparison_lower_bound.
