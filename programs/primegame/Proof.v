From Fractran Require Import Semantics.
From Stdlib Require Import Znumtheory.
Import ListNotations.
Open Scope Z_scope.

Definition eight : program :=
  [(27,1886500); (26950,9); (507,26950); (5,39039);
   (42,13); (766584,1375); (1,2); (4719,1)]%positive.
Definition step := guest eight.

(* Log the positive powers at the sources of steps. The final integer of
   a path is the first integer not yet inspected. *)
Definition quiet x := forall e, 0 < e -> x <> 10^e.
Inductive path : Z -> Z -> list Z -> Z -> Prop :=
| stay x : path 0 x [] x
| skip t x y z l : quiet x -> step x = Some y -> path t y l z -> path (t+1) x l z
| emit t e y z l : 0 < e -> step (10^e) = Some y -> path t y l z ->
                   path (t+1) (10^e) (e::l) z.

Lemma join a b x y z l m : path a x l y -> path b y m z -> path (a+b) x (l++m) z.
Proof.
  induction 1; cbn [app]; intro T; [now rewrite Z.add_0_l| |];
    replace (t+1+b) with (t+b+1) by lia; eauto using path.
Qed.
Lemma prefix a b x y z l : path a x [] y -> path b y l z -> path (a+b) x l z.
Proof. apply (join _ _ _ _ _ [] l). Qed.
Lemma priced a b t x y z l : path a x [] y -> path b y l z -> a+b=t -> path t x l z.
Proof. intros P Q <-. eapply prefix; eassumption. Qed.

Lemma missing p x : 1 < p -> rel_prime p x -> ~(p | x).
Proof.
  intros P G D. apply Zgcd_1_rel_prime in G.
  assert (p | 1) by (rewrite <-G; apply Z.gcd_greatest; auto using Z.divide_refl).
  apply Z.divide_1_r in H. lia.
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

(* Check an entire box of input integers x*t, where t is coprime to q.
   A rejected denominator has a factor gcd(d,q) which already fails at x
   and cannot be supplied by t. None means the certificate did not work. *)
Fixpoint check (g:program) (q x:Z) : option Z :=
  match g with
  | [] => None
  | (a,b)::tail =>
    let z := x * Z.pos a in let d := Z.pos b in
    if z mod d =? 0 then Some (z/d) else
    if z mod Z.gcd d q =? 0 then None else check tail q x
  end.
Lemma check_sound g q x y t : rel_prime q t -> check g q x = Some y ->
  guest g (x*t) = Some (y*t).
Proof.
  intros G. induction g as [|[a b] tail IH]; [discriminate|].
  cbn [check guest]. set (d:=Z.pos b). set (z:=x*Z.pos a).
  assert (D : d<>0) by (unfold d;lia).
  replace (x*t*Z.pos a) with (t*z) by (unfold z; ring).
  destruct (z mod d =? 0) eqn:E.
  - intros H. inversion H; subst y. apply Z.eqb_eq, Z.mod_divide in E; [|assumption].
    assert (t*z mod d = 0) by (apply Z.mod_divide; [assumption|apply Z.divide_mul_r;exact E]).
    rewrite H0,Z.eqb_refl,Z.divide_div_mul_exact by assumption. now rewrite Z.mul_comm.
  - destruct (z mod Z.gcd d q =? 0) eqn:M; [discriminate|].
    destruct (t*z mod d =? 0) eqn:J; [|exact IH].
    apply Z.eqb_eq, Z.mod_divide in J; [|assumption]. exfalso. apply Z.eqb_neq in M. apply M.
    apply Z.mod_divide.
    + intros F. pose proof (Z.gcd_divide_l d q) as [k K]. rewrite F in K. nia.
    + apply Gauss with t.
      * eapply Z.divide_trans; [apply Z.gcd_divide_l|exact J].
      * eapply rel_prime_div; [exact G|apply Z.gcd_divide_r].
Qed.

(* The word checker also requires a non-output factor at every source. *)
Definition marker x := Z.gcd x (3*7*11*13).
Fixpoint block (fuel:nat) (q x:Z) : option Z :=
  match fuel with
  | O => Some x
  | S k => if 1 <? marker x then
             match check eight q x with Some y => block k q y | None => None end
           else None
  end.
Lemma block_sound fuel q x y t : rel_prime q t -> block fuel q x = Some y ->
  path (Z.of_nat fuel) (x*t) [] (y*t).
Proof.
  intros G. revert x. induction fuel as [|k IH]; intros x; cbn [block].
  - intros H. inversion H; apply stay.
  - destruct (1 <? marker x) eqn:M; [|discriminate].
    destruct (check eight q x) eqn:J; [|discriminate]. intros H.
    rewrite Nat2Z.inj_succ. unfold Z.succ.
    eapply skip; [|apply (check_sound _ _ _ _ _ G J)|now apply IH].
    apply marked with (marker x).
    + now apply Z.ltb_lt.
    + apply Z.divide_mul_l, Z.gcd_divide_l.
    + eapply rel_prime_div; [|apply Z.gcd_divide_r]. apply Zgcd_1_rel_prime. reflexivity.
Qed.

Definition M a b f d := 2^a * 5^b * 11^f * 13^d.
Definition W a b f d x y := M a b f d * 7^x * 3^y.
(* For fixed coordinates take their maximal denominator exponents;
   for free coordinates use zero. The control coordinates are fixed. *)
Definition mask a b f d := 2^a * 5^b * 11^f * 13^d * 7^3 * 3^2.
Ltac coprime :=
  try unfold M; repeat rewrite Z.pow_0_r;
  repeat first [apply rel_prime_mult | apply rp_pow; [|lia] | apply Zgcd_1_rel_prime; reflexivity].
Ltac scale := unfold W,M; repeat rewrite Z.pow_add_r by lia; ring.
Ltac box n q t lo hi :=
  match goal with |- path _ ?u [] ?v =>
    replace u with (lo*t) by scale; replace v with (hi*t) by scale;
    apply (block_sound n q); [coprime|vm_compute;reflexivity]
  end.

(* 5212323: load another unit of the dividend. *)
Lemma load_unit b f d : 0<=b -> 0<=f -> 0<=d ->
  path 7 (W 0 (1+b) (2+f) (1+d) 0 1) [] (W 0 b (2+f) (4+d) 0 1).
Proof.
  intros. box 7%nat (mask 2 0 0 0) (M 0 b f d) (W 0 1 2 1 0 1) (W 0 0 2 4 0 1).
Qed.

(* 5234: the first pair. *)
Lemma first_pair f d : 0<=f -> 0<=d ->
  path 4 (W 0 0 (2+f) (4+d) 0 1) [] (W 1 1 (1+f) (3+d) 0 0).
Proof.
  intros. box 4%nat (mask 2 3 0 0) (M 0 0 f d) (W 0 0 2 4 0 1) (W 1 1 1 3 0 0).
Qed.

(* 54: any subsequent pair. *)
Lemma pair_unit a b f d : 0<=a -> 0<=b -> 0<=f -> 0<=d ->
  path 2 (W a (1+b) (1+f) (3+d) 0 0) [] (W (1+a) (2+b) f d 0 0).
Proof.
  intros. box 2%nat (mask 0 0 0 0) (M a b f d) (W 0 1 1 3 0 0) (W 1 2 0 0 0 0).
Qed.

(* 552121, 22121, 22123234: begin, iterate and finish a reload. *)
Lemma open_reload a b d : 0<=a -> 0<=b -> 0<=d ->
  path 6 (W (2+a) (2+b) 0 (3+d) 0 0) [] (W (2+a) b 0 (1+d) 0 4).
Proof.
  intros. box 6%nat (mask 0 0 1 0) (M a b 0 d) (W 2 2 0 3 0 0) (W 2 0 0 1 0 4).
Qed.
Lemma reload_unit a b f d : 0<=a -> 0<=b -> 0<=f -> 0<=d ->
  path 5 (W (1+a) b f (1+d) 0 4) [] (W a b (1+f) (1+d) 0 4).
Proof.
  intros. box 5%nat (mask 0 0 0 0) (M a b f d) (W 1 0 0 1 0 4) (W 0 0 1 1 0 4).
Qed.
Lemma close_reload b f d : 0<=b -> 0<=f -> 0<=d ->
  path 8 (W 0 b (2+f) (1+d) 0 4) [] (W 0 (2+b) (2+f) (3+d) 0 0).
Proof.
  intros. box 8%nat (mask 2 0 0 0) (M 0 b f d) (W 0 0 2 1 0 4) (W 0 2 2 3 0 0).
Qed.

(* 6, (21221 or 22121), 221232345323: a failed trial. *)
Lemma open_next a b f : 0<=a -> 0<=b -> 0<=f ->
  path 1 (W (1+a) (3+b) (1+f) 0 0 0) [] (W (4+a) b f 2 1 4).
Proof.
  intros. box 1%nat (mask 0 0 0 2) (M a b f 0) (W 1 3 1 0 0 0) (W 4 0 0 2 1 4).
Qed.
Lemma next_unit a b f : 0<=a -> 0<=b -> 0<=f ->
  path 5 (W (1+a) b f 2 1 4) [] (W a b (1+f) 2 1 4).
Proof.
  intros. destruct (Z.eq_dec b 0) as [->|N].
  - box 5%nat (mask 0 3 0 2) (M a 0 f 0) (W 1 0 0 2 1 4) (W 0 0 1 2 1 4).
  - replace b with (1+(b-1)) by lia.
    box 5%nat (mask 0 0 0 2) (M a (b-1) f 0) (W 1 1 0 2 1 4) (W 0 1 1 2 1 4).
Qed.
Lemma close_next b f : 0<=b -> 0<=f ->
  path 12 (W 0 b (4+f) 2 1 4) [] (W 0 b (3+f) 7 0 1).
Proof.
  intros. box 12%nat (mask 2 0 0 2) (M 0 b f 0) (W 0 0 4 2 1 4) (W 0 0 3 7 0 1).
Qed.

Definition answer a b := W a b 0 0 0 0.
Lemma clear_step a b : 0<=a -> 1<=b -> step (answer (a+1) b) = Some (answer a b).
Proof.
  intros. unfold answer. replace b with (1+(b-1)) by lia.
  replace (W (a+1) (1+(b-1)) 0 0 0 0) with (10*M a (b-1) 0 0) by scale.
  replace (W a (1+(b-1)) 0 0 0 0) with (5*M a (b-1) 0 0) by scale.
  apply (check_sound eight (mask 0 0 1 2)); [coprime|vm_compute;reflexivity].
Qed.
Lemma start_step b : 1<=b -> step (answer 0 b) = Some (W 0 b 2 1 0 1).
Proof.
  intros. unfold answer. replace b with (1+(b-1)) by lia.
  replace (W 0 (1+(b-1)) 0 0 0 0) with (5*M 0 (b-1) 0 0) by scale.
  replace (W 0 (1+(b-1)) 2 1 0 1) with ((5*4719)*M 0 (b-1) 0 0) by scale.
  apply (check_sound eight (mask 2 0 1 2)); [coprime|vm_compute;reflexivity].
Qed.

(* Glue the boxes by linear arithmetic on exponents. *)
Lemma endpoints t x y x' y' : path t x' [] y' -> x=x' -> y=y' -> path t x [] y.
Proof. now intros H -> ->. Qed.
Ltac align H := apply (endpoints _ _ _ _ _ H); f_equal; lia.

Definition ready n d k := W 0 (n-k) d (3*k-2) 0 1.
Definition count n d a b := W a b (d-a) (3*(n-b)) 0 0.
Definition trial n d := count n d 1 1.

Lemma prepare n d k : 2<=d<=n -> 1<=k<=n -> path (7*(n-k)+4) (ready n d k) [] (trial n d).
Proof.
  intros D K. remember (n-k) as fuel eqn:F. revert k F K.
  induction fuel as [i IH] using (well_founded_ind (Z.lt_wf 0)). intros k F K.
  destruct (Z.eq_dec k n) as [->|N].
  - replace (7*i+4) with 4 by lia. unfold ready, trial, count.
    align (first_pair (d-2) (3*n-6) ltac:(lia) ltac:(lia)).
  - eapply priced with (y:=ready n d (k+1)) (a:=7).
    + unfold ready. align (load_unit (n-k-1) (d-2) (3*k-3) ltac:(lia) ltac:(lia) ltac:(lia)).
    + apply (IH (i-1) ltac:(lia) (k+1)); lia.
    + lia.
Qed.

(* The two five-instruction transfers share the same induction. *)
Lemma transfer b h x : 0<=b -> ((1<=h /\ x=0) \/ (h=2 /\ x=1)) ->
  forall a f, 0<=a -> 0<=f -> path (5*a) (W a b f h x 4) [] (W 0 b (a+f) h x 4).
Proof.
  intros B H a. induction a as [a IH] using (well_founded_ind (Z.lt_wf 0)). intros f A F.
  destruct (Z.eq_dec a 0) as [->|N]; [rewrite Z.add_0_l; apply stay|].
  eapply priced with (a:=5) (y:=W (a-1) b (1+f) h x 4).
  - destruct H as [[D ->]|[-> ->]].
    + align (reload_unit (a-1) b f (h-1) ltac:(lia) B F ltac:(lia)).
    + align (next_unit (a-1) b f ltac:(lia) B F).
  - replace (a+f) with (a-1+(1+f)) by lia. apply (IH (a-1));lia.
  - lia.
Qed.

Lemma reload n d b : 2<=d<=b -> b<n -> path (14+5*d) (count n d d b) [] (count n d 0 b).
Proof.
  intros D B. unfold count.
  eapply priced with (a:=6) (y:=W d (b-2) 0 (3*(n-b)-2) 0 4).
  - align (open_reload (d-2) (b-2) (3*(n-b)-3) ltac:(lia) ltac:(lia) ltac:(lia)).
  - eapply prefix; [apply transfer; [lia|left;lia|lia|lia]|].
    align (close_reload (b-2) (d-2) (3*(n-b)-3) ltac:(lia) ltac:(lia) ltac:(lia)).
  - lia.
Qed.
Lemma pair n d a b : 0<=a<d -> 1<=b<n ->
  path 2 (count n d a b) [] (count n d (a+1) (b+1)).
Proof.
  intros A B. unfold count.
  align (pair_unit a (b-1) (d-a-1) (3*(n-b)-3) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
Qed.
Lemma next_divisor n d a : 1<=a<d -> d<n ->
  path (7*n+5*a+11) (count n d a n) [] (trial n (d+1)).
Proof.
  intros A D. unfold count.
  eapply priced with (a:=1) (y:=W (a+3) (n-3) (d-a-1) 2 1 4).
  - align (open_next (a-1) (n-3) (d-a-1) ltac:(lia) ltac:(lia) ltac:(lia)).
  - eapply prefix; [apply transfer; [lia|right;lia|lia|lia]|].
    eapply prefix with (y:=ready n (d+1) 3); [|apply prepare;lia].
    unfold ready. align (close_next (n-3) (d-2) ltac:(lia) ltac:(lia)).
  - lia.
Qed.

(* Counting preserves d | b-a. Keep a=d, rather than zero, at the
   end of a full block; reload only if there is more to count. *)
Lemma division n d a b : 2<=d<=n -> 1<=a<=d -> a<=b<=n -> (d | b-a) ->
  exists e r, 1<=e<=d /\ 0<=r /\ r*d+e=a+n-b /\ (d | n-e) /\
    path (2*(n-b)+(14+5*d)*r) (count n d a b) [] (count n d e n).
Proof.
  intros D. remember (n-b) as fuel eqn:F. revert a b F.
  induction fuel as [i IH] using (well_founded_ind (Z.lt_wf 0)). intros a b F A B K.
  destruct (Z.eq_dec b n) as [->|N].
  - exists a,0. split; [exact A|]. split; [lia|]. split; [lia|]. split; [exact K|].
    replace (2*i+(14+5*d)*0) with 0 by lia. apply stay.
  - destruct (Z.eq_dec a d) as [->|G].
    + assert (Q : (d | b+1-1)).
      { replace (b+1-1) with (b-d+d) by lia. auto using Z.divide_add_r,Z.divide_refl. }
      destruct (IH (i-1) ltac:(lia) 1 (b+1) ltac:(lia) ltac:(lia) ltac:(lia) Q)
        as (e&r&A'&R&E&J&T).
      exists e,(r+1). split; [exact A'|]. split; [lia|]. split; [nia|]. split; [exact J|].
      eapply priced; [apply reload;lia| |].
      * eapply prefix; [apply (pair n d 0 b);lia|exact T].
      * ring.
    + assert (Q : (d | b+1-(a+1))) by (replace (b+1-(a+1)) with (b-a) by lia; exact K).
      destruct (IH (i-1) ltac:(lia) (a+1) (b+1) ltac:(lia) ltac:(lia) ltac:(lia) Q)
        as (e&r&A'&R&E&J&T).
      exists e,r. split; [exact A'|]. split; [lia|]. split; [lia|]. split; [exact J|].
      eapply priced; [apply pair;lia|exact T|ring].
Qed.

Lemma search n d fuel : 2<=d<=n -> fuel=n-d ->
  (forall k, 1<k<d -> ~(k | n)) ->
  exists f t, d<=f<=n /\ (f | n) /\ (forall k, 1<k<f -> ~(k | n)) /\
    n*(f-d+1)<=t<=32*n*(f-d+1) /\ path t (trial n d) [] (answer f n).
Proof.
  revert d. induction fuel as [fuel IH] using (well_founded_ind (Z.lt_wf 0)).
  intros d D F L. assert (Z0 : (d | 1-1)) by (rewrite Z.sub_diag; apply Z.divide_0_r).
  destruct (division n d 1 1 D ltac:(lia) ltac:(lia) Z0) as (e&r&A&R&E&J&T).
  set (u:=2*(n-1)+(14+5*d)*r) in *.
  assert (U : n<=u<=14*n) by (unfold u; nia).
  destruct (Z.eq_dec e d) as [->|G].
  - exists d,u. split; [lia|]. split.
    + replace n with (n-d+d) by lia. auto using Z.divide_add_r, Z.divide_refl.
    + split; [assumption|]. split; [nia|]. unfold count in T.
      rewrite !Z.sub_diag, Z.mul_0_r in T. exact T.
  - assert (K : ~(d | n)).
    { intros P. assert (d | e) by (replace e with (n-(n-e)) by lia;auto using Z.divide_sub_r).
      apply Z.divide_pos_le in H; lia. }
    assert (d<>n) by (intros ->; apply K,Z.divide_refl).
    assert (N : forall k, 1<k<d+1 -> ~(k | n)).
    { intros k Range. destruct (Z.eq_dec k d) as [->|Ne]; [assumption|apply L; lia]. }
    destruct (IH (fuel-1) ltac:(lia) (d+1) ltac:(lia) ltac:(lia) N) as (f&t&B&P&M&C&V).
    exists f,(u+(7*n+5*e+11+t)). split; [lia|]. split; [assumption|]. split; [assumption|].
    split; [nia|]. eapply prefix; [exact T|]. eapply prefix; [apply next_divisor;lia|exact V].
Qed.

Lemma diagonal n : answer n n = 10^n.
Proof.
  unfold answer,W,M. rewrite !Z.pow_0_r, !Z.mul_1_r, <- Z.pow_mul_l. reflexivity.
Qed.
Lemma off_diagonal a n : 0<=a<n -> quiet (answer a n).
Proof.
  intros A e E K. unfold answer,W,M in K. rewrite !Z.pow_0_r, !Z.mul_1_r in K.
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
Proof. unfold answer,W,M. rewrite !Z.pow_0_r. ring. Qed.
Lemma clear a n : 0<=a<n -> path a (answer a n) [] (5^n).
Proof.
  induction a as [a IH] using (well_founded_ind (Z.lt_wf 0)). intros A.
  destruct (Z.eq_dec a 0) as [->|G]; [rewrite cleared; apply stay|].
  replace a with (a-1+1) at 1 2 by lia. eapply skip.
  - apply off_diagonal; lia.
  - apply clear_step; lia.
  - apply IH; lia.
Qed.
Lemma start n : 2<=n -> path (7*n-2) (5^(n-1)) [] (trial n 2).
Proof.
  intros. rewrite <-cleared. replace (7*n-2) with (7*(n-1)+4+1) by lia.
  eapply skip; [apply off_diagonal;lia|apply start_step;lia|].
  apply (prepare n 2 1);lia.
Qed.
Definition is_prime n := if prime_dec n then true else false.
Theorem candidate n : 2<=n -> exists f t, (f | n) /\ 2<=f<=n /\
  (forall k, 1<k<f -> ~(k | n)) /\ n*f<=t<=32*n*f /\
  path t (5^(n-1)) (filter is_prime [n]) (5^n).
Proof.
  intros N.
  destruct (search n 2 (n-2) ltac:(lia) eq_refl ltac:(intros;lia)) as (f&u&B&F&L&C&H).
  exists f,(7*n-2+(u+f)). split; [exact F|]. split; [exact B|]. split; [exact L|].
  split; [nia|]. eapply prefix; [apply start;lia|]. eapply prefix; [exact H|]. cbn [filter]. unfold is_prime. destruct (prime_dec n) as [P|P].
  - destruct (prime_divisors n P f F) as [E|[E|[E|E]]]; try lia.
    subst f. rewrite diagonal. replace n with (n-1+1) at 1 by lia. eapply emit with (y:=answer (n-1) n); [lia| |apply clear;lia].
    rewrite <-diagonal. replace n with (n-1+1) at 1 by lia. apply clear_step; lia.
  - assert (f<>n).
    { intros ->. apply P, prime_alt. split; [lia|assumption]. }
    apply clear; lia.
Qed.

Theorem primegame m : step 10 = Some 5 /\
  exists t, path t 5 (filter is_prime (map Z.of_nat (seq 2 m))) (5^(1+Z.of_nat m)).
Proof.
  split; [reflexivity|]. induction m as [|m [t IH]]; [exists 0;apply stay|].
  destruct (candidate (Z.of_nat (2+m)) ltac:(lia)) as (f&u&_&_&_&_&P).
  rewrite seq_S, map_app, filter_app. exists (t+u). eapply join; [exact IH|].
  cbn [map]. replace (1+Z.of_nat (S m)) with (Z.of_nat (2+m)) by lia.
  replace (1+Z.of_nat m) with (Z.of_nat (2+m)-1) by lia. exact P.
Qed.

Lemma bounded k x : stops step k x -> exists b, forall u l y, path u x l y -> y <= b.
Proof.
  induction 1 as [x H|k x t H S [b B]].
  - exists x. intros u l y P. inversion P; subst; first [lia|congruence].
  - exists (Z.max x b). intros u l y P. inversion P; subst; [lia| |];
    match goal with
    | J: path ?v ?w ?s y |- _ => assert (w=t) by congruence; subst w; specialize (B v s y J); lia
    end.
Qed.
Theorem infinite : ~ halts step 10.
Proof.
  intros [k H]. destruct (bounded k 10 H) as [b B].
  destruct (primegame (Z.to_nat b)) as [E [t P]].
  pose proof (B _ _ _ (emit t 1 _ _ _ ltac:(lia) E P)).
  pose proof (Z.pow_gt_lin_r 5 (1+Z.of_nat (Z.to_nat b)) ltac:(lia) ltac:(lia)). lia.
Qed.

Print Assumptions candidate.
Print Assumptions primegame.
Print Assumptions infinite.
