From Fractran Require Import Semantics.
From Stdlib Require Import Znumtheory.
Import ListNotations.
Open Scope bool_scope.

Definition pigame : program := [
  (57,221); (17,19); (1,17); (3887,267); (89,23);
  (352014325,89); (89,319); (31,58); (451,29); (5958887,155);
  (31,37); (29,31); (43,205); (4277,129); (43,47);
  (697,43); (11713,369); (1,861); (59,583); (3965,177);
  (59,61); (901,59); (67,53); (781,469); (67,71);
  (41,67); (553,219); (73,79); (1,74752); (1,73);
  (3,77); (146,11); (1,3); (1,7); (89,1)
]%positive.

Definition pw (p : Z) (i : nat) := p ^ Z.of_nat i.
Lemma pw_zero p : pw p 0 = 1. Proof. reflexivity. Qed.
Lemma pw_succ p i : pw p (S i) = p * pw p i.
Proof. unfold pw. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. reflexivity. Qed.

(* A segment excludes powers of two on the half-open interval [start,end). *)
Inductive segment : Z -> Z -> Prop :=
| empty x : segment x x
| edge x y : (forall j, x <> pw 2 j) -> guest pigame x = Some y -> segment x y
| join x y z : segment x y -> segment y z -> segment x z.

(* A finite test for steps with symbolic multipliers. If b*a/d fails,
   exhibit an obstruction f dividing d that no supported m can remove. *)
Fixpoint check (g : program) (b c k : Z) :=
  match g with
  | [] => false
  | (a,d)::tail =>
    let v := b * Z.pos a in let w := Z.pos d in
    if v mod w =? 0 then v =? w * c
    else let f := w / Z.gcd w (k^10) in
      negb (f =? 0) && (w mod f =? 0) && (Z.gcd f k =? 1) &&
      negb (v mod f =? 0) && check tail b c k
  end.

Definition supported k m := forall d, Z.gcd d k = 1 -> rel_prime d m.
Lemma sup_one k : supported k 1.
Proof. intros d _. apply rel_prime_sym, rel_prime_1. Qed.
Lemma sup_mul k m n : supported k m -> supported k n -> supported k (m*n).
Proof. intros H K d G. apply rel_prime_mult; auto. Qed.
Lemma sup_pow k p i : p <> 0 -> k mod p = 0 -> supported k (pw p i).
Proof.
  intros P E d G. induction i; [apply rel_prime_sym, rel_prime_1|].
  rewrite pw_succ. apply rel_prime_mult; [|assumption].
  apply rel_prime_sym, (rel_prime_div k); [apply rel_prime_sym, Zgcd_1_rel_prime; auto|].
  now apply Z.mod_divide.
Qed.

Lemma checked g b c k m : supported k m -> check g b c k = true ->
  guest g (m*b) = Some (m*c).
Proof.
  intros M. induction g as [|[a d] tail IH]; [discriminate|].
  cbn [check guest]. rewrite <- Z.mul_assoc.
  set (v := b * Z.pos a). set (w := Z.pos d).
  assert (W : w<>0) by (unfold w; lia).
  destruct (v mod w =? 0).
  - rewrite Z.eqb_eq. intros ->. rewrite Z.mul_comm with (n:=w), Z.mul_assoc,
      Z.mod_mul, Z.eqb_refl, Z.div_mul by assumption. reflexivity.
  - set (f := w / Z.gcd w (k^10)).
    rewrite !Bool.andb_true_iff, !Bool.negb_true_iff, !Z.eqb_neq, !Z.eqb_eq.
    intros [[[[F D] G] N] C]. destruct (m*v mod w =? 0) eqn:H; [|auto].
    exfalso. apply N, Z.mod_divide; [assumption|].
    apply Gauss with m; [|auto]. eapply Z.divide_trans with w.
    + now apply Z.mod_divide.
    + apply Z.mod_divide; [assumption|now apply Z.eqb_eq].
Qed.

Lemma not_power b m f : 1 < f -> b mod f = 0 -> Z.gcd f 2 = 1 ->
  forall i, m*b <> pw 2 i.
Proof.
  intros L D G i E. assert (H : (f | pw 2 i)).
  { rewrite <- E. apply Z.divide_mul_r, Z.mod_divide; lia. }
  clear E. induction i; [apply Z.divide_1_r in H; lia|].
  apply IHi. rewrite pw_succ in H. apply Gauss with 2; [assumption|].
  now apply Zgcd_1_rel_prime.
Qed.

Definition reg c q e x y w t := c * pw 2 q * pw 3 e * pw 5 x * pw 7 y * pw 11 w * pw 13 t.

(* Split a monomial into a literal b, a variable part m and its support k.
   The checker and ring equalities are both rechecked by the kernel. *)
Ltac parts z :=
  lazymatch z with
  | (?u * ?v)%Z =>
    let p := parts u in let q := parts v in
    lazymatch p with (?a,?m,?k) => lazymatch q with (?b,?n,?l) =>
      constr:(((a*b)%Z,(m*n)%Z,(k*l)%Z)) end end
  | pw ?p _ => constr:((1%Z,z,p))
  | _ => constr:((z,1%Z,1%Z))
  end.
Ltac by_step :=
  unfold reg; cbn [Nat.add]; rewrite ?pw_succ, ?pw_zero;
  lazymatch goal with |- segment ?s ?t =>
    let src := parts s in let dst := parts t in
    lazymatch src with (?a,?m,?l) => lazymatch dst with (?d,_,_) =>
      let b := eval vm_compute in a in let c := eval vm_compute in d in
      let k := eval vm_compute in l in
      let f := eval vm_compute in (b / Z.gcd b 1024)%Z in
      replace s with (m*b)%Z by ring; replace t with (m*c)%Z by ring;
      apply edge;
      [ apply not_power with f; vm_compute; reflexivity
      | apply checked with k;
        [repeat first [apply sup_one | apply sup_mul | apply sup_pow; vm_compute; congruence]
        | vm_compute; reflexivity] ]
    end end
  end.

Open Scope nat_scope.
Inductive caller := Init | Upper | Lower.
Definition tag c : Z := match c with Init => 29 | Upper => 41 | Lower => 53 end.
Lemma restore c q e x y w t :
  segment (reg (17*tag c)%Z q e x y w t) (reg (tag c) q (t+e) x y w 0).
Proof.
  revert e. induction t; intro e.
  - cbn [Nat.add]. destruct c; cbv [tag]; by_step.
  - eapply join with (reg (19*tag c)%Z q (S e) x y w t); [destruct c; cbv [tag]; by_step|].
    eapply join with (reg (17*tag c)%Z q (S e) x y w t); [destruct c; cbv [tag]; by_step|].
    replace (S t + e) with (t + S e) by lia. apply IHt.
Qed.

Tactic Notation "via" constr(y) := eapply join with y; [by_step|].

(* Initialisation: each 89 visit doubles e and adds four. *)
Lemma double_pass n e x w t :
  segment (reg 89 n e x 0 w t) (reg 29 n (2*e+t+4) (2+x) 0 w 0).
Proof.
  revert t. induction e; intro t.
  - via (reg (17*29) n 0 (2+x) 0 w (4+t)).
    replace (2*0+t+4) with (4+t+0) by lia. apply (restore Init).
  - via (reg 23 n e x 0 w (S (S t))).
    via (reg 89 n e x 0 w (S (S t))).
    replace (2*S e+t+4) with (2*e+S (S t)+4) by lia. apply IHe.
Qed.

Lemma times_five n e x w :
  segment (reg 31 n e x 0 w 0) (reg 29 n e 0 0 (5*x+w) 0).
Proof.
  revert w. induction x; intro w.
  - cbn [Nat.mul Nat.add]. by_step.
  - via (reg 37 n e x 0 (5+w) 0).
    via (reg 31 n e x 0 (5+w) 0).
    replace (5*S x+w) with (5*x+(5+w)) by lia. apply IHx.
Qed.

Definition cutoff h := 4*(2^h-1).
Lemma raise_cutoff n x w h :
  segment (reg 29 n (cutoff h) x 0 w 0)
          (reg 29 n (cutoff (h+w)) (2*w+x) 0 0 0).
Proof.
  revert h x. induction w; intros h x.
  - rewrite Nat.add_0_r. apply empty.
  - via (reg 89 n (cutoff h) x 0 w 0).
    eapply join; [apply double_pass|].
    replace (2*cutoff h+0+4) with (cutoff (S h)).
    + replace (h+S w) with (S h+w) by lia.
      replace (2*S w+x) with (2*w+(2+x)) by lia. apply IHw.
    + unfold cutoff. rewrite Nat.pow_succ_r by lia.
      assert (2^h<>0) by (apply Nat.pow_nonzero; lia). lia.
Qed.

Fixpoint tally n x := match n with
  | 0 => 0 | S j => 5*x + tally j (10*x) end.
Definition height n := 1 + tally n 2.

Lemma scale n x h :
  segment (reg 29 n (cutoff h) x 0 0 0)
          (reg 41 0 (cutoff (h+tally n x)) (10^n*x) 0 1 0).
Proof.
  revert x h. induction n; intros x h.
  - cbn [tally Nat.pow]. rewrite Nat.add_0_r, Nat.mul_1_l. by_step.
  - via (reg 31 n (cutoff h) x 0 0 0).
    eapply join; [apply times_five|]. eapply join; [apply raise_cutoff|].
    cbn [tally]. rewrite !Nat.add_0_r, Nat.add_assoc, Nat.pow_succ_r by lia.
    replace (2*(5*x)) with (10*x) by lia.
    replace (10*10^n*x) with (10^n*(10*x)) by nia. apply IHn.
Qed.

Lemma init n : segment (reg 89 n 0 0 0 0 0)
  (reg 41 0 (cutoff (height n)) (2*10^n) 0 1 0).
Proof.
  eapply join; [apply double_pass|]. unfold height.
  rewrite Nat.mul_comm with (n:=2) (m:=10^n). apply (scale n 2 1).
Qed.

(* The two multipliers and the rotation of the accumulating products. *)
Lemma upper_add e x y w t :
  segment (reg 43 0 e x y w t) (reg 41 0 (e+t) x (e+y) w 0).
Proof.
  revert y t. induction e; intros y t.
  - via (reg (17*41) 0 0 x y w t).
    replace (0+t) with (t+0) by lia. apply (restore Upper).
  - via (reg 47 0 e x (S y) w (S t)).
    via (reg 43 0 e x (S y) w (S t)).
    replace (S e+t) with (e+S t) by lia.
    replace (S e+y) with (e+S y) by lia. apply IHe.
Qed.
Lemma upper e x y w :
  segment (reg 41 0 e x y w 0) (reg 41 0 e 0 (x*e+y) w 0).
Proof.
  revert y. induction x; intro y; [apply empty|].
  via (reg 43 0 e x y w 0). eapply join; [apply upper_add|].
  rewrite Nat.add_0_r. replace (S x*e+y) with (x*e+(e+y)) by lia. apply IHx.
Qed.
Lemma lower_add e x y w t :
  segment (reg 59 0 e x y w t) (reg 53 0 (e+t) (e+x) y w 0).
Proof.
  revert x t. induction e; intros x t.
  - via (reg (17*53) 0 0 x y w t).
    replace (0+t) with (t+0) by lia. apply (restore Lower).
  - via (reg 61 0 e (S x) y w (S t)).
    via (reg 59 0 e (S x) y w (S t)).
    replace (S e+t) with (e+S t) by lia.
    replace (S e+x) with (e+S x) by lia. apply IHe.
Qed.
Lemma lower e x y w :
  segment (reg 53 0 e x y w 0) (reg 53 0 e (w*e+x) y 0 0).
Proof.
  revert x. induction w; intro x; [apply empty|].
  via (reg 59 0 e x y w 0). eapply join; [apply lower_add|].
  rewrite Nat.add_0_r. replace (S w*e+x) with (w*e+(e+x)) by lia. apply IHw.
Qed.
Lemma rotate e x y w :
  segment (reg 67 0 e x y w 0) (reg 41 0 e x 0 (y+w) 0).
Proof.
  revert w. induction y; intro w; [by_step|].
  via (reg 71 0 e x y (S w) 0). via (reg 67 0 e x y (S w) 0).
  replace (S y+w) with (y+S w) by lia. apply IHy.
Qed.

Definition at_factor e a b := reg 41 0 e a 0 b 0.
Lemma descend e a b : segment (at_factor (S (S e)) a b)
  (at_factor (S e) (b*S e) (a*S (S e))).
Proof.
  unfold at_factor. eapply join; [apply upper|]. rewrite Nat.add_0_r.
  via (reg (17*53) 0 e 0 (a*S (S e)) b 1).
  eapply join; [apply (restore Lower)|]. eapply join; [apply lower|].
  rewrite Nat.add_0_r. via (reg 67 0 (S e) (b*S e) (a*S (S e)) 0 0).
  rewrite <- Nat.add_0_r with (n:=a*S (S e)) at 2. apply rotate.
Qed.

(* Products for cutoffs 2,4,6,...; e.g. cutoff 4 uses (2*4*2)/(3*3). *)
Definition even_factor k := S (S (2*k)).
Fixpoint numerator k := match k with
  | 0 => 2
  | S i => even_factor (S i) * even_factor i * numerator i end.
Fixpoint denominator k := match k with
  | 0 => 1
  | S i => S (even_factor i) * S (even_factor i) * denominator i end.
Lemma products k a b :
  segment (at_factor (even_factor k) a b)
          (at_factor 1 (b*denominator k) (a*numerator k)).
Proof.
  revert a b. induction k; intros a b.
  - apply (descend 0).
  - cbn [numerator denominator].
    replace (even_factor (S k)) with (S (S (even_factor k)))
      by (unfold even_factor; lia).
    eapply join; [apply descend|]. unfold even_factor at 1.
    eapply join; [apply descend|].
    rewrite !Nat.mul_assoc. apply IHk.
Qed.

(* The untagged divider stores one fewer unit of the divisor. *)
Definition division q n d t := reg 1 q t 0 d n 0.
Lemma launch n d : segment (at_factor 1 (S d) n) (division 0 n d 0).
Proof.
  unfold at_factor, division. eapply join; [apply upper|].
  rewrite Nat.mul_1_r, Nat.add_0_r. by_step.
Qed.

Lemma cancel_pairs k q n d t :
  segment (division q (k+n) (k+d) t) (division q n d (k+t)).
Proof.
  revert t. induction k; intro t; [apply empty|]. unfold division.
  via (reg 1 q (S t) 0 (k+d) (k+n) 0).
  replace (S k+t) with (k+S t) by lia. apply IHk.
Qed.
Lemma clear_divisor q d t : segment (division q 0 d t) (division q 0 0 0).
Proof.
  unfold division. induction t.
  - induction d; [apply empty|]. via (reg 1 q 0 0 d 0 0). apply IHd.
  - via (reg 1 q t 0 d 0 0). apply IHt.
Qed.
Lemma restore_divisor q n d t :
  segment (reg 73 q t 0 d n 0) (reg 73 q 0 0 (t+d) n 0).
Proof.
  revert d. induction t; intro d; [apply empty|].
  via (reg 79 q t 0 (S d) n 0). via (reg 73 q t 0 (S d) n 0).
  replace (S t+d) with (t+S d) by lia. apply IHt.
Qed.
Lemma digit_wrap q n d : q<10 ->
  segment (reg 73 (S q) 0 0 d n 0) (division (S q mod 10) n d 0).
Proof.
  unfold division. intro L.
  do 10 (destruct q as [|q]; [let j := match goal with
      |- segment (reg _ ?i _ _ _ _ _) _ => eval vm_compute in (i mod 10) end in
    change (S _ mod 10) with j; by_step|]). lia.
Qed.
Lemma quotient_step q n d : q<10 ->
  segment (division q (S d+n) d 0) (division (S q mod 10) n d 0).
Proof.
  intro L. replace (S d+n) with (d+S n) by lia.
  eapply join with (division q (S n) 0 (d+0)).
  - rewrite <- (Nat.add_0_r d) at 2. apply cancel_pairs.
  - rewrite Nat.add_0_r. unfold division. via (reg 73 (S q) d 0 0 n 0).
    eapply join; [apply restore_divisor|]. rewrite Nat.add_0_r. now apply digit_wrap.
Qed.
Lemma quotient n d q : q<10 ->
  segment (division q n d 0) (division ((n / S d+q) mod 10) 0 0 0).
Proof.
  revert q. induction n as [n IH] using lt_wf_ind. intros q Q.
  destruct (le_dec (S d) n) as [L|L].
  - set (r:=n-S d). assert (H : r<n) by (unfold r; lia).
    replace n with (S d+r) by (unfold r; lia).
    eapply join; [apply quotient_step; assumption|].
    replace ((S d+r)/S d) with (1+r/S d).
    + replace (1+r/S d+q) with (r/S d+S q) by lia.
      rewrite <- Nat.Div0.add_mod_idemp_r. apply IH; [auto|].
      apply Nat.mod_upper_bound; lia.
    + rewrite <- Nat.div_add_l by lia. now rewrite Nat.mul_1_l.
  - rewrite Nat.div_small by lia. rewrite Nat.add_0_l, Nat.mod_small by lia.
    replace d with (n+(d-n)) at 1 by lia.
    rewrite <- (Nat.add_0_r n) at 1.
    eapply join; [apply cancel_pairs|apply clear_divisor].
Qed.

Definition index n := 2*(2^height n-1)-1.
Lemma exact_cutoff n : cutoff (height n) = even_factor (index n).
Proof.
  unfold cutoff, index, even_factor, height. cbn [Nat.add]; rewrite Nat.pow_succ_r by lia.
  assert (2^tally n 2<>0) by (apply Nat.pow_nonzero; lia). lia.
Qed.
Lemma tally_bound n x : 5*x*10^n <= tally (S n) x.
Proof.
  revert x. induction n; intro x.
  - cbn [tally Nat.pow]. lia.
  - change (5*x*10^(S n) <= 5*x+tally (S n) (10*x)).
    rewrite Nat.pow_succ_r by lia. specialize (IHn (10*x)). nia.
Qed.
Theorem cutoff_growth n : 0 < n -> 4*2^(10^n) <= cutoff (height n).
Proof.
  destruct n as [|n]; [lia|]. intros _. unfold cutoff, height.
  cbn [Nat.add]; rewrite Nat.pow_succ_r with (a:=2) by lia.
  assert (L : 10^(S n) <= tally (S n) 2).
  { rewrite Nat.pow_succ_r by lia. apply (tally_bound n 2). }
  assert (K : 2^(10^(S n)) <= 2^tally (S n) 2) by (apply Nat.pow_le_mono_r; lia).
  assert (2^tally (S n) 2<>0) by (apply Nat.pow_nonzero; lia). lia.
Qed.

Definition digit n := (2*10^n*numerator (index n)/denominator (index n)) mod 10.
Lemma denominator_pos k : 0 < denominator k.
Proof. induction k; cbn [denominator]; [lia|]. apply Nat.mul_pos_pos; [apply Nat.mul_pos_pos|]; lia. Qed.

Theorem tagged n : segment (89*pw 2 n)%Z (pw 2 (digit n)).
Proof.
  replace (89*pw 2 n)%Z with (reg 89 n 0 0 0 0 0)
    by (unfold reg; rewrite !pw_zero; ring).
  eapply join; [apply init|]. rewrite exact_cutoff.
  eapply join; [apply products|]. rewrite Nat.mul_1_l. unfold digit.
  pose proof (denominator_pos (index n)) as H.
  destruct (denominator (index n)) as [|d]; [lia|].
  eapply join; [apply launch|]. eapply join; [apply quotient; lia|].
  rewrite Nat.add_0_r. unfold division, reg. rewrite !pw_zero, !Z.mul_1_r, Z.mul_1_l.
  apply empty.
Qed.
Lemma restart n : guest pigame (pw 2 n) = Some (89*pw 2 n)%Z.
Proof.
  replace (pw 2 n) with (pw 2 n*1)%Z at 1 by ring.
  rewrite Z.mul_comm with (n:=89%Z). apply checked with 2%Z.
  - apply sup_pow; vm_compute; congruence.
  - vm_compute. reflexivity.
Qed.

Fixpoint after k x := match k with
  | 0 => Some x
  | S j => match guest pigame x with Some y => after j y | None => None end
  end.
Lemma after_plus x y i j : after i x = Some y -> after (i+j) x = after j y.
Proof.
  revert x. induction i; intro x; cbn [after Nat.add].
  - intros E. now inversion E.
  - destruct (guest pigame x); [apply IHi|discriminate].
Qed.
Lemma segment_sound x y : segment x y ->
  exists k, after k x = Some y /\ forall i j, i<k -> after i x <> Some (pw 2 j).
Proof.
  induction 1 as [x|x y L H|x y z _ [a [A U]] _ [b [B V]]].
  - exists 0. split; [reflexivity|lia].
  - exists 1. split; [cbn [after]; now rewrite H|].
    intros [|i] j I; [cbn [after]; specialize (L j); congruence|lia].
  - exists (a+b). split; [now rewrite (after_plus _ _ _ _ A)|].
    intros i j I. destruct (lt_dec i a); [auto|].
    replace i with (a+(i-a)) by lia. rewrite (after_plus _ _ _ _ A). apply V; lia.
Qed.

Theorem tagged_power n : exists k,
  after k (89*pw 2 n)%Z = Some (pw 2 (digit n)) /\
  forall i j, i<k -> after i (89*pw 2 n)%Z <> Some (pw 2 j).
Proof. exact (segment_sound _ _ (tagged n)). Qed.

(* First strictly subsequent power, even for exponents >= 10. *)
Theorem first_power n : exists k,
  after (S k) (pw 2 n) = Some (pw 2 (digit n)) /\
  forall i j, i<k -> after (S i) (pw 2 n) <> Some (pw 2 j).
Proof.
  destruct (tagged_power n) as [k H].
  exists k. cbn [after]. now rewrite restart.
Qed.
Print Assumptions first_power.
Print Assumptions cutoff_growth.
