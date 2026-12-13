From Fractran Require Import Semantics.
From Stdlib Require Import Znumtheory Arith.
Import ListNotations.
Open Scope bool_scope.

Definition pigame : program := [
  (5,23); (19,29); (69594328557,13596259609); (46703886273,3577963055);
  (136395342923,130625); (8993,75); (46703886273,3221157875); (2488039186423,76261250);
  (12901781,767125); (1,14409901625); (89,12867859375); (1,60800000);
  (1,59375); (61009,420175); (25,361); (81,17);
  (8408717260453125,89); (11,218491); (118750,13); (1,16807);
  (1,11); (89,1)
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

Definition reg c q e x y w t := c * pw 2 q * pw 17 e * pw 13 x * pw 11 y * pw 7 w * pw 3 t.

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
  unfold reg; cbn [Nat.mul Nat.add]; rewrite ?pw_succ, ?pw_zero;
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
(* A mode m is represented by six control factors, m of them 5.
   Rows 1 and 2 normalise copies of 23 and 29 to 5 and 19 respectively.
   The interval encoding follows benrg's control trick (see proof.html). *)
Definition mode m := (pw 5 m * pw 19 (6-m))%Z.
Definition pending m l a b := (pw 5 m * pw 19 l * pw 23 a * pw 29 b)%Z.
Lemma normalize m l a b q e x y w t :
  segment (reg (pending m l a b) q e x y w t)
          (reg (pw 5 (a+m) * pw 19 (b+l)) q e x y w t).
Proof.
  revert m l. induction a; intros m l.
  - revert l. induction b; intro l.
    + unfold pending. rewrite !pw_zero, !Z.mul_1_r. apply empty.
    + eapply join with (reg (pending m (S l) 0 b) q e x y w t).
      * unfold pending. by_step.
      * replace (S b+l) with (b+S l) by lia. apply IHb.
  - eapply join with (reg (pending (S m) l a b) q e x y w t).
    + unfold pending. by_step.
    + replace (S a+m) with (a+S m) by lia. apply IHa.
Qed.

(* A block counts groups of five factors of 7, not individual factors. *)
Definition block c q e x y w t := reg c q e x y (w*5) t.
Ltac direct :=
  try unfold block;
  repeat match goal with |- context[mode ?i] =>
    let v := eval vm_compute in (mode i) in change (mode i) with v end;
  by_step.
Ltac normalized a b :=
  try unfold block;
  lazymatch goal with |- segment _ (reg (mode ?i) ?q ?e ?x ?y ?w ?t) =>
    let m := eval compute in (i-a) in let l := eval compute in (6-i-b) in
    let c := eval vm_compute in (pending m l a b) in
    eapply join with (reg c q e x y w t); [direct|apply (normalize m l a b)]
  end.
Ltac dispatch :=
  lazymatch goal with |- segment _ (?r (mode ?i) _ _ _ _ _ _) =>
    let j := eval compute in (6-i) in normalized i j end.
Tactic Notation "via" constr(y) := eapply join with y; [direct|].
Tactic Notation "send" constr(y) := eapply join with y; [dispatch|].

(* The restore row covers modes 2,3 and 6; it is harmless in 4..5
   because those modes are entered with t=0. *)
Inductive caller := Init | Upper | Lower.
Definition idc c := match c with Init => 6 | Upper => 3 | Lower => 2 end.
Lemma restore c q e x y w t :
  segment (reg (mode (idc c)) q e x y w t) (reg (mode (idc c)) q (t+e) x y w 0).
Proof.
  revert e. induction t; intro e; [apply empty|].
  eapply join with (reg (mode (idc c)) q (S e) x y w t).
  - destruct c; cbv [idc]; normalized 2 0.
  - replace (S t + e) with (t+S e) by lia. apply IHt.
Qed.

(* The same y-to-w transfer (row 5) scales, rotates and restores a divisor. *)
Lemma transfer i q e x y w : 4<=i<=5 ->
  segment (block (mode i) q e x y w 0) (block (mode i) q e x 0 (y+w) 0).
Proof.
  intro H. revert w. induction y; intro w; [apply empty|].
  eapply join with (block (mode i) q e x y (S w) 0).
  - assert (i=4 \/ i=5) by lia. destruct H0 as [-> | ->]; normalized 4 1.
  - replace (S y+w) with (y+S w) by lia. apply IHy.
Qed.

(* A complete visit to 89 adds four to y, restores a reserve of five
   factors of 7 and replaces e by 4e+7 when entered with t=0. *)
Lemma expand_pass n e y w t :
  segment (reg 89 n e 0 y w t) (reg (mode 6) n (4*e+t+7) 0 (4+y) (5+w) 0).
Proof.
  revert t. induction e; intro t.
  - via (reg (mode 6) n 0 0 (4+y) (5+w) (7+t)).
    replace (4*0+t+7) with (7+t+0) by lia. apply (restore Init).
  - via (reg 89 n e 0 y w (4+t)).
    replace (4*S e+t+7) with (4*e+(4+t)+7) by lia. apply IHe.
Qed.

Fixpoint level h := match h with 0 => 1 | S j => 4*level j+4 end.
Definition precision h := 4*level h+2.
Lemma raise_precision n y w h :
  segment (reg (mode 6) n (S (precision h)) 0 y (5+w*2) 0)
          (reg (mode 6) n (S (precision (h+w))) 0 (4*w+y) 5 0).
Proof.
  revert h y. induction w; intros h y.
  - rewrite !Nat.add_0_r. apply empty.
  - via (reg 89 n (S (precision h)) 0 y (w*2) 0).
    eapply join; [apply expand_pass|].
    replace (4*S (precision h)+0+7) with (S (precision (S h)))
      by (unfold precision; cbn [level]; lia).
    replace (h+S w) with (S h+w) by lia.
    replace (4*S w+y) with (4*w+(4+y)) by lia. apply IHw.
Qed.

Fixpoint tally n y := match n with
  | 0 => 0 | S j => 10*y + tally j (10*y) end.
Definition index n := level (tally n 1).

Lemma scale n y h :
  segment (reg (mode 6) n (S (precision h)) 0 (4*y) 5 0)
          (block (mode 3) 0 (precision (h+tally n y)) 2 0 (4*10^n*y) 0).
Proof.
  revert y h. induction n; intros y h.
  - cbn [tally Nat.pow]. rewrite Nat.add_0_r, Nat.mul_1_r.
    via (block (mode 4) 0 (S (precision h)) 2 (4*y) 0 0).
    eapply join; [apply transfer; lia|]. rewrite Nat.add_0_r. normalized 2 3.
  - via (block (mode 4) (S n) (S (precision h)) 2 (4*y) 0 0).
    eapply join; [apply transfer; lia|]. rewrite Nat.add_0_r.
    send (block (mode 6) n (S (precision h)) 0 0 (S (4*y)) 0).
    unfold block at 1. replace (S (4*y)*5) with (5+10*y*2) by lia.
    eapply join; [apply raise_precision|].
    cbn [tally]. rewrite Nat.add_0_r, Nat.add_assoc, Nat.pow_succ_r by lia.
    replace (4*(10*10^n)*y) with (4*10^n*(10*y)) by nia. apply IHn.
Qed.

Lemma init n : segment (reg 89 n 0 0 0 0 0)
  (block (mode 3) 0 (S (2*index n)*2) 2 0 (4*10^n) 0).
Proof.
  eapply join; [apply expand_pass|]. unfold index.
  replace (S (2*level (tally n 1))*2) with (precision (0+tally n 1))
    by (unfold precision; rewrite Nat.add_0_l; lia).
  rewrite <- (Nat.mul_1_r (4*10^n)). apply (scale n 1 0).
Qed.

(* In mode 3 the precision register now contains twice the current
   factor minus two. The two inner loops see different parities: mode
   1 drains an even number of units, mode 0 leaves one unit behind. *)
Lemma upper_add e x y w t :
  segment (block (mode 1) 0 (e*2) x y w (t*2))
          (block (mode 3) 0 ((e+t)*2) x (e+y) w 0).
Proof.
  revert y t. induction e; intros y t.
  - via (block (mode 3) 0 0 x y w (t*2)).
    replace ((0+t)*2) with (t*2+0) by lia. unfold block. apply (restore Upper).
  - send (block (mode 1) 0 (e*2) x (S y) w (S t*2)).
    replace (S e+t) with (e+S t) by lia.
    replace (S e+y) with (e+S y) by lia. apply IHe.
Qed.
Lemma upper e x y w :
  segment (block (mode 3) 0 (S e*2) x y w 0)
          (block (mode 3) 0 (S e*2) 0 (x*S e+y) w 0).
Proof.
  revert y. induction x; intro y; [apply empty|].
  send (block (mode 1) 0 (e*2) x (S y) w (1*2)). eapply join; [apply upper_add|].
  replace (e+1) with (S e) by lia.
  replace (S x*S e+y) with (x*S e+(e+S y)) by lia. apply IHx.
Qed.
Lemma lower_add e x y w t :
  segment (block (mode 0) 0 (S (e*2)) x y w (t*2))
          (block (mode 2) 0 (S ((e+t)*2)) (e+x) y w 0).
Proof.
  revert x t. induction e; intros x t.
  - via (block (mode 2) 0 1 x y w (t*2)).
    replace (S ((0+t)*2)) with (t*2+1) by lia. unfold block. apply (restore Lower).
  - send (block (mode 0) 0 (S (e*2)) (S x) y w (S t*2)).
    replace (S e+t) with (e+S t) by lia.
    replace (S e+x) with (e+S x) by lia. apply IHe.
Qed.
Lemma lower e x y w :
  segment (block (mode 2) 0 (S (e*2)) x y w 0)
          (block (mode 2) 0 (S (e*2)) (w*S (S e)+x) y 0 0).
Proof.
  revert x. induction w; intro x; [apply empty|].
  via (block (mode 0) 0 (S (e*2)) (2+x) y w (0*2)). eapply join; [apply lower_add|].
  rewrite Nat.add_0_r.
  replace (S w*S (S e)+x) with (w*S (S e)+(e+(2+x))) by lia. apply IHw.
Qed.

Definition at_factor e a b := block (mode 3) 0 (e*2) b 0 a 0.
Lemma descend e a b : segment (at_factor (S e) a b)
  (at_factor e (b*S e) (a*S (S e))).
Proof.
  unfold at_factor. eapply join; [apply upper|]. rewrite Nat.add_0_r.
  eapply join with (block (mode 2) 0 (S (e*2)) 0 (b*S e) a 0); [normalized 2 3|].
  eapply join; [apply lower|]. rewrite Nat.add_0_r.
  via (block (mode 4) 0 (S (e*2)) (a*S (S e)) (b*S e) 0 0).
  eapply join; [apply transfer; lia|]. rewrite Nat.add_0_r. normalized 2 3.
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
  segment (at_factor (S (2*k)) a b)
          (at_factor 0 (b*denominator k) (a*numerator k)).
Proof.
  revert a b. induction k; intros a b.
  - apply (descend 0).
  - cbn [numerator denominator].
    replace (even_factor (S k)) with (S (S (even_factor k)))
      by (unfold even_factor; lia).
    replace (S (2*S k)) with (S (S (S (2*k)))) by lia.
    eapply join; [apply descend|].
    eapply join; [apply descend|].
    rewrite !Nat.mul_assoc. apply IHk.
Qed.

(* The untagged divider stores one fewer unit of the divisor. *)
Definition division q n d t := block 1 q 0 n t d 0.
Lemma launch n d : segment (at_factor 0 (S d) n) (division 0 n d 0).
Proof. unfold at_factor, division. direct. Qed.

Lemma cancel_pairs k q n d t :
  segment (division q (k+n) (k+d) t) (division q n d (k+t)).
Proof.
  revert t. induction k; intro t; [apply empty|]. unfold division.
  via (block 1 q 0 (k+n) (S t) (k+d) 0).
  replace (S k+t) with (k+S t) by lia. apply IHk.
Qed.
Lemma clear_divisor q d t : segment (division q 0 d t) (division q 0 0 0).
Proof.
  unfold division. induction d.
  - induction t; [apply empty|]. via (block 1 q 0 0 t 0 0). apply IHt.
  - via (block 1 q 0 0 t d 0). apply IHd.
Qed.
Lemma digit_wrap q n d : q<10 ->
  segment (block (mode 5) (S q) 0 n 0 d 0) (division (S q mod 10) n d 0).
Proof.
  unfold division. intro L.
  do 10 (destruct q as [|q]; [let j := match goal with
      |- segment (block _ ?i _ _ _ _ _) _ => eval vm_compute in (i mod 10) end in
    change (S _ mod 10) with j; direct|]). lia.
Qed.
Lemma quotient_step q n d : q<10 ->
  segment (division q (S d+n) d 0) (division (S q mod 10) n d 0).
Proof.
  intro L. replace (S d+n) with (d+S n) by lia.
  eapply join with (division q (S n) 0 (d+0)).
  - rewrite <- (Nat.add_0_r d) at 2. apply cancel_pairs.
  - rewrite Nat.add_0_r. unfold division. via (block (mode 5) (S q) 0 n d 0 0).
    eapply join; [apply transfer; lia|]. rewrite Nat.add_0_r. now apply digit_wrap.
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

(* Closed forms for the visit count and the cutoff. *)
Lemma tally_exact n y : 9*tally n y + 10*y = 10^(S n)*y.
Proof.
  revert y. induction n; intro y.
  - cbn [tally Nat.pow]. lia.
  - cbn [tally]. specialize (IHn (10*y)).
    rewrite Nat.pow_succ_r by lia. nia.
Qed.
Theorem cutoff_exact h : 3*even_factor (level h)+2 = 14*4^h.
Proof.
  unfold even_factor. induction h; [reflexivity|].
  cbn [level]. rewrite Nat.pow_succ_r by lia. lia.
Qed.
Lemma tally_bound n y : 10*y*10^n <= tally (S n) y.
Proof.
  revert y. induction n; intro y.
  - cbn [tally Nat.pow]. lia.
  - change (10*y*10^(S n) <= 10*y+tally (S n) (10*y)).
    rewrite Nat.pow_succ_r by lia. specialize (IHn (10*y)). nia.
Qed.
Lemma level_bound h : 4^h <= level h.
Proof. induction h; [apply Nat.le_refl|]. cbn [level]. rewrite Nat.pow_succ_r by lia. lia. Qed.
Theorem cutoff_growth n : 0 < n -> 4*2^(10^n) <= even_factor (index n).
Proof.
  destruct n as [|n]; [lia|]. intros _.
  assert (L : 10^(S n) <= tally (S n) 1).
  { rewrite Nat.pow_succ_r by lia. apply (tally_bound n 1). }
  assert (H : 1 <= 10^(S n)) by (pose proof (Nat.pow_nonzero 10 (S n) ltac:(lia)); lia).
  assert (K : 2^(S (10^(S n))) <= 2^(2*tally (S n) 1)) by (apply Nat.pow_le_mono_r; lia).
  rewrite Nat.pow_succ_r, Nat.pow_mul_r in K by lia.
  unfold even_factor, index. pose proof (level_bound (tally (S n) 1)).
  change (2*2^(10^(S n)) <= 4^tally (S n) 1) in K. lia.
Qed.

(* For E=2k+2 these products are (E-2)!! and (E-1)!! respectively. *)
Fixpoint evens k := match k with 0 => 1 | S j => even_factor j*evens j end.
Fixpoint odds k := match k with 0 => 1 | S j => S (even_factor j)*odds j end.
Lemma products_exact k :
  numerator k = even_factor k * evens k^2 /\ denominator k = odds k^2.
Proof.
  induction k as [|k [N D]]; [split; reflexivity|].
  cbn [numerator denominator evens odds]. rewrite N, D. cbn [Nat.pow]. split; ring.
Qed.
Definition digit n :=
  let k := index n in (2*10^n * (even_factor k * evens k^2) / odds k^2) mod 10.
Lemma machine_digit n : digit n = (4*10^n*numerator (index n)/(2*denominator (index n))) mod 10.
Proof.
  destruct (products_exact (index n)) as [N D]. unfold digit. rewrite N, D.
  replace (4*10^n*(even_factor (index n)*evens (index n)^2))
    with (2*(2*10^n*(even_factor (index n)*evens (index n)^2))) by ring.
  rewrite Nat.Div0.div_mul_cancel_l by lia. reflexivity.
Qed.
Lemma denominator_pos k : 0 < denominator k.
Proof. induction k; cbn [denominator]; [lia|]. apply Nat.mul_pos_pos; [apply Nat.mul_pos_pos|]; lia. Qed.

Theorem tagged n : segment (89*pw 2 n)%Z (pw 2 (digit n)).
Proof.
  replace (89*pw 2 n)%Z with (reg 89 n 0 0 0 0 0)
    by (unfold reg; rewrite !pw_zero; ring).
  eapply join; [apply init|].
  eapply join; [apply products|]. rewrite machine_digit.
  pose proof (denominator_pos (index n)) as H.
  destruct (2*denominator (index n)) as [|d] eqn:F; [lia|].
  eapply join; [apply launch|]. eapply join; [apply quotient; lia|].
  rewrite Nat.add_0_r. unfold division, block, reg. rewrite !pw_zero, !Z.mul_1_r, Z.mul_1_l.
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
(* Running past an answer asks another query at the output exponent. *)
Fixpoint iterate j n := match j with 0 => n | S i => iterate i (digit n) end.
Theorem all_powers n m :
  (exists t, after t (pw 2 n) = Some (pw 2 m)) <-> (exists j, iterate j n = m).
Proof.
  split.
  - intros [t H]. revert n H. induction t as [t IH] using lt_wf_ind. intros n H.
    destruct t as [|t].
    + exists 0. cbn [after] in H. injection H as E.
      apply Nat2Z.inj, (Z.pow_inj_r 2); [lia|lia|lia|exact E].
    + destruct (first_power n) as [k [A N]].
      assert (L : k<=t) by (destruct (lt_dec t k); [exfalso; apply (N t m); auto|lia]).
      replace (S t) with (S k+(t-k)) in H by lia. rewrite (after_plus _ _ _ _ A) in H.
      destruct (IH (t-k) ltac:(lia) (digit n) H) as [j J]. now exists (S j).
  - intros [j <-]. revert n. induction j; intro n; [now exists 0|].
    destruct (first_power n) as [k [A _]]. destruct (IHj (digit n)) as [t T].
    exists (S k + t). now rewrite (after_plus _ _ _ _ A).
Qed.
Print Assumptions first_power.
Print Assumptions all_powers.
Print Assumptions cutoff_growth.
