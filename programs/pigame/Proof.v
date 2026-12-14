From Fractran Require Import Monomial.
Import ListNotations.
Open Scope bool_scope.

Definition pigame : program := [
  (5,17); (13,19); (9738497367,4059346369); (4167274617,1561287065);
  (26671011493,89375); (8381,75); (4167274617,5312071375); (405680122183,111751250);
  (1982251,612625); (1,4615622375); (89,12867859375); (1,41600000);
  (1,40625); (89401,420175); (25,169); (81,29);
  (8408717260453125,89); (11,386561); (81250,23); (1,16807);
  (1,11); (89,1)
]%positive.

(* A segment excludes powers of two on the half-open interval [start,end). *)
Inductive segment : Z -> Z -> nat -> Prop :=
| empty x : segment x x 0
| edge x y : (forall j, x <> pw 2 j) -> guest pigame x = Some y -> segment x y 1
| join x y z a b : segment x y a -> segment y z b -> segment x z (a+b).
Lemma charge x y a b : segment x y a -> a=b -> segment x y b.
Proof. now intros H <-. Qed.

Lemma not_power b m f : 1 < f -> b mod f = 0 -> Z.gcd f 2 = 1 ->
  forall i, m*b <> pw 2 i.
Proof.
  intros L D G i E. assert (H : (f | pw 2 i)).
  { rewrite <- E. apply Z.divide_mul_r, Z.mod_divide; lia. }
  clear E. induction i; [apply Z.divide_1_r in H; lia|].
  apply IHi. rewrite pw_succ in H. apply Gauss with 2; [assumption|].
  now apply Zgcd_1_rel_prime.
Qed.

Definition reg c q e x y w t := c * pw 2 q * pw 29 e * pw 23 x * pw 11 y * pw 7 w * pw 3 t.

Ltac by_step :=
  unfold reg; cbn [Nat.mul Nat.add]; rewrite ?pw_succ, ?pw_zero;
  lazymatch goal with |- segment ?s ?t _ =>
    let src := parts s in let dst := parts t in
    lazymatch src with (?a,?m,?l) => lazymatch dst with (?d,_,_) =>
      let b := eval vm_compute in a in let c := eval vm_compute in d in
      let k := eval vm_compute in l in
      let f := eval vm_compute in (b / Z.gcd b 1024)%Z in
      replace s with (m*b)%Z by ring; replace t with (m*c)%Z by ring;
      apply edge;
      [ apply not_power with f; vm_compute; reflexivity
      | certify_step k ]
    end end
  end.

Open Scope nat_scope.
(* A mode m is represented by six control factors, m of them 5.
   Rows 1 and 2 normalise copies of 17 and 19 to 5 and 13 respectively.
   The interval encoding follows benrg's control trick (see proof.html). *)
Definition mode m := (pw 5 m * pw 13 (6-m))%Z.
Definition pending m l a b := (pw 5 m * pw 13 l * pw 17 a * pw 19 b)%Z.
Lemma normalize m l a b q e x y w t :
  segment (reg (pending m l a b) q e x y w t)
          (reg (pw 5 (a+m) * pw 13 (b+l)) q e x y w t) (a+b).
Proof.
  revert m l. induction a; intros m l.
  - revert l. induction b; intro l.
    + unfold pending. rewrite !pw_zero, !Z.mul_1_r. apply empty.
    + eapply join with (y:=reg (pending m (S l) 0 b) q e x y w t) (a:=1) (b:=b).
      * unfold pending. by_step.
      * replace (S b+l) with (b+S l) by lia. apply IHb.
  - eapply join with (y:=reg (pending (S m) l a b) q e x y w t) (a:=1) (b:=a+b).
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
  lazymatch goal with |- segment _ (reg (mode ?i) ?q ?e ?x ?y ?w ?t) _ =>
    let m := eval compute in (i-a) in let l := eval compute in (6-i-b) in
    let c := eval vm_compute in (pending m l a b) in
    eapply (join _ (reg c q e x y w t) _ 1 (a+b)); [direct|apply (normalize m l a b)]
  end.
Ltac dispatch :=
  lazymatch goal with |- segment _ (?r (mode ?i) _ _ _ _ _ _) _ =>
    let j := eval compute in (6-i) in normalized i j end.
Tactic Notation "via" constr(dest) := eapply join with (y:=dest); [direct|].
Tactic Notation "send" constr(dest) := eapply join with (y:=dest); [dispatch|].

(* The restore row covers modes 2,3 and 6; it is harmless in 4..5
   because those modes are entered with t=0. *)
Inductive caller := Init | Upper | Lower.
Definition idc c := match c with Init => 6 | Upper => 3 | Lower => 2 end.
Lemma restore c q e x y w t :
  segment (reg (mode (idc c)) q e x y w t) (reg (mode (idc c)) q (t+e) x y w 0) (3*t).
Proof.
  revert e. induction t; intro e; [apply empty|].
  eapply charge. eapply join with (y:=reg (mode (idc c)) q (S e) x y w t) (a:=1+(2+0)).
  - destruct c; cbv [idc]; normalized 2 0.
  - replace (S t + e) with (t+S e) by lia. apply IHt.
  - lia.
Qed.

(* The same y-to-w transfer (row 5) scales, rotates and restores a divisor. *)
Lemma transfer i q e x y w : 4<=i<=5 ->
  segment (block (mode i) q e x y w 0) (block (mode i) q e x 0 (y+w) 0) (6*y).
Proof.
  intro H. revert w. induction y; intro w; [apply empty|].
  eapply charge. eapply join with (y:=block (mode i) q e x y (S w) 0) (a:=1+(4+1)).
  - assert (i=4 \/ i=5) by lia. destruct H0 as [-> | ->]; normalized 4 1.
  - replace (S y+w) with (y+S w) by lia. apply IHy.
  - lia.
Qed.

(* A complete visit to 89 adds four to y, restores a reserve of five
   factors of 7 and replaces e by 4e+7 when entered with t=0. *)
Lemma expand_pass n e y w t :
  segment (reg 89 n e 0 y w t) (reg (mode 6) n (4*e+t+7) 0 (4+y) (5+w) 0) (13*e+3*t+22).
Proof.
  revert t. induction e; intro t; eapply charge.
  - via (reg (mode 6) n 0 0 (4+y) (5+w) (7+t)).
    replace (4*0+t+7) with (7+t+0) by lia. apply (restore Init).
  - lia.
  - via (reg 89 n e 0 y w (4+t)).
    replace (4*S e+t+7) with (4*e+(4+t)+7) by lia. apply IHe.
  - lia.
Qed.

Fixpoint level h := match h with 0 => 1 | S j => 4*level j+4 end.
Definition precision h := 4*level h+2.
Fixpoint raise_cost w h := match w with
  | 0 => 0 | S j => 1+(13*S (precision h)+22+raise_cost j (S h)) end.
Lemma raise_precision n y w h :
  segment (reg (mode 6) n (S (precision h)) 0 y (5+w*2) 0)
          (reg (mode 6) n (S (precision (h+w))) 0 (4*w+y) 5 0) (raise_cost w h).
Proof.
  revert h y. induction w; intros h y.
  - rewrite !Nat.add_0_r. apply empty.
  - eapply charge. via (reg 89 n (S (precision h)) 0 y (w*2) 0).
    eapply join; [apply expand_pass|].
    replace (4*S (precision h)+0+7) with (S (precision (S h)))
      by (unfold precision; cbn [level]; lia).
    replace (h+S w) with (S h+w) by lia.
    replace (4*S w+y) with (4*w+(4+y)) by lia. apply IHw.
    cbn [raise_cost]. rewrite Nat.add_0_r. reflexivity.
Qed.

Fixpoint tally n y := match n with
  | 0 => 0 | S j => 10*y + tally j (10*y) end.
Definition index n := level (tally n 1).

Fixpoint scale_cost n y h := match n with
  | 0 => 1+6*(4*y)+6
  | S j => 1+6*(4*y)+7+raise_cost (10*y) h+scale_cost j (10*y) (h+10*y) end.
Lemma scale n y h :
  segment (reg (mode 6) n (S (precision h)) 0 (4*y) 5 0)
          (block (mode 3) 0 (precision (h+tally n y)) 2 0 (4*10^n*y) 0) (scale_cost n y h).
Proof.
  revert y h. induction n; intros y h.
  - eapply charge. cbn [tally Nat.pow]. rewrite Nat.add_0_r, Nat.mul_1_r.
    via (block (mode 4) 0 (S (precision h)) 2 (4*y) 0 0).
    eapply join; [apply transfer; lia|]. rewrite Nat.add_0_r. normalized 2 3.
    cbn [scale_cost]. lia.
  - eapply charge. via (block (mode 4) (S n) (S (precision h)) 2 (4*y) 0 0).
    eapply join; [apply transfer; lia|]. rewrite Nat.add_0_r.
    send (block (mode 6) n (S (precision h)) 0 0 (S (4*y)) 0).
    unfold block at 1. replace (S (4*y)*5) with (5+10*y*2) by lia.
    eapply join; [apply raise_precision|].
    cbn [tally]. rewrite Nat.add_0_r, Nat.add_assoc, Nat.pow_succ_r by lia.
    replace (4*(10*10^n)*y) with (4*10^n*(10*y)) by nia. apply IHn.
    cbn [scale_cost]. lia.
Qed.

Lemma init n : segment (reg 89 n 0 0 0 0 0)
  (block (mode 3) 0 (S (2*index n)*2) 2 0 (4*10^n) 0) (22+scale_cost n 1 0).
Proof.
  eapply join; [apply (expand_pass n 0 0 0 0)|]. unfold index.
  replace (S (2*level (tally n 1))*2) with (precision (0+tally n 1))
    by (unfold precision; rewrite Nat.add_0_l; lia).
  rewrite <- (Nat.mul_1_r (4*10^n)). apply (scale n 1 0).
Qed.

(* In mode 3 the precision register now contains twice the current
   factor minus two. The two inner loops see different parities: mode
   1 drains an even number of units, mode 0 leaves one unit behind. *)
Lemma upper_add e x y w t :
  segment (block (mode 1) 0 (e*2) x y w (t*2))
          (block (mode 3) 0 ((e+t)*2) x (e+y) w 0) (13*e+6*t+1).
Proof.
  revert y t. induction e; intros y t; eapply charge.
  - via (block (mode 3) 0 0 x y w (t*2)).
    replace ((0+t)*2) with (t*2+0) by lia. unfold block. apply (restore Upper).
  - lia.
  - send (block (mode 1) 0 (e*2) x (S y) w (S t*2)).
    replace (S e+t) with (e+S t) by lia.
    replace (S e+y) with (e+S y) by lia. apply IHe.
  - lia.
Qed.
Lemma upper e x y w :
  segment (block (mode 3) 0 (S e*2) x y w 0)
          (block (mode 3) 0 (S e*2) 0 (x*S e+y) w 0) (x*(13*S e+1)).
Proof.
  revert y. induction x; intro y; [apply empty|].
  eapply charge. send (block (mode 1) 0 (e*2) x (S y) w (1*2)). eapply join; [apply upper_add|].
  replace (e+1) with (S e) by lia.
  replace (S x*S e+y) with (x*S e+(e+S y)) by lia. apply IHx. nia.
Qed.
Lemma lower_add e x y w t :
  segment (block (mode 0) 0 (S (e*2)) x y w (t*2))
          (block (mode 2) 0 (S ((e+t)*2)) (e+x) y w 0) (13*e+6*t+1).
Proof.
  revert x t. induction e; intros x t; eapply charge.
  - via (block (mode 2) 0 1 x y w (t*2)).
    replace (S ((0+t)*2)) with (t*2+1) by lia. unfold block. apply (restore Lower).
  - lia.
  - send (block (mode 0) 0 (S (e*2)) (S x) y w (S t*2)).
    replace (S e+t) with (e+S t) by lia.
    replace (S e+x) with (e+S x) by lia. apply IHe.
  - lia.
Qed.
Lemma lower e x y w :
  segment (block (mode 2) 0 (S (e*2)) x y w 0)
          (block (mode 2) 0 (S (e*2)) (w*S (S e)+x) y 0 0) (w*(13*e+2)).
Proof.
  revert x. induction w; intro x; [apply empty|].
  eapply charge. via (block (mode 0) 0 (S (e*2)) (2+x) y w (0*2)). eapply join; [apply lower_add|].
  rewrite Nat.add_0_r.
  replace (S w*S (S e)+x) with (w*S (S e)+(e+(2+x))) by lia. apply IHw. nia.
Qed.

Definition at_factor e a b := block (mode 3) 0 (e*2) b 0 a 0.
Definition descent_cost e a b := b*(19*S e+1)+a*(13*e+2)+13.
Lemma descend e a b : segment (at_factor (S e) a b)
  (at_factor e (b*S e) (a*S (S e))) (descent_cost e a b).
Proof.
  eapply charge. unfold at_factor. eapply join; [apply upper|]. rewrite Nat.add_0_r.
  eapply join with (y:=block (mode 2) 0 (S (e*2)) 0 (b*S e) a 0); [normalized 2 3|].
  eapply join; [apply lower|]. rewrite Nat.add_0_r.
  via (block (mode 4) 0 (S (e*2)) (a*S (S e)) (b*S e) 0 0).
  eapply join; [apply transfer; lia|]. rewrite Nat.add_0_r. normalized 2 3.
  unfold descent_cost. nia.
Qed.

(* Products for cutoffs 2,4,6,...; e.g. cutoff 4 uses (2*4*2)/(3*3). *)
Definition even_factor k := S (S (2*k)).
Fixpoint numerator k := match k with
  | 0 => 2
  | S i => even_factor (S i) * even_factor i * numerator i end.
Fixpoint denominator k := match k with
  | 0 => 1
  | S i => S (even_factor i) * S (even_factor i) * denominator i end.
Fixpoint product_cost e a b := match e with
  | 0 => 0
  | S j => descent_cost j a b + product_cost j (b*S j) (a*S (S j)) end.
Lemma products k a b :
  segment (at_factor (S (2*k)) a b)
          (at_factor 0 (b*denominator k) (a*numerator k)) (product_cost (S (2*k)) a b).
Proof.
  revert a b. induction k; intros a b.
  - eapply charge; [apply (descend 0)|]. change (descent_cost 0 a b = descent_cost 0 a b + 0). lia.
  - cbn [numerator denominator].
    replace (even_factor (S k)) with (S (S (even_factor k)))
      by (unfold even_factor; lia).
    replace (S (2*S k)) with (S (S (S (2*k)))) by lia.
    eapply charge. eapply join; [apply descend|].
    eapply join; [apply descend|].
    rewrite !Nat.mul_assoc. apply IHk.
    cbn [product_cost]. unfold even_factor. reflexivity.
Qed.

(* The untagged divider stores one fewer unit of the divisor. *)
Definition division q n d t := block 1 q 0 n t d 0.
Lemma launch n d : segment (at_factor 0 (S d) n) (division 0 n d 0) 1.
Proof. unfold at_factor, division. direct. Qed.

Lemma cancel_pairs k q n d t :
  segment (division q (k+n) (k+d) t) (division q n d (k+t)) k.
Proof.
  revert t. induction k; intro t; [apply empty|]. eapply charge. unfold division.
  via (block 1 q 0 (k+n) (S t) (k+d) 0).
  replace (S k+t) with (k+S t) by lia. apply IHk. reflexivity.
Qed.
Lemma clear_divisor q d t : segment (division q 0 d t) (division q 0 0 0) (d+t).
Proof.
  unfold division. induction d.
  - induction t; [apply empty|]. eapply charge. via (block 1 q 0 0 t 0 0). apply IHt. reflexivity.
  - eapply charge. via (block 1 q 0 0 t d 0). apply IHd. reflexivity.
Qed.
Lemma digit_wrap q n d : q<10 ->
  segment (block (mode 5) (S q) 0 n 0 d 0) (division (S q mod 10) n d 0) 1.
Proof.
  unfold division. intro L.
  do 10 (destruct q as [|q]; [let j := match goal with
      |- segment (block _ ?i _ _ _ _ _) _ _ => eval vm_compute in (i mod 10) end in
    change (S _ mod 10) with j; direct|]). lia.
Qed.
Lemma quotient_step q n d : q<10 ->
  segment (division q (S d+n) d 0) (division (S q mod 10) n d 0) (7*d+2).
Proof.
  intro L. eapply charge. replace (S d+n) with (d+S n) by lia.
  eapply join with (y:=division q (S n) 0 (d+0)).
  - rewrite <- (Nat.add_0_r d) at 2. apply cancel_pairs.
  - rewrite Nat.add_0_r. unfold division. via (block (mode 5) (S q) 0 n d 0 0).
    eapply join; [apply transfer; lia|]. rewrite Nat.add_0_r. now apply digit_wrap.
  - lia.
Qed.
Definition division_cost n d := n/S d*(7*d+2)+d+n mod S d.
Lemma quotient n d q : q<10 ->
  segment (division q n d 0) (division ((n / S d+q) mod 10) 0 0 0) (division_cost n d).
Proof.
  revert q. induction n as [n IH] using lt_wf_ind. intros q Q.
  destruct (le_dec (S d) n) as [L|L].
  - set (r:=n-S d). assert (H : r<n) by (unfold r; lia).
    replace n with (S d+r) by (unfold r; lia).
    eapply charge. eapply join; [apply quotient_step; assumption|].
    replace ((S d+r)/S d) with (1+r/S d).
    + replace (1+r/S d+q) with (r/S d+S q) by lia.
      rewrite <- Nat.Div0.add_mod_idemp_r. apply IH; [auto|].
      apply Nat.mod_upper_bound; lia.
    + rewrite <- Nat.div_add_l by lia. now rewrite Nat.mul_1_l.
    + unfold division_cost. replace (S d+r) with (1*S d+r) by lia.
      rewrite Nat.div_add_l by lia.
      replace ((1*S d+r) mod S d) with (r mod S d) by
        (rewrite Nat.add_comm, Nat.Div0.mod_add; reflexivity). nia.
  - eapply charge. rewrite Nat.div_small by lia. rewrite Nat.add_0_l, Nat.mod_small by lia.
    replace d with (n+(d-n)) at 1 by lia.
    rewrite <- (Nat.add_0_r n) at 1.
    eapply join; [apply cancel_pairs|apply clear_divisor].
    unfold division_cost. rewrite Nat.div_small, Nat.mod_small by lia. lia.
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

Definition tagged_cost n :=
  (22+scale_cost n 1 0) +
  (product_cost (S (2*index n)) (4*10^n) 2 +
   (1+division_cost (4*10^n*numerator (index n)) (Nat.pred (2*denominator (index n))))).
Theorem tagged n : segment (89*pw 2 n)%Z (pw 2 (digit n)) (tagged_cost n).
Proof.
  pose proof (denominator_pos (index n)) as H.
  destruct (2*denominator (index n)) as [|d] eqn:F; [lia|].
  eapply charge.
  replace (89*pw 2 n)%Z with (reg 89 n 0 0 0 0 0)
    by (unfold reg; rewrite !pw_zero; ring).
  eapply join; [apply init|].
  eapply join; [apply products|]. rewrite machine_digit, F.
  eapply join; [apply launch|]. eapply join; [apply quotient; lia|].
  rewrite Nat.add_0_r. unfold division, block, reg. rewrite !pw_zero, !Z.mul_1_r, Z.mul_1_l.
  apply empty.
  unfold tagged_cost. rewrite F, Nat.add_0_r. reflexivity.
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
Lemma segment_sound x y k : segment x y k ->
  after k x = Some y /\ forall i j, i<k -> after i x <> Some (pw 2 j).
Proof.
  induction 1 as [x|x y L H|x y z a b _ [A U] _ [B V]].
  - split; [reflexivity|lia].
  - split; [cbn [after]; now rewrite H|].
    intros [|i] j I; [cbn [after]; specialize (L j); congruence|lia].
  - split; [now rewrite (after_plus _ _ _ _ A)|].
    intros i j I. destruct (lt_dec i a); [auto|].
    replace i with (a+(i-a)) by lia. rewrite (after_plus _ _ _ _ A). apply V; lia.
Qed.

Theorem tagged_power n : exists k,
  after k (89*pw 2 n)%Z = Some (pw 2 (digit n)) /\
  forall i j, i<k -> after i (89*pw 2 n)%Z <> Some (pw 2 j).
Proof. exists (tagged_cost n). exact (segment_sound _ _ _ (tagged n)). Qed.

Theorem pigame_runtime n :
  after (S (tagged_cost n)) (pw 2 n) = Some (pw 2 (digit n)) /\
  (forall i j, i<tagged_cost n -> after (S i) (pw 2 n) <> Some (pw 2 j)).
Proof. cbn [after]. rewrite restart. exact (segment_sound _ _ _ (tagged n)). Qed.
Lemma division_lower n d : n <= division_cost n d.
Proof. unfold division_cost. pose proof (Nat.div_mod n (S d) ltac:(lia)). nia. Qed.
Theorem pigame_lower n : 4*10^n*numerator (index n) < S (tagged_cost n).
Proof.
  unfold tagged_cost. pose proof (division_lower (4*10^n*numerator (index n))
    (Nat.pred (2*denominator (index n)))). lia.
Qed.
Print Assumptions pigame_runtime.
Print Assumptions pigame_lower.

(* Amortize expansion against the increase in precision. *)
Lemma raise_bound w h : raise_cost w h + 30*level h <= 30*level (h+w).
Proof.
  revert h. induction w; intro h; [rewrite Nat.add_0_r; apply Nat.le_refl|].
  specialize (IHw (S h)). replace (h+S w) with (S h+w) by lia.
  cbn [raise_cost]. unfold precision. cbn [level] in IHw. lia.
Qed.
Lemma scale_bound n y h : 0<y -> scale_cost n y h + 30*level h + 4*y <=
  30*level (h+tally n y) + 40*(10^n*y).
Proof.
  revert y h. induction n; intros y h Y.
  - cbn [scale_cost tally Nat.pow]. rewrite Nat.add_0_r. lia.
  - specialize (IHn (10*y) (h+10*y) ltac:(lia)). pose proof (raise_bound (10*y) h).
    cbn [scale_cost tally]. rewrite Nat.add_assoc, Nat.pow_succ_r'. nia.
Qed.

(* Except on the last descent, the sum of the two accumulators at least
   doubles. Charge each pass to the increase; keep 33 units for the last. *)
Fixpoint mass e a b := match e with
  | 0 => a+b | S j => mass j (b*S j) (a*S (S j)) end.
Lemma product_bound e a b : 0<a -> 0<b ->
  product_cost e a b + 66*(a+b) <= 99*mass e a b.
Proof.
  revert a b. induction e; intros a b A B; [cbn [product_cost mass];lia|].
  cbn [product_cost mass]. unfold descent_cost.
  specialize (IHe (b*S e) (a*S (S e)) ltac:(nia) ltac:(nia)).
  destruct e; [cbn [mass product_cost];lia|]. nia.
Qed.
Lemma mass_exact k a b : mass (S (2*k)) a b = b*denominator k+a*numerator k.
Proof.
  revert a b. induction k; intros a b; [reflexivity|].
  replace (S (2*S k)) with (S (S (S (2*k)))) by lia.
  change (mass (S (2*k)) (a*S (S (S (S (2*k))))*S (S (2*k)))
    (b*S (S (S (2*k)))*S (S (S (2*k)))) = b*denominator (S k)+a*numerator (S k)).
  rewrite IHk. cbn [numerator denominator]. unfold even_factor. ring.
Qed.
Lemma product_sizes k :
  k < numerator k /\ S (even_factor k)*denominator k <= even_factor k*numerator k.
Proof.
  induction k as [|k [N D]]; [cbn;lia|].
  cbn [numerator denominator].
  replace (even_factor (S k)) with (even_factor k + 2) by (unfold even_factor;lia).
  set (u:=even_factor k) in *. assert (U:2<=u) by (unfold u,even_factor;lia).
  split.
  - assert (2*numerator k <= (u+2)*u*numerator k) by (apply Nat.mul_le_mono_r;nia). lia.
  - pose proof (Nat.mul_le_mono_l _ _ ((u+2)*(u+2)) D).
    assert (L : S (u+2)*S u <= (u+2)*(u+2)) by nia.
    pose proof (Nat.mul_le_mono_r _ _ (S u*denominator k) L). nia.
Qed.
Lemma division_upper n d : division_cost n d <= 7*n+d.
Proof. unfold division_cost. pose proof (Nat.div_mod n (S d) ltac:(lia)). nia. Qed.
Theorem pigame_upper n : S (tagged_cost n) <= 200*(4*10^n*numerator (index n)).
Proof.
  assert (P:0<10^n) by (pose proof (Nat.pow_nonzero 10 n ltac:(lia));lia).
  pose proof (scale_bound n 1 0 ltac:(lia)) as A.
  rewrite Nat.add_0_l, Nat.mul_1_r in A. fold (index n) in A.
  pose proof (product_bound (S (2*index n)) (4*10^n) 2 ltac:(lia) ltac:(lia)) as B.
  rewrite mass_exact in B.
  pose proof (division_upper (4*10^n*numerator (index n)) (Nat.pred (2*denominator (index n)))) as C.
  destruct (product_sizes (index n)) as [I D].
  assert (U:2<=even_factor (index n)) by (unfold even_factor;lia).
  assert (J:denominator (index n)<=numerator (index n)) by nia.
  assert (L:4*10^n <= 4*10^n*numerator (index n)).
  { apply Nat.le_mul_r. lia. }
  assert (M:4*numerator (index n) <= 4*10^n*numerator (index n)).
  { apply Nat.mul_le_mono_r. lia. }
  clear D U. unfold tagged_cost. lia.
Qed.
Print Assumptions pigame_upper.

(* First strictly subsequent power, even for exponents >= 10. *)
Theorem first_power n : exists k,
  after (S k) (pw 2 n) = Some (pw 2 (digit n)) /\
  forall i j, i<k -> after (S i) (pw 2 n) <> Some (pw 2 j).
Proof.
  exists (tagged_cost n). exact (pigame_runtime n).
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
