From Fractran Require Import Semantics.
From Stdlib Require Import Znumtheory.
Import ListNotations.
Open Scope Z_scope.

Definition eight : program :=
  [(1,17745); (11,65); (637,55); (31142475,22);
   (8450,9); (324201153375,56); (1,25); (232331967868,1)]%positive.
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

Definition W a b f d x y := 5^a*2^b*7^f*3^d*11^x*13^y.
Definition answer a b := W a b 0 0 0 0.
Definition count n d a b := W a b (d-a) (3*(n-b)) 0 0.
Definition checkpoint b := answer (b mod 2) b.
Ltac coprime :=
  unfold W; rewrite ?Z.pow_0_r;
  repeat first [apply rel_prime_mult | apply rp_pow; [|lia] | apply Zgcd_1_rel_prime; reflexivity].
Lemma split_W a b f d x y i j k l r s :
  0<=a -> 0<=b -> 0<=f -> 0<=d -> 0<=x -> 0<=y ->
  0<=i -> 0<=j -> 0<=k -> 0<=l -> 0<=r -> 0<=s ->
  W a b f d x y * W i j k l r s = W (a+i) (b+j) (f+k) (d+l) (x+r) (y+s).
Proof. intros. unfold W. repeat rewrite Z.pow_add_r by lia. ring. Qed.
Ltac scale := first [rewrite split_W by lia; f_equal;lia | unfold W;repeat rewrite Z.pow_add_r by lia;ring].
Ltac div2 a := pose proof (Z.div_mod a 2 ltac:(lia)); pose proof (Z.mod_pos_bound a 2 ltac:(lia)).
Ltac box n q t lo hi :=
  match goal with |- path _ ?u [] ?v =>
    replace u with (lo*t) by scale; replace v with (hi*t) by scale;
    apply (block_sound n q); [coprime|vm_compute;reflexivity]
  end.
Ltac word n q t lo hi :=
  lazymatch goal with |- path _ ?u [] ?v =>
    let mid:=eval vm_compute in (lo*232331967868) in
    replace u with (lo*t) by scale; replace v with (hi*t) by scale;
    eapply skip with (y:=mid*t);
    [ idtac | apply (check_sound eight q); [coprime|vm_compute;reflexivity]
    | apply (block_sound n q); [coprime|vm_compute;reflexivity]]
  end.
Lemma diagonal n : answer n n=10^n.
Proof. unfold answer,W. rewrite !Z.pow_0_r,!Z.mul_1_r,<-Z.pow_mul_l. reflexivity. Qed.
Lemma off_diagonal a n : 0<=a<n -> quiet (answer a n).
Proof.
  intros A e E K. unfold answer,W in K. rewrite !Z.pow_0_r, !Z.mul_1_r in K.
  destruct (Z_le_gt_dec e a) as [L|G].
  - assert (10^e <= 10^a) by (apply Z.pow_le_mono_r;lia).
    rewrite <-K in H. change (5^a * 2^n <= (5*2)^a) in H. rewrite Z.pow_mul_l in H.
    assert (2^a < 2^n) by (apply Z.pow_lt_mono_r;lia).
    assert (0<5^a) by (apply Z.pow_pos_nonneg;lia). nia.
  - change (5^a * 2^n = (5*2)^e) in K. rewrite Z.pow_mul_l in K.
    replace (5^e) with (5^a * (5*5^(e-a-1))) in K.
    + rewrite <-Z.mul_assoc in K. apply Z.mul_reg_l in K; [|pose proof (Z.pow_pos_nonneg 5 a); lia].
      apply (missing 5 (2^n)); [lia|coprime|]. rewrite K. apply Z.divide_mul_l, Z.divide_factor_l.
    + change (5^a * (5^1*5^(e-a-1)) = 5^e).
      rewrite <- !Z.pow_add_r by lia. f_equal. lia.
Qed.
Lemma clear_step a n : 0<=a -> 2<=n -> step (answer (2+a) n) = Some (answer a n).
Proof.
  intros. unfold answer. replace n with (2+(n-2)) by lia.
  set (t:=W a (n-2) 0 0 0 0).
  replace (W (2+a) (2+(n-2)) 0 0 0 0) with (100*t) by (unfold t;scale).
  replace (W a (2+(n-2)) 0 0 0 0) with (4*t) by (unfold t;scale).
  apply (check_sound eight (7*9*11*169)); [unfold t;coprime|vm_compute;reflexivity].
Qed.
Lemma clear a n : 0<=a<n -> 2<=n -> path (a/2) (answer a n) [] (answer (a mod 2) n).
Proof.
  induction a as [a IH] using (well_founded_ind (Z.lt_wf 0)). intros A N.
  destruct (Z_lt_ge_dec a 2).
  - rewrite Z.div_small,Z.mod_small by lia. apply stay.
  - div2 a. div2 (a-2). replace (a/2) with ((a-2)/2+1) by lia.
    eapply skip with (y:=answer (a-2) n); [apply off_diagonal;lia| |].
    + pose proof (clear_step (a-2) n ltac:(lia) N) as C. replace (2+(a-2)) with a in C by lia. exact C.
    + replace (a mod 2) with ((a-2) mod 2) by lia. apply IH;lia.
Qed.

Lemma pair n d a b : 0<=a<d -> 0<=b<n ->
 path 2 (count n d a b) [] (count n d (a+1) (b+1)).
Proof.
  intros. unfold count.
  box 2%nat (11*169) (W a b (d-a-1) (3*(n-b)-3) 0 0)
    (W 0 0 1 3 0 0) (W 1 1 0 0 0 0).
Qed.

Lemma carry b f d x : 1<=b -> 1<=f -> 0<=d -> 1<=x ->
 path 3 (W 0 b f d x 1) [] (W 0 (b-1) (f-1) (d+2) (x-1) 0).
Proof.
  intros. box 3%nat (25*169) (W 0 (b-1) (f-1) d (x-1) 0)
    (W 0 1 1 0 1 1) (W 0 0 0 2 0 0).
Qed.
Lemma two_at_once a b f d : 0<=a -> a mod 2=0 -> 0<=b -> 0<=f -> 0<=d ->
 path a (W a b f d 1 1) [] (W 0 b (a+f) d 1 1).
Proof.
  revert f. induction a as [a IH] using (well_founded_ind (Z.lt_wf 0)). intros f A E B F D.
  destruct (Z.eq_dec a 0) as [->|N]; [rewrite Z.add_0_l; apply stay|]. div2 a. div2 (a-2).
  eapply priced with (a:=2) (y:=W (a-2) b (2+f) d 1 1).
  - box 2%nat (11*169) (W (a-2) b f d 0 0) (W 2 0 0 0 1 1) (W 0 0 2 0 1 1).
  - replace (a+f) with (a-2+(2+f)) by lia. apply IH;lia.
  - lia.
Qed.
Lemma reload n d b : 3<=d -> d mod 2=1 -> 0<=b<n ->
 path (d+6) (count n d d b) [] (count n d 0 b).
Proof.
  intros D P B. div2 d. div2 (d+1). unfold count.
  eapply priced with (a:=2) (y:=W (d+1) (b+1) 0 (3*(n-b)-2) 1 1).
  - box 2%nat (7*11*169) (W d b 0 (3*(n-b)-3) 0 0) (W 0 0 0 3 0 0) (W 1 1 0 1 1 1).
  - eapply prefix; [apply two_at_once;lia|].
    pose proof (carry (b+1) (d+1+0) (3*(n-b)-2) 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as T.
    replace (b+1-1) with b in T by lia. replace (d+1+0-1) with (d-0) in T by lia.
    replace (3*(n-b)-2+2) with (3*(n-b)) in T by lia. exact T.
  - lia.
Qed.
Lemma division n d a b : 3<=d<=n -> d mod 2=1 -> 1<=a<=d -> a<=b<=n -> (d | b-a) ->
  exists e r, 1<=e<=d /\ 0<=r /\ r*d+e=a+n-b /\ (d | n-e) /\
    path (2*(n-b)+(d+6)*r) (count n d a b) [] (count n d e n).
Proof.
  intros D O. remember (n-b) as fuel eqn:F. revert a b F.
  induction fuel as [i IH] using (well_founded_ind (Z.lt_wf 0)). intros a b F A B K.
  destruct (Z.eq_dec b n) as [->|N].
  - exists a,0. split; [exact A|]. split; [lia|]. split; [lia|]. split; [exact K|].
    replace (2*i+(d+6)*0) with 0 by lia. apply stay.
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

Definition failed n d r := W r n (d-2-r) 0 0 0.
Lemma drain a b f : 0<=a -> 0<=b -> 0<=f ->
 path a (W a b f 11 4 0) []
  (W 0 b (a+f+a mod 2) 11 (4-a mod 2) (a mod 2)).
Proof.
  revert f. induction a as [a IH] using (well_founded_ind (Z.lt_wf 0)). intros f A B F.
  destruct (Z.eq_dec a 0) as [->|N].
  - rewrite !Z.add_0_l, Z.mod_0_l by lia. rewrite Z.add_0_r. apply stay.
  - destruct (Z.eq_dec a 1) as [->|N1].
    + change (1 mod 2) with 1. box 1%nat (25*9*11*169) (W 0 b f 0 0 0) (W 1 0 0 11 4 0) (W 0 0 2 11 3 1).
    + div2 a. div2 (a-2). eapply priced with (a:=2) (y:=W (a-2) b (2+f) 11 4 0).
      * box 2%nat (9*11*169) (W (a-2) b f 0 0 0) (W 2 0 0 11 4 0) (W 0 0 2 11 4 0).
      * replace (a+f) with (a-2+(2+f)) by lia. replace (a mod 2) with ((a-2) mod 2) by lia. apply IH;lia.
      * lia.
Qed.
Lemma fill b d z x : 0<=b -> 0<=d -> 0<=z -> 2<=x ->
 path (3*b) (W 0 b d z x 0) [] (W 0 0 d (3*b+z) x 0).
Proof.
  revert z. induction b as [b IH] using (well_founded_ind (Z.lt_wf 0)). intros z B D Z X.
  destruct (Z.eq_dec b 0) as [->|N]; [replace (3*0+z) with z by lia;apply stay|].
  eapply priced with (a:=3) (y:=W 0 (b-1) d (z+3) x 0).
  - box 3%nat (25*169) (W 0 (b-1) d z (x-2) 0) (W 0 1 0 0 2 0) (W 0 0 0 3 2 0).
  - replace (3*b+z) with (3*(b-1)+(z+3)) by lia. apply IH;lia.
  - lia.
Qed.
Lemma trim d z x : 1<=d -> 3<=z -> 2<=x ->
 path 6 (W 0 0 d z x 0) [] (W 0 0 d (z-1) (x-2) 0).
Proof.
  intros. box 6%nat (25*8*169) (W 0 0 (d-1) (z-3) (x-2) 0)
    (W 0 0 1 3 2 0) (W 0 0 1 2 0 0).
Qed.
Lemma ends t x y x' y' : path t x' [] y' -> x=x' -> y=y' -> path t x [] y.
Proof. now intros P -> ->. Qed.
Ltac align P := eapply (ends _ _ _ _ _ P);unfold count;f_equal;lia.
Lemma prep4 n d : 3<=n -> 3<=d ->
 path (3*(n-3)+12) (W 0 (n-3) d 11 4 0) [] (count n d 0 0).
Proof.
  intros. eapply prefix; [apply fill;lia|].
  change 12 with (6+6). eapply prefix; [apply trim;lia|].
  align (trim d (3*n+1) 2 ltac:(lia) ltac:(lia) ltac:(lia)).
Qed.
Definition extra n := if n=?3 then 12 else 0.
Lemma advance n d r : 3<=d<=n -> 0<=r<=d-3 ->
 path (3*n+r+1+6*(r mod 2)+extra n) (failed n d r) [] (count n d 0 0).
Proof.
  intros D R. unfold failed. eapply priced with (a:=1) (y:=W (r+3) (n-3) (d-3-r) 11 4 0).
  - box 1%nat (9*11*169) (W r (n-3) (d-3-r) 0 0 0) (W 0 3 1 0 0 0) (W 3 0 0 11 4 0).
  - eapply priced with (a:=r+3) (b:=3*n-3+6*(r mod 2)+extra n); [apply drain;lia| |reflexivity].
    div2 r. div2 (r+3). unfold extra. destruct (Z.eq_dec (r mod 2) 1) as [P|P].
    + assert (E:(n=?3)=false) by (apply Z.eqb_neq; lia). rewrite E,P. replace ((r+3) mod 2) with 0 by lia.
      replace (r+3+(d-3-r)+0) with d by lia.
      replace (3*n-3+6*1+0) with (3*(n-3)+12) by lia. apply prep4;lia.
    + replace (r mod 2) with 0 by lia. replace ((r+3) mod 2) with 1 by lia.
      replace (r+3+(d-3-r)+1) with (d+1) by lia.
      destruct (n=?3) eqn:E.
      * apply Z.eqb_eq in E. assert (d=3) by lia. subst n d.
        eapply priced with (a:=6) (y:=W 0 0 3 11 4 0).
        -- box 6%nat (25*8*7*9*11*169) (W 0 0 0 0 0 0) (W 0 0 4 11 3 1) (W 0 0 3 11 4 0).
        -- exact (prep4 3 3 ltac:(lia) ltac:(lia)).
        -- reflexivity.
      * apply Z.eqb_neq in E.
        eapply priced; [apply carry;lia| |].
        -- eapply prefix; [apply fill;lia|].
           align (trim d (3*n+1) 2 ltac:(lia) ltac:(lia) ltac:(lia)).
        -- lia.
  - ring.
Qed.

Lemma odd_div n k : n mod 2=1 -> (k | n) -> k mod 2=1.
Proof.
  intros P [m E]. div2 k. destruct (Z.eq_dec (k mod 2) 1); [assumption|].
  assert (K:k=2*(k/2)) by lia.
  assert (n mod 2=0) by (replace n with ((m*(k/2))*2) by nia;apply Z.mod_mul;lia). lia.
Qed.
Lemma search n d r : 3<=d<=n -> n mod 2=1 -> d mod 2=1 -> 0<=r<=d-3 ->
 (forall j, 1<j<d -> ~(j|n)) ->
 exists f t, d<=f<=n /\ (f|n) /\ (forall j,1<j<f -> ~(j|n)) /\
   2*n*(f-d+2)<=t<=6*n*(f-d+2) /\ path t (failed n d r) [] (answer f n).
Proof.
  intros D O. remember (n-d) as fuel eqn:F. revert r d D F.
  induction fuel as [i IH] using (well_founded_ind (Z.lt_wf 0)). intros r d D F P R L.
  destruct (division n d 1 1 D P ltac:(lia) ltac:(lia) ltac:(rewrite Z.sub_diag;apply Z.divide_0_r))
    as (e&j&A&J&B&K&V).
  set (t:=3*n+r+1+6*(r mod 2)+extra n+(2+(2*(n-1)+(d+6)*j))).
  assert (T:path t (failed n d r) [] (count n d e n)).
  { unfold t. eapply prefix; [apply advance;lia|]. eapply prefix; [apply pair;lia|exact V]. }
  assert (U:4*n<=t<=12*n).
  { unfold t,extra. div2 r. destruct (n=?3) eqn:E.
    - apply Z.eqb_eq in E. assert (d=3) by lia. subst n d. nia.
    - apply Z.eqb_neq in E. nia. }
  destruct (Z.eq_dec e d) as [->|N].
  - exists d,t. split; [lia|]. split.
    + replace n with (n-d+d) by lia. auto using Z.divide_add_r,Z.divide_refl.
    + split; [assumption|]. split; [nia|]. unfold count in T.
      rewrite !Z.sub_diag, Z.mul_0_r in T. exact T.
  - assert (G:~(d|n)).
    { intro Q. assert (d|e) by (replace e with (n-(n-e)) by lia;auto using Z.divide_sub_r).
      apply Z.divide_pos_le in H;lia. }
    assert (d<>n) by (intro E;apply G;rewrite E;apply Z.divide_refl).
    div2 d. div2 n. div2 (d+2).
    assert (L':forall k,1<k<d+2 -> ~(k|n)).
    { intros k Z M. pose proof (odd_div n k O M). div2 k.
      destruct (Z.eq_dec k d) as [->|NE]; [contradiction|apply (L k ltac:(lia) M)]. }
    destruct (IH (i-2) ltac:(lia) e (d+2) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) L')
      as (f&u&D'&Q&L''&U'&T').
    exists f,(t+u). split; [lia|]. split; [exact Q|]. split; [exact L''|]. split; [nia|].
    eapply prefix; [exact T|]. unfold count. replace (3*(n-n)) with 0 by lia.
    unfold failed in T'. replace (d+2-2) with d in T' by lia. exact T'.
Qed.

Lemma start_odd n : 3<=n -> n mod 2=1 -> path 10 (checkpoint (n-1)) [] (failed n 3 0).
Proof.
  intros N P. div2 n. div2 (n-1). unfold checkpoint,answer,failed.
  replace ((n-1) mod 2) with 0 by lia.
  change 10 with (9+1) at 1.
  word 9%nat (25*7*9*11*169) (W 0 (n-3) 0 0 0 0) (W 0 2 0 0 0 0) (W 0 3 1 0 0 0).
  rewrite split_W by lia. apply off_diagonal;lia.
Qed.
Lemma start_even n : 3<=n -> n mod 2=0 -> path 15 (checkpoint (n-1)) [] (answer 2 n).
Proof.
  intros N P. div2 n. div2 (n-1). unfold checkpoint,answer.
  replace ((n-1) mod 2) with 1 by lia.
  eapply priced with (a:=10+1) (y:=W 0 (n-2) 2 6 0 0).
  - word 10%nat (25*7*9*11*169) (W 0 (n-2) 0 0 0 0) (W 1 1 0 0 0 0) (W 0 0 2 6 0 0).
    rewrite split_W by lia. apply off_diagonal;lia.
  - box 4%nat (25*7*9*11*169) (W 0 (n-2) 0 0 0 0) (W 0 0 2 6 0 0) (W 2 2 0 0 0 0).
  - reflexivity.
Qed.
Definition is_prime n := if prime_dec n then true else false.
Lemma finish f n : 2<=f<=n -> (f|n) -> (forall k,1<k<f -> ~(k|n)) ->
 path (f/2) (answer f n) (filter is_prime [n]) (checkpoint n).
Proof.
  intros B F L. unfold checkpoint. cbn [filter]. unfold is_prime.
  destruct (prime_dec n) as [P|P].
  - destruct (prime_divisors n P f F) as [E|[E|[E|E]]];try lia. subst f.
    rewrite diagonal. div2 n. div2 (n-2).
    replace (n/2) with ((n-2)/2+1) by lia. eapply emit with (y:=answer (n-2) n);[lia| |].
    + rewrite <-diagonal. pose proof (clear_step (n-2) n ltac:(lia) ltac:(lia)) as C.
      replace (2+(n-2)) with n in C by lia. exact C.
    + replace (n mod 2) with ((n-2) mod 2) by lia. apply clear;lia.
  - assert (f<>n) by (intros ->;apply P,prime_alt;split;[lia|exact L]).
    assert (n mod 2=f mod 2).
    { div2 n. div2 f. destruct (Z.eq_dec (n mod 2) 1) as [O|O]; [rewrite O; symmetry; now apply odd_div with n|].
      assert (f=2).
      { destruct (Z.eq_dec f 2);[assumption|]. exfalso. apply (L 2 ltac:(lia)). exists (n/2);lia. }
      subst f. lia. }
    rewrite H0. apply clear;lia.
Qed.
Theorem candidate n : 3<=n -> exists f t, (f|n) /\ 2<=f<=n /\
 (forall k,1<k<f -> ~(k|n)) /\
 (if n mod 2 =? 0 then t=16 else n*f<=t<=7*n*f) /\
 path t (checkpoint (n-1)) (filter is_prime [n]) (checkpoint n).
Proof.
  intro N. div2 n. destruct (n mod 2 =? 0) eqn:E.
  - apply Z.eqb_eq in E. assert (F: (2|n)) by (exists (n/2);lia).
    exists 2,16. split; [exact F|]. split; [lia|]. split; [intros;lia|]. split; [reflexivity|].
    eapply priced; [apply start_even;assumption|apply finish;auto;intros;lia|reflexivity].
  - apply Z.eqb_neq in E. assert (O:n mod 2=1) by lia.
    assert (Z:forall j,1<j<3 -> ~(j|n)).
    { intros j B J. pose proof (odd_div _ _ O J). assert (j=2) by lia. subst;discriminate. }
    destruct (search n 3 0 ltac:(lia) O eq_refl ltac:(lia) Z) as (f&u&A&F&L&C&T).
    exists f,(10+(u+f/2)). split; [exact F|]. split; [lia|]. split; [exact L|]. split.
    + div2 f. nia.
    + eapply prefix; [apply start_odd;assumption|]. eapply prefix; [exact T|apply finish;auto;lia].
Qed.
Lemma initial : path 16 10 [1;2] (checkpoint 2).
Proof.
  eapply emit with (e:=1) (y:=2323319678680) (t:=15); [lia|reflexivity|].
  eapply prefix with (a:=14) (b:=1) (y:=100).
  - replace 2323319678680 with (2323319678680*1) by ring. replace 100 with (100*1) by ring.
    apply (block_sound 14%nat (25*8*7*9*11*169)); [apply rel_prime_sym,rel_prime_1|vm_compute;reflexivity].
  - eapply emit with (e:=2) (y:=4) (t:=0); [lia|reflexivity|]. change (path 0 4 [] 4). apply stay.
Qed.
(* Logs include the seed at time zero; discard its exponent 1. *)
Theorem primegame m : exists t, path t 10 (1::2::filter is_prime (map Z.of_nat (seq 3 m)))
 (checkpoint (2+Z.of_nat m)).
Proof.
  induction m as [|m [t IH]]; [exists 16;exact initial|].
  destruct (candidate (Z.of_nat (3+m)) ltac:(lia)) as (f&u&_&_&_&_&P).
  replace (Z.of_nat (3+m)-1) with (2+Z.of_nat m) in P by lia.
  rewrite seq_S,map_app,filter_app. exists (t+u).
  replace (2+Z.of_nat (S m)) with (Z.of_nat (3+m)) by lia. exact (join _ _ _ _ _ _ _ IH P).
Qed.
Theorem infinite : ~halts step 10.
Proof.
  intros [k H]. induction H as [x F|k x y G _ IH]; [|assumption].
  unfold step,eight in F. cbn [guest] in F. rewrite Z.mod_1_r,Z.eqb_refl in F.
  repeat match type of F with context[if ?b then _ else _] => destruct b end; discriminate.
Qed.
Print Assumptions candidate.
Print Assumptions primegame.
Print Assumptions infinite.
