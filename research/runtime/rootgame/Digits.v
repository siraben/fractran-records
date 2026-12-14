From Fractran Require Import Timed Monomial.
Import ListNotations.
Open Scope nat_scope.

Inductive variant := Digits | Compact | Batch.
Definition listing v : program := match v with
| Digits => [(173,11);(311803400042866855277058983508200869984775050810605,389077);
 (605,209503);(77,2249);(1,1211);(9,173);(282475249,5);(13,21);(59339,3);
 (952144062838788094233965750170078954981566421356045,26);(346,7);(1,1024)]%positive
| Compact => [(173,11);(92884077,149645);(44926453,209503);(539,1689453125);
 (1,8477);(9,173);(49,13);(9765625,147);(20353277,3);(283637133,10);
 (346,49);(1,1024)]%positive
| Batch => [(29929,121);(37728211405186889488524137004492305268157781148083205,11644685533);
 (73205,43891507009);(539,2249);(1,1211);(9,173);(79792266297612001,5);
 (13,147);(3521116921,3);(351811353786445541633683468356053000538806190429198405,26);
 (3806,49);(1,1024)]%positive
end.
Definition step v := guest (listing v).
Notation run v := (elapsed (step v)).
Definition choose v (d c b:nat) := match v with Digits=>d | Compact=>c | Batch=>b end.
Definition buf v := match v with Compact=>13%Z | _=>5%Z end.
Definition tmp v := match v with Compact=>5%Z | _=>13%Z end.
(* b,t are scale-transfer units here, and trial units in reg. *)
Definition raw v c h n w b t u :=
 (pw 173 c * pw 11 h * pw 2 n * pw 3 w * pw 7 (b*choose v 1 1 2) *
  pw (tmp v) t * pw (buf v) u)%Z.
Definition reg v c h n w b t := raw v c h n w (b*choose v 1 2 1) (t*choose v 1 10 1) 0.
Definition trial v n w b t := reg v 0 0 n w b t.
Definition mode v := choose v 2 2 4.
Definition unit v := choose v 1 1 2.

(* Check priorities at the common symbolic multiplier. *)
Ltac single :=
  unfold step,trial,reg,raw,mode,unit,buf,tmp,choose;
  cbn [Nat.mul Nat.add]; rewrite ?pw_succ, ?pw_zero;
  lazymatch goal with |- guest _ ?s = Some ?target =>
    let src := parts s in let dst := parts target in
    lazymatch src with (?a,?m,?l) => lazymatch dst with (?d,_,_) =>
      let b := eval vm_compute in a in let c := eval vm_compute in d in
      let mask := eval vm_compute in l in
      replace s with (m*b)%Z by ring; replace target with (m*c)%Z by ring;
      certify_step mask
    end end
  end.
Tactic Notation "go" constr(dest) := eapply next with (y:=dest); [single|].

Section Stages.
Variable v:variant.
Ltac all_versions := destruct v; single.
Lemma init n : step v (173 * pw 2 n)%Z = Some (trial v n 2 0 0).
Proof. all_versions. Qed.
Lemma pair n w b t : step v (trial v n (S w) (S b) t) = Some (trial v n w b (S t)).
Proof. all_versions. Qed.
Lemma pairs i n w b t : run v i (trial v n (i+w) (i+b) t) (trial v n w b (i+t)).
Proof.
  revert t. induction i; intro t; [constructor|].
  rewrite !Nat.add_succ_l. eapply next; [apply pair|]. rewrite <- Nat.add_succ_r. apply IHi.
Qed.
Lemma restore c h n w b t u :
  step v (raw v c (unit v+h) n w b t u)=Some (raw v (unit v+c) h n w b t u).
Proof. all_versions. Qed.
Lemma twice n w b t u : run v 2 (raw v 0 (mode v) n w b t u) (raw v (mode v) 0 n w b t u).
Proof.
  replace (mode v) with (unit v+(unit v+0)) by (destruct v;reflexivity).
  eapply next; [apply restore|]. eapply next; [apply restore|constructor].
Qed.
Definition timesW := choose v 100 10 100.
Definition timesU := choose v 1 5 1.
Definition timesB := choose v 10 2 10.
Lemma growT n w b t u :
  run v 3 (raw v (mode v) 0 n w b (S t) u)
          (raw v (mode v) 0 n (timesW+w) b t (S u)).
Proof. eapply next; [|apply twice]. unfold timesW. all_versions. Qed.
Lemma growB n w b u :
  run v 3 (raw v (mode v) 0 n w (S b) 0 u)
          (raw v (mode v) 0 n w b 0 (timesU+u)).
Proof. eapply next; [|apply twice]. unfold timesU. all_versions. Qed.
Lemma scaleT n w b t u :
  run v (3*t) (raw v (mode v) 0 n w b t u)
          (raw v (mode v) 0 n (t*timesW+w) b 0 (t+u)).
Proof.
  revert w u. induction t; intros w u; [constructor|].
  eapply timed_join with (b:=3*t); [apply growT| |lia].
  replace (S t*timesW+w) with (t*timesW+(timesW+w)) by ring.
  rewrite Nat.add_succ_l,<-Nat.add_succ_r. apply IHt.
Qed.
Lemma scaleB n w b u :
  run v (3*b) (raw v (mode v) 0 n w b 0 u)
          (raw v (mode v) 0 n w 0 0 (b*timesU+u)).
Proof.
  revert u. induction b; intro u; [constructor|].
  eapply timed_join with (b:=3*b); [apply growB| |lia].
  replace (S b*timesU+u) with (b*timesU+(timesU+u)) by ring. apply IHb.
Qed.
Lemma exits c n w u : run v c (raw v c 0 n w 0 0 u) (raw v 0 0 n (2*c+w) 0 0 u).
Proof.
  revert w. induction c; intro w; [constructor|].
  replace (2*S c+w) with (2*c+(2+w)) by lia.
  eapply next; [|apply IHc]. all_versions.
Qed.
Lemma expand n w b u : run v u (raw v 0 0 n w b 0 u) (raw v 0 0 n w (u*timesB+b) 0 0).
Proof.
  revert b. induction u; intro b; [constructor|].
  replace (S u*timesB+b) with (u*timesB+(timesB+b)) by ring.
  eapply next; [|apply IHu]. unfold timesB. all_versions.
Qed.
Definition scale_cost q r := choose v (8*q) (32*q+24*r) (8*q+2).
Lemma advance_digit n q r : 0<r -> r<2*q ->
  run v (scale_cost q r) (trial v (S n) 0 (2*q-r) r) (trial v n (100*r) (2*(10*q)) 0).
Proof.
  intros R D. set (t:=r*choose v 1 10 1-1).
  set (b:=(2*q-r)*choose v 1 2 1).
  set (w:=choose v 96 6 92).
  eapply retime. eapply next with (y:=raw v (mode v) 0 n w b t 1).
  - unfold trial,reg. fold b. replace (r*choose v 1 10 1) with (S t) by
      (unfold t;destruct v;cbn [choose];lia).
    unfold w. all_versions.
  - eapply append_time; [apply scaleT|]. eapply append_time; [apply scaleB|].
    eapply append_time; [apply exits|].
    pose proof (expand n (2*mode v+(t*timesW+w)) 0 (b*timesU+(t+1))) as X.
    unfold trial,reg. rewrite !Nat.mul_0_l.
    match type of X with run _ _ _ ?z => replace (raw v 0 0 n (100*r) (2*(10*q)*choose v 1 2 1) 0 0) with z end.
    + exact X.
    + unfold t,b,w,timesU,timesW,timesB,mode. f_equal; destruct v; cbn [choose]; lia.
  - unfold t,b,timesU,scale_cost,mode. destruct v;cbn [choose];lia.
Qed.
End Stages.

Section Plain.
Variable v:variant.
Hypothesis plain:v<>Batch.
Ltac plain_step := destruct v; [single|single|contradiction].
Lemma refill n w b t : run v (2*t) (reg v 1 0 n w b t) (reg v 1 0 n w (t+b) 0).
Proof.
  revert b. induction t; intro b; [constructor|].
  replace (2*S t) with (S (S (2*t))) by lia. replace (S t+b) with (t+S b) by lia.
  eapply next with (y:=reg v 0 1 n w (S b) t); [plain_step|].
  eapply next; [|apply IHt]. plain_step.
Qed.
Lemma exit_one n w b : step v (reg v 1 0 n w (S b) 0)=Some (trial v n w b 0).
Proof. plain_step. Qed.
Lemma win_plain n w x : run v (4*x+2) (trial v n (S w) 0 (2*x)) (trial v n w (2*S x) 0).
Proof.
  eapply retime. eapply next with (y:=reg v 1 0 n w 3 (2*x)); [plain_step|].
  eapply append_time; [apply refill|]. replace (2*x+3) with (S (2*S x)) by lia.
  eapply next; [apply exit_one|constructor]. lia.
Qed.
Lemma convert_plain k n : run v (2*k) (trial v n 0 (2*k) 0) (trial v (k+n) 0 0 0).
Proof.
  revert n. induction k; intro n; [constructor|].
  replace (2*S k) with (S (S (2*k))) by lia. replace (S k+n) with (k+S n) by lia.
  eapply next with (y:=reg v 1 0 (S n) 0 (S (2*k)) 0); [plain_step|].
  eapply next; [apply exit_one|apply IHk].
Qed.
Lemma final_plain k r : 0<r -> r<2*k ->
  run v (2*k+2*r) (trial v 0 0 (2*k-r) r) (trial v k 0 0 0).
Proof.
  intros R B. destruct k as [|k]; [lia|].
  replace (2*S k-r) with (S (2*S k-r-1)) by lia.
  eapply retime. eapply next with (y:=reg v 1 0 1 0 (2*S k-r-1) r); [plain_step|].
  eapply append_time; [apply refill|]. replace (r+(2*S k-r-1)) with (S (2*k)) by lia.
  eapply next; [apply exit_one|]. replace (S k) with (k+1) by lia. apply convert_plain. lia.
Qed.
End Plain.

(* During the last conversion there can be an odd number of physical 7s. *)
Definition br c h n w b t := (pw 173 c * pw 11 h * pw 2 n * pw 3 w * pw 7 b * pw 13 t * pw 5 0)%Z.
Lemma physical c h n w b t : reg Batch c h n w b t=br c h n w (2*b) t.
Proof. unfold reg,raw,br. cbn [choose tmp buf]. rewrite !Nat.mul_1_r,Nat.mul_comm. reflexivity. Qed.
Ltac one := unfold br; single.
Tactic Notation "hop" constr(dest) := eapply next with (y:=dest); [one|].
Lemma refill_two n w b t : run Batch 3 (br 2 0 n w b (S (S t))) (br 2 0 n w (4+b) t).
Proof.
  hop (br 1 1 n w (2+b) (S t)). hop (br 0 2 n w (4+b) t).
  hop (br 2 0 n w (4+b) t). constructor.
Qed.
Lemma refill_all n w b k t :
  run Batch (3*k) (br 2 0 n w b (2*k+t)) (br 2 0 n w (4*k+b) t).
Proof.
  revert b. induction k; intro b; [constructor|].
  replace (2*S k+t) with (S (S (2*k+t))) by lia.
  replace (4*S k+b) with (4*k+(4+b)) by lia.
  eapply timed_join; [apply refill_two|apply IHk|lia].
Qed.
Lemma win_batch n w x : run Batch (3*x+3) (trial Batch n (S w) 0 (2*x)) (trial Batch n w (2*S x) 0).
Proof.
  unfold trial. rewrite !physical. eapply retime.
  hop (br 2 0 n w 6 (2*x)). rewrite <- (Nat.add_0_r (2*x)).
  eapply append_time; [apply refill_all|].
  replace (4*x+6) with (S (S (2*(2*S x)))) by lia.
  hop (br 1 0 n w (S (2*(2*S x))) 0). hop (br 0 0 n w (2*(2*S x)) 0). constructor. lia.
Qed.
Lemma end_batch k n h : h<2 -> k mod 2=h ->
  exists t, 2*t=7*k+3*h /\ run Batch t (br 0 h n 0 (4*k+h) 0) (br 0 0 (k+n) 0 0 0).
Proof.
  revert n h. induction k; intros n h H P; [subst h;exists 0;split;[reflexivity|constructor]|].
  pose proof (Nat.mod_upper_bound k 2 ltac:(lia)) as U.
  pose proof (Nat.div_mod k 2 ltac:(lia)). pose proof (Nat.div_mod (S k) 2 ltac:(lia)).
  destruct (IHk (S n) (k mod 2) U eq_refl) as (t&T&R).
  replace (S k+n) with (k+S n) by lia.
  destruct h as [|[|h]]; try lia.
  - assert (Z:k mod 2=1) by lia. rewrite Z in T,R.
    exists (2+t). split; [lia|]. replace (4*S k+0) with (4+(4*k)) by lia.
    hop (br 1 1 (S n) 0 (2+4*k) 0). hop (br 0 1 (S n) 0 (1+4*k) 0).
    replace (1+4*k) with (4*k+1) by lia. exact R.
  - assert (Z:k mod 2=0) by lia. rewrite Z in T,R.
    exists (5+t). split; [lia|]. replace (4*S k+1) with (5+(4*k)) by lia.
    hop (br 1 2 (S n) 0 (3+4*k) 0). hop (br 3 0 (S n) 0 (3+4*k) 0).
    hop (br 2 0 (S n) 0 (2+4*k) 0). hop (br 1 0 (S n) 0 (1+4*k) 0).
    hop (br 0 0 (S n) 0 (4*k) 0). rewrite Nat.add_0_r in R. exact R.
Qed.
Lemma final_batch q r : 0<r -> r<2*q -> q mod 2=r mod 2 ->
  run Batch ((7*q+3*r)/2) (trial Batch 0 0 (2*q-r) r) (trial Batch q 0 0 0).
Proof.
  intros R B P. unfold trial. rewrite !physical. destruct q as [|k]; [lia|].
  replace (2*(2*S k-r)) with (2+(2*(2*S k-r)-2)) by lia.
  set (b:=2*(2*S k-r)-2). destruct r as [|r]; [lia|].
  assert (C : b+2+2*r=4*S k-2) by (unfold b;lia).
  pose proof (Nat.mod_upper_bound k 2 ltac:(lia)). pose proof (Nat.mod_upper_bound r 2 ltac:(lia)).
  pose proof (Nat.div_mod k 2 ltac:(lia)). pose proof (Nat.div_mod r 2 ltac:(lia)).
  pose proof (Nat.div_mod (S k) 2 ltac:(lia)). pose proof (Nat.div_mod (S r) 2 ltac:(lia)).
  assert (Q:k mod 2 = r mod 2) by lia.
  destruct (end_batch k 1 (r mod 2) ltac:(lia) Q) as (t&T&J).
  rewrite Nat.add_1_r in J.
  eapply retime with (a:=3+(3*(r/2)+(2+t))); [|apply Nat.div_unique with (r:=0);lia].
  hop (br 1 1 1 0 b (S r)). hop (br 0 2 1 0 (2+b) r).
  hop (br 2 0 1 0 (2+b) r).
  pose proof (refill_all 1 0 (2+b) (r/2) (r mod 2)) as F.
  rewrite <- (Nat.div_mod r 2 ltac:(lia)) in F.
  eapply append_time; [exact F|].
  destruct (Nat.eq_dec (r mod 2) 0) as [Z|Z].
  - rewrite Z in T,J |- *. rewrite Nat.add_0_r in J.
    replace (4*(r/2)+(2+b)) with (2+4*k) by lia.
    hop (br 1 0 1 0 (1+4*k) 0). hop (br 0 0 1 0 (4*k) 0). exact J.
  - assert (O:r mod 2=1) by lia. rewrite O in T,J |- *.
    replace (4*(r/2)+(2+b)) with (4*k) by lia.
    hop (br 1 1 1 0 (2+4*k) 0). hop (br 0 1 1 0 (1+4*k) 0).
    replace (1+4*k) with (4*k+1) by lia. exact J.
Qed.

Definition q j := Nat.sqrt (2*100^j).
Definition rem j := 2*100^j-q j*q j.
Lemma size j : 10^j<=q j<2*10^j.
Proof.
  pose proof (Nat.sqrt_spec (2*100^j) (Nat.le_0_l _)) as Q. fold (q j) in Q.
  assert (P : 0<10^j) by (pose proof (Nat.pow_nonzero 10 j ltac:(lia));lia).
  replace (100^j) with (10^j*10^j) in Q by (rewrite <- Nat.pow_mul_l; reflexivity). nia.
Qed.
Lemma bounds j : q j*q j+rem j=2*100^j /\ 0<rem j<2*q j /\ q j mod 2=rem j mod 2.
Proof.
  pose proof (Nat.sqrt_spec (2*100^j) (Nat.le_0_l _)) as Q. fold (q j) in Q.
  assert (A:q j*q j+rem j=2*100^j) by (unfold rem;lia).
  assert (D:100^j mod 9=1) by
    (clear;induction j; [reflexivity|]; rewrite Nat.pow_succ_r',Nat.Div0.mul_mod,IHj;reflexivity).
  assert (X:forall k, k*k<>2*100^j /\ k*k<>1+2*100^j).
  { intro k. assert (B:k mod 9<9) by (apply Nat.mod_upper_bound;lia).
    split; intro H; apply (f_equal (fun z=>z mod 9)) in H; cbn beta in H;
    try rewrite (Nat.Div0.add_mod 1) in H;
    rewrite (Nat.Div0.mul_mod 2), D, (Nat.Div0.mul_mod k) in H;
    remember (k mod 9) as r; do 9 (destruct r; [discriminate|]);lia. }
  split; [exact A|]. split.
  - specialize (X (S (q j))) as K. specialize (X (q j)). nia.
  - assert (B:(q j*q j+rem j) mod 2=0) by (rewrite A,Nat.mul_comm;apply Nat.Div0.mod_mul).
    rewrite Nat.Div0.add_mod,Nat.Div0.mul_mod in B.
    pose proof (Nat.mod_upper_bound (q j) 2 ltac:(lia)).
    pose proof (Nat.mod_upper_bound (rem j) 2 ltac:(lia)).
    remember (q j mod 2) as x. remember (rem j mod 2) as y.
    destruct x as [|[|x]],y as [|[|y]];try lia;discriminate.
Qed.
Lemma next_root j : 10*q j<=q (S j)<10*q j+10.
Proof.
  pose proof (Nat.sqrt_spec (2*100^j) (Nat.le_0_l _)) as A. fold (q j) in A.
  pose proof (Nat.sqrt_spec (2*100^S j) (Nat.le_0_l _)) as B. fold (q (S j)) in B.
  rewrite Nat.pow_succ_r' in B. nia.
Qed.

Section Complete.
Variable v:variant.
Definition price x := choose v (6*x+2) (6*x+2) (5*x+3).
Fixpoint passes x k := match k with 0=>0 | S i=>price x+passes (S x) i end.
Definition ready n j := trial v n 0 (2*q j-rem j) (rem j).
Lemma stage j n x w k : x+k=q j -> x*x+w=2*100^j ->
  run v (passes x k+rem j) (trial v n w (2*x) 0) (ready n j).
Proof.
  destruct (bounds j) as [A [R P]]. revert x w. induction k; intros x w K W.
  - rewrite Nat.add_0_r in K. subst x. replace w with (rem j) by lia.
    pose proof (pairs v (rem j) n 0 (2*q j-rem j) 0) as B.
    rewrite !Nat.add_0_r in B. replace (rem j+(2*q j-rem j)) with (2*q j) in B by lia. exact B.
  - assert (B:2*x<w) by nia. set (r:=w-2*x-1).
    replace w with (2*x+S r) by (unfold r;lia).
    pose proof (pairs v (2*x) n (S r) 0 0) as L. rewrite !Nat.add_0_r in L.
    eapply retime. eapply append_time; [exact L|].
    eapply append_time with (x:=trial v n (S r) 0 (2*x)) (y:=trial v n r (2*S x) 0)
      (a:=choose v (4*x+2) (4*x+2) (3*x+3)).
    + destruct v; [apply win_plain;discriminate|apply win_plain;discriminate|apply win_batch].
    + apply IHk; unfold r;nia.
    + cbn [passes]. unfold price. destruct v;cbn [choose];lia.
Qed.
Fixpoint work j := match j with
  | 0 => 1+(passes 0 1+rem 0)
  | S i => work i + (scale_cost v (q i) (rem i) +
       (passes (10*q i) (q (S i)-10*q i)+rem (S i))) end.
Lemma through j n : run v (work j) (173*pw 2 (j+n))%Z (ready n j).
Proof.
  revert n. induction j; intro n.
  - cbn [work]. eapply next; [apply init|]. exact (stage 0 n 0 2 1 eq_refl eq_refl).
  - cbn [work]. rewrite Nat.add_succ_l,<-Nat.add_succ_r.
    destruct (bounds j) as [A [B P]]. pose proof (next_root j).
    eapply append_time; [apply IHj|]. eapply append_time; [apply advance_digit;lia|].
    apply stage; [lia|rewrite Nat.pow_succ_r';nia].
Qed.
Lemma last_digit x : run v (x/10) (trial v x 0 0 0) (pw 2 (x mod 10)).
Proof.
  induction x as [x IH] using lt_wf_ind. destruct (lt_dec x 10).
  - rewrite Nat.mod_small,Nat.div_small by assumption. unfold trial,reg,raw.
    rewrite !Nat.mul_0_l,!pw_zero,!Z.mul_1_r,!Z.mul_1_l. constructor.
  - set (r:=x-10). assert (E:x=10+r) by (unfold r;lia).
    assert (Q:x mod 10=r mod 10) by (rewrite E,Nat.Div0.add_mod;
      change ((r mod 10) mod 10 = r mod 10);apply Nat.Div0.mod_mod).
    rewrite Q,E. replace ((10+r)/10) with (S (r/10)) by
      (replace (10+r) with (1*10+r) by lia; rewrite Nat.div_add_l by lia;reflexivity).
    eapply next; [|apply IH;unfold r;lia]. destruct v;single.
Qed.
Definition finish j := choose v (2*q j+2*rem j) (2*q j+2*rem j) ((7*q j+3*rem j)/2).
Definition runtime j := work j+(finish j+q j/10).
Theorem root_runtime j : run v (runtime j) (173*pw 2 j)%Z (pw 2 (q j mod 10)) /\
  step v (pw 2 (q j mod 10))=None.
Proof.
  split.
  - pose proof (through j 0) as T. rewrite Nat.add_0_r in T.
    unfold runtime. eapply append_time; [exact T|]. eapply append_time; [|apply last_digit].
    destruct (bounds j) as [_ [B P]]. unfold ready,finish.
    destruct v; [apply final_plain|apply final_plain|apply final_batch];try discriminate;lia.
  - pose proof (Nat.mod_upper_bound (q j) 10 ltac:(lia)). remember (q j mod 10) as r.
    destruct v; do 10 (destruct r; [reflexivity|]);lia.
Qed.
Lemma pass_bound x k : passes x k <= k*(6*(x+k)+3).
Proof.
  revert x. induction k; intro x; [reflexivity|]. specialize (IHk (S x)).
  cbn [passes]. unfold price at 1. destruct v;cbn [choose];nia.
Qed.
Lemma work_bound j : work j<=200*10^j.
Proof.
  induction j; [cbn [work passes]; unfold price; destruct v;vm_compute;lia|].
  pose proof (size j). pose proof (size (S j)). pose proof (next_root j).
  pose proof (bounds j). pose proof (bounds (S j)).
  pose proof (pass_bound (10*q j) (q (S j)-10*q j)).
  assert (P:0<10^j) by (pose proof (Nat.pow_nonzero 10 j ltac:(lia));lia).
  cbn [work]. rewrite Nat.pow_succ_r' in H0 |- *. unfold scale_cost.
  destruct v; cbn [choose];nia.
Qed.
Theorem root_bounds j : 2*10^j <= runtime j <= 220*10^j.
Proof.
  pose proof (work_bound j). pose proof (size j). pose proof (bounds j).
  pose proof (Nat.div_mod (q j) 10 ltac:(lia)).
  pose proof (Nat.div_mod (7*q j+3*rem j) 2 ltac:(lia)).
  pose proof (Nat.mod_upper_bound (7*q j+3*rem j) 2 ltac:(lia)).
  unfold runtime,finish. destruct v;cbn [choose];lia.
Qed.
End Complete.
Print Assumptions root_runtime.
Print Assumptions root_bounds.
