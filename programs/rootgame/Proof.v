From Fractran Require Import Monomial Timed.
Import ListNotations.

Definition rootgame : program := [
  (173,7); (20253807,25888585); (2734375,15533151);
  (147,329219); (1,29929); (68359375,519); (8575,346);
  (25,173); (11,15); (538722,5); (29929,3); (1,1024)
]%positive.
Definition reg c q w d t := c * pw 2 q * pw 5 w * pw 3 d * pw 11 t.
Notation run := (elapsed (guest rootgame)).

(* The literal multiplier carries through arbitrary powers common to both
   states. checked also verifies that every earlier fraction fails. *)
Ltac single :=
  unfold reg; cbn [Nat.mul Nat.add]; rewrite ?pw_succ, ?pw_zero;
  lazymatch goal with |- run _ ?s ?target =>
    let src := parts s in let dst := parts target in
    lazymatch src with (?a,?m,?l) => lazymatch dst with (?d,_,_) =>
      let b := eval vm_compute in a in let c := eval vm_compute in d in
      let mask := eval vm_compute in l in
      replace s with (m*b)%Z by ring; replace target with (m*c)%Z by ring;
      eapply next with (k:=0%nat) (y:=(m*c)%Z); [certify_step mask|constructor]
    end end
  end.
Tactic Notation "via" constr(z) := eapply timed_join with (y:=z); [single| |].
Open Scope nat_scope.
Definition state i := reg (pw 173 i).
Lemma restore i j q w d t : run i (reg (pw 7 i * pw 173 j)%Z q w d t)
  (state (i+j) q w d t).
Proof.
  revert j. induction i; intro j.
  - unfold state. rewrite pw_zero,Z.mul_1_l. constructor.
  - via (reg (pw 7 i * pw 173 (S j))%Z q w d t).
    + rewrite Nat.add_succ_l, <- Nat.add_succ_r. apply IHi.
    + reflexivity.
Qed.
Ltac tick :=
  lazymatch goal with |- run _ _ (state ?i ?q ?w ?d ?tmp) =>
    let v := eval vm_compute in (pw 7 i) in
    eapply append_time with (y:=reg v q w d tmp);
    [unfold state; single | exact (restore i 0 q w d tmp)]
  end.
Tactic Notation "send" constr(z) := eapply timed_join with (y:=z); [tick| |].

Lemma forward q w d : run (4*w) (state 3 q w d 0) (state 3 q 0 (10*w+d) 0).
Proof.
  revert d. induction w; intro d; [constructor|].
  send (state 3 q w (10+d) 0).
  - replace (10*S w+d) with (10*w+(10+d)) by lia. apply IHw.
  - lia.
Qed.
Lemma backward q w d : run (2*d) (state 1 q w d 0) (state 1 q (10*d+w) 0 0).
Proof.
  revert w. induction d; intro w; [constructor|].
  send (state 1 q (10+w) d 0).
  - replace (10*S d+w) with (10*d+(10+w)) by lia. apply IHd.
  - lia.
Qed.
Fixpoint scaling n x := match n with
  | 0 => 1 | S j => 24*x+4+scaling j (100*x) end.
Lemma scaling_exact n x : 99*scaling n x+24*x=99+396*n+24*x*100^n.
Proof.
  revert x. induction n; intro x; [cbn [scaling Nat.pow];ring|].
  specialize (IHn (100*x)). cbn [scaling]. rewrite Nat.pow_succ_r'. nia.
Qed.
Lemma scale n w : run (scaling n (2+w)) (state 1 n w 0 0) (state 0 0 ((2+w)*100^n) 0 0).
Proof.
  revert w. induction n; intro w.
  - rewrite Nat.pow_0_r, Nat.mul_1_r. unfold state. single.
  - send (state 3 n (2+w) 0 0).
    eapply timed_join; [apply forward| |].
    replace (10*(2+w)+0) with (S (19+10*w)) by lia.
    send (state 1 n 8 (19+10*w) 0).
    eapply timed_join; [apply backward| |].
    rewrite Nat.pow_succ_r'. replace ((2+w)*(100*100^n)) with ((2+(10*(19+10*w)+8))*100^n) by nia.
    apply IHn. all: try reflexivity.
    cbn [scaling]. replace (2+(10*(19+10*w)+8)) with (100*(2+w)) by lia. lia.
Qed.

(* At an odd subtraction the countdown starts at 2k. Row 10 consumes
   the last unit separately. Row 4 restores the countdown from t. *)
Lemma pairs i q w d t : run i (state 0 q (i+w) (i+d) t) (state 0 q w d (i+t)).
Proof.
  revert t. induction i; intro t; [constructor|].
  rewrite !Nat.add_succ_l. unfold state at 1.
  via (reg 1 q (i+w) (i+d) (S t)).
  - rewrite <- Nat.add_succ_r. apply IHi.
  - reflexivity.
Qed.
Lemma refill q w d t : run (3*t+1) (state 2 q w d t) (state 0 q w (t+d) 0).
Proof.
  revert d. induction t; intro d.
  - unfold state. single.
  - send (state 2 q w (S d) t).
    + rewrite Nat.add_succ_l, <- Nat.add_succ_r. apply IHt.
    + lia.
Qed.
Lemma odd q w : run (8*q+2) (state 0 q (2*q+S w) (2*q) 0) (state 0 (S q) w (2*S q) 0).
Proof.
  eapply timed_join with (y:=state 0 q (S w) 0 (2*q)).
  - pose proof (pairs (2*q) q (S w) 0 0) as H. rewrite !Nat.add_0_r in H. exact H.
  - unfold state at 1. via (reg (173^2)%Z (S q) w 2 (2*q)).
    + replace (2*S q) with (2*q+2) by lia. exact (refill (S q) w 2 (2*q)).
    + reflexivity.
  - lia.
Qed.
Lemma remove q d : run (2*d) (state 0 q 0 d 0) (state 0 q 0 0 0).
Proof.
  induction d; [constructor|]. unfold state at 1.
  via (reg (173^2)%Z q 0 d 0).
  - eapply append_time; [apply (refill q 0 d 0)|exact IHd].
  - lia.
Qed.
Lemma cleanup q d t : run (5*t+2*d+2) (state 0 q 0 (S d) t) (state 0 q 0 0 0).
Proof.
  unfold state at 1. via (reg (173^2)%Z q 0 d t).
  - eapply append_time; [apply (refill q 0 d t)|apply remove].
  - lia.
Qed.

Lemma not_square n k : S (2*100^n) <> k*k.
Proof.
  assert (D : 100^n mod 9 = 1).
  { induction n; [reflexivity|]. rewrite Nat.pow_succ_r', Nat.Div0.mul_mod, IHn. reflexivity. }
  intro E. apply (f_equal (fun x=>x mod 9)) in E. cbn beta in E.
  change ((1+2*100^n) mod 9 = k*k mod 9) in E.
  rewrite Nat.Div0.add_mod, (Nat.Div0.mul_mod 2), D, (Nat.Div0.mul_mod k) in E.
  pose proof (Nat.mod_upper_bound k 9 ltac:(lia)). remember (k mod 9) as r.
  do 9 (destruct r; [discriminate|]). lia.
Qed.
Definition root n := Nat.sqrt (2*100^n).
Lemma extract n fuel k w : k+fuel=root n -> k*k+w=2*100^n ->
  run (4*w+2*fuel+4*k) (state 0 k w (2*k) 0) (state 0 (root n) 0 0 0).
Proof.
  pose proof (Nat.sqrt_spec (2*100^n) (Nat.le_0_l _)) as R. fold (root n) in R.
  revert k w. induction fuel; intros k w F W.
  - rewrite Nat.add_0_r in F. rewrite <- F in *. pose proof (not_square n (S k)).
    assert (w<2*k) by nia. replace (2*k) with (w+S (2*k-w-1)) by lia.
    eapply timed_join with (y:=state 0 k 0 (S (2*k-w-1)) w).
    + pose proof (pairs w k 0 (S (2*k-w-1)) 0) as P. rewrite !Nat.add_0_r in P. exact P.
    + apply cleanup.
    + lia.
  - assert (2*k<w) by nia. set (r:=w-2*k-1).
    replace w with (2*k+S r) at 2 by (unfold r;lia).
    eapply timed_join; [apply odd|apply IHfuel; unfold r;nia|unfold r;lia].
Qed.
Lemma last_digit q : run (q/10) (state 0 q 0 0 0) (pw 2 (q mod 10)).
Proof.
  induction q as [q IH] using lt_wf_ind. destruct (lt_dec q 10).
  - rewrite Nat.mod_small, Nat.div_small by assumption. unfold state,reg.
    rewrite !pw_zero, !Z.mul_1_r,Z.mul_1_l. constructor.
  - set (r:=q-10). assert (E:q=10+r) by (unfold r;lia).
    assert (Q:q mod 10=r mod 10) by (rewrite E, Nat.Div0.add_mod; change ((r mod 10) mod 10 = r mod 10); apply Nat.Div0.mod_mod).
    rewrite Q. rewrite E at 2. unfold state at 1. via (reg 1 r 0 0 0).
    + apply IH. lia.
    + rewrite E at 1. replace (10+r) with (1*10+r) by lia. rewrite Nat.div_add_l by lia. reflexivity.
Qed.
Definition runtime n := scaling n 2 + 8*100^n + 2*root n + root n/10.
Theorem root_bounds n : 8*100^n <= runtime n <= 20*100^n.
Proof.
  assert (N : S n <= 100^n).
  { induction n; [reflexivity|]. rewrite Nat.pow_succ_r'. lia. }
  pose proof (Nat.sqrt_spec (2*100^n) (Nat.le_0_l _)) as R. fold (root n) in R.
  assert (B : root n <= 2*100^n) by nia.
  pose proof (Nat.div_mod (root n) 10 ltac:(lia)).
  pose proof (scaling_exact n 2). unfold runtime. lia.
Qed.
Theorem root_timed n : run (runtime n) (173 * pw 2 n)%Z (pw 2 (root n mod 10)).
Proof.
  replace (173 * pw 2 n)%Z with (state 1 n 0 0 0)
    by (unfold state, reg; rewrite !pw_zero; change (pw 173 1) with 173%Z; ring).
  eapply retime.
  - eapply append_time; [apply (scale n 0)|].
    eapply append_time; [apply (extract n (root n) 0 _); cbn;lia|apply last_digit].
  - unfold runtime. rewrite Nat.add_0_r. ring.
Qed.
Theorem rootgame_correct n :
  runs (guest rootgame) (173 * pw 2 n)%Z (pw 2 (root n mod 10)) /\ guest rootgame (pw 2 (root n mod 10))=None.
Proof.
  split; [exact (erase_time _ _ _ _ (root_timed n))|].
  pose proof (Nat.mod_upper_bound (root n) 10 ltac:(lia)). remember (root n mod 10) as r.
  do 10 (destruct r; [reflexivity|]). lia.
Qed.
Theorem rootgame_runtime n : stops (guest rootgame) (runtime n) (173 * pw 2 n)%Z.
Proof. eapply stop_time; [apply root_timed|apply rootgame_correct]. Qed.
Print Assumptions rootgame_correct.
Print Assumptions rootgame_runtime.
Print Assumptions root_bounds.
