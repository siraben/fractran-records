From Fractran Require Export SharedPaths Scan.

Lemma old_input x p c y z : 0<=x ->
  SR (St 0 p 1 c x y 0 0 z 0) (St 0 p 1 c 0 y 0 0 z 0) (9*x).
Proof. intros H. loop H body 1 exit 0. Qed.
Lemma shared_rewind c p t y z : 0<=c ->
  SR (St 0 p t c 0 y 0 0 z 0) (St 1 p (t+2*c) 0 0 y 0 0 z 0) (9*c+5).
Proof. intros H. loop H body 1 exit 1 add 2 to t. Qed.
Lemma install y p t x z : 0<=y ->
  SR (St 1 p t 0 x y 0 0 z 0) (St 1 p t 0 (x+y) 0 0 0 z 0) (9*y).
Proof. intros H. loop H body 1 exit 0 add 1 to x. Qed.
Lemma rejected y p c x z r : 0<=y ->
  SR (St 6 p 2 c x y 0 0 z r) (St 6 p 2 c x 0 0 0 z r) (9*y).
Proof. intros H. loop H body 1 exit 0. Qed.
Lemma drain r p c x z : 0<=p -> 1<=c -> 0<=r ->
  SR (St 1 p 0 c x 0 0 0 z r) (St 1 p 0 c x 0 0 0 (z+r) 0) (19*r).
Proof. intros P C H. loop H body 3 exit 0 add 1 to z. Qed.

Definition shared_checkpoint d u c n := sharedN u c n d 0 0.
Definition shared_entry := full shared_checkpoint.
Definition start14 d f n := St 0 0 1 f 0 n 0 0 (d-1) 0.
Lemma shared_success d f s n q : 0<=s<=f -> 0<=n -> 0<=q ->
  SR (St 0 (2*s) 1 (f-s) n q 0 0 (d-1) 0) (shared_entry d f q)
    (9*n+9*(f-s)+9*q+20*s+25).
Proof.
  intros. eapply reprice. unfold shared_entry,full,shared_checkpoint,sharedN.
  useU (old_input n (2*s) (f-s) q (d-1)). useU (shared_rewind (f-s) (2*s) 1 q (d-1)).
  useU (install q (2*s) (1+2*(f-s)) 0 (d-1)). do 3 tick.
  useU (load_n (2*s) (1+2*(f-s)) 0 q 0 (d-1) 0). matchU. lia.
Qed.
Lemma shared_failure f s n q d r : 0<=s<f -> 0<=q -> 0<r<d ->
  SR (St 0 (2*s) 1 (f-s) n q 0 0 (d-1-r) r) (shared_checkpoint d s (f-s) n)
    (25+19*r+9*q+20*s).
Proof.
  intros. eapply reprice. unfold shared_checkpoint,sharedN. tick.
  useU (rejected q (2*s+1) (f-s-1) n (d-r) (r-1)). tick.
  useU (drain (r-1) (2*s+1) (f-s) n (d-r)). do 3 tick.
  useU (load_n (2*s+1) 0 (f-s) n 0 (d-1) 0). matchU. lia.
Qed.
Lemma shared_trial : trial shared_next shared_checkpoint.
Proof.
  intros d k s f n u D K S F N. pose proof (marks_gt k s S ltac:(lia)) as G. fold u in G.
  destruct (field_n k s n d S N ltac:(lia) (f-u) 0 0 ltac:(lia) ltac:(lia))
    as (q&r&R&E&L). fold u in L.
  exists q,r. split; [lia|]. split; [lia|]. split; intro H.
  - eapply nonempty; [eapply forget_price; exact L|discriminate|]. rewrite H.
    eapply forget_price. useU (shared_success d f s n q). apply free.
  - eapply forget_price. eapply paid_join; [exact L|].
    useU (shared_failure f s n q d r). apply free.
Qed.
Lemma shared_empty d c n : 0<n -> finishes shared_next (shared_checkpoint d 0 c n).
Proof.
  intros. exists (St 5 0 1 c 0 0 0 (0+n) (d-1-0) 0). split; [eapply forget_price;apply to_buffer;lia|reflexivity].
Qed.
(* A field starting at u and leaving suffix s. The cost of quotient and
   remainder handling cancels into a single term 36*n*k on either branch. *)
Fixpoint scan_bill d f (g:program) n := match g with
  | nil => 8*n
  | cons (a,b) tail =>
      let s:=tape d tail in let k:=Z.pos a*(d/Z.pos b) in
      28*(marks k s-s)+4+36*n*k +
        if n*Z.pos a mod Z.pos b =? 0 then 9*(n+f-s) else scan_bill d f tail n
  end.
Lemma scan_time g d f n : 0<n -> 0<d -> (divisor g | d) -> tape d g<=f ->
  let start:=shared_checkpoint d (tape d g) (f-tape d g) n in
  let cost:=scan_bill d f g n in
  match guest g n with
  | None => exists h, SR start h cost /\ shared_next h=None
  | Some q => 0<q /\ SR start (shared_entry d f q) cost
  end.
Proof.
  intros N D. induction g as [|[a b] g IH]; intros Div F.
  - cbn [tape guest scan_bill]. unfold shared_checkpoint,sharedN.
    exists (St 5 0 1 (f-0) 0 0 0 (0+n) (d-1-0) 0).
    split; [apply to_buffer;lia|reflexivity].
  - cbn [divisor] in Div. cbn [tape guest scan_bill] in F |- *.
    assert (B : (Z.pos b | d)) by (eapply Z.divide_trans; [apply Z.divide_lcm_l|exact Div]).
    pose proof (Z.divide_pos_le _ _ D B) as L.
    pose proof (Z.div_str_pos d (Z.pos b) ltac:(lia)) as K.
    set (k:=Z.pos a*(d/Z.pos b)) in *. set (s:=tape d g) in *.
    assert (S : 0<=s) by (apply tape_pos;lia).
    pose proof (marks_gt k s S ltac:(unfold k;nia)) as G.
    destruct (field_n k s n d S N ltac:(nia) (f-marks k s) 0 0 ltac:(lia) ltac:(lia))
      as (q&r&R&E&P).
    destruct (scaled_division n (Z.pos a) (Z.pos b) d q r ltac:(lia) D B R ltac:(unfold k in E;nia)) as [Q M].
    replace (f-marks k s+marks k s-s) with (f-s) in P by lia.
    rewrite Q. destruct (n*Z.pos a mod Z.pos b =? 0) eqn:T.
    + apply Z.eqb_eq in T. apply M in T. subst r. split; [nia|]. rewrite (Z.sub_0_r (d-1)) in P.
      eapply reprice. eapply paid_join; [exact P|apply shared_success;nia]. nia.
    + apply Z.eqb_neq in T. assert (V : 0<r<d) by (destruct M; lia).
      specialize (IH ltac:(eapply Z.divide_trans; [apply Z.divide_lcm_r|exact Div]) ltac:(lia)).
      pose proof (paid_join _ _ _ _ _ _ _ P (shared_failure f s n q d r ltac:(lia) ltac:(nia) V)) as A.
      destruct (guest g n) as [m|].
      * destruct IH as [U I]. split; [exact U|]. eapply reprice; [eapply paid_join; [exact A|exact I]|nia].
      * destruct IH as (h&I&H). exists h. split; [|exact H]. eapply reprice; [eapply paid_join; [exact A|exact I]|nia].
Qed.

(* Fuel is the actual guest running time. Its final failed scan is included. *)
Fixpoint bills g n fuel :=
  let d:=divisor g in scan_bill d (tape d g) g n +
    match fuel,guest g n with S j,Some q => bills g q j | _,_ => 0 end.
Definition interpreter_cost g n fuel := 9*tape (divisor g) g+9*n+25+bills g n fuel.
Lemma bills_exact g n fuel : stops (guest g) fuel n -> 0<n ->
  exists h, SR (shared_entry (divisor g) (tape (divisor g) g) n) h (bills g n fuel) /\ shared_next h=None.
Proof.
  pose proof (divisor_pos g) as D.
  induction 1 as [x E|j x y E _ IH]; intro N;
    pose proof (scan_time g _ _ x N D (Z.divide_refl _) (Z.le_refl _)) as P;
    cbn [bills]; rewrite E, Z.sub_diag in P.
  - rewrite Z.add_0_r. exact P.
  - rewrite E. destruct P as [Y A]. destruct (IH Y) as (h&B&H).
    exists h. split; [eapply paid_join; eassumption|exact H].
Qed.
(* Each scan pays once for the full tape and once per input unit per
   attempted mark. The extra unit also accounts for an empty guest. *)
Fixpoint tried d (g:program) n := match g with
  | nil => 0
  | cons (a,b) tail => Z.pos a*(d/Z.pos b) +
      if n*Z.pos a mod Z.pos b =? 0 then 0 else tried d tail n
  end.
Lemma scan_bound g d f n : 0<n -> 0<d -> (divisor g | d) -> tape d g<=f ->
  14*tape d g+8*n+8*n*tried d g n <= scan_bill d f g n <=
  28*tape d g+9*f+9*n+40*n*tried d g n.
Proof.
  intros N D. induction g as [|[a b] g IH]; intros Div F.
  - cbn [scan_bill tried tape] in *. nia.
  - cbn [divisor] in Div. cbn [scan_bill tried tape] in F |- *.
    assert (B : (Z.pos b | d)) by (eapply Z.divide_trans; [apply Z.divide_lcm_l|exact Div]).
    pose proof (Z.divide_pos_le _ _ D B) as L.
    pose proof (Z.div_str_pos d (Z.pos b) ltac:(lia)) as K.
    pose proof (tape_pos d g D) as S.
    set (k:=Z.pos a*(d/Z.pos b)) in *. assert (P:0<k) by (unfold k;nia).
    assert (G : 2*tape d g+1<=marks k (tape d g)).
    { unfold marks. pose proof (Z.pow_pos_nonneg 2 k ltac:(lia) ltac:(lia)). nia. }
    specialize (IH ltac:(eapply Z.divide_trans; [apply Z.divide_lcm_r|exact Div]) ltac:(lia)).
    destruct (n*Z.pos a mod Z.pos b =? 0); nia.
Qed.
Fixpoint volume g n fuel :=
  let d:=divisor g in tape d g+n+n*tried d g n +
    match fuel,guest g n with S j,Some q => volume g q j | _,_ => 0 end.
Lemma bills_bound g n fuel : stops (guest g) fuel n -> 0<n ->
  8*volume g n fuel <= bills g n fuel <= 40*volume g n fuel.
Proof.
  pose proof (divisor_pos g) as D. pose proof (tape_pos _ g D) as F.
  induction 1 as [x E|j x y E _ IH]; intro N;
    pose proof (scan_bound g _ _ x N D (Z.divide_refl _) (Z.le_refl _)) as C;
    cbn [bills volume].
  - nia.
  - pose proof (scan_time g _ _ x N D (Z.divide_refl _) (Z.le_refl _)) as P.
    rewrite E in P |- *. specialize (IH (proj1 P)). nia.
Qed.
Lemma tried_nonneg g d n : 0<d -> 0<=tried d g n.
Proof.
  intro D. induction g as [|[a b] g IH]; cbn [tried]; [lia|].
  pose proof (Z.div_pos d (Z.pos b) ltac:(lia) ltac:(lia)).
  destruct (n*Z.pos a mod Z.pos b =? 0); nia.
Qed.
Lemma volume_min g n fuel : 0<n -> tape (divisor g) g+n <= volume g n fuel.
Proof.
  pose proof (divisor_pos g) as D. pose proof (tape_pos _ g D).
  revert n. induction fuel as [|j IH]; intros n N;
    cbn [volume]; pose proof (tried_nonneg g _ n D).
  - nia.
  - pose proof (scan_time g _ _ n N D (Z.divide_refl _) (Z.le_refl _)) as P.
    destruct (guest g n) as [q|]; [|nia]. destruct P as [Q P]. specialize (IH q Q). nia.
Qed.
Theorem interpreter_bound g n fuel : stops (guest g) fuel n -> 0<n ->
  8*volume g n fuel <= interpreter_cost g n fuel <= 74*volume g n fuel.
Proof.
  intros H N. pose proof (divisor_pos g) as D. pose proof (tape_pos _ g D).
  pose proof (volume_min g n fuel N). pose proof (bills_bound _ _ _ H N).
  unfold interpreter_cost. lia.
Qed.
Print Assumptions interpreter_bound.

Lemma shared_machine_correct g n : 0<n ->
  (halts shared_next (start14 (divisor g) (tape (divisor g) g) n) <-> halts (guest g) n).
Proof.
  intros N. pose proof (tape_pos _ g (divisor_pos g)) as F.
  pose proof (shared_success (divisor g) (tape (divisor g) g) 0 0 n ltac:(lia) ltac:(lia) ltac:(lia)) as B.
  rewrite Z.sub_0_r in B. apply forget_price in B. etransitivity; [exact (prefix_equiv _ _ _ B)|].
  exact (scan_correct shared_next shared_checkpoint shared_empty shared_trial g n N).
Qed.
