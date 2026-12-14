From Fractran Require Import Timed Monomial Scan.
From Research.interpreter Require Import Biased.
Import ListNotations.
Open Scope Z_scope.

Lemma ident x y : x=y -> path x y 0.
Proof. intros ->;apply free. Qed.
Ltac same := apply ident; f_equal; first [lia|nia].
Ltac use P :=
  let H:=fresh in pose proof P as H;
  repeat match type of H with ?L -> _ =>
    let Q:=fresh in assert (Q:L) by (first [lia|nia]); specialize (H Q); clear Q end;
  lazymatch type of H with path ?s _ _ =>
    eapply paid_join with (t:=s); [same|]; eapply paid_join; [exact H|clear H]
  end.
Ltac take P := eapply paid_join; [apply P;lia|].

Lemma digits i p t c n y d r : 0<=i -> 0<=p -> 1<=t -> 0<=c -> 0<=n -> 0<=y -> 0<=d -> 0<=r ->
 path (st 5 p (4*i+t) c n y 0 d r) (st 5 (p+i) t (c+i) n y 0 d r) (10*i).
Proof.
  intros I. revert p c. pattern i. apply natlike_ind; [| |exact I].
  - intros. eapply reprice; [same|lia].
  - intros j J IH p c P T C N Y D R. eapply reprice.
    take digit. use (IH (p+1) (c+1)). same. lia.
Qed.
Lemma buffer p c x y b d r : 1<=p -> 0<=c -> 0<=x -> 0<=y -> 0<=b -> 0<=d -> 0<=r ->
 path (st 5 p 1 c x y b d r) (st 4 (p-1) 3 c 0 y (b+x) d r) (10*x+2).
Proof.
  intros P C X Y B D R. revert b B. pattern x. apply natlike_ind; [| |exact X].
  - intros. rewrite Z.add_0_r. apply enter;lia.
  - intros j J IH b B. eapply reprice. take store. use (IH (b+1)). same. lia.
Qed.
Lemma load p t c x y d r : 0<=p -> -1<=t -> 1<=t+2*p -> 0<=c -> 0<=x -> 0<=y -> 0<=d -> 0<=r ->
 path (st 4 p t c x y 0 d r) (st 5 0 (t+2*p) c x y 0 d r) (4*p+2).
Proof.
  intros P. revert t. pattern p. apply natlike_ind; [| |exact P].
  - intros. replace (t+2*0) with t by lia. apply back;lia.
  - intros j J IH t T L C X Y D R. eapply reprice. take reload. use (IH (t+2)). same. lia.
Qed.
Lemma reset p c x y b d r : 0<=p -> 1<=c -> 0<=x -> 0<=y -> 0<=b -> 0<=d -> 0<=r ->
 path (st 2 p 3 c x y b d r) (st 4 p 3 c x y b (d+r) 0) (6*r+4).
Proof.
  intros P C X Y B D R. revert d D. pattern r. apply natlike_ind; [| |exact R].
  - intros. rewrite Z.add_0_r. apply restored;lia.
  - intros j J IH d D. eapply reprice. take restore. use (IH (d+1)). same. lia.
Qed.
Lemma units p c x y b d r : 0<=p -> 1<=c -> 0<=x -> 0<=y -> 0<=b -> 0<=r<d ->
 exists q v, 0<=q /\ 0<=v<d /\ d*q+v=d*y+r+b /\
 path (st 4 p 3 c x y b (d-1-r) r) (st 4 p 3 c (x+b) q 0 (d-1-v) v)
  (9*b+(6*d-4)*(q-y)).
Proof.
  intros P C X Y B R. revert x y r X Y R. pattern b. apply natlike_ind; [| |exact B].
  - intros. exists y,r. split;[lia|]. split;[lia|]. split;[lia|]. eapply reprice; [same|ring].
  - intros j J IH x y r X Y R. destruct (Z_lt_ge_dec (r+1) d).
    + destruct (IH (x+1) y (r+1) ltac:(lia) Y ltac:(lia)) as (q&v&Q&V&E&T).
      exists q,v. split;[lia|]. split;[lia|]. split;[lia|]. eapply reprice.
      take inc. use T. same. nia.
    + destruct (IH (x+1) (y+1) 0 ltac:(lia) ltac:(lia) ltac:(lia)) as (q&v&Q&V&E&T).
      exists q,v. split;[lia|]. split;[lia|]. split;[nia|]. eapply reprice.
      replace (d-1-r) with 0 by lia. take carry. take reset. use T. same. nia.
Qed.
Definition reader d u c x y r := st 5 0 (2*u+1) c x y 0 (d-1-r) r.
Lemma field k s n d : 0<=s -> 0<n -> 0<=k -> forall c y r, 0<=c -> 0<=y -> 0<=r<d ->
 exists q v, 0<=q /\ 0<=v<d /\ d*q+v=d*y+r+n*k /\
 path (reader d (marks k s) c n y r) (st 0 s 1 (c+marks k s-s) n q 0 (d-1-v) v)
   (14*(marks k s-(2*s+1))+10*s+3+19*n*k+(6*d-4)*(q-y)).
Proof.
  intros S N K. pattern k. apply natlike_ind; [| |exact K].
  - intros. exists y,r. split;[lia|]. split;[lia|]. split;[nia|]. rewrite marks_zero.
    unfold reader. eapply reprice. use (digits s 0 3 c n y (d-1-r) r). take separator. same. ring.
  - intros j J IH c y r C Y R. rewrite marks_more by lia.
    pose proof (marks_gt j s S J). set (u:=marks j s) in *.
    destruct (units (u-1) (c+u) 0 y n d r ltac:(lia) ltac:(lia) ltac:(lia) Y ltac:(lia) R)
      as (y'&r'&A&B&E&T).
    destruct (IH (c+u) y' r' ltac:(lia) A B) as (q&v&Q&V&G&L).
    exists q,v. split;[lia|]. split;[lia|]. split;[nia|]. unfold reader in *. eapply reprice.
    use (digits u 0 1 c n y (d-1-r) r). take buffer. use T. take load. use L. same. nia.
Qed.

Lemma old p c x y d : 0<=p -> 0<=c -> 0<=x -> 0<=y -> 0<=d ->
  path (st 0 p 1 c x y 0 d 0) (st 0 p 1 c 0 y 0 d 0) (5*x).
Proof.
  intros P C X Y D. pattern x. apply natlike_ind; [apply free| |exact X].
  intros j J IH. eapply reprice. take erase. use IH. same. lia.
Qed.
Lemma rewind_all p t c y d : 0<=p -> 1<=t -> 0<=c -> 0<=y -> 0<=d ->
  path (st 0 p t c 0 y 0 d 0) (st 1 p (t+2*c) 0 0 y 0 d 0) (5*c+2).
Proof.
  intros P T C Y D. revert t T. pattern c. apply natlike_ind; [| |exact C].
  - intros. replace (t+2*0) with t by lia. apply rewound;lia.
  - intros j J IH t T. eapply reprice. take rewind. use (IH (t+2)). same. lia.
Qed.
Lemma install_all p t x y d : 0<=p -> 1<=t -> 0<=x -> 0<=y -> 0<=d ->
  path (st 1 p t 0 x y 0 d 0) (st 4 p t 0 (x+y) 0 0 d 0) (6*y+6).
Proof.
  intros P T X Y D. revert x X. pattern y. apply natlike_ind; [| |exact Y].
  - intros. rewrite Z.add_0_r. apply installed;lia.
  - intros j J IH x X. eapply reprice. take install. use (IH (x+1)). same. lia.
Qed.
Definition entry d f n := reader d f 0 n 0 0.
Lemma success d f s n q : 0<d -> 0<=s<=f -> 0<=n -> 0<=q ->
  path (st 0 s 1 (f-s) n q 0 (d-1) 0) (entry d f q) (5*(n+f-s)+6*q+4*s+10).
Proof.
  intros. unfold entry,reader. eapply reprice. take old. take rewind_all. take install_all. take load. same. lia.
Qed.
Lemma discard_all p c n q d r : 1<=p -> 0<=c -> 0<=n -> 0<=q -> 0<=d -> 0<=r ->
  path (st 6 p 1 c n q 0 d r) (st 1 p (-1) (c+1) n 0 0 d r) (11*q+3).
Proof.
  intros P C N Q D R. pattern q. apply natlike_ind; [apply reject;lia| |exact Q].
  intros j J IH. eapply reprice. take discard. use IH. same. lia.
Qed.
Lemma drain_all p c n d r : 1<=p -> 1<=c -> 0<=n -> 0<=d -> 0<=r ->
  path (st 1 p (-1) c n 0 0 d r) (st 4 p (-1) c n 0 0 (d+r) 0) (6*r+6).
Proof.
  intros P C N D R. revert d D. pattern r. apply natlike_ind; [| |exact R].
  - intros. rewrite Z.add_0_r. apply drained;lia.
  - intros j J IH d D. eapply reprice. take drain. use (IH (d+1)). same. lia.
Qed.
Lemma failure d f s n q r : 0<=s<f -> 0<=n -> 0<=q -> 0<r<d ->
  path (st 0 s 1 (f-s) n q 0 (d-1-r) r) (reader d s (f-s) n 0 0)
   (6*r+11*q+4*s+10).
Proof.
  intros. unfold reader. eapply reprice. take fail. take discard_all. take drain_all. take load. same. lia.
Qed.

(* Every row has a divisibility obstruction at the empty reader. *)
Lemma terminal d f n : 0<d -> 0<=f -> 0<n -> step (reader d 0 f n 0 0)=None.
Proof.
  intros. unfold reader. set (m:=extra 0 0 f n 0 0 (d-1) 0).
  replace (st 5 0 (2*0+1) f n 0 0 (d-1-0) 0) with (m * st 5 0 1 0 0 0 0 0 0)
    by (unfold m;rewrite stretch by lia;f_equal;lia).
  apply (blocked_sound listing _ (17*41*37)); [unfold m;support|vm_compute;reflexivity].
Qed.

Fixpoint bill d f (g:program) n := match g with
  | nil => 0
  | cons (a,b) tail =>
      let s:=tape d tail in let k:=Z.pos a*(d/Z.pos b) in let q:=n*Z.pos a/Z.pos b in
      14*(marks k s-s)-1+25*n*k +
        if n*Z.pos a mod Z.pos b =? 0 then 5*(n+f-s)+2*q else 7*q+bill d f tail n
  end.
Lemma scan_time g d f n : 0<n -> 0<d -> (divisor g | d) -> tape d g<=f ->
  let start:=reader d (tape d g) (f-tape d g) n 0 0 in
  let cost:=bill d f g n in
  match guest g n with
  | None => path start (reader d 0 f n 0 0) cost
  | Some q => 0<q /\ 0<cost /\ path start (entry d f q) cost
  end.
Proof.
  intros N D. induction g as [|[a b] g IH]; intros Div F.
  - cbn [tape guest bill]. rewrite Z.sub_0_r. apply free.
  - cbn [divisor] in Div. cbn [tape guest bill] in F |- *.
    assert (B : (Z.pos b | d)) by (eapply Z.divide_trans; [apply Z.divide_lcm_l|exact Div]).
    pose proof (Z.divide_pos_le _ _ D B) as L.
    pose proof (Z.div_str_pos d (Z.pos b) ltac:(lia)) as K.
    set (k:=Z.pos a*(d/Z.pos b)) in *. set (s:=tape d g) in *.
    assert (S : 0<=s) by (apply tape_pos;lia).
    pose proof (marks_gt k s S ltac:(unfold k;nia)) as G.
    destruct (field k s n d S N ltac:(nia) (f-marks k s) 0 0 ltac:(lia) ltac:(lia) ltac:(lia))
      as (q&r&Q&R&E&P).
    destruct (scaled_division n (Z.pos a) (Z.pos b) d q r ltac:(lia) D B R ltac:(unfold k in E;nia)) as [V M].
    replace (f-marks k s+marks k s-s) with (f-s) in P by lia.
    rewrite V. destruct (n*Z.pos a mod Z.pos b =? 0) eqn:T.
    + apply Z.eqb_eq in T. apply M in T. subst r. split; [nia|]. split; [nia|].
      rewrite (Z.sub_0_r (d-1)) in P. eapply reprice. eapply paid_join; [exact P|apply success;nia]. nia.
    + apply Z.eqb_neq in T. assert (U : 0<r<d) by (destruct M; lia).
      specialize (IH ltac:(eapply Z.divide_trans; [apply Z.divide_lcm_r|exact Div]) ltac:(lia)).
      pose proof (paid_join _ _ _ _ _ _ _ P (failure d f s n q r ltac:(lia) ltac:(lia) Q U)) as A.
      destruct (guest g n) as [z|].
      * destruct IH as [I [W J]]. split; [exact I|]. split; [nia|].
        eapply reprice; [eapply paid_join; [exact A|exact J]|nia].
      * eapply reprice; [eapply paid_join; [exact A|exact IH]|nia].
Qed.
Definition seed d f n := (7^8*11*17^f*29^n*37^(d-1)).
Lemma load_seed d f n : 0<d -> 0<=f -> 0<n ->
  path (seed d f n) (entry d f n) (5*f+6*n+10).
Proof.
  intros. replace (seed d f n) with (st 0 0 1 (f-0) 0 n 0 (d-1) 0) by
    (unfold seed,st;rewrite !Z.sub_0_r;change (0+1+4*0-1) with 0;
     change (0+1) with 1;change (2*0) with 0;rewrite !Z.pow_0_r,Z.pow_1_r;ring).
  eapply reprice; [apply success;lia|ring].
Qed.
Theorem self_interpretation g n : 0<n ->
  (halts step (seed (divisor g) (tape (divisor g) g) n) <-> halts (guest g) n).
Proof.
  intro N. pose proof (divisor_pos g) as D. pose proof (tape_pos _ g D) as F.
  pose proof (load_seed _ _ _ D F N) as B. apply forget_price in B.
  rewrite (prefix_equiv _ _ _ B).
  apply (simulation (guest g) step (fun x=>0<x) (entry (divisor g) (tape (divisor g) g)));[|exact N].
  intros a A. pose proof (scan_time g _ _ a A D (Z.divide_refl _) (Z.le_refl _)) as S.
  rewrite Z.sub_diag in S. unfold matches. destruct (guest g a) as [q|].
  - destruct S as [Q [C S]]. split; [exact Q|]. destruct (timed _ _ _ S) as [_ T].
    destruct (Z.to_nat (bill _ _ _ _)) eqn:J in T; [lia|].
    inversion T; subst. eexists;split;[eassumption|eapply erase_time;eassumption].
  - eexists;split;[eapply forget_price;exact S|apply terminal;assumption].
Qed.
Fixpoint charges g n fuel :=
  let d:=divisor g in bill d (tape d g) g n +
    match fuel,guest g n with S j,Some q => charges g q j | _,_ => 0 end.
Definition runtime g n fuel := 5*tape (divisor g) g+6*n+10+charges g n fuel.
Theorem interpreter_runtime g n fuel : stops (guest g) fuel n -> 0<n ->
  stops step (Z.to_nat (runtime g n fuel)) (seed (divisor g) (tape (divisor g) g) n).
Proof.
  intros H N. pose proof (divisor_pos g) as D. pose proof (tape_pos _ g D) as F.
  assert (A : exists h, path (entry (divisor g) (tape (divisor g) g) n) h (charges g n fuel) /\ step h=None).
  { induction H as [x E|j x y E _ IH];
      pose proof (scan_time g _ _ x N D (Z.divide_refl _) (Z.le_refl _)) as P;
      cbn [charges]; rewrite E, Z.sub_diag in P.
    - rewrite Z.add_0_r. exists (reader (divisor g) 0 (tape (divisor g) g) x 0 0).
      split; [exact P|apply terminal;assumption].
    - rewrite E. destruct P as [Y [_ A]]. destruct (IH Y) as (h&B&J).
      exists h. split; [eapply paid_join; eassumption|exact J]. }
  destruct A as (h&A&E). pose proof (paid_join _ _ _ _ _ _ _ (load_seed _ _ _ D F N) A) as T.
  eapply stop_time; [exact (proj2 (timed _ _ _ T))|exact E].
Qed.
Print Assumptions self_interpretation.
Print Assumptions interpreter_runtime.

(* Compare the two exact whole-run bills, not emulator operations. *)
From Fractran Require SharedScan.
Lemma cheaper_scan g d f n : 0<n -> 0<d -> (divisor g|d) -> tape d g<=f ->
  24*bill d f g n <= 19*SharedScan.scan_bill d f g n.
Proof.
  intros N D. induction g as [|[a b] tail IH]; intros Div F.
  - cbn [bill SharedScan.scan_bill]. lia.
  - cbn [divisor] in Div. cbn [tape bill SharedScan.scan_bill] in F |- *.
    assert (B:(Z.pos b|d)) by (eapply Z.divide_trans;[apply Z.divide_lcm_l|exact Div]).
    pose proof (Z.divide_pos_le _ _ D B) as L.
    pose proof (Z.div_str_pos d (Z.pos b) ltac:(lia)) as K.
    set (k:=Z.pos a*(d/Z.pos b)) in *. set (s:=tape d tail) in *.
    pose proof (tape_pos d tail D) as S. fold s in S.
    assert (U:0<k) by (unfold k;nia). pose proof (marks_gt k s S ltac:(lia)).
    specialize (IH ltac:(eapply Z.divide_trans;[apply Z.divide_lcm_r|exact Div]) ltac:(lia)).
    pose proof (Z.div_mod (n*Z.pos a) (Z.pos b) ltac:(lia)) as M.
    pose proof (Z.mod_pos_bound (n*Z.pos a) (Z.pos b) ltac:(lia)).
    pose proof (Z.div_pos (n*Z.pos a) (Z.pos b) ltac:(nia) ltac:(lia)).
    assert (A:n*Z.pos a<=n*k) by (unfold k;nia).
    destruct (n*Z.pos a mod Z.pos b =? 0) eqn:E.
    + nia.
    + apply Z.eqb_neq in E. assert (2<=Z.pos b) by lia. nia.
Qed.
Theorem faster g n fuel : stops (guest g) fuel n -> 0<n ->
  24*runtime g n fuel < 19*SharedScan.interpreter_cost g n fuel.
Proof.
  intros T N. pose proof (divisor_pos g) as D. pose proof (tape_pos _ g D) as F.
  assert (A : 24*charges g n fuel<=19*SharedScan.bills g n fuel).
  { induction T as [x E|j x y E _ IH]; cbn [charges SharedScan.bills];
    pose proof (cheaper_scan g _ _ x N D (Z.divide_refl _) (Z.le_refl _)) as B.
    - lia.
    - pose proof (scan_time g _ _ x N D (Z.divide_refl _) (Z.le_refl _)) as P.
      rewrite E in P |- *. specialize (IH (proj1 P)). lia. }
  unfold runtime,SharedScan.interpreter_cost. lia.
Qed.
Print Assumptions faster.
