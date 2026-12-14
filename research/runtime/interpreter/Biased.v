(* Biased reader: count literal integer multiplications, including each
   intermediate step of the coupled restoration words. *)
From Fractran Require Import Timed Monomial Scan.
Import ListNotations.
Open Scope Z_scope.
Definition listing : program := [
 (49500,161);(343,217968750);(22717684874598501408192000000,86001419);
 (52929528236389160156250,2599925251);(5240023295402526855468750,98001617);
 (22183353389739990234375,5779624774);(12679144361447125,372085601097627648);
 (660247268112927734375,6971884060724352);(526090549722900390625,3538283502289536);
 (22257411025801203125,3320614507113598464);(797705078125,350080021610871552);
 (3238694483630515625,9298899992600064);(1127,600210000);(1870171875000,2401)]%positive.
Definition step := guest listing.
Notation path := (paid step (fun _=>1)).
Lemma timed x y t : path x y t -> 0<=t /\ elapsed step (Z.to_nat t) x y.
Proof.
  induction 1 as [x|x y z c k E C _ [A T]]; [split;[lia|constructor]|].
  split; [lia|]. replace (Z.to_nat (c+k)) with (S (Z.to_nat k)) by lia.
  eapply next; eassumption.
Qed.
Definition extra p t c x y b d r :=
  19^p*11^t*3^(t+4*p)*17^c*41^x*29^y*47^b*37^d*43^r.
Definition st m p t c x y b d r :=
  2^(2*m)*5^m*13^m*7^(8-m)*19^p*11^(m+t)*3^(m+t+4*p-1)*17^c*41^x*29^y*47^b*37^d*43^r.
Lemma stretch m p t c x y b d r a i j k l u v w :
  0<=p -> 0<=m+t -> 0<=m+t+4*p-1 -> 0<=c -> 0<=x -> 0<=y -> 0<=b -> 0<=d -> 0<=r ->
  0<=a -> 0<=i -> 0<=j -> 0<=k -> 0<=l -> 0<=u -> 0<=v -> 0<=w ->
  extra a i j k l u v w * st m p t c x y b d r =
  st m (p+a) (t+i) (c+j) (x+k) (y+l) (b+u) (d+v) (r+w).
Proof.
  intros. unfold extra,st. replace (m+(t+i)) with (m+t+i) by ring.
  replace (m+t+i+4*(p+a)-1) with ((m+t+4*p-1)+(i+4*a)) by ring.
  rewrite (Z.pow_add_r 3 (m+t+4*p-1)) by lia.
  rewrite (Z.pow_add_r 11 (m+t)) by lia.
  rewrite (Z.pow_add_r 19), (Z.pow_add_r 17), (Z.pow_add_r 41), (Z.pow_add_r 29),
    (Z.pow_add_r 47), (Z.pow_add_r 37), (Z.pow_add_r 43) by lia. ring.
Qed.
Lemma support_z k p i : 0<=i -> p<>0 -> k mod p=0 -> supported k (p^i).
Proof. intros. replace i with (Z.of_nat (Z.to_nat i)) by lia. apply sup_pow;assumption. Qed.
Lemma block x y z k m n : supported k m -> check listing x y k=true ->
  path (m*y) z n -> path (m*x) z (1+n).
Proof. intros S E R. eapply pay; [eapply checked;eassumption|reflexivity|exact R]. Qed.
Ltac support := unfold extra;
  repeat first [apply sup_mul | solve [apply support_z;[lia|vm_compute;congruence|vm_compute;reflexivity]]
               | match goal with |- supported _ (_^?e) => replace e with 0 by lia; rewrite Z.pow_0_r; apply sup_one end].
Ltac walk k m H :=
  lazymatch goal with |- path (m*?x) _ _ =>
    let y:=eval vm_compute in (step x) in
    lazymatch y with Some ?t => eapply (block x t _ k m); [exact H|vm_compute;reflexivity|] end
  end.
Tactic Notation "word" constr(mask) constr(src) constr(dst) integer(moves) :=
  lazymatch goal with |- path (st _ ?p ?t ?c ?x ?y ?b ?d ?r) _ _ =>
  lazymatch src with st _ ?p0 ?t0 ?c0 ?x0 ?y0 ?b0 ?d0 ?r0 =>
    let m:=constr:(extra (p-p0) (t-t0) (c-c0) (x-x0) (y-y0) (b-b0) (d-d0) (r-r0)) in
    let v:=eval vm_compute in src in let w:=eval vm_compute in dst in
    let k:=eval vm_compute in mask in
    match goal with |- path ?s ?z _ =>
      replace s with (m*src) by (rewrite stretch by lia; f_equal;lia);
      replace z with (m*dst) by (rewrite stretch by lia; f_equal;lia)
    end;
    change (m*src) with (m*v);change (m*dst) with (m*w);
    let H:=fresh "support" in assert (H:supported k m) by support;
    eapply reprice; [do moves (walk k m H); apply free|reflexivity]
  end end.

(* The small base state need only enable the same literal word. All positive
   offsets are carried through by the coprime-mask certificates. *)
Lemma digit p t c x y b d r : 0<=p -> 5<=t -> 0<=c -> 0<=x -> 0<=y -> 0<=b -> 0<=d -> 0<=r ->
 path (st 5 p t c x y b d r) (st 5 (p+1) (t-4) (c+1) x y b d r) 10.
Proof.
  intros. word (19*11*3*17*41*29*47*37*43) (st 5 0 5 0 0 0 0 0 0) (st 5 1 1 1 0 0 0 0 0) 10.
Qed.
Lemma separator p c x y d r : 0<=p -> 0<=c -> 0<=x -> 0<=y -> 0<=d -> 0<=r ->
 path (st 5 p 3 c x y 0 d r) (st 0 p 1 (c+1) x y 0 d r) 3.
Proof. intros. word (19*3*17*41*29*37*43) (st 5 0 3 0 0 0 0 0 0) (st 0 0 1 1 0 0 0 0 0) 3. Qed.
Lemma store p c x y b d r : 1<=p -> 0<=c -> 1<=x -> 0<=y -> 0<=b -> 0<=d -> 0<=r ->
 path (st 5 p 1 c x y b d r) (st 5 p 1 c (x-1) y (b+1) d r) 10.
Proof. intros. word (19*3*17*41*29*47*37*43) (st 5 1 1 0 1 0 0 0 0) (st 5 1 1 0 0 0 1 0 0) 10. Qed.
Lemma enter p c y b d r : 1<=p -> 0<=c -> 0<=y -> 0<=b -> 0<=d -> 0<=r ->
 path (st 5 p 1 c 0 y b d r) (st 4 (p-1) 3 c 0 y b d r) 2.
Proof. intros. word (19*3*17*29*47*37*43) (st 5 1 1 0 0 0 0 0 0) (st 4 0 3 0 0 0 0 0 0) 2. Qed.
Lemma inc p c x y b d r : 0<=p -> 0<=c -> 0<=x -> 0<=y -> 1<=b -> 1<=d -> 0<=r ->
 path (st 4 p 3 c x y b d r) (st 4 p 3 c (x+1) y (b-1) (d-1) (r+1)) 9.
Proof. intros. word (19*3*17*41*29*47*37*43) (st 4 0 3 0 0 0 1 1 0) (st 4 0 3 0 1 0 0 0 1) 9. Qed.
Lemma carry p c x y b r : 0<=p -> 0<=c -> 0<=x -> 0<=y -> 1<=b -> 0<=r ->
 path (st 4 p 3 c x y b 0 r) (st 2 p 3 c (x+1) (y+1) (b-1) 0 r) 7.
Proof. intros. word (19*3*17*41*29*47*43) (st 4 0 3 0 0 0 1 0 0) (st 2 0 3 0 1 1 0 0 0) 7. Qed.
Lemma restore p c x y b d r : 0<=p -> 1<=c -> 0<=x -> 0<=y -> 0<=b -> 0<=d -> 1<=r ->
 path (st 2 p 3 c x y b d r) (st 2 p 3 c x y b (d+1) (r-1)) 6.
Proof. intros. word (19*3*17*41*29*47*37*43) (st 2 0 3 1 0 0 0 0 1) (st 2 0 3 1 0 0 0 1 0) 6. Qed.
Lemma restored p c x y b d : 0<=p -> 1<=c -> 0<=x -> 0<=y -> 0<=b -> 0<=d ->
 path (st 2 p 3 c x y b d 0) (st 4 p 3 c x y b d 0) 4.
Proof. intros. word (19*3*17*41*29*47*37) (st 2 0 3 1 0 0 0 0 0) (st 4 0 3 1 0 0 0 0 0) 4. Qed.
Lemma reload p t c x y d r : 1<=p -> -1<=t -> 0<=c -> 0<=x -> 0<=y -> 0<=d -> 0<=r ->
 path (st 4 p t c x y 0 d r) (st 4 (p-1) (t+2) c x y 0 d r) 4.
Proof. intros. word (19*3*11*17*41*29*37*43) (st 4 1 (-1) 0 0 0 0 0 0) (st 4 0 1 0 0 0 0 0 0) 4. Qed.
Lemma back t c x y d r : 1<=t -> 0<=c -> 0<=x -> 0<=y -> 0<=d -> 0<=r ->
 path (st 4 0 t c x y 0 d r) (st 5 0 t c x y 0 d r) 2.
Proof. intros. word (3*11*17*41*29*37*43) (st 4 0 1 0 0 0 0 0 0) (st 5 0 1 0 0 0 0 0 0) 2. Qed.
Lemma fail p c n q d r : 0<=p -> 1<=c -> 0<=n -> 0<=q -> 0<=d -> 1<=r ->
 path (st 0 p 1 c n q 0 d r) (st 6 (p+1) 1 (c-1) n q 0 (d+1) (r-1)) 1.
Proof. intros. word (19*3*17*41*29*37*43) (st 0 0 1 1 0 0 0 0 1) (st 6 1 1 0 0 0 0 1 0) 1. Qed.
Lemma discard p c n q d r : 1<=p -> 0<=c -> 0<=n -> 1<=q -> 0<=d -> 0<=r ->
 path (st 6 p 1 c n q 0 d r) (st 6 p 1 c n (q-1) 0 d r) 11.
Proof. intros. word (19*3*17*41*29*37*43) (st 6 1 1 0 0 1 0 0 0) (st 6 1 1 0 0 0 0 0 0) 11. Qed.
Lemma reject p c n d r : 1<=p -> 0<=c -> 0<=n -> 0<=d -> 0<=r ->
 path (st 6 p 1 c n 0 0 d r) (st 1 p (-1) (c+1) n 0 0 d r) 3.
Proof. intros. word (19*3*17*41*37*43) (st 6 1 1 0 0 0 0 0 0) (st 1 1 (-1) 1 0 0 0 0 0) 3. Qed.
Lemma drain p c n d r : 1<=p -> 1<=c -> 0<=n -> 0<=d -> 1<=r ->
 path (st 1 p (-1) c n 0 0 d r) (st 1 p (-1) c n 0 0 (d+1) (r-1)) 6.
Proof. intros. word (19*3*17*41*37*43) (st 1 1 (-1) 1 0 0 0 0 1) (st 1 1 (-1) 1 0 0 0 1 0) 6. Qed.
Lemma drained p c n d : 1<=p -> 1<=c -> 0<=n -> 0<=d ->
 path (st 1 p (-1) c n 0 0 d 0) (st 4 p (-1) c n 0 0 d 0) 6.
Proof. intros. word (19*3*17*41*37) (st 1 1 (-1) 1 0 0 0 0 0) (st 4 1 (-1) 1 0 0 0 0 0) 6. Qed.
Lemma erase p c n q d : 0<=p -> 0<=c -> 1<=n -> 0<=q -> 0<=d ->
 path (st 0 p 1 c n q 0 d 0) (st 0 p 1 c (n-1) q 0 d 0) 5.
Proof. intros. word (19*3*17*41*29*37) (st 0 0 1 0 1 0 0 0 0) (st 0 0 1 0 0 0 0 0 0) 5. Qed.
Lemma rewind p t c q d : 0<=p -> 1<=t -> 1<=c -> 0<=q -> 0<=d ->
 path (st 0 p t c 0 q 0 d 0) (st 0 p (t+2) (c-1) 0 q 0 d 0) 5.
Proof. intros. word (19*3*11*17*29*37) (st 0 0 1 1 0 0 0 0 0) (st 0 0 3 0 0 0 0 0 0) 5. Qed.
Lemma rewound p t q d : 0<=p -> 1<=t -> 0<=q -> 0<=d ->
 path (st 0 p t 0 0 q 0 d 0) (st 1 p t 0 0 q 0 d 0) 2.
Proof. intros. word (19*3*11*29*37) (st 0 0 1 0 0 0 0 0 0) (st 1 0 1 0 0 0 0 0 0) 2. Qed.
Lemma install p t x q d : 0<=p -> 1<=t -> 0<=x -> 1<=q -> 0<=d ->
 path (st 1 p t 0 x q 0 d 0) (st 1 p t 0 (x+1) (q-1) 0 d 0) 6.
Proof. intros. word (19*3*11*41*29*37) (st 1 0 1 0 0 1 0 0 0) (st 1 0 1 0 1 0 0 0 0) 6. Qed.
Lemma installed p t x d : 0<=p -> 1<=t -> 0<=x -> 0<=d ->
 path (st 1 p t 0 x 0 0 d 0) (st 4 p t 0 x 0 0 d 0) 6.
Proof. intros. word (19*3*11*41*37) (st 1 0 1 0 0 0 0 0 0) (st 4 0 1 0 0 0 0 0 0) 6. Qed.
