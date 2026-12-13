From Fractran Require Export Fields.

(* The end of the denominator: discard its weight and seed the product. *)
Lemma drop1 b p c y d : 0<=b ->
  path (St 1 p 4 c 0 y 1 b d 0) (St 7 p 10 c 0 y 1 0 d 0).
Proof.
  intros H. pattern b; apply natlike_ind; [|intros k L IH|exact H].
  - tick. tick. tick. agree.
  - tick. via IH. agree.
Qed.
Lemma seed y p c x a d : 0<=y ->
  path (St 7 p 10 c x y a 0 d 0) (St 19 p 22 c (x+y) 0 (a+2*y) 0 d 0).
Proof.
  intros H; revert x a. pattern y; apply natlike_ind; [intros|intros k L IH x a|exact H].
  - do 6 tick. agree.
  - tick. via (IH (x+1) (a+2)). agree.
Qed.
Lemma handoff b s c n d : 0<=s -> 0<=b -> 0<n ->
  path (St 1 (4*s) 4 c 0 n 1 b (2*d-1) 0) (num s c n n d 0 0).
Proof.
  intros. unfold num. via (drop1 b (4*s) c n (2*d-1)).
  via (seed n (4*s) c 0 1 (2*d-1)). via (fill1 (4*s) 22 c n 0 (2*n+1) (2*d-1) 0). agree.
Qed.

(* All exits converge here, including a failed scan with empty suffix. *)
Lemma finish p t c y : 0<=p ->
  path (St 6 p t c 0 y 2 0 0 0) (St 22 0 (t+7*p+16) c 0 y 2 0 0 0).
Proof.
  intros. do 6 tick. via (fill0 p (t+12) c 0 y 2 0 0). agree.
Qed.

(* Success: cancel each newly created Y with its matching B in mode 0. *)
Lemma drop2 b p c x y d : 0<=b ->
  path (St 2 p 5 c x y 2 b d 0) (St 2 p 5 c x y 2 0 d 0).
Proof.
  intros H. pattern b; apply natlike_ind; [|intros k L IH|exact H].
  - agree.
  - tick. via IH. agree.
Qed.
Lemma discard x p c y d : 0<=x -> 0<=y ->
  path (St 2 p 5 c x y 2 0 d 0) (St 2 p 5 c 0 y 2 0 d 0).
Proof.
  intros H Y. pattern x; apply natlike_ind; [|intros k L IH|exact H].
  - agree.
  - tick. tick. tick. via IH. agree.
Qed.
Lemma rewind c p t y d : 0<=c ->
  path (St 2 p t c 0 y 2 0 d 0) (St 6 p (t+28*c+4) 0 0 y 2 0 d 0).
Proof.
  intros H; revert t. pattern c; apply natlike_ind; [intros|intros k L IH t|exact H].
  - tick. tick. agree.
  - tick. via (IH (t+28)). agree.
Qed.
Lemma erase d p t c y : 0<=d ->
  path (St 6 p t c 0 y 2 0 (2*d) 0) (St 6 p t c 0 y 2 0 0 0).
Proof.
  intros H. pattern d; apply natlike_ind; [|intros k L IH|exact H].
  - agree.
  - tick. via IH. agree.
Qed.
Lemma success f s n q b d : 0<=s<=f -> 0<=n -> 0<=q -> 0<=b -> 0<=d ->
  path (St 2 (4*s) 5 (f-s) n q 2 b (2*d) 0) (den f 0 q 1 0).
Proof.
  intros. unfold den. via (drop2 b (4*s) (f-s) n q (2*d)).
  via (discard n (4*s) (f-s) q (2*d)). via (rewind (f-s) (4*s) 5 q (2*d)).
  via (erase d (4*s) (9+28*(f-s)) 0 q). via (finish (4*s) (9+28*(f-s)) 0 q). agree.
Qed.

(* Failure: the first reset starts with T=5, later ones with T=2. *)
Lemma reject r p c x y b d : 0<=p -> 2<=c -> 0<=r -> 0<=d ->
  path (St 6 p 2 c x y 2 b d r) (St 6 p 2 c x y 2 b (d+2*r) 0).
Proof.
  intros P C H; revert d. pattern r; apply natlike_ind; [intros|intros k L IH d D|exact H].
  - agree.
  - tick. tick. tick. via (IH (d+2)). agree.
Qed.
Lemma cancel y p c x b d : 0<=y -> y<=b ->
  path (St 6 p 2 c x y 2 b d 0) (St 6 p 2 c x 0 2 (b-y) d 0).
Proof.
  intros H; revert b. pattern y; apply natlike_ind; [intros|intros k L IH b B|exact H].
  - agree.
  - tick. via (IH (b-1)). agree.
Qed.
Lemma drop4 b p c x y d : 0<=b ->
  path (St 4 p 0 c x y 2 b d 0) (St 6 p 2 c x y 2 0 d 0).
Proof.
  intros H. pattern b; apply natlike_ind; [|intros k L IH|exact H].
  - tick. agree.
  - tick. via IH. agree.
Qed.
Lemma recover x p c y d : 0<=x ->
  path (St 6 p 2 c x y 2 0 d 0) (St 6 p 2 c 0 (y+x) 2 0 d 0).
Proof.
  intros H; revert y. pattern x; apply natlike_ind; [intros|intros k L IH y|exact H].
  - agree.
  - tick. tick. tick. via (IH (y+1)). agree.
Qed.
Lemma failure f s n q b d r : 0<=s -> s+2<=f -> 0<n -> 0<=q<=b -> 0<r<d ->
  path (St 2 (4*s) 5 (f-s) n q 2 b (2*(d-1-r)) r) (den s (f-s) n 1 0).
Proof.
  intros. unfold den. tick. tick.
  via (reject (r-1) (4*s+1) (f-s) n q b (2*(d-r))).
  via (cancel q (4*s+1) (f-s) n b (2*(d-1))). tick.
  via (drop4 (b-q+1) (4*s+1) (f-s) (n-1) 1 (2*(d-1))).
  via (recover (n-1) (4*s+1) (f-s) 1 (2*(d-1))).
  via (erase (d-1) (4*s+1) 2 (f-s) n). via (finish (4*s+1) 2 (f-s) n). agree.
Qed.
