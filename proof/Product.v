From Fractran Require Export Integer.
From Stdlib Require Import Znumtheory.
Import ListNotations.

Lemma prod_pos xs s : good xs -> 0<prod s xs.
Proof.
  induction xs as [|[p e] tl IH]; cbn [good prod]; [lia|].
  intros (P&_&H). apply Z.mul_pos_pos; [apply Z.pow_pos_nonneg;lia|auto].
Qed.
Lemma whole xs : good xs -> (bot xs=1 <-> Forall (fun pe => 0<=snd pe) xs).
Proof.
  unfold bot. induction xs as [|[p e] tl IH]; cbn [good prod];
    [intros; split; constructor|].
  intros (P&_&H). rewrite Forall_cons_iff, <- (IH H). cbn [snd].
  destruct (Z_le_gt_dec 0 e).
  - replace (Z.max 0 (-1*e)) with 0 by lia. rewrite Z.pow_0_r; lia.
  - assert (1<p^Z.max 0 (-1*e)) by (apply Z.pow_gt_1;lia).
    pose proof (prod_pos tl (-1) H). nia.
Qed.

Inductive sums : list (Z*Z) -> list (Z*Z) -> list (Z*Z) -> Prop :=
| snil : sums [] [] []
| scons : forall p x y z xs ys zs, z=x+y -> sums xs ys zs ->
    sums ((p,x)::xs) ((p,y)::ys) ((p,z)::zs).
Lemma plus_ok x v : plusZ x v = x+v.
Proof. destruct v; cbv [plusZ]; lia. Qed.
Lemma sums_ok s f : sums (digits s) (digits f) (digits (multiply s f)).
Proof. destruct s,f; cbv [digits multiply]. repeat first [apply scons; [apply plus_ok|]|apply snil]. Qed.
Lemma product_law xs ys zs : sums xs ys zs ->
  top xs * top ys * bot zs = top zs * bot xs * bot ys.
Proof.
  unfold top,bot. induction 1 as [|p x y z xs ys zs E S IH]; cbn [prod]; [reflexivity|].
  assert (K : p^Z.max 0 (1*x) * p^Z.max 0 (1*y) * p^Z.max 0 (-1*z) =
              p^Z.max 0 (1*z) * p^Z.max 0 (-1*x) * p^Z.max 0 (-1*y)).
  { repeat rewrite <- Z.pow_add_r by lia. f_equal. lia. }
  (* Treat all powers and tail products as atoms. *)
  set (a:=p^Z.max 0 (1*x)) in *. set (b:=p^Z.max 0 (1*y)) in *.
  set (c:=p^Z.max 0 (-1*z)) in *. set (d:=p^Z.max 0 (1*z)) in *.
  set (e:=p^Z.max 0 (-1*x)) in *. set (f:=p^Z.max 0 (-1*y)) in *.
  transitivity ((a*b*c)*(prod 1 xs * prod 1 ys * prod (-1) zs)); [ring|].
  rewrite K,IH. ring.
Qed.

(* For each coordinate compare the denominator with the available exponent. *)
Lemma guard_ok v x b : 0<=x -> (guard v x b=true <-> 0<=plusZ x v /\ b=true).
Proof. destruct v; cbv [guard plusZ]; try rewrite Bool.andb_true_iff, Z.leb_le; intuition lia. Qed.
Lemma control_ok v x : 0<=x -> (control v x=true <-> 0<=plusZ x v).
Proof.
  destruct v; cbv [control plusZ]; try lia.
  destruct (Z.pos p ?= x) eqn:E; [apply Z.compare_eq_iff in E|pose proof (proj1 (Z.compare_lt_iff _ _) E)|apply Z.compare_gt_iff in E]; intuition (try discriminate; lia).
Qed.
Lemma enabled_ok s f : valid s -> (enabled s f=true <-> valid (multiply s f)).
Proof.
  destruct s,f. cbv [valid enabled multiply digits].
  repeat rewrite Forall_cons_iff. cbn [snd]. intros H.
  assert (L: Forall (fun pe : Z*Z => 0<=snd pe) []) by constructor.
  assert (G: forall b c:bool, (if b then c else false)=true <-> b=true /\ c=true)
    by (intros [] []; intuition discriminate).
  rewrite G. repeat rewrite Bool.andb_true_iff.
  repeat rewrite control_ok by lia. repeat rewrite guard_ok by lia. tauto.
Qed.
