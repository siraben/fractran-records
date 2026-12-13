From Fractran Require Export Interpreter.
From Stdlib Require Import Znumtheory.
Import ListNotations.

(* Interpret every exponent vector as a rational number in lowest terms. *)
Definition digits v : list (Z*Z) := match v with
  V i j k l p t c x y a b d r =>
    [(2,i);(3,j);(5,k);(7,l);(31,p);(13,t);(11,c);(17,x);(37,y);
     (19,a);(29,b);(41,d);(23,r)] end.
Fixpoint prod (sign:Z) (xs:list (Z*Z)) : Z :=
  match xs with
  | [] => 1
  | (p,e)::tl => p^(Z.max 0 (sign*e)) * prod sign tl
  end.
Definition top := prod 1.
Definition bot := prod (-1).
Definition value v := top (digits v).
Definition valid v := Forall (fun pe => 0<=snd pe) (digits v).
Definition fraction v := (value v,bot (digits v)).
Definition fractions := map fraction listing.

(* Pairwise coprimality suffices; no factorization oracle is needed. *)
Fixpoint good (xs:list (Z*Z)) := match xs with
  | [] => True
  | (p,_)::tl => 1<p /\ Forall (fun pe => Z.gcd p (fst pe)=1) tl /\ good tl
  end.
Lemma bases v : good (digits v).
Proof. destruct v; cbv [good digits fst]; repeat constructor; try reflexivity; lia. Qed.
Lemma powered a b e : rel_prime a b -> 0<=e -> rel_prime a (b^e).
Proof.
  intros H E. pattern e; apply natlike_ind; [|intros m M IH|exact E].
  - now apply rel_prime_sym, rel_prime_1.
  - rewrite Z.pow_succ_r by lia. now apply rel_prime_mult.
Qed.
Lemma against p xs s : Forall (fun pe => Z.gcd p (fst pe)=1) xs -> rel_prime p (prod s xs).
Proof.
  induction 1 as [|[a e] tl H _ IH]; cbn [prod].
  - now apply rel_prime_sym, rel_prime_1.
  - apply rel_prime_mult; [apply powered; [apply Zgcd_1_rel_prime;exact H|lia]|exact IH].
Qed.
Lemma reduced xs : good xs -> rel_prime (top xs) (bot xs).
Proof.
  unfold top,bot. induction xs as [|[p e] xs IH]; cbn [prod good].
  - intros; apply rel_prime_1.
  - intros (_&H&G). apply rel_prime_mult.
    + destruct (Z_le_gt_dec e 0).
      * replace (Z.max 0 (1*e)) with 0 by lia.
        rewrite Z.pow_0_r, Z.mul_1_l. apply powered; [|lia].
        apply rel_prime_sym. now apply against.
      * replace (Z.max 0 (-1*e)) with 0 by lia. apply rel_prime_sym, rel_prime_1.
    + apply rel_prime_sym, rel_prime_mult.
      * apply powered; [apply rel_prime_sym; now apply against|lia].
      * apply rel_prime_sym. auto.
Qed.
