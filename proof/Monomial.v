From Fractran Require Export Semantics.
From Stdlib Require Export Znumtheory Arith.
Import ListNotations.
Open Scope bool_scope.

Definition pw (p : Z) (i : nat) := p ^ Z.of_nat i.
Lemma pw_zero p : pw p 0 = 1. Proof. reflexivity. Qed.
Lemma pw_succ p i : pw p (S i) = p * pw p i.
Proof. unfold pw. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. reflexivity. Qed.

(* A finite test for steps with symbolic multipliers. If b*a/d fails,
   exhibit an obstruction f dividing d that no supported m can remove. *)
Fixpoint check (g : program) (b c k : Z) :=
  match g with
  | [] => false
  | (a,d)::tail =>
    let v := b * Z.pos a in let w := Z.pos d in
    if v mod w =? 0 then v =? w * c
    else let f := w / Z.gcd w (k^10) in
      negb (f =? 0) && (w mod f =? 0) && (Z.gcd f k =? 1) &&
      negb (v mod f =? 0) && check tail b c k
  end.

Definition supported k m := forall d, Z.gcd d k = 1 -> rel_prime d m.
Lemma sup_one k : supported k 1.
Proof. intros d _. apply rel_prime_sym, rel_prime_1. Qed.
Lemma sup_mul k m n : supported k m -> supported k n -> supported k (m*n).
Proof. intros H K d G. apply rel_prime_mult; auto. Qed.
Lemma sup_pow k p i : p <> 0 -> k mod p = 0 -> supported k (pw p i).
Proof.
  intros P E d G. induction i; [apply rel_prime_sym, rel_prime_1|].
  rewrite pw_succ. apply rel_prime_mult; [|assumption].
  apply rel_prime_sym, (rel_prime_div k); [apply rel_prime_sym, Zgcd_1_rel_prime; auto|].
  now apply Z.mod_divide.
Qed.

Lemma checked g b c k m : supported k m -> check g b c k = true ->
  guest g (m*b) = Some (m*c).
Proof.
  intros M. induction g as [|[a d] tail IH]; [discriminate|].
  cbn [check guest]. rewrite <- Z.mul_assoc.
  set (v := b * Z.pos a). set (w := Z.pos d).
  assert (W : w<>0) by (unfold w; lia).
  destruct (v mod w =? 0).
  - rewrite Z.eqb_eq. intros ->. rewrite Z.mul_comm with (n:=w), Z.mul_assoc,
      Z.mod_mul, Z.eqb_refl, Z.div_mul by assumption. reflexivity.
  - set (f := w / Z.gcd w (k^10)).
    rewrite !Bool.andb_true_iff, !Bool.negb_true_iff, !Z.eqb_neq, !Z.eqb_eq.
    intros [[[[F D] G] N] C]. destruct (m*v mod w =? 0) eqn:H; [|auto].
    exfalso. apply N, Z.mod_divide; [assumption|].
    apply Gauss with m; [|auto]. eapply Z.divide_trans with w.
    + now apply Z.mod_divide.
    + apply Z.mod_divide; [assumption|now apply Z.eqb_eq].
Qed.

(* The same obstruction can also certify that a whole prefix fails. *)
Fixpoint blocked (g:program) (b k:Z) := match g with
 | []=>true
 | (a,d)::tail => let f:=Z.pos d/Z.gcd (Z.pos d) (k^10) in
    (negb (f=?0) && (Z.pos d mod f =? 0) && (Z.gcd f k =? 1) &&
     negb (b*Z.pos a mod f =? 0) && blocked tail b k)%bool end.
Lemma blocked_sound g b k m : supported k m -> blocked g b k=true -> guest g (m*b)=None.
Proof.
  intro S. induction g as [|[a d] g IH]; [reflexivity|]. cbn [blocked guest].
  set (f:=Z.pos d/Z.gcd (Z.pos d) (k^10)).
  rewrite !Bool.andb_true_iff,!Bool.negb_true_iff,!Z.eqb_neq,!Z.eqb_eq.
  intros [[[[F D] G] V] T]. rewrite <- Z.mul_assoc.
  destruct (m*(b*Z.pos a) mod Z.pos d =? 0) eqn:E; [|auto].
  apply Z.eqb_eq, Z.mod_divide in E; [|lia]. exfalso. apply V,Z.mod_divide;[lia|].
  apply Z.mod_divide in D; [|lia]. apply Gauss with m; [eapply Z.divide_trans;[exact D|exact E]|auto].
Qed.

(* Split a monomial into a literal b, a variable part m and its support k. *)
Ltac parts z :=
  lazymatch z with
  | (?u * ?v)%Z =>
    let p := parts u in let q := parts v in
    lazymatch p with (?a,?m,?k) => lazymatch q with (?b,?n,?l) =>
      constr:(((a*b)%Z,(m*n)%Z,(k*l)%Z)) end end
  | pw ?p _ => constr:((1%Z,z,p))
  | _ => constr:((z,1%Z,1%Z))
  end.

Ltac certify_step k :=
  apply checked with k;
  [repeat first [apply sup_one | apply sup_mul | apply sup_pow; vm_compute; congruence]
  | vm_compute; reflexivity].
