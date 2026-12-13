From Fractran Require Export Machine.
Import ListNotations.

(* FRACTRAN over signed prime-exponent vectors. Inputs and reachable
   configurations are nonnegative; the listing contains signed deltas.
   Negative entries are precisely the denominator tests. *)
Definition guard (v x:Z) (rest:bool) :=
  match v with Z.neg n => ((Z.pos n <=? x) && rest)%bool | _ => rest end.
Definition control (v x:Z) :=
  match v with Z.neg n => match Z.compare (Z.pos n) x with Gt => false | _ => true end
  | _ => true end.
Definition enabled (s f:vector) :=
  match s,f with
  | V i j k l p t c x y a b d r, V ii J K L P T C X Y A B D R =>
    if (control ii i && control J j && control K k && control L l)%bool then
      guard P p (guard T t (guard C c (guard X x (guard Y y
        (guard A a (guard B b (guard D d (guard R r true))))))))
    else false
  end.
Definition plusZ (x v:Z) := match v with 0 => x | Z.pos n => x+Z.pos n | Z.neg n => x-Z.pos n end.
Definition multiply (s f:vector) :=
  match s,f with
  | V i j k l p t c x y a b d r, V ii J K L P T C X Y A B D R =>
    V (plusZ i ii) (plusZ j J) (plusZ k K) (plusZ l L)
      (plusZ p P) (plusZ t T) (plusZ c C) (plusZ x X) (plusZ y Y)
      (plusZ a A) (plusZ b B) (plusZ d D) (plusZ r R)
  end.
Fixpoint select (s:vector) (fs:list vector) : option vector :=
  match fs with
  | [] => None
  | f::tail => if enabled s f then Some (multiply s f) else select s tail
  end.
Definition raw (s:vector) := select s listing.
Definition pack (s:state) := match s with
  St m p t c x y a b d r => V m 0 (38-m) 0 p t c x y a b d r end.
Definition norm (s:vector) := match s with
  V i j k l p t c x y a b d r => St (i+j) p t c x y a b d r end.
Definition ready (s:state) := match s with
  St m _ _ _ _ _ _ _ _ _ => 0<=m<=38 end.
Definition balanced (s:vector) := match s with
  V i j k l _ _ _ _ _ _ _ _ _ => 0<=i /\ 0<=j /\ 0<=k /\ 0<=l /\ i+j+k+l=38 end.
Definition link s := match raw (pack s) with
  | None => next s=None
  | Some v => next s=Some (norm v) /\ balanced v
  end.

Ltac expand :=
  cbv beta iota delta [link pack];
  match goal with |- context[38 - ?m] => let v := eval vm_compute in (38-m) in change (38-m) with v end;
  cbv beta iota zeta delta [raw select listing enabled guard control multiply plusZ
    pack next Z.compare Pos.compare Pos.compare_cont andb].
Ltac link_mode := expand;
  repeat lazymatch goal with
  | |- match (if ?g then _ else _) with Some _ => _ | None => _ end =>
      destruct g; cbv beta iota
  end; solve [reflexivity | split; [reflexivity|cbv [balanced]; lia]].

(* Exhaustive over 39 control values, symbolic over all nine registers.
   In each branch both priority chains have literally the same tests. *)
Lemma linked s : ready s -> link s.
Proof.
  destruct s as [m p t c x y a b d r]. cbv [ready]. intros H.
  replace m with (Z.of_nat (Z.to_nat m)) by lia.
  remember (Z.to_nat m) as k. assert (k<=38)%nat by lia. clear Heqk H m.
  do 39 (destruct k as [|k]; [cbv [Z.of_nat Pos.of_succ_nat Pos.succ]; link_mode|]).
  lia.
Qed.

Lemma restore3 i j k l p t c x y a b d r : 0<j ->
  raw (V i j k l p t c x y a b d r) = Some (V (i+1) (j-1) k l p t c x y a b d r).
Proof. destruct j as [|[u|u|]|u]; try lia; reflexivity. Qed.
Lemma restore7 i k l p t c x y a b d r : 0<l ->
  raw (V i 0 k l p t c x y a b d r) = Some (V i 0 (k+1) (l-1) p t c x y a b d r).
Proof. destruct l as [|[u|u|]|u]; try lia; reflexivity. Qed.
