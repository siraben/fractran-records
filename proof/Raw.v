From Fractran Require Export Semantics.
Import ListNotations.

(* Signed prime exponents. Only negative coordinates need a guard. *)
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
Definition norm (s:vector) := match s with
  V i j k l p t c x y a b d r => St (i+j) p t c x y a b d r end.
