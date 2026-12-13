From Stdlib Require Export ZArith Lia List.
Import ListNotations.
Open Scope Z_scope.

(* Ordinary FRACTRAN: stop only when no fraction gives an integer. *)
Definition program := list (positive * positive).
Fixpoint guest (g:program) (n:Z) : option Z :=
  match g with
  | [] => None
  | (a,d)::tail =>
    let z := n*Z.pos a in
    if z mod Z.pos d =? 0 then Some (z / Z.pos d) else guest tail n
  end.
Inductive stops {A:Type} (step:A->option A) : nat -> A -> Prop :=
| done : forall s, step s=None -> stops step 0 s
| later : forall k s t, step s=Some t -> stops step k t -> stops step (S k) s.
Definition halts {A:Type} (step:A->option A) (s:A) := exists k, stops step k s.

(* Coordinate a (prime 41) is a spare parameter in the vector lemmas.
   It is zero in both the seed and every instruction of this program. *)
Inductive state := St (m p t c x y a b d r : Z).
Inductive vector := V (i j k l p t c x y a b d r : Z).
