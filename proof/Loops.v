From Fractran Require Export UnaryTape.

(* Follow the first applicable row of whichever machine is in the goal.
   No search depth or heuristic choice of rows is involved. *)
Ltac tick :=
  lazymatch goal with
  | |- runs ?f _ _ => eapply more; [decide_for f|]
  end.

(* A counted loop over a nonnegative Z.  The caller specifies how many
   restored-mode steps one iteration takes and how many steps exit the loop.
   Generalize the changing registers before induction; instantiate the
   induction hypothesis at the values reached by one traversal. *)
Ltac counter_loop H iterations exits update :=
  lazymatch type of H with
  | 0 <= ?n =>
    let k := fresh "k" in let L := fresh "nonneg" in let IH := fresh "IH" in
    pattern n; apply natlike_ind;
    [ intros; do exits tick; matchU
    | intros k L IH; update IH; intros; do iterations tick; useU IH; matchU
    | exact H ]
  end.
Tactic Notation "loop" hyp(H) "body" integer(i) "exit" integer(e) :=
  counter_loop H i e ltac:(fun IH => idtac).
Tactic Notation "loop" hyp(H) "body" integer(i) "exit" integer(e)
    "add" constr(dx) "to" ident(x) :=
  revert x; counter_loop H i e ltac:(fun IH => intro x; specialize (IH (x+dx))).
Tactic Notation "loop" hyp(H) "body" integer(i) "exit" integer(e)
    "add" constr(dx) "to" ident(x) "and" constr(dy) "to" ident(y) :=
  revert x y; counter_loop H i e ltac:(fun IH => intros x y; specialize (IH (x+dx) (y+dy))).

(* The arithmetic induction does not depend on modes or tape representation.
   cell x y b r is a decision point with divisor d and remainder r. *)
Section Counting.
Variable step : state -> option state.
Variable cell : Z -> Z -> Z -> Z -> state.
Variable d : Z.
Hypothesis increment : forall x y b r, 0<=b -> 0<=r -> r+1<d ->
  runs step (cell x y (Z.succ b) r) (cell (x+1) y b (r+1)).
Hypothesis carry : forall x y b r, 0<=b -> 0<=r -> r+1=d ->
  runs step (cell x y (Z.succ b) r) (cell (x+1) (y+1) b 0).

Lemma count_pass b x y r : 0<=b -> 0<=r<d ->
  exists q v, 0<=v<d /\ d*q+v=d*y+r+b /\
    runs step (cell x y b r) (cell (x+b) q 0 v).
Proof.
  intros H; revert x y r. pattern b; apply natlike_ind;
    [intros x y r R|intros k L IH x y r R|exact H].
  - exists y,r. replace (x+0) with x by lia. split; [lia|]. split; [lia|constructor].
  - destruct (Z_lt_ge_dec (r+1) d).
    + destruct (IH (x+1) y (r+1) ltac:(lia)) as (q&v&V&E&K).
      exists q,v. split; [lia|]. split; [lia|].
      replace (x+Z.succ k) with (x+1+k) by lia.
      eapply Simulation.concat; [apply increment;lia|exact K].
    + destruct (IH (x+1) (y+1) 0 ltac:(lia)) as (q&v&V&E&K).
      exists q,v. split; [lia|]. split; [nia|].
      replace (x+Z.succ k) with (x+1+k) by lia.
      eapply Simulation.concat; [apply carry;lia|exact K].
Qed.
End Counting.

(* Supplying the decision-point layout leaves just the non-carry and
   carry paths to prove. *)
Ltac count_at cell :=
  lazymatch goal with
  | |- exists q v, 0 <= v < ?d /\ _ /\ runs ?f _ _ =>
      eapply (count_pass f cell d); [| |lia|lia]
  end.
