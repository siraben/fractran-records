From Fractran Require Export Arithmetic Simulation.
Import ListNotations.

(* Relate restored modes to full integer FRACTRAN execution. *)
Definition packed w s := match s with
  St m p t c x y a b d r => V m 0 (w-m) 0 p t c x y a b d r end.
Definition legal w s := match s with
  St m _ _ _ _ _ _ _ _ _ => 0<=m<=w end.
Definition controlled w s := match s with
  V i j k l _ _ _ _ _ _ _ _ _ => 0<=i /\ 0<=j /\ 0<=k /\ 0<=l /\ i+j+k+l=w end.
Definition raw_step fs v := select v fs.
Definition restorers := [V 1 (-1) 0 0 0 0 0 0 0 0 0 0 0;
                         V 0 0 1 (-1) 0 0 0 0 0 0 0 0 0].
Definition agrees fs w step s := match raw_step fs (packed w s) with
  | None => step s=None
  | Some v => step s=Some (norm v) /\ controlled w v
  end.

(* Finite case split on the control value, never on register magnitudes. *)
Ltac check_mode fs step :=
  cbv beta iota delta [agrees packed];
  match goal with |- context[?w - ?m] => let v := eval vm_compute in (w-m) in change (w-m) with v end;
  cbv beta iota zeta delta [raw_step select fs enabled guard control multiply plusZ
    step Z.compare Pos.compare Pos.compare_cont andb];
  repeat lazymatch goal with
  | |- match (if ?g then _ else _) with Some _ => _ | None => _ end =>
      destruct g; cbv beta iota
  end; solve [reflexivity | split; [reflexivity|cbv [controlled]; lia]].

(* Enumerate the finite control register. All data counters stay symbolic. *)
Ltac each_mode solve_one :=
  let s := fresh "s" in let m := fresh "m" in let H := fresh "range" in
  let k := fresh "k" in let E := fresh "Eq" in
  intro s; destruct s as [m p t c x y a b d r]; cbv [legal]; intro H;
  lazymatch type of H with 0 <= m <= ?w =>
    let count := eval vm_compute in (S (Z.to_nat w)) in
    replace m with (Z.of_nat (Z.to_nat m)) by lia;
    remember (Z.to_nat m) as k eqn:E; assert ((k<count)%nat) by lia; clear E H m;
    let rec cases n := lazymatch n with
      | O => lia
      | S ?rest => destruct k as [|k];
          [cbv [Z.of_nat Pos.of_succ_nat Pos.succ]; solve_one tt|cases rest]
      end in cases count
  end.
Ltac check_modes fs step := each_mode ltac:(fun _ => check_mode fs step).

Section Bridge.
Variable fs : list vector.
Variable w : Z.
Variable step : state -> option state.
Hypothesis restores : firstn 2 fs=restorers.
Hypothesis coherent : forall s, legal w s -> agrees fs w step s.

Lemma restore_three i j k l p t c x y a b d r : 0<j ->
  raw_step fs (V i j k l p t c x y a b d r) = Some (V (i+1) (j-1) k l p t c x y a b d r).
Proof.
  destruct fs as [|u [|v tail]]; inversion restores; subst.
  destruct j as [|[h|h|]|h]; try lia; reflexivity.
Qed.
Lemma restore_five i k l p t c x y a b d r : 0<l ->
  raw_step fs (V i 0 k l p t c x y a b d r) = Some (V i 0 (k+1) (l-1) p t c x y a b d r).
Proof.
  destruct fs as [|u [|v tail]]; inversion restores; subst.
  destruct l as [|[h|h|]|h]; try lia; reflexivity.
Qed.
Lemma normalize v : controlled w v -> legal w (norm v) /\ runs (raw_step fs) v (packed w (norm v)).
Proof.
  destruct v as [i j k l p t c x y a b d r]. cbv [controlled norm packed legal].
  intros H. split; [lia|]. remember (Z.to_nat (j+l)) as fuel.
  revert i j k l H Heqfuel. induction fuel as [|fuel IH]; intros i j k l H E.
  - replace j with 0 by lia. replace l with 0 by lia.
    replace (i+0) with i by lia. replace (w-i) with k by lia. constructor.
  - destruct (Z_lt_ge_dec 0 j).
    + eapply more; [apply restore_three; lia|].
      replace (i+j) with (i+1+(j-1)) by lia. apply IH; lia.
    + assert (j=0) by lia. subst j. eapply more; [apply restore_five; lia|]. apply IH; lia.
Qed.
Lemma literal_run v : valid v ->
  (halts (guest (map literal fs)) (value v) <-> halts (raw_step fs) v).
Proof.
  intros V0. apply (simulation (raw_step fs) (guest (map literal fs)) valid value); [|exact V0].
  intros a A. pose proof (integer_step a fs A) as E. unfold raw_step.
  destruct (select a fs) as [u|] eqn:K; cbn [option_map] in E.
  - split; [exact (preserves _ _ _ A K)|]. exists (value u). split; [exact E|constructor].
  - exists (value a). split; [constructor|exact E].
Qed.
Theorem integer_bridge s : legal w s -> valid (packed w s) ->
  (halts (guest (map literal fs)) (value (packed w s)) <-> halts step s).
Proof.
  intros L V0. rewrite literal_run by exact V0.
  apply (simulation step (raw_step fs) (legal w) (packed w)); [|exact L].
    intros a A. pose proof (coherent _ A) as K. unfold agrees in K.
    destruct (raw_step fs (packed w a)) as [v|] eqn:E.
    + destruct K as [K H]. rewrite K. destruct (normalize _ H) as [Q P].
      split; [exact Q|]. exists v; auto.
    + rewrite K. exists (packed w a). split; [constructor|exact E].
Qed.
End Bridge.
