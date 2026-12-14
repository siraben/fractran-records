From Fractran Require Export Arithmetic Timed.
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
Definition delay v := match v with V _ j _ l _ _ _ _ _ _ _ _ _ => j+l end.
Definition agrees fs w step price s := match raw_step fs (packed w s) with
  | None => step s=None
  | Some v => step s=Some (norm v) /\ controlled w v /\ price s=1+delay v
  end.

(* Finite case split on the control value, never on register magnitudes. *)
Ltac check_mode fs step price :=
  cbv beta iota delta [agrees packed];
  match goal with |- context[?w - ?m] => let v := eval vm_compute in (w-m) in change (w-m) with v end;
  cbv beta iota zeta delta [raw_step select fs enabled guard control multiply plusZ
    step price Z.compare Pos.compare Pos.compare_cont andb];
  repeat lazymatch goal with
  | |- match (if ?g then _ else _) with Some _ => _ | None => _ end =>
      destruct g; cbv beta iota
  end; solve [reflexivity | split; [reflexivity|split; [cbv [controlled]; lia|reflexivity]]].

(* Enumerate the finite control register. All data counters stay symbolic. *)
Ltac check_modes fs step price :=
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
          [cbv [Z.of_nat Pos.of_succ_nat Pos.succ]; check_mode fs step price|cases rest]
      end in cases count
  end.

Section Bridge.
Variable fs : list vector.
Variable w : Z.
Variable step : state -> option state.
Variable price : state -> Z.
Hypothesis restores : firstn 2 fs=restorers.
Hypothesis coherent : forall s, legal w s -> agrees fs w step price s.

Lemma restore_two i j k l p t c x y a b d r : 0<j ->
  raw_step fs (V i j k l p t c x y a b d r) = Some (V (i+1) (j-1) k l p t c x y a b d r).
Proof.
  destruct fs as [|u [|v tail]]; inversion restores; subst.
  destruct j as [|[h|h|]|h]; try lia; reflexivity.
Qed.
Lemma low7 i k l p t c x y a b d r : 0<l ->
  raw_step fs (V i 0 k l p t c x y a b d r) = Some (V i 0 (k+1) (l-1) p t c x y a b d r).
Proof.
  destruct fs as [|u [|v tail]]; inversion restores; subst.
  destruct l as [|[h|h|]|h]; try lia; reflexivity.
Qed.
Lemma normalize v : controlled w v -> legal w (norm v) /\ elapsed (raw_step fs) (Z.to_nat (delay v)) v (packed w (norm v)).
Proof.
  destruct v as [i j k l p t c x y a b d r]. cbv [controlled norm packed legal delay].
  intros H. split; [lia|]. remember (Z.to_nat (j+l)) as fuel.
  revert i j k l H Heqfuel. induction fuel as [|fuel IH]; intros i j k l H E.
  - replace j with 0 by lia. replace l with 0 by lia.
    replace (i+0) with i by lia. replace (w-i) with k by lia. constructor.
  - destruct (Z_lt_ge_dec 0 j).
    + eapply next; [apply restore_two; lia|].
      replace (i+j) with (i+1+(j-1)) by lia. apply IH; lia.
    + assert (j=0) by lia. subst j. eapply next; [apply low7; lia|]. apply IH; lia.
Qed.
Lemma paid_raw s h k : paid step price s h k -> legal w s ->
  0<=k /\ legal w h /\ elapsed (raw_step fs) (Z.to_nat k) (packed w s) (packed w h).
Proof.
  induction 1 as [s|s t u c k E C _ IH]; intro L.
  - split; [lia|]. split; [assumption|constructor].
  - pose proof (coherent s L) as A. unfold agrees in A.
    destruct (raw_step fs (packed w s)) as [v|] eqn:J; [|congruence].
    destruct A as [T [B P]]. rewrite E in T. injection T as T. subst t.
    destruct (normalize v B) as [G R]. destruct (IH G) as [K [U H]].
    assert (D : 0<=delay v) by (destruct v; cbv [delay controlled] in *; lia).
    split; [lia|]. split; [exact U|].
    replace (Z.to_nat (c+k)) with (S (Z.to_nat (delay v)+Z.to_nat k)) by lia.
    eapply next; [exact J|]. eapply append_time; eassumption.
Qed.
Lemma raw_integer v k : stops (raw_step fs) k v -> valid v ->
  stops (guest (map literal fs)) k (value v).
Proof.
  induction 1 as [s H|k s t H _ IH]; intro V0; pose proof (integer_step s fs V0) as E;
    unfold raw_step in H; rewrite H in E.
  - constructor. exact E.
  - eapply later; [exact E|]. apply IH. exact (preserves _ _ _ V0 H).
Qed.
Theorem timed_bridge s h k : legal w s -> valid (packed w s) ->
  paid step price s h k -> step h=None ->
  stops (guest (map literal fs)) (Z.to_nat k) (value (packed w s)).
Proof.
  intros L V0 P N. destruct (paid_raw _ _ _ P L) as [_ [G T]].
  apply raw_integer; [|exact V0]. eapply stop_time; [exact T|].
  pose proof (coherent h G) as A. unfold agrees in A.
  destruct (raw_step fs (packed w h)); [destruct A;congruence|reflexivity].
Qed.
Theorem integer_bridge s : legal w s -> valid (packed w s) ->
  (halts (guest (map literal fs)) (value (packed w s)) <-> halts step s).
Proof.
  intros L V0. transitivity (halts (raw_step fs) (packed w s)).
  - apply (simulation (raw_step fs) (guest (map literal fs)) valid value); [|exact V0].
    intros a A. pose proof (integer_step a fs A) as E. unfold raw_step.
    destruct (select a fs) as [v|] eqn:K; cbn [option_map] in E.
    + split; [exact (preserves _ _ _ A K)|]. exists (value v). split; [exact E|constructor].
    + exists (value a). split; [constructor|exact E].
  - apply (simulation step (raw_step fs) (legal w) (packed w)); [|exact L].
    intros a A. pose proof (coherent _ A) as K. unfold agrees in K.
    destruct (raw_step fs (packed w a)) as [v|] eqn:E.
    + destruct K as [K [H _]]. rewrite K. destruct (normalize _ H) as [Q P]. apply erase_time in P.
      split; [exact Q|]. exists v; auto.
    + rewrite K. exists (packed w a). split; [constructor|exact E].
Qed.
End Bridge.
