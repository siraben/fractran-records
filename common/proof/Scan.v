From Fractran Require Export Loops.

Section Scan.
Variable step : state -> option state.
Variable checkpoint : Z -> Z -> Z -> Z -> state.
Definition full d f := fun n => checkpoint d f 0 n.
Definition trial := forall d k s f n,
  let u := marks k s in 0<d -> 0<k -> 0<=s -> u<=f -> 0<n ->
  exists q r, 0<=r<d /\ d*q+r=n*k /\
    (r=0 -> advances step (checkpoint d u (f-u) n) (full d f q)) /\
    (r<>0 -> runs step (checkpoint d u (f-u) n) (checkpoint d s (f-s) n)).
Hypothesis empty : forall d c n, 0<n -> finishes step (checkpoint d 0 c n).
Hypothesis attempt : trial.

Lemma scaled_division n a b d q r : 0<b -> 0<d -> (b | d) ->
  0<=r<d -> d*q+r=n*(a*(d/b)) ->
  n*a/b=q /\ (n*a mod b=0 <-> r=0).
Proof.
  intros B D Div R E.
  assert (M : d=b*(d/b)) by (apply Z.div_exact; [lia|apply Z.mod_divide;lia || assumption]).
  assert (K : 0<d/b) by nia.
  assert (Q : n*a*(d/b)/(b*(d/b))=q).
  { symmetry. eapply Z.div_unique with (r:=r); [left;lia|rewrite <- M; nia]. }
  assert (V : n*a*(d/b) mod (b*(d/b))=r).
  { symmetry. eapply Z.mod_unique with (q:=q); [left;lia|rewrite <- M; nia]. }
  rewrite Z.div_mul_cancel_r in Q by lia. rewrite Z.mul_mod_distr_r in V by lia.
  split; [exact Q|nia].
Qed.

Theorem scan g d f n : 0<n -> 0<d -> (divisor g | d) -> tape d g<=f ->
  matches step (fun v=>0<v) (full d f) (checkpoint d (tape d g) (f-tape d g) n) (guest g n).
Proof.
  intros N D. induction g as [|[a b] g IH]; intros Div F.
  - apply empty; assumption.
  - cbn [divisor] in Div. cbn [tape] in F |- *.
    assert (B : (Z.pos b | d)) by (eapply Z.divide_trans; [apply Z.divide_lcm_l|exact Div]).
    pose proof (Z.divide_pos_le _ _ D B) as L.
    pose proof (Z.div_str_pos d (Z.pos b) ltac:(lia)) as K.
    pose proof (tape_pos d g D) as S.
    destruct (attempt d (Z.pos a*(d/Z.pos b)) (tape d g) f n D ltac:(nia) S F N)
      as (q&r&R&E&yes&no).
    destruct (scaled_division n (Z.pos a) (Z.pos b) d q r ltac:(lia) D B R E) as [Q M].
    cbn [guest]. rewrite Q. destruct (n*Z.pos a mod Z.pos b =? 0) eqn:T.
    + apply Z.eqb_eq in T. apply M in T. split; [nia|now apply yes].
    + apply Z.eqb_neq in T. eapply prepend_runs; [apply no;tauto|].
      apply IH; [eapply Z.divide_trans; [apply Z.divide_lcm_r|exact Div]|].
      pose proof (marks_gt (Z.pos a*(d/Z.pos b)) _ S ltac:(nia)). lia.
Qed.
Theorem scan_correct g n : 0<n ->
  (halts step (full (divisor g) (tape (divisor g) g) n) <-> halts (guest g) n).
Proof.
  intros N. apply (simulation (guest g) step (fun v=>0<v) (full (divisor g) (tape (divisor g) g))); [|exact N].
  intros a A. pose proof (scan g _ _ a A (divisor_pos g) (Z.divide_refl _) (Z.le_refl _)) as K.
  rewrite Z.sub_diag in K. exact K.
Qed.
End Scan.
