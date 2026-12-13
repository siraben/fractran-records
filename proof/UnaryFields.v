From Fractran Require Export UnaryPaths.

Definition denom u c n z := St 11 0 (2*u+1) c 0 n 2 0 z 0.
Definition numer u c n d y r := St 12 0 (2*u+1) c 0 y (2*n+1) 0 (2*(d-1-r)+1) r.

Lemma parseD k s : 0<=s -> 0<=k -> forall c n z, 0<z+2*k ->
  U (denom (marks k s) c n z)
    (St 0 (2*s) 1 (c+marks k s-s) 0 n 1 1 (z+2*k-1) 0).
Proof.
  intros S K. pattern k. apply natlike_ind; [intros|intros i L IH c n z D|exact K].
  - rewrite marks_zero. unfold denom. stepU. useU (splitD s 0 3 c n z). stepU. matchU.
  - rewrite marks_more by lia. pose proof (marks_gt i s S L). set (u:=marks i s) in *.
    unfold denom. stepU. useU (splitD u 0 1 c n z). stepU. stepU.
    useU (loadD (2*u-1) 2 (c+u) n (z+2)). unfold denom in IH.
    useU (IH (c+u) n (z+2)). matchU.
Qed.

Lemma seedU n p c a d : 0<=n ->
  U (St 0 p 1 c 0 n a 0 d 0) (St 10 p 1 c 0 0 (a+2*n) 0 d 0).
Proof.
  intros H. revert a. pattern n; apply natlike_ind; [intros|intros k L IH a|exact H].
  - do 5 stepU. matchU.
  - stepU. useU (IH (a+2)). matchU.
Qed.
Lemma switch_field s c n d : 0<=s -> 0<n ->
  U (St 0 (2*s) 1 c 0 n 1 1 (2*d-1) 0) (numer s c n d 0 0).
Proof.
  intros. unfold numer. stepU. useU (seedU n (2*s) c 1 (2*d-1)).
  useU (loadN (2*s) 1 c 0 (1+2*n) (2*d-1) 0). matchU.
Qed.

(* In contrast to positional encoding, each mark contributes the same n.
   The separator therefore leaves n in B, regardless of the field length. *)
Lemma parseN k s n d : 0<=s -> 0<n -> 0<=k -> forall c y r,
  1<=c -> 0<=r<d -> exists q v,
  0<=v<d /\ d*q+v=d*y+r+n*k /\
  U (numer (marks k s) c n d y r)
    (St 1 (2*s) 1 (c+marks k s-s) 0 q 2 n (2*(d-1-v)) v).
Proof.
  intros S N K. pattern k. apply natlike_ind;
    [intros c y r C R|intros i L IH c y r C R|exact K].
  - exists y,r. split; [lia|]. split; [lia|]. rewrite marks_zero. unfold numer.
    useU (weightU n (2*(2*s+1)+1) c y 0 (2*(d-1-r)+1) r).
    useU (splitN s 0 3 c y n (2*(d-1-r)+1) r). stepU. matchU.
  - rewrite marks_more by lia. pose proof (marks_gt i s S L). set (u:=marks i s) in *.
    destruct (units n (2*u-1) (c+u) y 1 d r ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) R)
      as (y'&r'&R'&E'&M).
    destruct (IH (c+u) y' r' ltac:(lia) R') as (q&v&V&E&J).
    exists q,v. split; [lia|]. split; [nia|]. unfold numer in *.
    useU (weightU n (4*u+1) c y 0 (2*(d-1-r)+1) r).
    useU (splitN u 0 1 c y n (2*(d-1-r)+1) r). stepU. useU M.
    useU (loadN (2*u-1) 2 (c+u) y' (1+2*n) (2*(d-1-r')+1) r'). useU J. matchU.
Qed.
