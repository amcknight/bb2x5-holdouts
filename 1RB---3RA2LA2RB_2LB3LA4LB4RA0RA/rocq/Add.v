(** * An addition on a tape that is a number.

    Left of the head, from the head leftwards: digits in base 3 (cells 3, 4, 0 for 0, 1, 2) and runs of
    markers (cells [2 0]), and under them the leading digits and the 1 of the left end. [v] times one more
    at the head end is [addv]: what is carried doubles at each marker and is cut in three by each digit.
    The numbers carried are far too large to write; [addm] carries their remainders by a power of 3. *)

From Stdlib Require Import NArith List Lia.
From BB25 Require Import Machine Rules.
Import ListNotations.
Local Open Scope N_scope.

Inductive dg := D0 | D1 | D2.

Definition dcell (x : dg) : sym := match x with D0 => S3 | D1 => S4 | D2 => S0 end.
Definition dval (x : dg) : N := match x with D0 => 0 | D1 => 1 | D2 => 2 end.
Definition dof (n : N) : dg := match n mod 3 with 0 => D0 | 1 => D1 | _ => D2 end.

(** ** [v] times one more on a digit *)

Lemma dof_add3 v : dof (v + 1 * 3) = dof v.
Proof. unfold dof. rewrite N.Div0.mod_add. reflexivity. Qed.

Lemma IncN_digit v : forall x c l l',
  IncN ((dval x + v) / 3) c l l' ->
  exists c', c <= c' /\ IncN v c' (dcell x :: l) (dcell (dof (dval x + v)) :: l').
Proof.
  induction v using N.peano_ind; intros x c l l' H.
  - assert (E : (dval x + 0) / 3 = 0) by (destruct x; reflexivity).
    rewrite E in H. apply IncN_inv_0 in H. destruct H; subst.
    exists 0. split; [lia|]. replace (dof (dval x + 0)) with x by (destruct x; reflexivity). constructor.
  - destruct x.
    + assert (E : dval D0 + N.succ v = dval D1 + v) by (unfold dval; lia). rewrite E in *.
      destruct (IHv D1 c l l' H) as (c' & Hc & I).
      exists (1 + c'). split; [lia|]. eapply IncN_S; [lia | apply inc_3 | exact I].
    + assert (E : dval D1 + N.succ v = dval D2 + v) by (unfold dval; lia). rewrite E in *.
      destruct (IHv D2 c l l' H) as (c' & Hc & I).
      exists (1 + c'). split; [lia|]. eapply IncN_S; [lia | apply inc_4 | exact I].
    + assert (E : dval D2 + N.succ v = v + 1 * 3) by (unfold dval; lia). rewrite E in *.
      rewrite N.div_add in H by lia. rewrite N.add_1_r in H.
      apply IncN_inv_S in H. destruct H as (a & c0 & l1 & -> & Ha & I1 & H).
      destruct (IHv D0 c0 l1 l' H) as (c' & Hc & I).
      exists (a + c'). split; [lia|]. rewrite dof_add3.
      eapply IncN_S; [exact Ha | apply inc_carry; exact I1 | exact I].
Qed.

(** ** A number as items, from the head leftwards *)

Inductive item := Dg (x : dg) | Mk (r : N).

Fixpoint cells (its : list item) (b : list sym) : list sym :=
  match its with
  | [] => b
  | Dg x :: t => dcell x :: cells t b
  | Mk r :: t => rpt r [S0; S2] (cells t b)
  end.

(** The items after [v] times one more, and what is carried out under them. *)
Fixpoint addv (v : N) (its : list item) : list item * N :=
  match its with
  | [] => ([], v)
  | Dg x :: t => let (t', q) := addv ((dval x + v) / 3) t in (Dg (dof (dval x + v)) :: t', q)
  | Mk r :: t => let (t', q) := addv (v * 2 ^ r) t in (Mk r :: t', q)
  end.

Lemma addv_sound its : forall v c b b',
  IncN (snd (addv v its)) c b b' ->
  exists c', c <= c' /\ IncN v c' (cells its b) (cells (fst (addv v its)) b').
Proof.
  induction its as [|[x|r] t IH]; intros v c b b' H; simpl in *.
  - exists c. split; [lia | exact H].
  - destruct (addv ((dval x + v) / 3) t) as [t' q] eqn:E. simpl in *.
    specialize (IH ((dval x + v) / 3) c b b'). rewrite E in IH. simpl in IH.
    destruct (IH H) as (c1 & H1 & I1).
    destruct (IncN_digit v x c1 _ _ I1) as (c2 & H2 & I2).
    exists c2. split; [lia | exact I2].
  - destruct (addv (v * 2 ^ r) t) as [t' q] eqn:E. simpl in *.
    specialize (IH (v * 2 ^ r) c b b'). rewrite E in IH. simpl in IH.
    destruct (IH H) as (c1 & H1 & I1).
    exists c1. split; [exact H1 | apply IncN_markers; exact I1].
Qed.

(** ** Under the items: any digits, the 1 of the left end, and blank cells beyond *)

Definition good (b : list sym) : Prop := exists hi, Forall digit hi /\ b = hi ++ [S1].

Lemma good_inc b : good b -> exists b', good b' /\ Inc 1 b b'.
Proof.
  intros (hi & Hd & ->). induction Hd as [|x hi Hx Hd IH].
  - exists [S4; S1]. split; [exists [S4]; split; [repeat constructor; right; left; reflexivity | reflexivity] | apply inc_end].
  - destruct Hx as [-> | [-> | ->]].
    + exists ((S4 :: hi) ++ [S1]). split; [|apply inc_3].
      exists (S4 :: hi). split; [constructor; [right; left; reflexivity | exact Hd] | reflexivity].
    + exists ((S0 :: hi) ++ [S1]). split; [|apply inc_4].
      exists (S0 :: hi). split; [constructor; [right; right; reflexivity | exact Hd] | reflexivity].
    + destruct IH as (b' & (hi' & Hd' & ->) & I).
      exists ((S3 :: hi') ++ [S1]). split; [|apply inc_carry; exact I].
      exists (S3 :: hi'). split; [constructor; [left; reflexivity | exact Hd'] | reflexivity].
Qed.

Lemma good_incN q : forall b, good b -> exists b' c, good b' /\ IncN q c b b'.
Proof.
  induction q using N.peano_ind; intros b G.
  - exists b, 0. split; [exact G | constructor].
  - destruct (good_inc b G) as (b1 & G1 & I1). destruct (IHq b1 G1) as (b' & c & G' & I).
    exists b', (1 + c). split; [exact G' | eapply IncN_S; [lia | exact I1 | exact I]].
Qed.

(** ** The whole addition: [A> (4 2)^n] with a number behind it *)

Lemma add_words n its b r : good b ->
  exists b' c, good b' /\ snd (addv (2 ^ n - 1) its) <= c /\
    reach c (gor A (cells its b) (rpt n [S4; S2] r))
            (gor A (rpt n [S0; S2] (cells (fst (addv (2 ^ n - 1) its)) b')) r).
Proof.
  intros G. destruct (good_incN (snd (addv (2 ^ n - 1) its)) b G) as (b' & c & G' & I).
  pose proof (IncN_cost _ _ _ _ I) as Hq.
  destruct (addv_sound its _ _ _ _ I) as (c' & Hc & I').
  exists b', c'. split; [exact G' | split; [lia | apply words; exact I']].
Qed.

(** ** How much is carried out, at least: a power of 2 *)

Fixpoint lbexp (e : N) (its : list item) : option N :=
  match its with
  | [] => Some e
  | Dg _ :: t => if 2 <=? e then lbexp (e - 2) t else None
  | Mk r :: t => lbexp (e + r) t
  end.

Lemma lbexp_ok its : forall e e' v, lbexp e its = Some e' -> 2 ^ e <= v -> 2 ^ e' <= snd (addv v its).
Proof.
  induction its as [|[x|r] t IH]; intros e e' v H Hv; simpl in *.
  - injection H as <-. exact Hv.
  - destruct (2 <=? e) eqn:He; [|discriminate]. apply N.leb_le in He.
    destruct (addv ((dval x + v) / 3) t) as [t' q] eqn:E. simpl.
    specialize (IH (e - 2) e' ((dval x + v) / 3) H). rewrite E in IH. apply IH.
    replace e with (2 + (e - 2)) in Hv by lia. rewrite N.pow_add_r in Hv.
    apply N.div_le_lower_bound; [lia|]. change (2 ^ 2) with 4 in Hv. lia.
  - destruct (addv (v * 2 ^ r) t) as [t' q] eqn:E. simpl.
    specialize (IH (e + r) e' (v * 2 ^ r) H). rewrite E in IH. apply IH.
    rewrite N.pow_add_r. apply N.mul_le_mono_r. exact Hv.
Qed.

(** ** The same items by remainders *)

Fixpoint powmod_pos (b : N) (e : positive) (m : N) : N :=
  match e with
  | xH => b mod m
  | xO e' => let t := powmod_pos b e' m in (t * t) mod m
  | xI e' => let t := powmod_pos b e' m in ((t * t) mod m * b) mod m
  end.

Definition powmod (b e m : N) : N :=
  match e with
  | N0 => 1 mod m
  | Npos p => powmod_pos b p m
  end.

Lemma powmod_pos_ok b m p : powmod_pos b p m = b ^ Npos p mod m.
Proof.
  induction p; simpl powmod_pos.
  - rewrite IHp. replace (N.pos p~1) with (N.pos p + N.pos p + 1) by lia.
    rewrite !N.pow_add_r, N.pow_1_r.
    rewrite <- N.Div0.mul_mod. rewrite N.Div0.mul_mod_idemp_l. reflexivity.
  - rewrite IHp. replace (N.pos p~0) with (N.pos p + N.pos p) by lia.
    rewrite N.pow_add_r. rewrite <- N.Div0.mul_mod. reflexivity.
  - rewrite N.pow_1_r. reflexivity.
Qed.

Lemma powmod_ok b e m : powmod b e m = b ^ e mod m.
Proof. destruct e; [reflexivity | apply powmod_pos_ok]. Qed.

Fixpoint addm (m c : N) (its : list item) : list item :=
  match its with
  | [] => []
  | Dg x :: t => Dg (dof (dval x + c)) :: addm (m / 3) (((dval x + c) / 3) mod (m / 3)) t
  | Mk r :: t => Mk r :: addm m ((c * powmod 2 r m) mod m) t
  end.

Fixpoint ndig (its : list item) : N :=
  match its with
  | [] => 0
  | Dg _ :: t => N.succ (ndig t)
  | Mk _ :: t => ndig t
  end.

Lemma dof_mod x v M : dof (x + v mod (3 * M)) = dof (x + v).
Proof.
  unfold dof. rewrite N.Div0.mod_mul_r.
  replace (x + (v mod 3 + 3 * ((v / 3) mod M))) with (x + v mod 3 + ((v / 3) mod M) * 3) by lia.
  rewrite N.Div0.mod_add, N.Div0.add_mod_idemp_r. reflexivity.
Qed.

Lemma div3_mod x v M : M <> 0 -> ((x + v mod (3 * M)) / 3) mod M = ((x + v) / 3) mod M.
Proof.
  intros HM. rewrite (N.div_mod' v (3 * M)) at 2.
  replace (x + (3 * M * (v / (3 * M)) + v mod (3 * M)))
    with (x + v mod (3 * M) + (M * (v / (3 * M))) * 3) by lia.
  rewrite N.div_add by lia.
  replace ((x + v mod (3 * M)) / 3 + M * (v / (3 * M)))
    with ((x + v mod (3 * M)) / 3 + (v / (3 * M)) * M) by lia.
  rewrite N.Div0.mod_add. reflexivity.
Qed.

Lemma addm_ok its : forall j v, ndig its <= j -> addm (3 ^ j) (v mod 3 ^ j) its = fst (addv v its).
Proof.
  induction its as [|[x|r] t IH]; intros j v Hj; simpl in *.
  - reflexivity.
  - destruct (addv ((dval x + v) / 3) t) as [t' q] eqn:E. simpl.
    assert (Ej : j = N.succ (N.pred j)) by lia. rewrite Ej. rewrite N.pow_succ_r'.
    assert (HM : 3 ^ N.pred j <> 0) by (apply N.pow_nonzero; lia).
    replace (3 * 3 ^ N.pred j / 3) with (3 ^ N.pred j) by (rewrite N.mul_comm, N.div_mul; lia).
    rewrite dof_mod, div3_mod by exact HM. f_equal.
    rewrite IH by lia. rewrite E. reflexivity.
  - destruct (addv (v * 2 ^ r) t) as [t' q] eqn:E. simpl. f_equal.
    rewrite powmod_ok, <- N.Div0.mul_mod. rewrite IH by exact Hj. rewrite E. reflexivity.
Qed.

(** [2^n - 1] by a modulus. *)
Lemma pow2m1_mod n m : m <> 0 -> (powmod 2 n m + (m - 1)) mod m = (2 ^ n - 1) mod m.
Proof.
  intros Hm. rewrite powmod_ok, N.Div0.add_mod_idemp_l.
  assert (2 ^ n <> 0) by (apply N.pow_nonzero; lia).
  replace (2 ^ n + (m - 1)) with (2 ^ n - 1 + 1 * m) by lia.
  rewrite N.Div0.mod_add. reflexivity.
Qed.
