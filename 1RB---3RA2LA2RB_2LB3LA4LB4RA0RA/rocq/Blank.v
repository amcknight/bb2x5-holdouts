(** * With nothing left of the kept digits, the machine never halts.

    Theorem A ([Halt.v]) asks that the cells left of the 56 kept leading digits be digits and then the 1 of
    the left end. That cannot be dropped: the visit adds [2^162377096645 - 1] to the number, the addition
    carries out of the kept digits, and on a tape that is blank there the carry goes left for ever. *)

From Stdlib Require Import NArith List Lia.
From BB25 Require Import Machine Rules Add Engine Tape Halt.
Import ListNotations.
Local Open Scope N_scope.

(** ** Running for ever *)

Definition forever (c : conf) : Prop := forall k, exists c', stepsN k c c'.

Lemma stepsN_inv_S k c c'' : stepsN (N.succ k) c c'' -> exists c', step c = Some c' /\ stepsN k c' c''.
Proof.
  intros H. inversion H; subst.
  - exfalso. eapply N.neq_succ_0; eauto.
  - match goal with E : N.succ _ = N.succ _ |- _ => apply N.succ_inj in E; subst end. eauto.
Qed.

Lemma forever_not_halts c : forever c -> ~ halts c.
Proof.
  intros F [t H]. destruct (F (N.succ t)) as [c' S]. clear F. revert c' S.
  induction H as [c Hn | t c c1 Hs H IH]; intros c' S; apply stepsN_inv_S in S; destruct S as (c2 & Hs2 & S).
  - congruence.
  - rewrite Hs in Hs2. injection Hs2 as <-. eapply IH; exact S.
Qed.

Lemma forever_step c c' : step c = Some c' -> forever c' -> forever c.
Proof.
  intros Hs F k. destruct (N.eq_dec k 0) as [->|Hk].
  - exists c. constructor.
  - destruct (F (N.pred k)) as [c'' S]. exists c''.
    rewrite <- (N.succ_pred k Hk). econstructor; eauto.
Qed.

Lemma forever_reach w c c' : reach w c c' -> forever c' -> forever c.
Proof.
  intros (k & _ & S) F. induction S as [c | k c c1 c2 Hs S IH]; [exact F|].
  eapply forever_step; [exact Hs | apply IH; exact F].
Qed.

(** One step of the machine on cells that are written out, for [forever]. *)
Ltac fst :=
  eapply forever_step;
  [ first [ eapply stepRR; reflexivity | eapply stepRL; reflexivity
          | eapply stepLL; reflexivity | eapply stepLR; reflexivity ] | ].

(** ** A carry that never comes back *)

Definition Div (l : list sym) : Prop := forall r, forever (gol B l r).

Lemma Div_nil : Div [].
Proof.
  intros r k. revert r. induction k using N.peano_ind; intros r.
  - eexists. constructor.
  - destruct (IHk (S2 :: r)) as [c' S]. exists c'. econstructor; [|exact S]. reflexivity.
Qed.

Lemma Div_carry l : Div l -> Div (S0 :: l).
Proof. intros H r. fst. apply H. Qed.

Lemma Div_marker l : Div l -> Div (S0 :: S2 :: l).
Proof. intros H r. fst. fst. apply H. Qed.

Lemma Div_marker' a l l1 : Inc a l l1 -> Div l1 -> Div (S0 :: S2 :: l).
Proof.
  intros I H r. fst. fst. eapply forever_reach; [apply I|]. fst. fst. fst. apply H.
Qed.

(** [DivN v l]: one of the next [v] times one more on [l] never comes back. *)
Inductive DivN : N -> list sym -> Prop :=
  | DivN_now v l : Div l -> DivN (N.succ v) l
  | DivN_later v a l l1 : Inc a l l1 -> DivN v l1 -> DivN (N.succ v) l.

Lemma DivN_inv_0 l : ~ DivN 0 l.
Proof. intros H. inversion H; eapply N.neq_succ_0; eauto. Qed.

Lemma DivN_inv_S v l : DivN (N.succ v) l -> Div l \/ exists a l1, Inc a l l1 /\ DivN v l1.
Proof.
  intros H. inversion H; subst;
    match goal with E : N.succ _ = N.succ _ |- _ => apply N.succ_inj in E; subst end; eauto.
Qed.

Lemma DivN_marker v : forall l, DivN (2 * v) l -> DivN v (S0 :: S2 :: l).
Proof.
  induction v using N.peano_ind; intros l H.
  - exfalso. eapply DivN_inv_0; exact H.
  - replace (2 * N.succ v) with (N.succ (N.succ (2 * v))) in H by lia.
    apply DivN_inv_S in H. destruct H as [H | (a & l1 & I1 & H)].
    { apply DivN_now, Div_marker, H. }
    apply DivN_inv_S in H. destruct H as [H | (b & l2 & I2 & H)].
    { apply DivN_now. eapply Div_marker'; eauto. }
    eapply DivN_later; [eapply inc_marker; eassumption | apply IHv; exact H].
Qed.

Lemma DivN_markers r : forall v l, DivN (v * 2 ^ r) l -> DivN v (rpt r [S0; S2] l).
Proof.
  induction r using N.peano_ind; intros v l H.
  - rewrite N.pow_0_r, N.mul_1_r in H. exact H.
  - rewrite rpt_succ. simpl. apply DivN_marker. apply IHr.
    rewrite N.pow_succ_r' in H. replace (2 * v * 2 ^ r) with (v * (2 * 2 ^ r)) by lia. exact H.
Qed.

Lemma DivN_digit v : forall x l, DivN ((dval x + v) / 3) l -> DivN v (dcell x :: l).
Proof.
  induction v using N.peano_ind; intros x l H.
  - assert (E : (dval x + 0) / 3 = 0) by (destruct x; reflexivity).
    rewrite E in H. exfalso. eapply DivN_inv_0; exact H.
  - destruct x.
    + assert (E : dval D0 + N.succ v = dval D1 + v) by (unfold dval; lia). rewrite E in *.
      eapply DivN_later; [apply inc_3 | apply (IHv D1); exact H].
    + assert (E : dval D1 + N.succ v = dval D2 + v) by (unfold dval; lia). rewrite E in *.
      eapply DivN_later; [apply inc_4 | apply (IHv D2); exact H].
    + assert (E : dval D2 + N.succ v = v + 1 * 3) by (unfold dval; lia). rewrite E in *.
      rewrite N.div_add in H by lia. rewrite N.add_1_r in H.
      apply DivN_inv_S in H. destruct H as [H | (a & l1 & I1 & H)].
      { apply DivN_now, Div_carry, H. }
      eapply DivN_later; [apply inc_carry; exact I1 | apply (IHv D0); exact H].
Qed.

Lemma DivN_items its : forall v b, DivN (snd (addv v its)) b -> DivN v (cells its b).
Proof.
  induction its as [|[x|r] t IH]; intros v b H; simpl in *.
  - exact H.
  - destruct (addv ((dval x + v) / 3) t) as [t' q] eqn:E. simpl in *.
    apply DivN_digit, IH. rewrite E. exact H.
  - destruct (addv (v * 2 ^ r) t) as [t' q] eqn:E. simpl in *.
    apply DivN_markers, IH. rewrite E. exact H.
Qed.

(** Words with such a number behind them: the machine never gets through them. *)
Lemma words_forever n : forall l r, DivN (2 ^ n - 1) l -> forever (gor A l (rpt n [S4; S2] r)).
Proof.
  induction n using N.peano_ind; intros l r H.
  - exfalso. eapply DivN_inv_0. exact H.
  - assert (E : 2 ^ N.succ n - 1 = N.succ (2 * (2 ^ n - 1))).
    { rewrite N.pow_succ_r'. assert (2 ^ n <> 0) by (apply N.pow_nonzero; lia). lia. }
    rewrite E in H. rewrite rpt_succ. simpl. fst. fst. fst.
    apply DivN_inv_S in H. destruct H as [H | (a & l1 & I1 & H)]; [apply H|].
    eapply forever_reach; [apply I1|]. fst. fst. apply IHn, DivN_marker, H.
Qed.

(** ** The engine, on the words of the great addition, over blank cells *)

Definition at_add (s : ms) : bool :=
  match mq s, md s, mr s with
  | A, R, (w, n) :: _ =>
      if word_dec w [S4; S2] then
        match items_of (ml s) with
        | Some its => match lbexp (n - 1) its with Some _ => negb (n =? 0) | None => false end
        | None => false
        end
      else false
  | _, _, _ => false
  end.

Lemma at_add_forever s : at_add s = true -> forever (denote [] s).
Proof.
  unfold at_add, denote. destruct s as [q d lb rb log]; simpl. destruct q, d; try discriminate.
  destruct rb as [|[w n] t]; [discriminate|].
  destruct (word_dec w [S4; S2]) as [->|]; [|discriminate].
  destruct (items_of lb) as [its|] eqn:Ei; [|discriminate].
  destruct (lbexp (n - 1) its) as [e|] eqn:El; [|discriminate].
  destruct (n =? 0) eqn:En; [discriminate|]. apply N.eqb_neq in En. intros _.
  cbn [flat]. rewrite (items_of_ok _ _ Ei). apply words_forever, DivN_items.
  assert (Hq : 2 ^ e <= snd (addv (2 ^ n - 1) its)).
  { eapply lbexp_ok; [exact El|]. replace n with (N.succ (n - 1)) at 2 by lia. rewrite N.pow_succ_r'.
    assert (2 ^ (n - 1) <> 0) by (apply N.pow_nonzero; lia). lia. }
  assert (2 ^ e <> 0) by (apply N.pow_nonzero; lia).
  rewrite <- (N.succ_pred (snd (addv (2 ^ n - 1) its))) by lia. apply DivN_now, Div_nil.
Qed.

(** The start of the visit with nothing but blank cells left of the kept leading digits. After
    [moves_to_add] moves without an addition the engine stands before the words of the great one. *)
Definition blank_start : conf := mk A (flat tape_runs []) S0 [].

Definition moves_to_add : nat := 22.

Lemma engine_at_add : at_add (prun moves_to_add start_ms) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem blank_left_never_halts : ~ halts blank_start.
Proof.
  apply forever_not_halts.
  change blank_start with (denote [] start_ms).
  eapply forever_reach; [apply (prun_plain moves_to_add) | apply at_add_forever, engine_at_add].
Qed.

Print Assumptions blank_left_never_halts.
