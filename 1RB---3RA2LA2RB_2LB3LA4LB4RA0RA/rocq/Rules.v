(** * The machine's rules over long runs, and what an addition is.

    [reach w c c']: from [c] the machine comes to [c'], in at least [w] steps. The rules below are the ones
    experiments/bb2x5/adder_runs.py takes on trust, each proved here from the table by induction on the
    length of the run. *)

From Stdlib Require Import NArith List Lia.
From BB25 Require Import Machine.
Import ListNotations.
Local Open Scope N_scope.

(** ** Steps, counted *)

Inductive stepsN : N -> conf -> conf -> Prop :=
  | stepsN_refl c : stepsN 0 c c
  | stepsN_step k c c' c'' : step c = Some c' -> stepsN k c' c'' -> stepsN (N.succ k) c c''.

Definition reach (w : N) (c c' : conf) : Prop := exists k, w <= k /\ stepsN k c c'.

Lemma stepsN_trans a b c c' c'' : stepsN a c c' -> stepsN b c' c'' -> stepsN (a + b) c c''.
Proof.
  induction 1; intros H2.
  - exact H2.
  - rewrite N.add_succ_l. econstructor; eauto.
Qed.

Lemma reach_refl c : reach 0 c c.
Proof. exists 0. split; [lia | constructor]. Qed.

Lemma reach_weak a b c c' : reach a c c' -> b <= a -> reach b c c'.
Proof. intros (k & Hk & H) Hb. exists k. split; [lia | exact H]. Qed.

Lemma reach_trans a b c c' c'' : reach a c c' -> reach b c' c'' -> reach (a + b) c c''.
Proof.
  intros (k1 & H1 & S1) (k2 & H2 & S2'). exists (k1 + k2). split; [lia|].
  eapply stepsN_trans; eauto.
Qed.

Lemma reach_step w c c' c'' : step c = Some c' -> reach w c' c'' -> reach (N.succ w) c c''.
Proof. intros H (k & Hk & S). exists (N.succ k). split; [lia | econstructor; eauto]. Qed.

Lemma reach_step0 w c c' c'' : step c = Some c' -> reach w c' c'' -> reach w c c''.
Proof. intros H H'. eapply reach_weak; [eapply reach_step; eauto | lia]. Qed.

Lemma reach_step1 c c' c'' : step c = Some c' -> reach 0 c' c'' -> reach 1 c c''.
Proof. intros H H'. exact (reach_step 0 _ _ _ H H'). Qed.

Lemma reach_l w c c' c'' : reach 0 c c' -> reach w c' c'' -> reach w c c''.
Proof. intros H H'. exact (reach_trans _ _ _ _ _ H H'). Qed.

Lemma reach_r w c c' c'' : reach w c c' -> reach 0 c' c'' -> reach w c c''.
Proof. intros H H'. eapply reach_weak; [exact (reach_trans _ _ _ _ _ H H') | lia]. Qed.

Lemma stepsN_halts k c c' : stepsN k c c' -> step c' = None -> halts_in k c.
Proof. induction 1; intros Hn; [constructor; exact Hn | econstructor; eauto]. Qed.

Lemma reach_halts w c c' : reach w c c' -> step c' = None -> exists t, halts_in t c /\ w <= t.
Proof. intros (k & Hk & S) Hn. exists k. split; [eapply stepsN_halts; eauto | exact Hk]. Qed.

(** ** The head between two stacks

    [gor q l r]: state [q] about to read the first cell of [r], with [l] behind it.
    [gol q l r]: state [q] about to read the first cell of [l], with [r] behind it. *)

Definition gor (q : st) (l r : list sym) : conf := mk q l (hd S0 r) (tl r).
Definition gol (q : st) (l r : list sym) : conf := mk q (tl l) (hd S0 l) r.

Lemma stepRR q c w q' l r :
  table q c = Some (w, R, q') -> step (gor q l (c :: r)) = Some (gor q' (w :: l) r).
Proof. intros H. unfold gor, step; simpl. rewrite H. reflexivity. Qed.

Lemma stepRL q c w q' l r :
  table q c = Some (w, L, q') -> step (gor q l (c :: r)) = Some (gol q' l (w :: r)).
Proof. intros H. unfold gor, gol, step; simpl. rewrite H. reflexivity. Qed.

Lemma stepLL q c w q' l r :
  table q c = Some (w, L, q') -> step (gol q (c :: l) r) = Some (gol q' l (w :: r)).
Proof. intros H. unfold gol, step; simpl. rewrite H. reflexivity. Qed.

Lemma stepLR q c w q' l r :
  table q c = Some (w, R, q') -> step (gol q (c :: l) r) = Some (gor q' (w :: l) r).
Proof. intros H. unfold gor, gol, step; simpl. rewrite H. reflexivity. Qed.

(** One step of the machine on cells that are written out. *)
Ltac st :=
  eapply reach_step0;
  [ first [ eapply stepRR; reflexivity | eapply stepRL; reflexivity
          | eapply stepLL; reflexivity | eapply stepLR; reflexivity ] | ].

(** ** Runs *)

Lemma rpt_0 w t : rpt 0 w t = t.
Proof. reflexivity. Qed.

Lemma rpt_succ n w t : rpt (N.succ n) w t = w ++ rpt n w t.
Proof. unfold rpt. apply N.iter_succ. Qed.

Lemma rpt_succ_r n w t : rpt (N.succ n) w t = rpt n w (w ++ t).
Proof. unfold rpt. rewrite N.iter_succ, N.iter_swap. reflexivity. Qed.

Lemma rpt_add n m w t : rpt (n + m) w t = rpt n w (rpt m w t).
Proof. unfold rpt. apply N.iter_add. Qed.

Lemma rpt_1 c t : rpt 1 [c] t = c :: t.
Proof. reflexivity. Qed.

(** A rule that takes one copy of [w] to one copy of [w'] takes a run to a run. *)
Lemma chainR q w w' :
  (forall l r, reach 0 (gor q l (w ++ r)) (gor q (w' ++ l) r)) ->
  forall n l r, reach 0 (gor q l (rpt n w r)) (gor q (rpt n w' l) r).
Proof.
  intros H n. induction n using N.peano_ind; intros l r.
  - apply reach_refl.
  - rewrite rpt_succ. eapply reach_l; [apply H|]. rewrite rpt_succ_r. apply IHn.
Qed.

Lemma chainL q w w' :
  (forall l r, reach 0 (gol q (w ++ l) r) (gol q l (w' ++ r))) ->
  forall n l r, reach 0 (gol q (rpt n w l) r) (gol q l (rpt n w' r)).
Proof.
  intros H n. induction n using N.peano_ind; intros l r.
  - apply reach_refl.
  - rewrite rpt_succ. eapply reach_l; [apply H|]. rewrite rpt_succ_r. apply IHn.
Qed.

(** [A> 2^n  =>  3^n A>]: zeros behind the head become digits 0. *)
Lemma A_right_2 n l r : reach 0 (gor A l (rpt n [S2] r)) (gor A (rpt n [S3] l) r).
Proof. apply chainR. intros; simpl. st. apply reach_refl. Qed.

(** [(2 0)^n <B  =>  <B (4 2)^n]: markers become words. *)
Lemma B_left_markers n l r : reach 0 (gol B (rpt n [S0; S2] l) r) (gol B l (rpt n [S4; S2] r)).
Proof. apply chainL. intros; simpl. st. st. apply reach_refl. Qed.

(** [0^n <B  =>  <B 2^n]: digits 2 carry. *)
Lemma B_left_0 n l r : reach 0 (gol B (rpt n [S0] l) r) (gol B l (rpt n [S2] r)).
Proof. apply chainL. intros; simpl. st. apply reach_refl. Qed.

(** [3^n <A  =>  <A 2^n]: A going left takes digits 0 behind it. *)
Lemma A_left_3 n l r : reach 0 (gol A (rpt n [S3] l) r) (gol A l (rpt n [S2] r)).
Proof. apply chainL. intros; simpl. st. apply reach_refl. Qed.

(** [(2 0)^(n+1) <A 2  =>  <A 2 2 (4 2)^n 4]: A going left through markers, with a 2 behind it. *)
Lemma A_left_marker l r : reach 0 (gol A (S0 :: S2 :: l) (S2 :: r)) (gol A l (S2 :: S2 :: S4 :: r)).
Proof. st. st. st. st. st. st. apply reach_refl. Qed.

Lemma A_left_markers n l r :
  reach 0 (gol A (rpt (N.succ n) [S0; S2] l) (S2 :: r)) (gol A l (S2 :: S2 :: rpt n [S4; S2] (S4 :: r))).
Proof.
  revert r. induction n using N.peano_ind; intros r.
  - rewrite rpt_succ, !rpt_0. apply A_left_marker.
  - rewrite rpt_succ. eapply reach_l; [apply A_left_marker|].
    eapply reach_l; [apply IHn|]. rewrite rpt_succ_r. apply reach_refl.
Qed.

(** ** One more

    [Inc k l l']: B coming from the right onto [l] goes back right as A and leaves [l'], whatever is behind
    it, in at least [k] steps. On a tape that is a number, this is the number and one more. *)

Definition Inc (k : N) (l l' : list sym) : Prop := forall r, reach k (gol B l r) (gor A l' r).

Lemma inc_3 l : Inc 1 (S3 :: l) (S4 :: l).
Proof. intros r. eapply reach_step1; [eapply stepLR; reflexivity | apply reach_refl]. Qed.

Lemma inc_4 l : Inc 1 (S4 :: l) (S0 :: l).
Proof. intros r. eapply reach_step1; [eapply stepLR; reflexivity | apply reach_refl]. Qed.

(** A digit 2 becomes a 0 and the carry goes on. *)
Lemma inc_carry k l l' : Inc k l l' -> Inc k (S0 :: l) (S3 :: l').
Proof.
  intros H r. st. eapply reach_r; [apply H|]. st. apply reach_refl.
Qed.

(** Through a marker the carry is doubled. *)
Lemma inc_marker a b l l1 l2 : Inc a l l1 -> Inc b l1 l2 -> Inc (a + b) (S0 :: S2 :: l) (S0 :: S2 :: l2).
Proof.
  intros H1 H2 r. st. st.
  eapply reach_trans; [apply H1|]. st. st. st.
  eapply reach_r; [apply H2|]. st. st. apply reach_refl.
Qed.

(** At the 1 of the left end the number gets a new digit. *)
Lemma inc_end : Inc 1 [S1] [S4; S1].
Proof.
  intros r. eapply reach_step1; [eapply stepLL; reflexivity|].
  change (gol A [] (S3 :: r)) with (gol A [S0] (S3 :: r)). st. st. apply reach_refl.
Qed.

(** [IncN v c l l']: [v] times one more takes [l] to [l'], in at least [c] steps. *)
Inductive IncN : N -> N -> list sym -> list sym -> Prop :=
  | IncN_0 l : IncN 0 0 l l
  | IncN_S v a c l l1 l2 : 1 <= a -> Inc a l l1 -> IncN v c l1 l2 -> IncN (N.succ v) (a + c) l l2.

Lemma IncN_inv_0 c l l' : IncN 0 c l l' -> c = 0 /\ l = l'.
Proof.
  intros H. inversion H; subst.
  - split; reflexivity.
  - exfalso. eapply N.neq_succ_0; eassumption.
Qed.

Lemma IncN_inv_S v c l l2 :
  IncN (N.succ v) c l l2 -> exists a c' l1, c = a + c' /\ 1 <= a /\ Inc a l l1 /\ IncN v c' l1 l2.
Proof.
  intros H. inversion H; subst.
  - exfalso. eapply N.neq_succ_0; eauto.
  - match goal with E : N.succ _ = N.succ _ |- _ => apply N.succ_inj in E; subst end.
    eauto 8.
Qed.

Lemma IncN_cost v c l l' : IncN v c l l' -> v <= c.
Proof. induction 1; lia. Qed.

(** One marker: twice as many below it. *)
Lemma IncN_marker v : forall c l l', IncN (2 * v) c l l' -> IncN v c (S0 :: S2 :: l) (S0 :: S2 :: l').
Proof.
  induction v using N.peano_ind; intros c l l' H.
  - apply IncN_inv_0 in H. destruct H; subst. constructor.
  - replace (2 * N.succ v) with (N.succ (N.succ (2 * v))) in H by lia.
    apply IncN_inv_S in H. destruct H as (a & c1 & l1 & -> & Ha & I1 & H).
    apply IncN_inv_S in H. destruct H as (b & c2 & l2 & -> & Hb & I2 & H).
    rewrite N.add_assoc.
    eapply IncN_S; [lia | eapply inc_marker; eassumption | apply IHv; exact H].
Qed.

(** A run of [r] markers: [2^r] times as many below it. *)
Lemma IncN_markers r : forall v c l l',
  IncN (v * 2 ^ r) c l l' -> IncN v c (rpt r [S0; S2] l) (rpt r [S0; S2] l').
Proof.
  induction r using N.peano_ind; intros v c l l' H.
  - rewrite N.pow_0_r, N.mul_1_r in H. exact H.
  - rewrite !rpt_succ. simpl. apply IncN_marker. apply IHr.
    rewrite N.pow_succ_r' in H. replace (2 * v * 2 ^ r) with (v * (2 * 2 ^ r)) by lia. exact H.
Qed.

(** ** Words: [A> (4 2)^n  =>  (2 0)^n A>], and the number behind is [2^n - 1] more. *)
Lemma words n : forall c l l' r,
  IncN (2 ^ n - 1) c l l' -> reach c (gor A l (rpt n [S4; S2] r)) (gor A (rpt n [S0; S2] l') r).
Proof.
  induction n using N.peano_ind; intros c l l' r H.
  - change (2 ^ 0 - 1) with 0 in H. apply IncN_inv_0 in H. destruct H; subst. apply reach_refl.
  - assert (E : 2 ^ N.succ n - 1 = N.succ (2 * (2 ^ n - 1))).
    { rewrite N.pow_succ_r'. assert (2 ^ n <> 0) by (apply N.pow_nonzero; lia). lia. }
    rewrite E in H. apply IncN_inv_S in H. destruct H as (a & c1 & l1 & -> & Ha & I1 & H).
    apply IncN_marker in H.
    rewrite rpt_succ. simpl. st. st. st.
    eapply reach_trans; [apply I1|]. st. st.
    rewrite rpt_succ_r. apply IHn. exact H.
Qed.
