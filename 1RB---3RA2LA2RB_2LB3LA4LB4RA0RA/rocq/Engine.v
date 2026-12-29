(** * The tape as two stacks of runs, and a move of whole runs at once.

    This is experiments/bb2x5/adder_runs.py again, written so that it can be proved: [mstep] is a function
    that Rocq computes, and [mstep_sound] says that whatever it answers, the machine of [Machine.v] does. *)

From Stdlib Require Import NArith List Lia Bool.
From BB25 Require Import Machine Rules Add.
Import ListNotations.
Local Open Scope N_scope.

Definition blk := (list sym * N)%type.

Definition sym_dec (a b : sym) : {a = b} + {a <> b}.
Proof. decide equality. Defined.

Definition word_dec : forall a b : list sym, {a = b} + {a <> b} := list_eq_dec sym_dec.

(** ** Runs on and off a stack *)

Definition pushblk (b : blk) (s : list blk) : list blk :=
  match snd b with
  | 0 => s
  | _ => match s with
         | (w, m) :: t => if word_dec (fst b) w then (w, snd b + m) :: t else b :: s
         | [] => [b]
         end
  end.

Lemma pushblk_ok w n s t : flat (pushblk (w, n) s) t = rpt n w (flat s t).
Proof.
  unfold pushblk. cbn [fst snd]. destruct n as [|p]; [reflexivity|].
  destruct s as [|[w' m] s']; [reflexivity|].
  destruct (word_dec w w') as [->|]; [|reflexivity]. cbn [flat]. apply rpt_add.
Qed.

Definition pushR (x : sym) (s : list blk) : list blk := pushblk ([x], 1) s.

Lemma pushR_ok x s t : flat (pushR x s) t = x :: flat s t.
Proof. unfold pushR. rewrite pushblk_ok. reflexivity. Qed.

(** On the left a 0 put on a single 2 makes a marker; a 2 is kept by itself. *)
Definition pushL (x : sym) (s : list blk) : list blk :=
  match x with
  | S0 =>
      match s with
      | (w, n) :: t =>
          if word_dec w [S2] then if n =? 1 then pushblk ([S0; S2], 1) t else pushblk ([S0], 1) s
          else pushblk ([S0], 1) s
      | [] => pushblk ([S0], 1) s
      end
  | S2 => ([S2], 1) :: s
  | _ => pushblk ([x], 1) s
  end.

Lemma pushL_ok x s t : flat (pushL x s) t = x :: flat s t.
Proof.
  unfold pushL. destruct x; try (rewrite pushblk_ok; reflexivity); try reflexivity.
  destruct s as [|[w n] s']; [reflexivity|].
  destruct (word_dec w [S2]) as [->|]; [|rewrite pushblk_ok; reflexivity].
  destruct (n =? 1) eqn:E; [|rewrite pushblk_ok; reflexivity].
  apply N.eqb_eq in E. subst. rewrite pushblk_ok. reflexivity.
Qed.

Definition singles (w : list sym) : list blk := map (fun c => ([c], 1)) w.

Lemma flat_singles w s t : flat (singles w ++ s) t = w ++ flat s t.
Proof. induction w; simpl; [reflexivity | rewrite IHw; reflexivity]. Qed.

(** The first cell of a stack, and the stack without it. *)
Definition pop (s : list blk) : option (sym * list blk) :=
  match s with
  | (x :: w, Npos p) :: t =>
      Some (x, singles w ++ (if (p =? 1)%positive then t else (x :: w, Pos.pred_N p) :: t))
  | _ => None
  end.

Lemma pop_ok s x s' : pop s = Some (x, s') -> forall t, flat s t = x :: flat s' t.
Proof.
  destruct s as [|[[|y w] [|p]] s0]; cbn [pop]; try discriminate.
  intros H t. injection H as <- <-. cbn [flat]. rewrite flat_singles.
  rewrite <- (N.succ_pos_pred p) at 1. rewrite rpt_succ, <- app_comm_cons. f_equal. f_equal.
  destruct p; reflexivity.
Qed.

(** On the right the stack ends in blank cells. *)
Definition popR (s : list blk) : option (sym * list blk) :=
  match s with
  | [] => Some (S0, [])
  | _ => pop s
  end.

Lemma popR_ok s x s' : popR s = Some (x, s') ->
  forall q l, gor q l (flat s []) = gor q l (x :: flat s' []).
Proof.
  destruct s as [|b s0].
  - intros H. injection H as <- <-. reflexivity.
  - intros H q l. rewrite (pop_ok _ _ _ H). reflexivity.
Qed.

(** ** Stacks that are numbers *)

Definition blk_of (i : item) : blk :=
  match i with
  | Dg x => ([dcell x], 1)
  | Mk r => ([S0; S2], r)
  end.

Definition blocks_of (its : list item) : list blk := fold_right (fun i s => pushblk (blk_of i) s) [] its.

Lemma blocks_of_ok its b : flat (blocks_of its) b = cells its b.
Proof.
  induction its as [|[x|r] t IH]; simpl.
  - reflexivity.
  - change (pushblk (blk_of (Dg x)) (blocks_of t)) with (pushblk ([dcell x], 1) (blocks_of t)).
    rewrite pushblk_ok, IH. reflexivity.
  - change (pushblk (blk_of (Mk r)) (blocks_of t)) with (pushblk ([S0; S2], r) (blocks_of t)).
    rewrite pushblk_ok, IH. reflexivity.
Qed.

Definition digits_of (x : dg) (n : N) (its : list item) : list item := repeat (Dg x) (N.to_nat n) ++ its.

Lemma digits_of_ok x n its b : cells (digits_of x n its) b = rpt n [dcell x] (cells its b).
Proof.
  unfold digits_of. induction n using N.peano_ind.
  - reflexivity.
  - rewrite N2Nat.inj_succ, rpt_succ. simpl. rewrite IHn. reflexivity.
Qed.

Fixpoint items_of (s : list blk) : option (list item) :=
  match s with
  | [] => Some []
  | (w, n) :: t =>
      match items_of t with
      | None => None
      | Some its =>
          if word_dec w [S0; S2] then Some (Mk n :: its)
          else if word_dec w [S3] then Some (digits_of D0 n its)
          else if word_dec w [S4] then Some (digits_of D1 n its)
          else if word_dec w [S0] then Some (digits_of D2 n its)
          else None
      end
  end.

Lemma items_of_ok s : forall its, items_of s = Some its -> forall b, flat s b = cells its b.
Proof.
  induction s as [|[w n] t IH]; intros its H b; simpl in *.
  - injection H as <-. reflexivity.
  - destruct (items_of t) as [its0|]; [|discriminate]. rewrite (IH its0 eq_refl b).
    destruct (word_dec w [S0; S2]) as [->|]; [injection H as <-; reflexivity|].
    destruct (word_dec w [S3]) as [->|]; [injection H as <-; rewrite digits_of_ok; reflexivity|].
    destruct (word_dec w [S4]) as [->|]; [injection H as <-; rewrite digits_of_ok; reflexivity|].
    destruct (word_dec w [S0]) as [->|]; [injection H as <-; rewrite digits_of_ok; reflexivity|].
    discriminate.
Qed.

(** [A> (4 2)^n] with the stack [lb] behind: the stack after the addition, and, if it can be said, [e] with
    at least [2^e] steps in the addition. *)
Definition add_rule (n : N) (lb : list blk) : option (list blk * option N) :=
  match items_of lb with
  | None => None
  | Some its =>
      let m := 3 ^ ndig its in
      let c := (powmod 2 n m + (m - 1)) mod m in
      Some (blocks_of (addm m c its), if n =? 0 then None else lbexp (n - 1) its)
  end.

Definition lbound (e : option N) : N := match e with Some e => 2 ^ e | None => 0 end.

Lemma add_rule_ok n lb lb' e : add_rule n lb = Some (lb', e) ->
  forall b r, good b -> exists b', good b' /\
    reach (lbound e) (gor A (flat lb b) (rpt n [S4; S2] r)) (gor A (rpt n [S0; S2] (flat lb' b')) r).
Proof.
  unfold add_rule. destruct (items_of lb) as [its|] eqn:Ei; [|discriminate].
  intros H b r G. injection H as <- <-.
  destruct (add_words n its b r G) as (b' & c & G' & Hc & Hr).
  exists b'. split; [exact G'|].
  rewrite (items_of_ok _ _ Ei), blocks_of_ok.
  assert (Hm : 3 ^ ndig its <> 0) by (apply N.pow_nonzero; lia).
  rewrite pow2m1_mod by exact Hm. rewrite addm_ok by lia.
  eapply reach_weak; [exact Hr|].
  destruct (n =? 0) eqn:En; [simpl; lia|]. apply N.eqb_neq in En.
  destruct (lbexp (n - 1) its) as [e|] eqn:El; [|simpl; lia]. simpl.
  eapply N.le_trans; [|exact Hc]. eapply lbexp_ok; [exact El|].
  replace n with (N.succ (n - 1)) at 2 by lia. rewrite N.pow_succ_r'.
  assert (2 ^ (n - 1) <> 0) by (apply N.pow_nonzero; lia). lia.
Qed.

(** ** A state of the engine *)

Record ms := mkms { mq : st; md : dir; ml : list blk; mr : list blk; mlog : list N }.

(** The configuration it stands for, over the cells [base] that it never looks at. *)
Definition denote (base : list sym) (s : ms) : conf :=
  match md s with
  | R => gor (mq s) (flat (ml s) base) (flat (mr s) [])
  | L => gol (mq s) (flat (ml s) base) (flat (mr s) [])
  end.

(** The steps the additions so far took, at least. *)
Definition bound (log : list N) : N := fold_right (fun e acc => 2 ^ e + acc) 0 log.

Definition logged (e : option N) (log : list N) : list N := match e with Some e => e :: log | None => log end.

Lemma bound_logged e log : bound (logged e log) = lbound e + bound log.
Proof. destruct e; reflexivity. Qed.

(** One step of the machine itself. *)
Definition base_step (s : ms) : option ms :=
  match md s with
  | R =>
      match popR (mr s) with
      | None => None
      | Some (c, rb) =>
          match table (mq s) c with
          | None => None
          | Some (w, R, q') => Some (mkms q' R (pushL w (ml s)) rb (mlog s))
          | Some (w, L, q') => Some (mkms q' L (ml s) (pushR w rb) (mlog s))
          end
      end
  | L =>
      match pop (ml s) with
      | None => None
      | Some (c, lb) =>
          match table (mq s) c with
          | None => None
          | Some (w, L, q') => Some (mkms q' L lb (pushR w (mr s)) (mlog s))
          | Some (w, R, q') => Some (mkms q' R (pushL w lb) (mr s) (mlog s))
          end
      end
  end.

(** A whole run at once, where a rule of [Rules.v] applies. *)
Definition chain (s : ms) : option ms :=
  match mq s, md s with
  | A, R =>
      match mr s with
      | (w, n) :: t => if word_dec w [S2] then Some (mkms A R (pushblk ([S3], n) (ml s)) t (mlog s)) else None
      | [] => None
      end
  | B, L =>
      match ml s with
      | (w, n) :: t =>
          if word_dec w [S0; S2] then Some (mkms B L t (pushblk ([S4; S2], n) (mr s)) (mlog s))
          else if word_dec w [S0] then Some (mkms B L t (pushblk ([S2], n) (mr s)) (mlog s))
          else None
      | [] => None
      end
  | A, L =>
      match ml s with
      | (w, n) :: t =>
          if word_dec w [S3] then Some (mkms A L t (pushblk ([S2], n) (mr s)) (mlog s))
          else if word_dec w [S0; S2] then
            match n, pop (mr s) with
            | Npos p, Some (S2, rb) =>
                Some (mkms A L t (pushR S2 (pushR S2 (pushblk ([S4; S2], Pos.pred_N p) (pushR S4 rb)))) (mlog s))
            | _, _ => None
            end
          else None
      | [] => None
      end
  | B, R => None
  end.

(** A move without an addition. *)
Definition pstep (s : ms) : option ms :=
  match chain s with
  | Some s' => Some s'
  | None => base_step s
  end.

(** A going right onto words, with a number behind it: the addition. *)
Definition add (s : ms) : option ms :=
  match mq s, md s, mr s with
  | A, R, (w, n) :: t =>
      if word_dec w [S4; S2] then
        match add_rule n (ml s) with
        | Some (lb, e) => Some (mkms A R (pushblk ([S0; S2], n) lb) t (logged e (mlog s)))
        | None => None
        end
      else None
  | _, _, _ => None
  end.

Definition mstep (s : ms) : option ms :=
  match add s with
  | Some s' => Some s'
  | None => pstep s
  end.

(** [plain s s']: the machine goes from [s] to [s'] whatever the cells under the stack are.
    [sound s s']: it does so when they are a number, and they may be another number afterwards. *)
Definition plain (s s' : ms) : Prop :=
  mlog s' = mlog s /\ forall b, reach 0 (denote b s) (denote b s').

Definition sound (s s' : ms) : Prop :=
  forall b, good b -> exists b' w,
    good b' /\ reach w (denote b s) (denote b' s') /\ bound (mlog s') = w + bound (mlog s).

Lemma plain_sound s s' : plain s s' -> sound s s'.
Proof. intros [E H] b G. exists b, 0. rewrite E. split; [exact G | split; [apply H | reflexivity]]. Qed.

Lemma base_step_plain s s' : base_step s = Some s' -> plain s s'.
Proof.
  unfold base_step. destruct s as [q d lb rb log]; simpl. destruct d.
  - destruct (pop lb) as [[c lb']|] eqn:Ep; [|discriminate].
    destruct (table q c) as [[[w d'] q']|] eqn:Et; [|discriminate].
    destruct d'; intros H; injection H as <-; (split; [reflexivity|]); intros b;
      unfold denote; cbn [md mq ml mr mlog flat]; rewrite (pop_ok _ _ _ Ep).
    + rewrite pushR_ok. eapply reach_step0; [apply stepLL; exact Et | apply reach_refl].
    + rewrite pushL_ok. eapply reach_step0; [apply stepLR; exact Et | apply reach_refl].
  - destruct (popR rb) as [[c rb']|] eqn:Ep; [|discriminate].
    destruct (table q c) as [[[w d'] q']|] eqn:Et; [|discriminate].
    destruct d'; intros H; injection H as <-; (split; [reflexivity|]); intros b;
      unfold denote; cbn [md mq ml mr mlog flat]; rewrite (popR_ok _ _ _ Ep).
    + rewrite pushR_ok. eapply reach_step0; [apply stepRL; exact Et | apply reach_refl].
    + rewrite pushL_ok. eapply reach_step0; [apply stepRR; exact Et | apply reach_refl].
Qed.

Lemma chain_plain s s' : chain s = Some s' -> plain s s'.
Proof.
  unfold chain. destruct s as [q d lb rb log]; simpl. destruct q, d; try discriminate.
  - (* A going left *)
    destruct lb as [|[w n] t]; [discriminate|].
    destruct (word_dec w [S3]) as [->|].
    { intros H; injection H as <-. split; [reflexivity|]. intros b. unfold denote; cbn [md mq ml mr mlog flat].
      rewrite pushblk_ok. apply A_left_3. }
    destruct (word_dec w [S0; S2]) as [->|]; [|discriminate].
    destruct n as [|p]; [discriminate|].
    destruct (pop rb) as [[c rb']|] eqn:Ep; [|discriminate].
    destruct c; try discriminate.
    intros H; injection H as <-. split; [reflexivity|]. intros b. unfold denote; cbn [md mq ml mr mlog flat].
    rewrite (pop_ok _ _ _ Ep), !pushR_ok, pushblk_ok, pushR_ok.
    rewrite <- (N.succ_pos_pred p). apply A_left_markers.
  - (* A going right *)
    destruct rb as [|[w n] t]; [discriminate|].
    destruct (word_dec w [S2]) as [->|]; [|discriminate].
    intros H; injection H as <-. split; [reflexivity|]. intros b. unfold denote; cbn [md mq ml mr mlog flat].
    rewrite pushblk_ok. apply A_right_2.
  - (* B going left *)
    destruct lb as [|[w n] t]; [discriminate|].
    destruct (word_dec w [S0; S2]) as [->|].
    { intros H; injection H as <-. split; [reflexivity|]. intros b. unfold denote; cbn [md mq ml mr mlog flat].
      rewrite pushblk_ok. apply B_left_markers. }
    destruct (word_dec w [S0]) as [->|]; [|discriminate].
    intros H; injection H as <-. split; [reflexivity|]. intros b. unfold denote; cbn [md mq ml mr mlog flat].
    rewrite pushblk_ok. apply B_left_0.
Qed.

Lemma pstep_plain s s' : pstep s = Some s' -> plain s s'.
Proof.
  unfold pstep. destruct (chain s) as [s1|] eqn:E.
  - intros H; injection H as <-. apply chain_plain; exact E.
  - apply base_step_plain.
Qed.

Lemma add_sound s s' : add s = Some s' -> sound s s'.
Proof.
  unfold add. destruct s as [q d lb rb log]; simpl. destruct q, d; try discriminate.
  destruct rb as [|[w n] t]; [discriminate|].
  destruct (word_dec w [S4; S2]) as [->|]; [|discriminate].
  destruct (add_rule n lb) as [[lb' e]|] eqn:Ea; [|discriminate].
  intros H; injection H as <-. intros b G.
  destruct (add_rule_ok _ _ _ _ Ea b (flat t []) G) as (b' & G' & Hr).
  exists b', (lbound e). split; [exact G'|]. split; [|apply bound_logged].
  unfold denote; cbn [md mq ml mr mlog flat]. rewrite pushblk_ok. exact Hr.
Qed.

Lemma mstep_sound s s' : mstep s = Some s' -> sound s s'.
Proof.
  unfold mstep. destruct (add s) as [s1|] eqn:E.
  - intros H; injection H as <-. apply add_sound; exact E.
  - intros H. apply plain_sound, pstep_plain, H.
Qed.

(** ** Many moves *)

Fixpoint run (fuel : nat) (s : ms) : ms :=
  match fuel with
  | O => s
  | S f => match mstep s with Some s' => run f s' | None => s end
  end.

Lemma plain_refl s : plain s s.
Proof. split; [reflexivity | intros; apply reach_refl]. Qed.

Lemma sound_refl s : sound s s.
Proof. apply plain_sound, plain_refl. Qed.

Lemma sound_trans s1 s2 s3 : sound s1 s2 -> sound s2 s3 -> sound s1 s3.
Proof.
  intros H1 H2 b G. destruct (H1 b G) as (b1 & w1 & G1 & R1 & B1).
  destruct (H2 b1 G1) as (b2 & w2 & G2 & R2 & B2).
  exists b2, (w1 + w2). split; [exact G2|]. split; [eapply reach_trans; eauto | lia].
Qed.

Lemma run_sound fuel : forall s, sound s (run fuel s).
Proof.
  induction fuel as [|f IH]; intros s; simpl.
  - apply sound_refl.
  - destruct (mstep s) as [s'|] eqn:E; [|apply sound_refl].
    eapply sound_trans; [apply mstep_sound; exact E | apply IH].
Qed.

(** Many moves without an addition. *)
Fixpoint prun (fuel : nat) (s : ms) : ms :=
  match fuel with
  | O => s
  | S f => match pstep s with Some s' => prun f s' | None => s end
  end.

Lemma prun_plain fuel : forall s b, reach 0 (denote b s) (denote b (prun fuel s)).
Proof.
  induction fuel as [|f IH]; intros s b; simpl.
  - apply reach_refl.
  - destruct (pstep s) as [s'|] eqn:E; [|apply reach_refl].
    eapply reach_l; [apply (pstep_plain _ _ E) | apply IH].
Qed.

(** The engine stands on the undefined pair. *)
Definition halted (s : ms) : bool :=
  match md s with
  | L => match pop (ml s) with
         | Some (c, _) => match table (mq s) c with None => true | Some _ => false end
         | None => false
         end
  | R => match popR (mr s) with
         | Some (c, _) => match table (mq s) c with None => true | Some _ => false end
         | None => false
         end
  end.

Lemma halted_ok s : halted s = true -> forall b, step (denote b s) = None.
Proof.
  unfold halted, denote. destruct s as [q d lb rb log]; simpl. destruct d.
  - destruct (pop lb) as [[c lb']|] eqn:Ep; [|discriminate].
    destruct (table q c) eqn:Et; [discriminate|]. intros _ b.
    rewrite (pop_ok _ _ _ Ep). unfold gol, step; simpl. rewrite Et. reflexivity.
  - destruct (popR rb) as [[c rb']|] eqn:Ep; [|discriminate].
    destruct (table q c) eqn:Et; [discriminate|]. intros _ b.
    rewrite (popR_ok _ _ _ Ep). unfold gor, step; simpl. rewrite Et. reflexivity.
Qed.

(** If the engine comes to the undefined pair, the machine halts, and not before the additions are done. *)
Theorem engine_halts fuel s b :
  good b -> halted (run fuel s) = true ->
  exists t, halts_in t (denote b s) /\ bound (mlog (run fuel s)) <= t + bound (mlog s).
Proof.
  intros G H. destruct (run_sound fuel s b G) as (b' & w & G' & Hr & Hb).
  destruct (reach_halts _ _ _ Hr (halted_ok _ H b')) as (t & Ht & Hw).
  exists t. split; [exact Ht | lia].
Qed.
