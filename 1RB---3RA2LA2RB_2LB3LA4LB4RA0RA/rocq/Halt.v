(** * The machine halts in visit 162,377,096,646.

    The statement rests on [Machine.v] (the table, a step, halting, runs) and on [Tape.v] (the tape). *)

From Stdlib Require Import NArith List.
From BB25 Require Import Machine Rules Add Engine Tape.
Import ListNotations.
Local Open Scope N_scope.

(** The start of the visit: state A on the blank cell just right of the tape of [Tape.v], nothing but blank
    cells further right; and left of the kept leading digits the cells [hi] (the nearest first), then the 1
    of the left end, then blank cells. *)
Definition start (hi : list sym) : conf := mk A (flat tape_runs (hi ++ [S1])) S0 [].

(** The same in the engine, and as many of its moves as it needs. *)
Definition start_ms : ms := mkms A R tape_runs [] [].
Definition moves : nat := 838.

Lemma start_is hi : start hi = denote (hi ++ [S1]) start_ms.
Proof. reflexivity. Qed.

Lemma engine_result : halted (run moves start_ms) = true /\ mlog (run moves start_ms) = [324754193177].
Proof. vm_compute. split; reflexivity. Qed.

(** ** Theorem A

    Whatever digits [hi] stand left of the 56 kept leading digits, the machine halts from the start of the
    visit, and it takes more than [2^324754193177] steps to do so. *)
Theorem halts_from_visit_162377096646 :
  forall hi : list sym, Forall digit hi ->
  exists t : N, halts_in t (start hi) /\ 2 ^ 324754193177 <= t.
Proof.
  intros hi Hd. destruct engine_result as [Hh Hl].
  assert (G : good (hi ++ [S1])) by (exists hi; split; [exact Hd | reflexivity]).
  destruct (engine_halts moves start_ms _ G Hh) as (t & Ht & Hb).
  exists t. split; [rewrite start_is; exact Ht|].
  rewrite Hl in Hb. unfold bound, fold_right in Hb.
  change (mlog start_ms) with (@nil N) in Hb. rewrite !N.add_0_r in Hb. exact Hb.
Qed.

(** The same without the count of steps. *)
Corollary visit_162377096646_halts :
  forall hi : list sym, Forall digit hi -> halts (start hi).
Proof.
  intros hi Hd. destruct (halts_from_visit_162377096646 hi Hd) as (t & Ht & _). exists t. exact Ht.
Qed.

Print Assumptions halts_from_visit_162377096646.
