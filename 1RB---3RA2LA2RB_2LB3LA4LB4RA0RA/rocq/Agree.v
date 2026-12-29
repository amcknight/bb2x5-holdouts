(** * The machine of [Machine.v] against the repository's runner.

    Written by gen.py; do not edit it by hand. The configurations below are what [beaver.tm.run] answers, and
    Rocq repeats the runs step by step with [step]. Nothing else in this directory uses this file. *)

From Stdlib Require Import NArith List.
From BB25 Require Import Machine.
Import ListNotations.
Local Open Scope N_scope.

(** [n] steps from [c]; [None] if the machine halts before that. *)
Definition after (n : N) (c : conf) : option conf :=
  N.iter n (fun oc => match oc with Some c => step c | None => None end) (Some c).

(** 20,000 steps from the blank tape. *)
Definition blank_end : conf := mk A [
  S0; S2; S0; S0; S2; S3; S0; S2; S0; S3; S0; S4; S3; S0; S1] S4 [
  S4; S4; S4; S4; S4; S2; S4; S2; S4; S4; S4; S2; S4; S4; S4; S2; S4; S2; S4; S2; S4; S4; S2; S4; S4; S3; S2].

Example blank_agrees : after 20000 (mk A [] S0 []) = Some blank_end.
Proof. vm_compute. reflexivity. Qed.

(** The end of the visit. The Python engine's tape 620 moves into visit 162,377,096,646: all 856 cells left
    of the head, down to the 56 kept leading digits and with a 1 for the left end in place of what is not
    known, and 400 cells from the head on. The runner halts 2,497 steps later without leaving these
    cells, and so does [step]. *)
Definition late_start : conf := mk A [
  S3; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2;
  S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0;
  S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2;
  S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0;
  S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2;
  S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0;
  S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2;
  S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0;
  S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2;
  S0; S2; S0; S2; S3; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2;
  S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0;
  S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2;
  S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0;
  S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2;
  S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0;
  S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S3; S0; S2; S0; S2; S0; S2; S0;
  S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2;
  S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0;
  S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2;
  S0; S2; S0; S2; S0; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2;
  S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0;
  S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2;
  S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S0; S2;
  S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0;
  S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0;
  S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S0;
  S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S3; S0; S2; S0; S2; S0; S2; S0; S2; S0;
  S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S0;
  S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S0; S0; S2; S0; S2; S0; S2; S0;
  S2; S0; S2; S0; S2; S3; S0; S2; S0; S2; S0; S2; S0; S2; S0; S2; S3; S3; S0; S3; S3; S3; S3; S3; S0; S0; S0;
  S3; S3; S4; S3; S0; S4; S3; S0; S0; S4; S0; S0; S3; S0; S4; S4; S4; S3; S4; S4; S3; S0; S3; S0; S4; S4; S3;
  S4; S4; S3; S4; S4; S0; S3; S3; S0; S4; S4; S4; S4; S0; S0; S4; S3; S3; S1] S3 [
  S2; S4; S2; S4; S4; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2;
  S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4;
  S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2;
  S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4;
  S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2;
  S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4;
  S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2;
  S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4;
  S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2;
  S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4;
  S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2;
  S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4;
  S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2;
  S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4;
  S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2].

Definition late_end : conf := mk A [
  S0; S3; S3; S4; S3; S0; S4; S3; S0; S0; S4; S0; S0; S3; S0; S4; S4; S4; S3; S4; S4; S3; S0; S3; S0; S4; S4;
  S3; S4; S4; S3; S4; S4; S0; S3; S3; S0; S4; S4; S4; S4; S0; S0; S4; S3; S3; S1] S1 [
  S3; S4; S2; S4; S2; S2; S2; S4; S2; S2; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S2; S4; S2; S4; S2; S4;
  S2; S4; S2; S4; S2; S2; S4; S2; S4; S4; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S2;
  S4; S2; S4; S4; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4;
  S2; S4; S2; S4; S2; S4; S2; S4; S2; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S2;
  S4; S2; S4; S4; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4;
  S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S2; S4;
  S2; S4; S4; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2;
  S2; S4; S2; S4; S4; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2;
  S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4;
  S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2;
  S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S2; S4; S2; S4; S4; S4; S2;
  S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4;
  S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2;
  S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4;
  S2; S4; S2; S4; S2; S4; S2; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4;
  S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2;
  S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4;
  S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2;
  S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4;
  S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2;
  S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S2; S4; S2; S4; S2;
  S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4;
  S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2;
  S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4;
  S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2;
  S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4;
  S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2;
  S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4;
  S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2;
  S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S2;
  S4; S2; S4; S4; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4;
  S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2;
  S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4;
  S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2;
  S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4;
  S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2;
  S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4;
  S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2;
  S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4;
  S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2;
  S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4;
  S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2;
  S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4;
  S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2;
  S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2; S4; S2].

Example late_agrees : after 2497 late_start = Some late_end /\ step late_end = None.
Proof. split; vm_compute; reflexivity. Qed.
