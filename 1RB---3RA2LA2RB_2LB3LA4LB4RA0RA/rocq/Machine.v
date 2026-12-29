(** * The machine [1RB---3RA2LA2RB_2LB3LA4LB4RA0RA], one step of it, and halting.

    Everything the statement of the theorem in [Halt.v] rests on is in this file and in [Tape.v].
    Nothing here is proved; it is meant to be read. *)

From Stdlib Require Import NArith List.
Import ListNotations.

(** The five symbols, 0 to 4; [S0] is the blank. The two states. *)
Inductive sym := S0 | S1 | S2 | S3 | S4.
Inductive st := A | B.
Inductive dir := L | R.

(** The table: in state [q] reading [s], write a symbol, move, go to a state. [None] is the one undefined
    pair, A reading 1: the machine halts there. *)
Definition table (q : st) (s : sym) : option (sym * dir * st) :=
  match q, s with
  | A, S0 => Some (S1, R, B)
  | A, S1 => None
  | A, S2 => Some (S3, R, A)
  | A, S3 => Some (S2, L, A)
  | A, S4 => Some (S2, R, B)
  | B, S0 => Some (S2, L, B)
  | B, S1 => Some (S3, L, A)
  | B, S2 => Some (S4, L, B)
  | B, S3 => Some (S4, R, A)
  | B, S4 => Some (S0, R, A)
  end.

(** A configuration: the state, the cells left of the head (the nearest first), the cell under the head, and
    the cells right of the head (the nearest first). Beyond the end of either list every cell is blank. *)
Record conf := mk { state : st; left : list sym; cur : sym; right : list sym }.

(** One step. [None]: the pair read is undefined, and the machine has halted. *)
Definition step (c : conf) : option conf :=
  match table (state c) (cur c) with
  | None => None
  | Some (w, R, q) => Some (mk q (w :: left c) (hd S0 (right c)) (tl (right c)))
  | Some (w, L, q) => Some (mk q (tl (left c)) (hd S0 (left c)) (w :: right c))
  end.

(** [halts_in t c]: from [c] the machine makes exactly [t] steps and then reads the undefined pair. *)
Inductive halts_in : N -> conf -> Prop :=
  | halts_now c : step c = None -> halts_in 0 c
  | halts_later t c c' : step c = Some c' -> halts_in t c' -> halts_in (N.succ t) c.

Definition halts (c : conf) : Prop := exists t, halts_in t c.

(** Long tapes are written as runs. [rpt n w t] is the word [w] written [n] times and then [t];
    [flat runs t] is each run in turn and then [t]. *)
Definition rpt (n : N) (w : list sym) (t : list sym) : list sym := N.iter n (app w) t.

Fixpoint flat (runs : list (list sym * N)) (t : list sym) : list sym :=
  match runs with
  | [] => t
  | (w, n) :: more => rpt n w (flat more t)
  end.

(** The cells that are digits of base 3: 3, 4 and 0 for the digits 0, 1 and 2. *)
Definition digit (c : sym) : Prop := c = S3 \/ c = S4 \/ c = S0.
