(** * The tape at the start of visit 162,377,096,646.

    Written by gen.py from experiments/bb2x5/adder_rs/tapes/visit_162377096646.txt; do not edit it by hand.
    [python -m experiments.bb2x5.rocq.gen --check] says whether it is still what the tape file gives. *)

From Stdlib Require Import NArith List.
From BB25 Require Import Machine.
Import ListNotations.
Local Open Scope N_scope.

(** A run of [r] markers. A marker is the two cells [2 0]: from the head leftwards, a 0 and then a 2. *)
Definition markers (r : N) : list sym * N := ([S0; S2], r).

(** One digit of base 3: the cells 3, 4 and 0 are the digits 0, 1 and 2. *)
Definition d0 : list sym * N := ([S3], 1).
Definition d1 : list sym * N := ([S4], 1).
Definition d2 : list sym * N := ([S0], 1).

(** The visit about to begin. *)
Definition visit : N := 162377096646.

(** The cells left of the head, from the head leftwards: 61 runs of markers with 60 digits between
    them (649,508,386,878 cells), and then the 56 leading digits that were kept, the last of them first. What
    is left of those is not in the tape file. *)
Definition tape_runs : list (list sym * N) := [
  markers 1;
  d1;
  markers 162377096645;
  d1;
  markers 108251397763;
  d1;
  markers 24055866170;
  d1;
  markers 12027933085;
  d1;
  markers 668218508;
  d1;
  markers 4009311050;
  d1;
  markers 4009311021;
  d2;
  markers 3019357702;
  d2;
  markers 1955157834;
  d2;
  markers 1347436488;
  d2;
  markers 988120076;
  d2;
  markers 673107217;
  d0;
  markers 452404548;
  d1;
  markers 312942153;
  d0;
  markers 203920306;
  d1;
  markers 134728677;
  d2;
  markers 89254356;
  d2;
  markers 59265103;
  d1;
  markers 39793387;
  d1;
  markers 26524446;
  d0;
  markers 17676042;
  d0;
  markers 11796019;
  d2;
  markers 7862849;
  d2;
  markers 5235109;
  d1;
  markers 3492676;
  d0;
  markers 2327797;
  d1;
  markers 1550850;
  d1;
  markers 1034110;
  d2;
  markers 689859;
  d2;
  markers 460125;
  d1;
  markers 308670;
  d0;
  markers 203546;
  d0;
  markers 135238;
  d1;
  markers 91876;
  d2;
  markers 60592;
  d0;
  markers 40688;
  d2;
  markers 26578;
  d1;
  markers 17902;
  d1;
  markers 12379;
  d2;
  markers 8103;
  d1;
  markers 5176;
  d2;
  markers 3530;
  d0;
  markers 2364;
  d1;
  markers 1626;
  d1;
  markers 1019;
  d1;
  markers 689;
  d1;
  markers 510;
  d1;
  markers 302;
  d0;
  markers 254;
  d0;
  markers 124;
  d0;
  markers 88;
  d1;
  markers 46;
  d2;
  markers 50;
  d1;
  markers 14;
  d1;
  markers 26;
  d1;
  markers 9;
  d2;
  markers 17;
  d2;
  markers 10;
  d2;
  markers 6;
  d0;
  markers 5;
  (* the leading digits that were kept *)
  d1; d1; d0; d1; d0; d1; d2; d1; d0; d1; d2; d1; d0; d2;
  d0; d0; d0; d0; d0; d0; d0; d2; d1; d2; d1; d1; d1; d0;
  d1; d2; d1; d1; d1; d1; d0; d2; d2; d0; d0; d1; d2; d0;
  d2; d1; d1; d1; d1; d0; d2; d0; d1; d2; d2; d0; d2; d1
].
