"""Write the two Rocq files that come from data: Tape.v and Agree.v.

    python -m experiments.bb2x5.rocq.gen            write them beside this file
    python -m experiments.bb2x5.rocq.gen --check    fail if either is not what would be written

Tape.v is the tape at the start of visit 162,377,096,646, read with `adder_runs.Runs.load`, the reader the
engines use. Agree.v holds two runs of the repository's runner (`beaver.tm.run`) for Rocq to repeat with the
machine of Machine.v: 20,000 steps from the blank tape, and the last steps of the visit, from the Python
engine's tape 620 moves into it to the halt.
"""

from __future__ import annotations

import argparse
from pathlib import Path

from beaver.tm import run
from beaver.tm.simulate import Result
from experiments.bb2x5 import adder_runs as ar

HERE = Path(__file__).parent
TAPE = HERE.parent / "adder_rs" / "tapes" / "visit_162377096646.txt"
BLANK_STEPS = 20000
LATE_MOVES, LATE_RIGHT = 620, 400  # the engine's tape after so many moves, and so many cells from the head on

TAPE_HEAD = """(** * The tape at the start of visit {visit:,}.

    Written by gen.py from experiments/bb2x5/adder_rs/tapes/{name}; do not edit it by hand.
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
Definition visit : N := {visit}.

(** The cells left of the head, from the head leftwards: {runs} runs of markers with {singles} digits between
    them ({cells:,} cells), and then the {lead} leading digits that were kept, the last of them first. What
    is left of those is not in the tape file. *)
Definition tape_runs : list (list sym * N) := [
"""

AGREE_HEAD = """(** * The machine of [Machine.v] against the repository's runner.

    Written by gen.py; do not edit it by hand. The configurations below are what [beaver.tm.run] answers, and
    Rocq repeats the runs step by step with [step]. Nothing else in this directory uses this file. *)

From Stdlib Require Import NArith List.
From BB25 Require Import Machine.
Import ListNotations.
Local Open Scope N_scope.

(** [n] steps from [c]; [None] if the machine halts before that. *)
Definition after (n : N) (c : conf) : option conf :=
  N.iter n (fun oc => match oc with Some c => step c | None => None end) (Some c).
"""

AGREE_BLANK = """
(** {steps:,} steps from the blank tape. *)
Definition blank_end : conf := {end}.

Example blank_agrees : after {steps} (mk A [] S0 []) = Some blank_end.
Proof. vm_compute. reflexivity. Qed.
"""

AGREE_LATE = """
(** The end of the visit. The Python engine's tape {moves} moves into visit {visit:,}: all {left:,} cells left
    of the head, down to the {lead} kept leading digits and with a 1 for the left end in place of what is not
    known, and {right} cells from the head on. The runner halts {steps:,} steps later without leaving these
    cells, and so does [step]. *)
Definition late_start : conf := {start}.

Definition late_end : conf := {end}.

Example late_agrees : after {steps} late_start = Some late_end /\\ step late_end = None.
Proof. split; vm_compute; reflexivity. Qed.
"""


def digits(a: list[int]) -> list[str]:
    """The digits of a run of digits, the one nearest the head first."""
    return [f"d{a[2] // 3**i % 3}" for i in range(a[1])]


def wrapped(words: list[str], width: int = 110) -> list[str]:
    lines, line = [], " "
    for w in words:
        if len(line) + 1 + len(w) > width:
            lines.append(line)
            line = " "
        line += " " + w
    return [*lines, line]


def load() -> tuple[ar.Runs, int]:
    return ar.Runs.load(TAPE.read_text(encoding="utf-8"))


def tape_v() -> str:
    f, visit = load()
    assert (f.state, f.rightward, f.right, f.left[0]) == (ar.A, True, [], ar.END)
    lead, body = f.left[1], f.left[2:]
    assert lead[0] == ar.DIGITS and all(a[0] in (ar.DIGITS, ar.MARKERS) for a in body)
    lines, singles, cells = [], 0, 0
    for a in reversed(body):
        if a[0] == ar.MARKERS:
            lines.append(f"  markers {a[1]};")
            cells += 2 * a[1]
        else:
            lines.append("  " + " ".join(d + ";" for d in digits(a)))
            singles, cells = singles + a[1], cells + a[1]
    lines.append("  (* the leading digits that were kept *)")
    lines += wrapped([d + ";" for d in digits(lead)], 60)
    lines[-1] = lines[-1].rstrip(";")
    runs = sum(a[0] == ar.MARKERS for a in body)
    head = TAPE_HEAD.format(visit=visit, name=TAPE.name, runs=runs, singles=singles, cells=cells, lead=lead[1])
    return head + "\n".join(lines) + "\n].\n"


def conf(r: Result) -> str:
    """A result of the runner as a [conf] of Machine.v."""
    i = r.head - r.left

    def cells(cs: bytes) -> str:
        return "[\n" + "\n".join(wrapped([f"S{c};" for c in cs])).rstrip(";") + "]" if cs else "[]"

    return f"mk {'AB'[r.state]} {cells(r.tape[:i][::-1])} S{r.tape[i]} {cells(r.tape[i + 1 :])}"


def agree_v() -> str:
    blank = run(ar.MACHINE, BLANK_STEPS)
    assert not blank.halted and blank.steps == BLANK_STEPS
    out = AGREE_HEAD + AGREE_BLANK.format(steps=BLANK_STEPS, end=conf(blank))
    f, visit = load()
    lead = f.lead()
    for _ in range(LATE_MOVES):
        f.move()
    left, right = f.near(LATE_RIGHT)
    assert len(right) == LATE_RIGHT
    start = Result(False, 0, f.state, len(left) - (not f.rightward), 0, left + right)
    end = run(ar.MACHINE, 10**6, start=start)
    assert end.halted and end.left == 0 and len(end.tape) == len(start.tape) and end.state == ar.A
    return out + AGREE_LATE.format(moves=LATE_MOVES, visit=visit, left=len(left), lead=lead, right=LATE_RIGHT,
                                   steps=end.steps, start=conf(start), end=conf(end))  # fmt: skip


def main() -> None:
    ap = argparse.ArgumentParser(description="Write Tape.v and Agree.v.")
    ap.add_argument("--check", action="store_true", help="only compare the files with what would be written")
    args = ap.parse_args()
    for name, new in (("Tape.v", tape_v()), ("Agree.v", agree_v())):
        if not args.check:
            (HERE / name).write_text(new, encoding="utf-8")
        elif (HERE / name).read_text(encoding="utf-8") != new:
            raise SystemExit(f"{name} is not what gen.py writes")


if __name__ == "__main__":
    main()
