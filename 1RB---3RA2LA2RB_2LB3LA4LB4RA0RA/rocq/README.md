# #07 halts from the tape of visit 162,377,096,646: a Rocq proof

The machine is `1RB---3RA2LA2RB_2LB3LA4LB4RA0RA`. Our engines (`../adder_runs.py`, `../adder_rs`) say that it
halts during visit 162,377,096,646 and wrote the tape at the start of that visit to
`../adder_rs/tapes/visit_162377096646.txt`, with only the last 56 leading digits kept. This directory proves in
Rocq what happens from that tape on. It compiles, with no axiom and nothing admitted.

## What is proved

**Theorem A** (`Halt.v`). Take the tape of the file: state A on the blank cell just right of it, blank cells
further right. Left of the 56 kept leading digits put *any digits* (cells 3, 4, 0), then the 1 of the left end,
then blank cells. Then the machine halts, and it makes at least 2^324,754,193,177 steps before it does.

```coq
Definition start (hi : list sym) : conf := mk A (flat tape_runs (hi ++ [S1])) S0 [].

Theorem halts_from_visit_162377096646 :
  forall hi : list sym, Forall digit hi ->
  exists t : N, halts_in t (start hi) /\ 2 ^ 324754193177 <= t.

Corollary visit_162377096646_halts :
  forall hi : list sym, Forall digit hi -> halts (start hi).
```

`hi` is those digits, the one nearest the kept digits first. The statement rests on two files and nothing else:

- `Machine.v` (about 60 lines, no proofs): the five symbols, the two states, the table, a configuration (`mk state
  left cur right`, both sides nearest the head first, blank beyond the end of a list), one `step`, `halts_in t c`
  (exactly `t` steps and then the undefined pair, A reading 1), `halts`, `digit`, and the two functions that
  write a long tape as runs (`rpt n w t` is `w` written `n` times and then `t`; `flat` is a list of such runs).
- `Tape.v` (written by `gen.py` from the tape file): `tape_runs`, the 61 runs of markers, the 60 digits between
  them and the 56 kept leading digits, from the head leftwards.

**Theorem B** (`Blank.v`): the condition on what is left of the kept digits cannot be dropped.

```coq
Definition blank_start : conf := mk A (flat tape_runs []) S0 [].

Theorem blank_left_never_halts : ~ halts blank_start.
```

With nothing but blank cells left of the 56 kept digits the machine never halts. So "it halts whatever stands
left of the kept digits" is false, and Theorem A says what is true instead: it halts whenever those cells are a
number, which is what the engines say they are.

`Agree.v` (written by `gen.py`) is a check of `Machine.v` against the repository's runner and not part of the
proof: Rocq repeats, step by step, 20,000 steps of `beaver.tm.run` from the blank tape, and the last 2,497 steps
of the visit from the Python engine's tape 620 moves into it (856 cells left of the head and 400 from it on), and
halts on the same cell after the same number of steps.

## What is not proved

- **That the blank tape reaches this tape.** Theorem A starts from the tape file. That the machine, started on
  the blank tape, is ever in a configuration `start hi` rests on the engines alone, through 1.6 × 10^11 visits.
  Until that is proved or checked by someone else, "#07 halts" is our engines' claim and not a theorem.
- That `Tape.v` is the tape file is not a Rocq statement. `python -m experiments.bb2x5.rocq.gen --check` compares
  it with what `adder_runs.Runs.load` reads from the file.

## Two things the proof found out

**The visit is not a sweep, and it is not short.** Twenty-two moves of the engine into the visit, B has turned
the run of 162,377,096,645 markers into as many words `4 2` and A stands before them. Going through them adds
2^162,377,096,645 - 1 to the number behind, one at a time. What is carried out of a digit is doubled by every
marker below it, so the carry goes through all 59 digits and 162,377,096,763 markers that lie between the head
and the leading digits and comes out of the 56 kept digits too. Every one more at any depth is at least a step of
the machine, and that is where the bound comes from: at least 2^(n - 1 + 162,377,096,763 - 2 × 115) steps with
n = 162,377,096,645, two off the exponent for each of the 115 digits passed.

That bound is proved. What follows is an estimate and is not. One more comes to the leading digits about
2^(n + 162,377,096,763) / 3^59 times, and on small tapes the runner spends about nine steps on each, so this
addition is near 2^324,754,193,318 steps, about 10^97,760,753,406. All the visits before it together are of the
same order: from the fifth on a visit costs between three and four times the one before (34, 98, 186, 458, 1,298,
3,862, 13,094, 51,212, 198,886, 657,552, 2,474,468, 8,470,662, 32,390,986 and 112,665,326 steps for visits 1 to
14 of `adder_runs.py`, counted by the runner), because the tape gains about two markers a visit and an addition
costs about 2 to the number of markers on the tape. So it is about 4^v steps to reach visit v (`ADDER.md` said
2^v for a day, from a count of the runner's arrivals at the right end, two of which make one visit), and the
whole run to the halt is about 10^(9.776 × 10^10) steps. The part of the visit after the addition,
where A goes left through the whole tape to the leading digits and halts, is a few steps a cell over 6.5 × 10^11
cells, and is not counted here.

**The cells left of the kept digits are written.** The addition carries into them an unknown number of times.
That is harmless when they are digits, and Theorem A is proved for all of them at once: a number takes one more
whatever its digits are, growing by a digit at the 1 of the left end if it must. After the addition the visit
reads ten of the 56 kept digits and nothing left of them.

## How it is proved

- `Rules.v`: steps counted (`reach w c c'`: from `c` to `c'` in at least `w` steps), and the rules that take a
  whole run at once, each from the table by induction on the length of the run:
  `A> 2^n => 3^n A>`, `(2 0)^n <B => <B (4 2)^n`, `0^n <B => <B 2^n`, `3^n <A => <A 2^n`,
  `(2 0)^(n+1) <A 2 => <A 2 2 (4 2)^n 4`. Then one more: `Inc k l l'` says that B coming onto `l` from the
  right goes back as A leaving `l'`, in at least `k` steps; a digit 2 carries (`inc_carry`), a marker doubles
  (`inc_marker`), the left end grows (`inc_end`). `IncN v c l l'` is `v` times one more. And the words:
  `A> (4 2)^n => (2 0)^n A>` with the number behind `2^n - 1` more (`words`).
- `Add.v`: the tape behind the head as items (digits and runs of markers) and `addv`, the addition as the
  engine does it: cut in three by a digit, doubled `r` times by a run of `r` markers (`addv_sound`). The numbers
  carried have 10^11 bits and more, so `addm` carries only their remainders by a power of 3 that falls with each
  digit passed, with `2^r` by a modulus by repeated squaring (`addm_ok`); and `lbexp` gives a power of 2 that is
  at most what is carried out at the far end (`lbexp_ok`).
- `Engine.v`: `adder_runs.py` again as a Rocq function. The tape is two stacks of runs, `mstep` moves a whole
  run by one of the rules above, or does the addition, or does one step of the machine. `mstep_sound`: whatever
  `mstep` answers, the machine does, over any cells below the stack that are a number.
- `Halt.v`: Rocq computes 838 moves of that engine from the tape (`vm_compute`, a few seconds) and finds it on
  the undefined pair, with one addition logged. The engine's last state is the Python engine's: the same 46
  leading digits under a 1, and the same runs nearest the head behind it.
- `Blank.v`: the same rules for a carry that never comes back (`Div`, `DivN`), and the engine run to the words of
  the addition over blank cells.

## Building

Rocq 9 with its Stdlib (the files say `From Stdlib Require`):

    make            # about 12 seconds; `make ROCQ=/path/to/rocq` if rocq is not on the path
    make clean

Built and checked here with **Rocq 9.3.1 and Stdlib 9.2.0** (nixpkgs: `nix build nixpkgs#rocq-core
nixpkgs#rocqPackages.stdlib`, with `ROCQPATH` set to the Stdlib's `lib/coq/9.3/user-contrib`).
`Halt.v` and `Blank.v` end in `Print Assumptions` for the two theorems, and both print

    Closed under the global context

`rocqchk -o -Q . BB25 BB25.Halt BB25.Blank BB25.Agree` (the kernel alone, 85 seconds) ends with
`Axioms: <none>`. There is no `Admitted`, `Axiom` or `admit` in the files.

`Tape.v` and `Agree.v` are written by `python -m experiments.bb2x5.rocq.gen` (run from the repository root) and
committed; Rocq checks the committed text.

## For the part that is missing

A proof that the blank tape reaches this tape cannot go visit by visit through the engine above: there are
1.6 × 10^11 of them. What this directory gives towards it:

- The rules `adder_runs.py` moves by are lemmas here, for a run of any length, and the addition is proved for any
  number of words over any tape of digits and markers (`Add.add_words`, with `Add.addm_ok` for the remainders).
  `Engine.mstep_sound` makes any one visit a computation, as it did this one.
- If the engines are right, the cells left of the head at the start of a visit are always digits and runs of
  markers over leading digits and the 1 of the left end (`cells its (hi ++ [S1])`). Theorem A assumes that shape,
  Theorem B shows it is needed, and a proof of reachability has to keep it as its invariant.
- `../CLOCK.md` argues on paper that the runs nearest the head, once they have come back, come back again. A
  Rocq statement of that over `addv` would let one period stand for all the visits it covers, as `adder_rs` does
  with its tables. Nothing of it is here.
