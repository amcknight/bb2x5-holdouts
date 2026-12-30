# `1RB---3RA2LA2RB_2LB3LA4LB4RA0RA`

BB(2,5) holdout. It halts.

- **Proved earlier by tonerio, in Lean 4, from the blank tape:**
  [tonerio/bb25-07-halt-certificate](https://github.com/tonerio/bb25-07-halt-certificate), commit `cec2b45`
  dated 15 December 2026. We learned of it after publishing this folder and have not built it.
- **This folder** is a second derivation, made without knowledge of that proof: an accelerated simulation
  from the blank tape to configuration C below, and a Rocq proof that C halts after at least
  2^324,754,193,177 steps. That the blank tape reaches C is simulated here, not proved.
- **The two agree.** The last tape of the Lean certificate (`data/exceptions.txt`, cut 162,377,096,645)
  equals C in everything it lists: 60 runs of `20`, the 59 digits between them and all 56 digits we kept.
  It does not list the `4 (20)^1` next to the head.

All code here was written and run by Claude (AI). No human has reviewed it.

## Configuration C

`(20)^n` is `20` repeated n times. `A>` is state A reading the cell to its right. `...` is about 2×10^11
cells we did not keep, each 0, 3 or 4, with `0^inf 1` left of them.

    ... 40300430344440304330034444043444040333333303404340434344 (20)^5 3 (20)^6 0 (20)^10 0 (20)^17 0 (20)^9 4 (20)^26 4 (20)^14 4 (20)^50 0 (20)^46 4 (20)^88 3 (20)^124 3 (20)^254 3 (20)^302 4 (20)^510 4 (20)^689 4 (20)^1019 4 (20)^1626 4 (20)^2364 3 (20)^3530 0 (20)^5176 4 (20)^8103 0 (20)^12379 4 (20)^17902 4 (20)^26578 0 (20)^40688 3 (20)^60592 0 (20)^91876 4 (20)^135238 3 (20)^203546 3 (20)^308670 4 (20)^460125 0 (20)^689859 0 (20)^1034110 4 (20)^1550850 4 (20)^2327797 3 (20)^3492676 4 (20)^5235109 0 (20)^7862849 0 (20)^11796019 3 (20)^17676042 3 (20)^26524446 4 (20)^39793387 4 (20)^59265103 0 (20)^89254356 0 (20)^134728677 4 (20)^203920306 3 (20)^312942153 4 (20)^452404548 3 (20)^673107217 0 (20)^988120076 0 (20)^1347436488 0 (20)^1955157834 0 (20)^3019357702 0 (20)^4009311021 4 (20)^4009311050 4 (20)^668218508 4 (20)^12027933085 4 (20)^24055866170 4 (20)^108251397763 4 (20)^162377096645 4 (20)^1 A> 0^inf

61 runs of `20`, 324,754,193,467 pairs in total.

## Rules

Left of the head is a base-3 number, most significant digit first: cells 3, 4, 0 are digits 0, 1, 2, and
`20` pairs sit between digits.

    A> 42  =>  <B 44        20 <B  =>  <B 42        3 <B  =>  4 A>        3 <A  =>  <A 2
    A> 44  =>  20 A>        A> 2   =>  3 A>         4 <B  =>  0 A>        4 <A  =>  2 B>
                                                    0 <B  =>  <B 2        0 <A  =>  1 B>

- `A> (42)^n` is a binary counter. It sends B left 2^n - 1 times.
- Each B adds 1 to the first digit it meets. A carry is doubled by every `20` it passes.
- `0 <A => 1 B>` writes a 1 inside the tape. The machine halts if A reads that 1 (A on 1 is the undefined
  transition). This is the mid-tape halt from the bbchallenge Discord thread of 13 October 2026.
- Nothing moves rightward past a digit: the head's behaviour right of a cell does not depend on the cells left
  of it until A reads that far. So the number is only needed modulo a power of 3.

## Simulation

A *visit* starts when A reaches a blank cell at the right end with only digits and `20` pairs behind it.
Visit v starts 4(v - 1) cells right of the start cell (checked by direct simulation for v ≤ 12). C is the
start of visit 162,377,096,646, at cell 649,508,386,580. The machine halts during that visit: it reads ten
of the 56 digits shown and halts on a 1 written 24 steps earlier.

The simulator (`engine/`, Rust):

- applies the rules to whole runs;
- keeps only the low digits of the number: 280 at visit 3,000, 56 left at C. Digits are used up when A reads
  them. It stops with an error if A would read past the kept digits;
- from visit 4.5×10^9, takes the 16 runs nearest the head from a table. Those runs repeat every 2·3^15
  visits, each longer by a fixed amount per period. It builds the table after three periods agree and
  simulates one by one every visit that reads below those runs. The table is sound because run lengths enter
  only as 2^r modulo a power of 3; that argument is on paper and not machine-checked.

Steps: at least 2^324,754,193,177 ≈ 10^(9.776×10^10) in the last visit (proved here). Each visit takes
about 4 times the previous one, so the total is of the same order. The Lean certificate proves at least
2^324,754,193,317 steps from the blank tape and estimates 5.34×10^97,760,753,406.

Tape at the halt: about 8.5×10^11 cells. Number of nonzero cells: unknown.

## Checked

1. **Halting visit.** From the tape at visit 162,309,279,187 the Rust simulator halts in visit
   162,377,096,646 with no table, a 9-run table and a 16-run table. A second simulator (Python, not included)
   halts in it from C. A step-by-step simulator, started from the Python simulator's tape inside that visit,
   halts 62,861,504 steps later on the same cell.
2. **Whole run again.** The nine segments between the tapes in `configs.txt`, from visit 3,000 to visit
   162,309,279,187, were rerun with a 15-run table. Each ends on the next tape.
3. **Rust against Python.** Same digits read through visit 10^7. Same tape after 300,000 visits from visit
   162,309,279,187. Same 11 halts in the same visits on 81 tapes with other digits.
4. **Rules against step-by-step simulation.** 13,299 small tapes, and the first 10^8 steps from the blank
   tape.

5. **Against the Lean certificate.** Its tape before cut 162,377,096,645 against C, as above.

## Not checked

- We have not built the Lean proof.
- The simulator's rules are tested, not proved. The run applies them over 1.6×10^11 visits.
- The exact step count and the number of nonzero cells.

## Files

- `configs.txt`: the tape at the start of eleven visits, from visit 3,000 (whole tape) to C. One per line:
  visit, tab, tape in the notation above. A simulator that gets from one line to the next confirms that
  segment. It must keep the number modulo a power of 3 or in full: carries run into the `...` cells.
- `tapes/`: the same tapes in the simulator's input format: `visit`, `state` (0 is A), `rightward`, `lead k
  ddd` (the k kept digits, as base-3 digits), then one line per run from the number towards the head: `left
  M n` is n pairs `20`, `left D k ddd` is k digits.
- `engine/`: the simulator. Needs only `cargo`.

      cd engine && cargo build --release
      ./target/release/adder ../tapes/visit_162377096646.txt 162377096646              # halting visit
      ./target/release/adder ../tapes/visit_162309279187.txt 162400000000              # last 68 million visits, 4 minutes
      ./target/release/adder ../tapes/visit_144200958553.txt 162309279186 out.txt 15   # one segment, 15-run table

- `rocq/`: the proof. Rocq 9.3.1 with Stdlib 9.2.0; `make` takes 15 seconds.

## Rocq

`Machine.v` (60 lines, no proofs) defines the machine, `step` and `halts_in`. `Tape.v` is C as a list of
runs, transcribed from `tapes/visit_162377096646.txt`. `Halt.v`:

```coq
Definition start (hi : list sym) : conf := mk A (flat tape_runs (hi ++ [S1])) S0 [].

Theorem halts_from_visit_162377096646 :
  forall hi : list sym, Forall digit hi ->
  exists t : N, halts_in t (start hi) /\ 2 ^ 324754193177 <= t.
```

`hi` is the `...` cells: any list of digits. `Print Assumptions` reports "Closed under the global context".
`rocqchk` reports no axioms.

`Blank.v` proves that with blank cells in place of `...` the machine never halts, so the digit hypothesis is
needed. `Rules.v`, `Add.v` and `Engine.v` are the lemmas. `Agree.v` checks `step` in `Machine.v`
against 20,000 steps of our step-by-step simulator from the blank tape.
