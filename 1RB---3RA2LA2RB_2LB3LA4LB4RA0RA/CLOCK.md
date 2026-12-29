# The clock of #07: what it can know of its runs

Machine: `1RB---3RA2LA2RB_2LB3LA4LB4RA0RA`. Written 2026-12-29. This is a proof on paper about the moves of
`adder_runs.py` (the table at the head of that file, without `keep`). That those moves are the machine's own
steps is tested there and is no part of this. Lemma 2 is tried from both sides by
`tests/bb2x5/test_adder_runs.py`, and its conditions are what `adder_rs/src/clock.rs` checks before it writes a
table; those runs check the writing, they are not the proof. What is left open is in section 4.

**Result.** Count the runs of markers from the head. The first j of them, with the digits between them, are the
*clock*. As long as the head stays above the lowest run of the clock, the clock can tell a run of r markers from
one of r + g in two ways only: a move finds the run at its end, or a number that was doubled r times comes to
digits of the clock. With u digits of the clock under the run the second cannot tell them apart when g is a
multiple of 2·3^(u-1), the order of 2 modulo 3^u. So a clock whose runs are longer by such amounts makes the
same moves, and what it passes down to the rest of the tape is a sum of parts `coef * 2^exp / 3^cut` with the
same `coef` and `cut` and each `exp` larger by a fixed amount. That is what lets the Rust engine skip the
visits that stay in the clock.

## 1. Where a length enters a move

The tape is runs, as `adder_runs.py` has them: left of the head DIGITS (k digits holding x), MARKERS r and CELL;
right of it ZEROS, WORDS n and CELL. A **length** is the r of a MARKERS or the n of a WORDS. Reading `Runs`,
a move uses a length in these places and in no other:

| where | what it does with the length |
|---|---|
| B going left onto MARKERS r | they become WORDS r |
| `_markers(r)`: after `_add`, at a `44`, when a 0 is put on a 2 | a run of r is put on the left, or joined to the MARKERS r' there: r + r' |
| `_pop_left` on MARKERS, `_pop_right` on WORDS, `_words` at a `44`, `_past_markers` | one is taken off. **If the length was 1 the run is gone**: the one test of a length there is |
| `_add(n)` | below |

`_add(n)` takes the number 2^n - 1 down the runs left of the head. At MARKERS r it is doubled r times. At
DIGITS (k, x) the run keeps (x + it) mod 3^k and the quotient goes on. It answers True when the quotient is 0,
or when it reaches the leading digits or the left end; it answers False, with nothing changed, when it comes to
a CELL, which it always does with something still to pass on.

Everything else a move looks at is the state, the way the head faces, the kind of the nearest run on each side,
the first-word mark of a WORDS, and digits.

## 2. Two tapes that differ in lengths

At the start of a visit let `base` be the place in `left` of the j-th MARKERS from the head, so the clock is
`left[base:]`. A **stretch** is the moves from there for as long as more than `base` runs are left of the head,
through as many visits as that takes: it ends when the lowest run of the clock is taken off.

**Lemma 1 (nothing comes up).** In a stretch no move reads or changes `left[:base]`, but that `_add` adds into
it, and no answer of `_add` depends on it.

*Proof.* A move acts on the nearest run of each side, and `left[:base]` is never nearest in a stretch. `_add`
goes down through everything but answers False only at a CELL. A visit starts with no CELL on the left but the 1
of the left end, which `_add` does not refuse, and a CELL is only ever put on the near end. ∎

Now take tapes S and S' at the start of a stretch: the same state, the same clock but that each of its MARKERS
is longer in S' by some g ≥ 0, its **growth**, and anything at all under the clock in each. Carry the growth
along the moves of S by the table of section 1: a length that is moved keeps its growth, lengths that are joined
add theirs, taking one off changes nothing, and a new run has growth 0.

**Lemma 2 (lengths are felt at their ends and as powers of 2).** Suppose that in the stretch of S

- (a) every run found at its end (length 1, and one is taken off) has growth 0;
- (b) in every `_add(n)` that answers True, n has growth a multiple of 2·3^(u-1), and so has every MARKERS that
  the number goes by before it is 0, where u is the number of digits in the runs of the clock under it (for n,
  under the head; nothing is asked when u = 0);
- (c) in every `_add(n)` that stops at a run of the clock with quotient 0 while a CELL is under that run, n and
  every MARKERS gone by have growth 0.

Then S' makes the same moves as S to the end of the stretch: the same state, the same kinds of runs and the same
digits in the clock and right of the head, every length longer by its growth. So S' does not halt in the
stretch unless S does.

*Proof.* By induction on the moves. Before a move the two are the same but for lengths. Which move is made and
how it branches rests on things that are the same, and on a length only through "is this run at its end". By
(a) a run at its end in S has the same length in S'; a run not at its end in S is no shorter in S'. So the move
is the same, and outside `_add` it leaves the two the same but for lengths, which carry their growth.

For `_add(n)`, let m and m' be the numbers of S and S' as they come to a run with u digits of the clock in it
and under it. Claim: m' ≥ m and m' ≡ m modulo 3^u. If S stops with quotient 0, let it go on with 0, which
changes nothing; no condition is needed from there, because 0 stays 0.

- At the start m = 2^n - 1 and m' = 2^(n+g) - 1, so m' - m = 2^n (2^g - 1), which is not negative and by (b) is
  a multiple of 3^u.
- At MARKERS r with growth g: m' 2^(r+g) - m 2^r = (m' - m) 2^(r+g) + m 2^r (2^g - 1). Both parts are not
  negative; the first is a multiple of 3^u by the claim and the second by (b), or because m is 0.
- At DIGITS (k, x), where k ≤ u: x + m' ≡ x + m modulo 3^k, so the run keeps the same digits; and the
  quotients differ by (m' - m) / 3^k, which is not negative and a multiple of 3^(u-k), the digits under it.

So every digit of the clock ends the same. The answers are the same too. If S came to a CELL, S' came to it
with no less, so both answer False and change nothing. If S stopped with quotient 0 above a CELL, then by (c)
m' = m all the way and S' stopped there. Otherwise no CELL is under where S stopped or went out of the clock
(Lemma 1), and both answer True. ∎

**Lemma 3 (what is passed down).** In an `_add(n)` of a stretch, let M and D be the markers and the digits in
the clock under the head, and for each run of digits of the clock, changed from x to x'', let M_i be the
markers of the clock under it and D_i the digits in it and under it. What leaves the lowest run of the clock is

    (2^n - 1) 2^M / 3^D  +  the sum over those runs of  (x - x'') 2^(M_i) / 3^(D_i)

*Proof.* The quotient at a run of k digits is (x + m - x'') / 3^k exactly; multiply out down the clock. ∎

In S' the same formula holds with the same x, x'', D and D_i (Lemma 2), and each exponent, being a sum of
lengths, is larger by the sum of their growths.

## 3. What a table rests on

`clock.rs` follows three tapes T0, T1, T2, each a period of 2·3^(j-1) visits on from the one before, stretch by
stretch, a stretch being the visits from one that goes below the clock to the next. It writes a table only if

1. at the start of every stretch the three clocks are the same but for runs that grow by as much each time;
2. every length that (a), (b) or (c) speaks of, logged on each tape where it is used, is at the same place in
   the three logs and grows by as much each time, and that growth is 0 for (a) and (c) and a multiple of
   2·3^(u-1) for (b).

A logged length's growth from T0 to T1 is its carried growth for as long as T1 has done what T0 did, and by
Lemma 2 that is up to the first length that fails 2. So when 1 and 2 hold, the conditions of Lemma 2 hold for
S = T1 and S' any tape whose clock at the start of the stretch is that of T1 with each run longer by m times
its growth, for every m ≥ 0: 0 stays 0 and a multiple stays a multiple. Such a tape therefore makes the moves
of T1 through the stretch. None of the visits in it halts; when the head gets below the clock, the state and
what is right of the head are as T1 had them, each WORDS longer by m times its growth; and what was passed down
is Lemma 3's parts with each exponent larger by m times its growth. Those are the three things the table gives.

The Rust engine leaves an addition owed at a run of digits and carries it further later. It logs a length when
the number does go by it; nothing under an owed number changes meanwhile, so the length and the digits under it
are those of the moment the addition was made.

## 4. What is not shown here

1. That the clock is again "T1's, each run longer by m times its growth" after a visit that went below it. That
   depends on what is under the clock. `clock.rs` compares it after every such visit and stops if it is not.
2. That the clock ever does come back with its digits as they were. It has, for every j and tape tried, after
   2·3^(j-1) visits, which is the order of 2 modulo 3^j, and with one factor of 3 more in every growth than
   (b) asks. Lemma 2 says only that a clock which has come back so once does it again; why it comes back, and
   why then, is open.
3. That (b) is needed as well as enough. In the test a run longer by a third of its order (half, under one
   digit) does change the moves, for every run tried; that is a test.
4. That the Rust engine makes these moves (it carries remainders and owes additions; tests/bb2x5 hold it to
   the Python engine), and that these moves are the machine's steps (tests/bb2x5, against `beaver.tm`).
