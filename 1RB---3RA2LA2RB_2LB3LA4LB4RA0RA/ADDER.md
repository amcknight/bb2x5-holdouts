# #07: a number in base 3, a lottery, and a halt

`1RB---3RA2LA2RB_2LB3LA4LB4RA0RA` is one of the 35 informal BB(2,5) holdouts (wiki revision of 10 December
2026). This page is everything we have on it. The files: `adder.py` (the machine as a number and a program),
`adder_visits.py` (the table of all its moves), `adder_runs.py` (the same on a tape of runs, the engine in
Python), `adder_rs` (that engine in Rust, with a table for the runs nearest the head), `adder_chain.py` (the
deep run made again from its kept tapes), [CLOCK.md](CLOCK.md) (what a table may skip, proved), the tests
in `tests/bb2x5`, and for people outside [ADDER_CLAIM.md](README.md) (the claim in the thread's notation
and how to check it), which `adder_bundle.py` packs with the tapes and the engine into one folder that
stands alone.

## The claim

**By our engines the machine halts, in visit 162,377,096,646.** A *visit* begins each time state A arrives at
the right end with nothing behind it but the number and its markers. That is every second time A arrives on a
cell the head has never been on, and visit v begins on the cell 4(v - 1) places right of the start (held to
the runner to visit 12), so this one begins on cell 649,508,386,580. Nobody outside has checked this, and until someone
with an engine of their own finds the same it is a claim and #07 is not decided.

- At the start of that visit there are 61 runs of markers left of the head, 324,754,193,467 markers in all,
  the longest of 162,377,096,645. Left of them are the leading digits, of which the low 56 are known; there
  are about 2×10^11 of them (to visit 3,000 they number log 2 / log 3 of the markers, less a few). So the
  tape at the halt has about 8.5×10^11 cells, and how many of them are not 0 is not known.
- The visit is a draw like the 69 before it since visit 196. It begins as every even visit does, by
  counting through the 162,377,096,645 markers of the longest run as a binary counter, each count adding one
  to the number behind, and what is carried out of a digit there is doubled by every marker it passes. Then
  the head works its way left through all the runs (649,508,386,934 cells; the last 62,861,504 steps, which
  the runner followed, are three a cell), reads ten of the 56 digits, and halts in state A on a 1 that it
  wrote 24 steps before.
- **The last visit is proved in Rocq** ([rocq/](rocq/README.md)): from this tape, with any digits whatever
  left of the 56 and the 1 of the left end beyond them, the machine halts, after at least 2^324,754,193,177
  steps. No axiom, nothing admitted. It also proves that with blank cells in place of those digits the
  machine never halts: the addition carries out of the 56 and must find digits there. That the blank tape
  comes to this tape is not proved; it is the engines' run.
- The steps are not counted exactly. The addition of the last visit alone is at least 2^324,754,193,177 of
  them (proved, above), which is 10 to the power 9.776×10^10, a number of some 98 thousand million digits;
  each visit costs about four times the one before (the runner, visits 1 to 14: 34, 98, 186, 458 ...
  112,665,326 steps), so the whole run is of that order, about 4^v. An earlier state of this page said 2^v
  from a count of the runner's arrivals at the right end, two of which make one visit; that was wrong.

## Making it again

    python -m experiments.bb2x5.adder_chain --jobs 3
    python -m experiments.bb2x5.adder_runs 162377096646 --load experiments/bb2x5/adder_rs/tapes/visit_162377096646.txt
    python -m pytest tests/bb2x5 -q

The first follows each tape kept in `adder_rs/tapes` to the next and the last to the halt, with a table of 15
runs where the run that found the halt used 16 (`--runs 0` for no table at all; that is 150 hours of one
processor, and the links are independent). The second is the halting visit alone by the Python engine. The
tapes are text: the visit about to begin, the state, the low leading digits, and a line for each run from the
leading digits towards the head (`adder_runs.Runs.dump`).

## What has been checked, and what it rests on

- **Without the table.** From the tape 67,817,459 visits before the halt (`tapes/visit_162309279187.txt`)
  the halt comes in the same visit one visit at a time, with a table of 9 runs, and with the table of 16 that
  found it.
- **The Python engine.** Loaded with that tape (`adder_runs.py --load`) it has the same tape as the Rust
  engine 300,000 visits on, run for run; loaded with the tape of the halting visit it halts in it, after 768
  moves.
- **The machine itself.** By the runner, from the Python engine's tape after 300 of those 768 moves (the
  20,953,801 cells left of the head and a million from it on), it halts 62,861,504 steps later on the same
  cell, never leaves those cells, and leaves them as the engine has them. `tests/bb2x5/test_adder_runs.py`
  has this from move 500, and `test_adder_rs.py` the halt by both engines.
- **The way there.** The Python engine made the tape at visit 3,000, with 280 leading digits kept. The Rust
  engine went on one visit at a time to visit 4.5×10^9 (a copy with 520 digits kept had the same draws to
  2.5×10^9, and the Python engine to 10^7), and from there with a table of 16 runs, each table checked as
  [CLOCK.md](CLOCK.md) asks and the first, second, fourth, eighth ... period after it followed a second
  time one visit at a time. A second run one visit at a time from visit 3,000 has the same draws as far as
  it has come (visit 1.4×10^10).
- **The run made again.** Each kept tape followed to the next with a table of 15 runs (`adder_chain.py`),
  from the Python engine's tape at visit 3,000: all nine links to the tape 68 million visits before the halt
  hold, the first two of them over visits the first run made one at a time, the other seven over visits it
  made with a table of 16. The tenth link, from there to the halt, is the first item above.

What it rests on, and nothing has checked from outside: that the tape at the start of the halting visit is
the machine's. That is 1.6×10^11 visits of the engines' moves. Each move is a rule held to the runner by tests
on small tapes, and none is proved. The table's skipping is proved ([CLOCK.md](CLOCK.md)) given those moves,
and that the clock is as the table says after each visit below it is checked at every such visit. Keeping
only the low leading digits is exact by a test and by the look of the rules (nothing passes from a digit to a
lower one), and not by a proof.

## The machine as a number and a program

`adder.py` and `adder_visits.py`. DeepMind's Lean files leave this machine out ("no closed formal reduction
yet"). A loose shape costs four lines: a cell right of the head was last written by an instruction that moved
left, those are A3, B0, B1 and B2, and they write 2, 2, 3 and 4. The tight shape: left of the head is a
number, written with 3, 4, 0 for the digits 0, 1, 2 in base 3 and the pair `20` for a marker; right of it is
a program, `2` (put a digit 0 at the end), `44` (put a marker) and `42` (add one, then put a marker). Adding
one to a number that ends in a marker adds one twice to what is left of the marker, so r markers multiply by
2^r. These rules were held to the runner on every number of up to 4 tokens before every program of up to 3
instructions (13,299 tapes); the model agrees with the runner at every new cell of the first 1e8 steps, and
on 1,105 made-up tapes of which 654 halt.

*The right end has no rule of its own.* All the machine's moves fit a table of 18 rows (`adder_visits.TABLE`,
each row held to the runner): 11 for what A does with the one or two cells it reads, 5 for B carrying an
addition left, and 2 that halt. A going left reads a cell and the row for that cell applies; the only rows a
program never uses are those for 3 (a digit 0 becomes the instruction for one, and A goes on left) and for 0.
From them, three lemmas and a rule: a visit adds one left of its last run of markers and sets off left with
seven fixed cells behind it; it passes digits 0 and markers; at a digit 1 it adds one to the left and runs
the program back to the right end. `adder_visits.visit` computes the next number by this rule for every
visit that meets a digit 1 before a digit 2. On visits 3 to 299 it gives the model's number at all 149 odd
visits and at 70 of the 148 even ones, and never another number; the other 78 meet a digit 2 first, and
those the model follows and no rule here covers.

*Odd visits stop at once.* The digit left of the last run of markers is 0 at an odd visit and 1 at an even
one, the visit adds 2^(v-1) there, which is 1 or 2 mod 3, so at an odd visit it finds a digit 1 straight
away. Only an even visit goes further left.

*The value.* With V(N d) = 3 V(N) + d and V(N M) = V(N) / 2 the instructions are V -> 3V, V/2 and (V+1)/2,
and for x the value of the number left of the last run of markers, x' = x/2 + 5 * 2^(v-2) + k: k = 0 at every
odd visit (149 of 149), k = 2 at 50 even visits, among them every one that stops at the first digit left of
the second run, and other values when it goes further. So x / 2^v returns to 5/6: it stood at 0.8333 at
visits 16 and 24, fell to about 0.5 after each of those went deep, and was back within three visits; after
visit 30 it never left 0.8333 up to visit 120. The value is a recurrence and carries almost nothing. What
decides a halt is how that value is spread over the digits, and for that we have no formula.

*Where it halts, corrected.* An earlier version of this note said a halt needs A to go left through the
whole number to the 1 at the left end, and priced that at about 1,100 bits. That was wrong, and the same
mistake is on record in the Discord thread about this machine (legionmammal978 and prurq, 13 October 2026),
where two other analyses made it. A going left onto a digit 2 writes a 1 there when the cell to its right is
a 3 or a 4, and halts if it comes back onto that 1. A few digits decide this wherever they stand: with
fourteen digits 1 guarding the left end, 22 of the 729 values of the six digits right of the guard halt, 6
of them within 240 steps (`tests/bb2x5/test_adder_visits.py`). The left end is not what protects the
machine.

## A lottery

*So it is a lottery, and its draws are counted.* A draw is an even visit that gets left through every run
of markers and reads at least one of the digits before the first marker. `adder_runs.py` keeps the tape as
runs (a run of digits is one number, a run of markers one count) and is held to the runner on every tape of
four cells and to `adder.py` visit by visit; it follows 20,000 visits in 8 seconds. In 300,000 visits it
finds 33 draws after the 30th visit, about 3 for each doubling of the visit number from 256 on (5, 5, 3, 1,
4, 3, 2, 3, 4, 1 in the ten doublings to 262,144), all at even visits. The runs of markers a draw must pass
grow from 9 at visit 196 to 28 at visit 281,478, and the digits read at a draw were 1 or 2 in more than
half the draws and up to 12.

*The chance at a draw.* At each of the 28 draws of the first 20,000 visits we put every value in place of
the last six leading digits and ran the visit: 558 of 20,412 halt, 3 in 100, and between 6 and 67 of 729 at
a single draw. So if those digits are as good as random the machine halts with certainty, and half the time
within about 25 more draws, which at 3 draws a doubling is near visit 10^8; it needs about 5 cells
a visit and about 4^v steps to reach visit v. The thread's figure is of the same kind and larger ("about 10^11
symbols and 10^10^9 steps", then "the median could be 10^15 steps or more"); we do not know what makes the
difference. Ours is an estimate under one assumption (the low digits before the first marker, at a draw, are
equidistributed among the values tried), and that assumption is not tested yet.

*Is the chance real?* A machine expected to halt has turned out not to before, so the assumption was put
to three tests. (1) Over the first 20,000 visits the last two leading digits take each of their nine values
between 1,038 and 1,165 times at odd visits and between 1,075 and 1,136 at even ones, and so does their
change from one visit to the next. (2) Tapes like the true one: the tape at visit 100 with other digits in
place of six of the single digits between its runs of markers, 300 of them, each followed to visit 2,000
(`adder_runs.siblings`). These have their draws at other visits and make their own leading digits on the
way. 78 of the 300 halt, after 2,556 draws in all: 3 in 100 at a draw, the figure the substitution gave.
So nothing in how the machine makes its digits keeps a draw away from the halting patterns. (3) The true
tape has come through 33 draws, and at 3 in 100 that happens 4 times in 10. What is left of the doubt is
that the true tape is special among its like, for which we know no reason, and that somebody has already
run it further than we have and said nothing.

*Only a deep reading can halt.* The substitution again, at the 39 draws between visits 100 and 10^6, this
time recording how many leading digits A read: of 28,431 tapes 789 halt (3 in 100, as before), and none of
the 21,060 that read four digits or fewer. Exactly 1/3, 2/9, 1/9 and 2/27 of the tapes read one, two, three
and four digits, so the last four digits seem to decide it, and 20 of every 27 readings are that short. Of
the 7,371 deeper readings 1 in 10 halts (301 of 4,008 that read five to seven digits, 488 of 3,363 that
read eight or more). The true tape matches in how often
it reads deep: 16 of its 61 draws since visit 196 read five digits or more, 7 in 27 of them. So what counts
is a deep reading, about 0.8 for each doubling of the visit number at 1 chance in 10: 1 in 4 of halting in
each further factor of ten in the visit number.

*Tapes like the true one, deep.* The tape at visit 3,000 with other digits in place of six of the single
digits between its runs of markers, 240 of them (`adder_runs.sibling_tapes`), each followed by `adder_rs`
to visit 10^7. 120 halt and 120 arrive: 10 have halted by visit 10^4, 50 by 10^5, 90 by 10^6. There are
4,087 draws in all, so 3 in 100 at a draw once more, now measured out to visit 10^7. The draws are fewer
than the true tape's: the 120 that arrive had between 10 and 39 draws on the way, 22 in the middle, where
the true tape had 35. So for such tapes it is about 2 draws a doubling and 1 chance in 5 of halting in each
factor of ten, a little under the 1 in 4 above, and half of them were still running at visit 10^7, where they were left. The true
tape at visit 10^9 is in the company of about a third of its like, by that rate; it has had more draws
than most and come through them.

*A lottery that halts has a half-life.* With a chance at each draw that does not shrink, "never halts"
has chance 0 under the assumption and a margin in bits says nothing. What can be said: 2.9 in 100 a draw
(the tapes like the true one) and 2 to 2.6 draws a doubling (those tapes, and the true one so far) is a
half-life of 9 to 12 doublings of the visit number; from visit 4.6×10^9 that puts the median halt between
visits 2×10^12 and 1.5×10^13, and having come through the 63 draws so far has chance 1 in 6.5.
The halt came at visit 1.6×10^11, 5.1 doublings on and 7 draws later: sooner than the median, as it
would be 3 times in 10 by that half-life.

## The engines

*What would settle it.* A draw reads only the low end of the leading digits, and what is carried into them
comes from the right, so a digit further left should matter only when a visit reads that far. Tested: cut
the leading digits down to their last 60 at visit 2,000 and follow both tapes to visit 20,000. The ten
draws fall at the same visits and read the same digits, everything right of the leading digits is the same
cell for cell, and the two tapes agree on 60 leading digits less the 39 the draws read: a draw uses up the
digits it reads and nothing else is lost (`tests/bb2x5/test_adder_runs.py` has this from visit 300 to
1,000). So an engine that keeps only the last few hundred leading digits, and takes what is carried modulo a
power of 3, is exact until the draws have read them all, with numbers of fixed size. It could be run to
visit 10^9 and beyond: far enough to meet the halt if the estimate is right.

*Run deep (29 December).* `adder_runs.py --keep` is that engine, at 1,400 visits a second.
`experiments/bb2x5/adder_rs` is the same in Rust with one idea more: an addition is left owed at the first
run of digits it comes to and carried further only when that run is read or changed, so a visit that turns
round at once costs a few additions of remainders. It does 250,000 visits a second, and
`tests/bb2x5/test_adder_rs.py` holds it to the Python engine: the same draws and the same tape after, the
same stop when the kept digits are used up, and on 81 tapes like the true one the same 11 halts in the same
visits. From the tape at visit 3,000 with 280 leading digits kept it went one visit at a time to visit
4.5×10^9, through 48 more draws that read 193 digits between them (two of them 18 digits each). A second
copy that keeps 520 digits had the same draws as far as it was taken (visit 2.5×10^9), and the Python engine
the same through visit 10^7, where it ended. From the tape at visit 4.5×10^9 + 1 the table engine (below)
went on through six draws more (visit 7,704,706,554 reading 15 digits, visit 14,120,463,642 reading 1,
visit 44,416,742,910 reading 11, visits 85,197,894,942 and 85,726,262,802 reading 1 each, and visit
103,667,591,536 reading 2) to the halt in visit 162,377,096,646, with 56 leading digits still kept of the
280: a draw uses up the digits it reads. The tapes it wrote on the way are in `adder_rs/tapes`, and `adder`
goes on from any of them.

*The runs nearest the head keep time.* Count the runs of markers from the head; at visit 10^8 there are about 45,
each about 0.7 times as long as the one nearer the head. Two things found by following the tape, tested
and not proved (`tests/bb2x5/test_adder_runs.py`). (1) Nothing under the j-th run ever changes what is
nearer the head: put another digit under it and the j - 1 runs nearer the head go on exactly as before,
through visits that go below and come back. The thread's "information only travels leftward" holds at
every run, not only at the leading digits. (2) The first j runs and the digits under them do the same
thing again every 2·3^(j-1) visits, each run only longer by a fixed amount (seen for j = 4 to 10; the
first three have periods 1, 2 and 6). So whether a visit gets below the j-th run is a question about the
visit number modulo 2·3^(j-1): it gets into at least 4, 5, ... 11 runs in 4 of every 6 visits, 21 of 54, 46
of 162, 101 of 486, 220 of 1,458, 482 of 4,374, 1,012 of 13,122 and 2,118 of 39,366, about 2.2 of the three
visits that lie over each one that got a run less deep, and from 7 runs on only in even visits. This is the
"Cantor condition" of the thread, as a set of visit numbers. A draw is a visit in all of these sets at
once, and with 0.7 a run and 1/0.7 as many runs for each factor in the visit number that is a steady
number of draws for each doubling, which is what was counted.

*What that is good for.* For a proof: the machine comes apart into a clock (the runs nearest the head,
periodic, needing no knowledge of the rest), the young runs next to the leading digits, which have not
lived one period yet, and the leading digits, which only receive. A reduction would state (1) and (2) as
lemmas and leave a question about the leading digits at the visits of a set given by arithmetic. For
speed: the engine spends nearly all its time on the first ten or so runs, redoing what it did a period
before. With the first j runs taken from a table over one period, only the visits that get below them
need following, 1 in 27 for j = 11 (118,098 rows) and 1 in 39 for j = 12; what the table must hold is what
the block passes down, as a few powers of 2 with exponents that grow by a fixed amount each period. One
tape cannot be shared among processors, since every visit starts from the one before; what can be shared
is many tapes like the true one, and the making of the table.

*The table engine (29 December).* It is written: `adder_rs/src/clock.rs`, and `adder TAPE LAST OUT RUNS`.
What the clock passes down in a visit is a sum of parts c·2^e/3^t, one for each addition that comes to a
run of the clock and one for each digit of the clock an addition changes, and a period later the same
parts come with e larger by a fixed amount. So the table keeps, for each stretch of visits between two
that go below the clock, one number for each of those amounts (j - 1 of them), and a stretch costs that
many multiplications whatever its length. A visit that goes below is followed from the moment it gets
there (its way down through the clock is in the table too) to its end, and then the clock must be what
the table says or the run stops. Nothing is taken on trust that can be checked: a table is written only
where three periods one after another agree in every part kept (the runs, where each visit that goes
below gets there, every part passed down and its growth), and the first, second, fourth, eighth ...
period after that is followed a second time one visit at a time and must end on the same tape. What
no run checks in the other periods is that no skipped visit halts and that the clock goes through them
as before; that is the lemma of CLOCK.md. Held to the plain engine: the same draws and the same tape after
1.7×10^9 visits from the tape at 2.5×10^9 with j = 13 (and the same from the Python engine at small j in
the tests); on the 240 tapes like the true one, with j = 9, the same 120 halts in the same visits, 77 of
them while a table was in use, and the same draws on the 120 that did not halt.
The clock is not periodic from the start: a run must have lived a few periods first, and until then the
three periods differ and no table is written (j = 9 from visit 3,000: the first try fails, the second
holds). Speed, past visit 4.5×10^9 where the plain engine does 250,000 to 350,000 visits a second (the
binary of the deep run, and the present one): 2.6 million with j = 13 and 6.4 million with j = 16 (a
period of 28,697,814 visits, 219,618 of them below the clock, 1 in 131; the table takes about ten minutes
to write and 1.2 GB), so 18 to 25 times. Most of the time left is in the followed visits after they get
below the clock (three quarters of it at j = 11), and much of that must be their way back up through the
clock, which is the clock's own doing as well and could come from the table; but the engine counts runs,
and on the way back the place where the clock ends is a cell inside a run, so the tape has to be cut
there first. The eight draws since visit 2.5×10^9 read 1, 12, 15, 1, 11, 1, 1 and 2 digits (69 draws since
visit 196, 19 of them of five digits or more), so still none of 6 or 7. From visit 3,000 to 1.4×10^10 the 50
draws read 1 digit
19 times, 2 digits 14 times, 3 to 7 digits 6 times (where tapes like the true one would give 16) and 8 or
more 11 times (where they would give 6): fewer middling readings and more very deep ones. For so few
middling ones alone the odds are 1 in 1,400, but the bins were chosen after looking, so this too is a
thing to predict and not a finding: of the next 30 draws the tapes like the true one say 10 read 3 to 7
digits, and the true tape so far says 4. The first four of those 30, to visit 1.4×10^11, read 11, 1, 1 and 2, and the fifth read 10 and halted: too
few to say anything, and the true tape has no more draws to give.

*Why the clock keeps time, and what a table now rests on.* The period 2·3^(j-1) is the order of 2 modulo
3^j. A run of r markers multiplies what passes it by 2^r, and a digit k places further down feels a
number only modulo 3^k; so u digits of the clock cannot tell 2^r from 2^(r+g) when g is a multiple of the
order of 2 modulo 3^u, which is 2·3^(u-1). That is now a lemma with a proof
(`experiments/bb2x5/CLOCK.md`): while the head stays in the clock, the clock can tell a run from a longer
one only when a move finds the run at its end or when a number doubled that many times comes to digits of
the clock, so a clock whose runs are longer by amounts its digits cannot feel makes the same moves, and
passes down the same parts with larger exponents. It is tried from both sides on the Python engine
(`test_the_clock_feels_the_length_of_a_run_only_as_a_power_of_2`): each run longer by exactly its order,
the same moves through several visits; any one run longer by a third of its order, not the same; the run
nearest the head longer at all, not the same. And the builder no longer asks this of the runs at the
start of a period only: tape.rs logs every length a move finds at its end or a number is doubled by, with
the digits of the clock under it, and a table is written only if each grew from period to period by
nothing the clock could feel. The tables of 5, 9, 13 and 16 runs on the true tape pass; those of 5 and 9
would with one factor of 3 more asked of every growth, and not with two. For j = 13 the runs grow in a period of
1,062,882 visits by 0, 1,062,882 (the second run gains a marker every visit), 708,588, 157,464, 78,732,
4,374, 26,244, 26,244, 19,764, 12,798, 8,820, 6,468 and 4,406.
So for a table that is written, "the clock goes through the skipped visits as before and none of them
halts" is proved from the moves of the engine, and fact (1) is checked as the run goes: after every
followed visit the clock is compared with the table. What a table run still rests on without proof is
that the Rust engine makes the moves of the Python one and that those are the machine's steps, both held
by tests. What is open about the clock itself is why it comes back at all, and after 2·3^(j-1) visits:
the lemma says a clock that has come back once comes back again, not that it must. That, and fact (1),
and the moves against the machine, are what stand between #07 and *reduced*.

## Written before the halt

These two paragraphs are from 28 and 29 December, while the run was going, and are kept as they were: they
say what we then expected and where we were looking for a reason it had not halted.

*What the run said at visit 10^9.* Coming through these 61 draws has chance about 1 in 5 on the estimate, and 1 in
4 given the depths the true tape happened to read. That is no evidence of anything by itself, but it is
the direction the doubt of the last paragraph points in, and every further factor of ten without a halt
multiplies it by 3/4. If #07 is still running at visit 10^10 the chance is near 1 in 9, and the estimate
should then be treated as in question and the true tape's digits looked at for what keeps them from the
halting patterns. A halt found by the run would be a claim, not a result, until the second engine and the
rules are checked (rule 6 of the status note).

*Where a protection would have to live.* That #07 is still running was to be expected whatever the truth:
a holdout is what is left after everybody's fast simulators, so a lottery that pays within reach is not on
the list, and the thread's "about 10^11 symbols" is near visit 1.9×10^10 at our 5.3 cells a visit, which
may be how far it has been followed already. The tapes like the true one say where to look. By (1) of *The runs nearest the head keep time*
they have the true tape's runs near the head exactly, for ever, and differ only in the young runs next to
the leading digits and in those digits; and they halt. So nothing in the clock protects the true tape,
and anything that does is a relation between its young runs and its leading digits that the blank tape
set up and a changed digit breaks. Two things looked at for it. Every one of the 78 halts among 300 such
tapes is the same event, A coming from the right to a digit 2 that stands just right of a 1 the machine
wrote, and there is no nearer miss to count: A meets a digit 1 there 7 times and a digit 2 there 74 times
by the leading digits, so the true tape cannot be seen to come close. And the true tape's draws read 1,
2, 3, 4 and 5 digits about as often as the others' do, but never 6 or 7 in 61 draws (the others: 8 draws
in 100, so 1 chance in 150) and 12 or 18 five times (expected once). Seen after looking, so it is a thing
to predict and not a finding: if the next twenty draws again have no 6 or 7, it is one.
