//! The runs of markers nearest the head, from a table.
//!
//! Count the runs of markers from the head. Two things were found by following the tape (adder_runs.py, and
//! tests/bb2x5/test_adder_runs.py): nothing under the j-th run changes what is nearer the head, and the first j
//! runs with the digits under them, the *clock*, do the same thing again every 2 * 3^(j-1) visits, each run
//! only longer by a fixed amount. Neither is proved, and the second holds only once the clock has settled, so
//! `build` takes neither on trust: it follows three periods side by side and writes a table only if they agree
//! in every part it keeps.
//!
//! What three periods that agree say of the periods after them is CLOCK.md, beside this crate. The clock can
//! tell a run of r markers from a longer one only when a move finds the run at its end, or when a number that
//! was doubled r times comes to digits of the clock; and u digits cannot tell 2^r from 2^(r+g) when g is a
//! multiple of the order of 2 modulo 3^u, which is 2 * 3^(u-1). tape.rs logs every length so used (`Felt`),
//! and `keeps_time` asks of each that it grew from period to period by nothing the clock could feel. Then
//! every later period makes the same moves for as long as the head stays in the clock: that is proved there.
//!
//! Most visits never get below the clock. All they do to the rest of the tape is pass a number down to the
//! run under the clock, and that number is a sum of parts `coef * 2^exp / 3^cut` (tape.rs logs them): an
//! addition of 2^n - 1 that comes to a run of the clock, and each change of a digit of the clock that an
//! addition causes. A period later the same parts come again with `exp` larger by a fixed amount, its *class*.
//! So for each stretch of visits between two that go below the clock the table keeps one number for each
//! class, and what the stretch passes down in a later period is those numbers, each times a power of 2 that
//! depends on the period alone, added up and divided by 3^RESERVE.
//!
//! A visit that does go below the clock first goes down through it, and that too is the clock's own doing:
//! what it passes down on the way is in the same numbers, and the table keeps what stands right of the head
//! at the moment nothing of the clock is left of it. From there tape.rs follows the visit to its end, and
//! then the clock must be what the table says or the run stops.
//!
//! The visits the table skips are not followed, so nothing checks them as the run goes. That the clock goes
//! through them as it did, and that none of them halts, is CLOCK.md's lemma with what `keeps_time` found. The
//! periods main.rs follows a second time one visit at a time (`due`) try this file and tape.rs, not the lemma.

use crate::num::Num;
use crate::tape::{Event, Felt, Left, Log, Right, Step, Stop, Tape, RESERVE, STILL};

/// A run, and how much longer it is a period later.
type Part<Run> = (Run, u64);

/// A run that can be longer a period later: its length if it has one, and the same run longer.
trait Grows: Copy + PartialEq {
    fn length(self) -> Option<u64>;
    fn longer(self, more: u64) -> Self;
}

impl Grows for Left {
    fn length(self) -> Option<u64> {
        if let Left::Markers(r) = self { Some(r) } else { None }
    }
    fn longer(self, more: u64) -> Left {
        if let Left::Markers(r) = self { Left::Markers(r + more) } else { self }
    }
}

impl Grows for Right {
    fn length(self) -> Option<u64> {
        match self {
            Right::Words { n, .. } => Some(n),
            Right::Zeros(_) | Right::Cell(_) => None,
        }
    }
    fn longer(self, more: u64) -> Right {
        match self {
            Right::Words { n, first } => Right::Words { n: n + more, first },
            Right::Zeros(_) | Right::Cell(_) => self,
        }
    }
}

/// What a visit said: its number, the leading digits kept, how many were read, the runs of markers.
pub type Seen<'a> = &'a mut dyn FnMut(u64, (u32, u32, usize));

/// A visit that goes below the clock, and the visits since the one before it.
struct Crossing {
    phase: u64,
    /// What the visits since the last crossing pass down, and this one on its way down through the clock, for
    /// each class, times 3^RESERVE.
    gap: Vec<Num>,
    /// Where the head is when nothing of the clock is left of it any more, and what is right of it then.
    state: usize,
    rightward: bool,
    right: Vec<Part<Right>>,
    /// The clock after the visit.
    after: Vec<Part<Left>>,
}

/// A tape in a visit that has come below the clock, with what the visit began with.
struct Below {
    lead: u32,
    runs: usize,
    /// Whether it did come below: if not, the visit has ended.
    came: bool,
}

pub struct Clock {
    runs: usize,
    pub period: u64,
    /// The clock at the first visit of a period.
    start: Vec<Part<Left>>,
    crossings: Vec<Crossing>,
    /// What the visits after the last crossing of a period pass down.
    tail: Vec<Num>,
    /// For each class, how much larger its exponents are a period later.
    classes: Vec<u64>,
    /// Periods since the one the table was written from.
    periods: u64,
}

/// What a visit said of itself (tape.rs).
type Said = (u32, u32, usize);

/// Three tapes, each a period on from the one before; the last is the true one.
type Tapes = [Tape; 3];

/// What was made if three periods agreed, or where they did not.
type Agreed<T> = Result<Result<T, String>, Stop>;

const FEW: Stop = Stop::Unknown("fewer runs of markers than the clock has");
const BROKEN: Stop = Stop::Unknown("the runs nearest the head are not what the table says");

fn logging(tape: &mut Tape, runs: usize) -> Result<usize, Stop> {
    let base = tape.run_from_head(runs).ok_or(FEW)?;
    let log = tape.log.get_or_insert_with(Log::default);
    (log.base, log.low) = (base, usize::MAX);
    Ok(base)
}

/// Follow one visit with the log on: whether it stayed in the clock, and what it said.
fn follow(tape: &mut Tape, runs: usize) -> Result<(bool, Said), Stop> {
    let base = logging(tape, runs)?;
    let said = tape.visit()?;
    let stayed = tape.run_from_head(runs) == Some(base) && tape.log.as_ref().is_some_and(|log| log.low > base);
    Ok((stayed, said))
}

/// Follow one visit with the log on until nothing of the clock is left of the head, or to its end.
fn descend(tape: &mut Tape, runs: usize) -> Result<Below, Stop> {
    let base = logging(tape, runs)?;
    let (lead, runs) = tape.begin();
    let ended = tape.go_on(Some(base))?;
    Ok(Below { lead, runs, came: !ended && tape.left.len() == base && tape.no_cells() })
}

/// Follow the visit to its end, if it has not ended: what it said.
fn ascend(tape: &mut Tape, below: &Below) -> Result<Said, Stop> {
    if !tape.at_the_right_end() {
        tape.go_on(None)?;
    }
    Ok((below.lead, tape.read_of(below.lead), below.runs))
}

/// The clock's runs brought up to date: what they owed goes down now, and into the log.
fn settled(tape: &mut Tape, runs: usize) -> Result<Vec<Left>, Stop> {
    let base = logging(tape, runs)?;
    tape.settle_from(base);
    Ok(tape.left[base..].iter().map(|a| a.run).collect())
}

/// The clocks of three tapes, each a period on from the one before, as parts; `None` if they do not fit.
fn all_settled(tapes: &mut Tapes, runs: usize) -> Result<Option<Vec<Part<Left>>>, Stop> {
    let [a, b, c] = [settled(&mut tapes[0], runs)?, settled(&mut tapes[1], runs)?, settled(&mut tapes[2], runs)?];
    Ok(parts(&a, &b, &c))
}

/// What the tape has logged since this was last asked.
fn logged(tape: &mut Tape) -> (Vec<Event>, Vec<Felt>) {
    tape.log.as_mut().map(|log| (std::mem::take(&mut log.events), std::mem::take(&mut log.felt))).unwrap_or_default()
}

/// Whether a length that is longer by `more` is felt as the same: 2^`more` is 1 modulo 3^`under`, which is
/// that `more` is a multiple of the order of 2 there, 2 * 3^(`under` - 1).
fn unfelt(more: u64, under: u32) -> bool {
    let whole = |under: u32| 3u64.checked_pow(under - 1).is_some_and(|third| more.is_multiple_of(2 * third));
    more == 0 || under == 0 || under != STILL && whole(under)
}

/// Whether the lengths three periods went by, one period after another, are the same ones at the same places,
/// each longer by as much each time and by nothing that the clock can feel.
fn keeps_time(a: &[Felt], b: &[Felt], c: &[Felt]) -> bool {
    a.len() == b.len() && b.len() == c.len() && a.iter().zip(b).zip(c).all(|((a, b), c)| {
        let more = b.len.checked_sub(a.len).filter(|more| c.len.checked_sub(b.len) == Some(*more));
        a.under == b.under && b.under == c.under && more.is_some_and(|more| unfelt(more, b.under))
    })
}

/// The runs of three periods one after another as parts, if they are the same but for runs that grow evenly.
fn parts<Run: Grows>(a: &[Run], b: &[Run], c: &[Run]) -> Option<Vec<Part<Run>>> {
    if a.len() != b.len() || b.len() != c.len() {
        return None;
    }
    a.iter().zip(b).zip(c).map(|((a, b), c)| part(*a, *b, *c)).collect()
}

fn part<Run: Grows>(a: Run, b: Run, c: Run) -> Option<Part<Run>> {
    let more = b.length().zip(a.length()).and_then(|(b, a)| b.checked_sub(a)).unwrap_or(0);
    (a.longer(more) == b && b.longer(more) == c).then_some((b, more))
}

fn grown<Run: Grows>(parts: &[Part<Run>], periods: u64) -> impl Iterator<Item = Run> + '_ {
    parts.iter().map(move |&(run, more)| run.longer(more * periods))
}

impl Clock {
    fn class(&mut self, growth: u64) -> usize {
        if let Some(at) = self.classes.iter().position(|&g| g == growth) {
            return at;
        }
        self.classes.push(growth);
        self.classes.len() - 1
    }

    /// What the three tapes have logged since this was last asked, as a number for each class; or what in
    /// their logs does not fit.
    fn taken(&mut self, tapes: &mut Tapes) -> Result<Vec<Num>, &'static str> {
        let [a, b, c] = [logged(&mut tapes[0]), logged(&mut tapes[1]), logged(&mut tapes[2])];
        if !keeps_time(&a.1, &b.1, &c.1) {
            return Err("the lengths the clock feels");
        }
        self.sums(&mut tapes[1], &a.0, &b.0, &c.0).ok_or("the numbers passed down")
    }

    /// The parts three periods passed down, as a number for each class; `None` if they are not the same parts
    /// in the same order, the exponents larger by the same each period. `tape` is the one `b` is from.
    fn sums(&mut self, tape: &mut Tape, a: &[Event], b: &[Event], c: &[Event]) -> Option<Vec<Num>> {
        let mut sums = Vec::new();
        if a.len() != b.len() || b.len() != c.len() {
            return None;
        }
        for ((a, b), c) in a.iter().zip(b).zip(c) {
            let even = (a.coef, a.cut) == (b.coef, b.cut) && (b.coef, b.cut) == (c.coef, c.cut);
            let growth = b.exp.checked_sub(a.exp).filter(|g| c.exp.checked_sub(b.exp) == Some(*g))?;
            if !even || b.cut > RESERVE {
                return None;
            }
            let class = self.class(growth);
            sums.resize(sums.len().max(class + 1), Num::ZERO);
            let mut term = tape.power(b.exp).product(&Num::small(b.coef.unsigned_abs()));
            term.times_pow3(RESERVE - b.cut);
            if b.coef < 0 {
                sums[class].sub(&term);
            } else {
                sums[class].add(&term);
            }
        }
        Some(sums)
    }

    /// Follow on the three tapes a visit that stays in the clock: what the last tape said, which is the true
    /// one, and what did not fit, if something did not.
    fn stay(tapes: &mut Tapes, runs: usize) -> Result<(Said, Option<&'static str>), Stop> {
        let [a, b, c] = [follow(&mut tapes[0], runs)?, follow(&mut tapes[1], runs)?, follow(&mut tapes[2], runs)?];
        Ok((c.1, (!(a.0 && b.0 && c.0)).then_some("the visits that go below")))
    }

    /// The same for a visit that goes below the clock, which is written in the table.
    fn cross(&mut self, tapes: &mut Tapes, phase: u64) -> Result<(Said, Option<&'static str>), Stop> {
        let runs = self.runs;
        let [a, b, c] = [descend(&mut tapes[0], runs)?, descend(&mut tapes[1], runs)?, descend(&mut tapes[2], runs)?];
        let came = a.came && b.came && c.came;
        let (state, rightward) = (tapes[1].state, tapes[1].rightward);
        let same = tapes.iter().all(|tape| (tape.state, tape.rightward) == (state, rightward));
        let right = parts(&tapes[0].right, &tapes[1].right, &tapes[2].right).filter(|_| came && same);
        let gap = self.taken(tapes);
        ascend(&mut tapes[0], &a)?;
        ascend(&mut tapes[1], &b)?;
        let said = ascend(&mut tapes[2], &c)?;
        let after = all_settled(tapes, runs)?;
        tapes.iter_mut().for_each(|tape| drop(logged(tape))); // what the rest of the visit logs is not kept
        let wrong = match (right, gap, after) {
            (None, ..) => Some("the visits that go below"),
            (_, Err(what), _) => Some(what),
            (.., None) => Some("the runs after"),
            (Some(right), Ok(gap), Some(after)) => {
                self.crossings.push(Crossing { phase, gap, state, rightward, right, after });
                None
            }
        };
        Ok((said, wrong))
    }

    /// Follow one period on three tapes, each a period on from the one before, and write the table from the
    /// middle one; or say where they do not agree. `below` says which visits went below the clock a period ago.
    fn written(&mut self, tapes: &mut Tapes, below: &[bool], visit: &mut u64, seen: Seen) -> Agreed<()> {
        let differ = |what: &str, phase: usize| Ok(Err(format!("{what} differ in visit {phase} of the period")));
        let Some(start) = all_settled(tapes, self.runs)? else { return differ("the runs before", 0) };
        self.start = start;
        tapes.iter_mut().for_each(|tape| drop(logged(tape))); // what the clock owed from before is not this period's
        for (phase, &below) in below.iter().enumerate() {
            let (said, wrong) = if below { self.cross(tapes, phase as u64)? } else { Self::stay(tapes, self.runs)? };
            seen(*visit, said);
            *visit += 1;
            if let Some(what) = wrong {
                return differ(what, phase);
            }
        }
        let Some(end) = all_settled(tapes, self.runs)? else { return differ("the runs after", below.len()) };
        match self.taken(tapes) {
            Ok(tail) => self.tail = tail,
            Err(what) => return differ(what, below.len()),
        }
        if !end.iter().map(|part| part.0).eq(grown(&self.start, 1)) {
            return differ("the runs a period on", below.len());
        }
        Ok(Ok(()))
    }

    /// Follow three periods of the clock of `runs` runs from where `tape` is, and write its table if they
    /// agree; if they do not, where. Either way the visits followed have been said.
    pub fn build(tape: &mut Tape, visit: &mut u64, runs: usize, seen: Seen) -> Agreed<Clock> {
        let period = 2 * 3u64.pow(runs as u32 - 1);
        let (mut earlier, mut below) = (Vec::new(), Vec::new());
        for _ in 0..2 {
            earlier.push(tape.clone());
            below.clear();
            for _ in 0..period {
                let (stayed, said) = follow(tape, runs)?;
                drop(logged(tape));
                below.push(!stayed);
                seen(*visit, said);
                *visit += 1;
            }
        }
        let (second, first) = (earlier.pop().ok_or(FEW)?, earlier.pop().ok_or(FEW)?);
        let mut tapes = [first, second, tape.clone()];
        let (start, crossings, tail, classes) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        let mut clock = Clock { runs, period, start, crossings, tail, classes, periods: 2 };
        let done = clock.written(&mut tapes, &below, visit, seen);
        let [_, _, mut last] = tapes;
        last.log = None;
        *tape = last;
        Ok(done?.map(|()| clock))
    }

    /// What a stretch of visits passes down in this period, owed to the run under the clock.
    fn pass_down(tape: &mut Tape, gap: &[Num], factors: &[Num]) {
        let mut sum = Num::ZERO;
        for (part, factor) in gap.iter().zip(factors).filter(|(part, _)| !part.is_zero()) {
            sum.add(&part.product(factor));
        }
        sum.cut(RESERVE);
        tape.owe(tape.left.len(), sum);
    }

    /// Follow a visit that goes below the clock from where it gets there, the clock being off the tape.
    fn enter(&self, tape: &mut Tape, crossing: &Crossing) -> Result<Said, Stop> {
        let (lead, runs) = tape.begin();
        (tape.state, tape.rightward) = (crossing.state, crossing.rightward);
        tape.right.extend(grown(&crossing.right, self.periods));
        tape.go_on(None)?;
        Ok((lead, tape.read_of(lead), runs + self.runs))
    }

    /// Take the clock off the tape, which must hold it as `parts` says.
    fn off(tape: &mut Tape, parts: &[Part<Left>], periods: u64) -> Step {
        let base = tape.left.len().checked_sub(parts.len()).ok_or(BROKEN)?;
        if tape.take_from(base).into_iter().eq(grown(parts, periods)) {
            return Ok(());
        }
        Err(BROKEN)
    }

    /// Follow one period from its first visit. `visit` is the visit being followed, also when it stops.
    pub fn period(&mut self, tape: &mut Tape, visit: &mut u64, seen: Seen) -> Step {
        let (first, m) = (*visit, self.periods);
        let factors: Vec<Num> = self.classes.iter().map(|growth| Num::two_to(growth * m)).collect();
        Self::off(tape, &self.start, m)?;
        for crossing in &self.crossings {
            Self::pass_down(tape, &crossing.gap, &factors);
            *visit = first + crossing.phase;
            let said = self.enter(tape, crossing)?;
            seen(*visit, said);
            Self::off(tape, &crossing.after, m)?;
        }
        Self::pass_down(tape, &self.tail, &factors);
        grown(&self.start, m + 1).for_each(|run| tape.place_left(run));
        *visit = first + self.period;
        self.periods += 1;
        Ok(())
    }

    /// Whether the period about to be followed is one to follow one visit at a time as well: the first, the
    /// second, the fourth and so on, each twice as far on as the last.
    pub fn due(&self) -> bool {
        (self.periods - 1).is_power_of_two()
    }

    /// The table in a line.
    pub fn told(&self) -> String {
        let (runs, period, below, classes) = (self.runs, self.period, self.crossings.len(), self.classes.len());
        let of = format!("{period} visits, {below} of them below those runs, {classes} classes");
        format!("a table of the {runs} runs nearest the head: {of}")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_longer_run_is_not_felt_when_its_power_of_2_is_1() {
        for under in 1..=6u32 {
            let modulus = 3u64.pow(under);
            let mut power = 1;
            for more in 0..2000 {
                assert_eq!(unfelt(more, under), power == 1, "2^{more} modulo 3^{under}");
                power = power * 2 % modulus;
            }
        }
        assert!(unfelt(7, 0) && unfelt(0, STILL) && !unfelt(2 * 3u64.pow(30), STILL) && !unfelt(6, 60));
    }

    #[test]
    fn three_periods_keep_time_only_with_lengths_that_are_not_felt() {
        let kept = |more: u64, at_its_end: u64| {
            let grown = |k: u64| vec![Felt { len: 10 + more * k, under: 2 }, Felt { len: 1 + at_its_end * k, under: STILL }];
            keeps_time(&grown(0), &grown(1), &grown(2))
        };
        assert!(kept(6, 0) && kept(0, 0) && !kept(2, 0) && !kept(6, 6));
        let (a, b) = (vec![Felt { len: 10, under: 2 }], vec![Felt { len: 16, under: 2 }]);
        let (c, lower) = (vec![Felt { len: 22, under: 2 }], vec![Felt { len: 22, under: 1 }]);
        assert!(keeps_time(&a, &b, &c) && !keeps_time(&a, &b, &b) && !keeps_time(&a, &b, &lower) && !keeps_time(&a, &b, &[]));
    }
}
