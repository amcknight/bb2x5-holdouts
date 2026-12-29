//! #07 on a tape of runs, keeping only the low leading digits: experiments/bb2x5/adder_runs.py after `keep`,
//! with one thing more.
//!
//! The Python engine carries every addition leftward at once, through every run of markers and of digits, and
//! that is nearly all its work. Here an addition is left *owed* at the first run of digits it comes to, and is
//! carried further only when something is about to read or change that run. Two additions owed at the same
//! place are one addition of their sum, because a digit that takes two numbers one after the other ends as it
//! would have taken both at once and passes on the same in all. A visit that turns round at once therefore
//! costs a few additions of remainders, and the leading digits are brought up to date only at a draw.
//!
//! Every number that is owed is a remainder by a power of 3 (num.rs), `held` digits of it. A run of digits
//! it passes on its way left cuts that many digits off what the remainder says, so the leading run may keep
//! `held` - SPARE digits, and loses the highest if it comes to more, and the other runs may hold SPARE -
//! RESERVE digits between them (clock.rs cuts RESERVE more); past that the engine stops and says so. As the
//! draws use the kept digits up, fewer are held and all the work is less.

use crate::num::{hold, pow3, Num, DIGITS};
use beaver_tm::Machine;
use std::collections::{BTreeMap, HashMap};
use std::hash::{BuildHasherDefault, Hasher};

pub const A: usize = 0;
pub const B: usize = 1;
pub const SPARE: u32 = 120;
const ROOM: u32 = 20; // digits the leading run can gain before it loses its highest
pub const RESERVE: u32 = 40; // digits clock.rs cuts off what its table passes down
const LONGEST: u32 = 40; // digits of a run short of the leading one: 3^40 fits in 64 bits
const EXACT: u64 = 256; // a number below 2^256 that has been cut by c digits is below 3^(LEAST - c): its own remainder
const LEAST: u32 = 180; // digits always held: 3^162 is above 2^256
const SYMBOL: [u8; 3] = [3, 4, 0];
const MOVES: u64 = 100_000_000;
const NEAR: u64 = 2000; // from a power of 2 this far below, doubling is quicker than starting again

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Left {
    Digits { n: u32, x: u64 },
    Markers(u64),
    Cell(u8),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Right {
    Zeros(u64),
    Words { n: u64, first: bool },
    Cell(u8),
}

#[derive(Clone)]
pub struct Run {
    pub run: Left,
    /// What has come to this run from the right and is not yet added to it. Boxed: runs go on and off
    /// `left` at every move, and few of them are owed anything.
    owed: Option<Box<Num>>,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Stop {
    Halted,
    Unknown(&'static str),
}

pub type Step = Result<(), Stop>;

/// A `cut` that says an addition went below the clock, and one that says a part does not fit an `Event`.
const BELOW: u32 = u32::MAX;
const UNFIT: u32 = u32::MAX - 1;

/// One part of what the runs above `base` pass down to the run under them: `coef` * 2^`exp` / 3^`cut`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Event {
    pub coef: i64,
    pub exp: u64,
    pub cut: u32,
}

/// An `under` that says a length has to be the same a period later, not only the same to some digits.
pub const STILL: u32 = u32::MAX;

/// A length that what the clock did depended on. Either a number was multiplied by 2^`len` on its way to
/// `under` digits of the clock, which is all that can tell one such length from another; or (STILL) a run was
/// found to be at its end, or a number small enough to be taken up before a cell was.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Felt {
    pub len: u64,
    pub under: u32,
}

/// Kept during a visit for clock.rs: the runs `left[base..]` are the clock's.
#[derive(Clone, Default)]
pub struct Log {
    pub base: usize,
    /// The fewest runs `left` held during the visit: `base` or fewer, and the visit went below the clock.
    pub low: usize,
    pub events: Vec<Event>,
    pub felt: Vec<Felt>,
}

#[derive(Clone)]
pub struct Tape {
    machine: Machine,
    /// The kept leading digits, the low `lead_n` digits of the number, and what is owed to them.
    pub lead: Num,
    pub lead_n: u32,
    lead_owed: Option<Box<Num>>,
    /// The digits every number holds (num.rs): never fewer than `lead_n` + SPARE.
    held: u32,
    /// The runs between the leading digits and the head, the nearest last; and those from the head on.
    pub left: Vec<Run>,
    pub right: Vec<Right>,
    pub state: usize,
    pub rightward: bool,
    cells: usize,   // runs of `left` that are a Cell
    digits: u32,    // digits in the runs of `left`
    untouched: u32, // the fewest leading digits left unread by A since the visit began
    powers: HashMap<u64, Num, BuildHasherDefault<Mixed>>,
    /// The same powers in order, to find the nearest one below.
    in_order: BTreeMap<u64, Num>,
    /// The most digits the runs of `left` have held at once.
    pub most_digits: u32,
    pub log: Option<Log>,
}

/// The hash of an exponent: the exponents met are near one another, and one multiplication spreads them.
#[derive(Default)]
pub struct Mixed(u64);

impl Hasher for Mixed {
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.write_u64(u64::from(b));
        }
    }
    fn write_u64(&mut self, v: u64) {
        self.0 = (self.0.rotate_left(5) ^ v).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    }
}

fn digit(c: u8) -> u64 {
    match c {
        3 => 0,
        4 => 1,
        _ => 2,
    }
}

impl Tape {
    pub fn new(machine: Machine, mut lead: Num, lead_n: u32, state: usize, rightward: bool) -> Tape {
        let (left, right, powers) = (Vec::new(), Vec::new(), HashMap::default());
        let held = hold(DIGITS.min((lead_n + SPARE + ROOM).max(LEAST)));
        let lead_n = lead_n.min(held - SPARE);
        lead.keep(lead_n);
        let (lead_owed, in_order, untouched) = (None, BTreeMap::new(), lead_n);
        let (cells, digits, most_digits, log) = (0, 0, 0, None);
        Tape { machine, lead, lead_n, lead_owed, held, left, right, state, rightward, cells, digits, untouched, powers, in_order, most_digits, log }
    }

    // --- the numbers that are owed ---

    /// 2^e. The runs of markers grow slowly, so a power worked out before is near: a few below it are looked
    /// for where they would be, and failing that the nearest below is found and doubled up to it.
    pub fn power(&mut self, e: u64) -> Num {
        if let Some(p) = self.powers.get(&e) {
            return *p;
        }
        if self.powers.len() > 100_000 {
            self.powers.clear();
            self.in_order.clear();
        }
        let close = (1..=4u64).filter(|&d| d <= e).find_map(|d| self.powers.get(&(e - d)).map(|p| (*p, d)));
        let (mut p, more) = match close.or_else(|| self.below(e)) {
            Some(found) => found,
            None => (Num::two_to(e), 0),
        };
        p.times_two_to(more);
        self.powers.insert(e, p);
        p
    }

    /// The nearest power below 2^e that `below` has been asked for before, if it is NEAR, and how far it is.
    fn below(&mut self, e: u64) -> Option<(Num, u64)> {
        let found = self.in_order.range(..e).next_back().filter(|(&at, _)| e - at <= NEAR).map(|(&at, p)| (*p, e - at));
        let (mut p, more) = found.unwrap_or_else(|| (Num::two_to(e), 0));
        p.times_two_to(more);
        self.in_order.insert(e, p);
        Some((p, 0))
    }

    /// `more` has come to the run under the lowest `above` runs of `left` (to the leading digits if `above` is 0).
    pub fn owe(&mut self, above: usize, more: Num) {
        if more.is_zero() {
            return;
        }
        let owed = if above == 0 { &mut self.lead_owed } else { &mut self.left[above - 1].owed };
        match owed {
            Some(sum) => sum.add(&more),
            None => *owed = Some(Box::new(more)),
        }
    }

    /// The markers and the digits in `left[from..to]`.
    fn weights(&self, from: usize, to: usize) -> (u64, u32) {
        self.left[from..to].iter().fold((0, 0), |(m, d), a| match a.run {
            Left::Markers(r) => (m + r, d),
            Left::Digits { n, .. } => (m, d + n),
            Left::Cell(_) => (m, d),
        })
    }

    /// For the log: `coef` * 2^`exp` has been added at the end of the number that `left[..above]` is.
    fn note(&self, above: usize, coef: i64, exp: u64) -> Option<Event> {
        let base = self.log.as_ref()?.base;
        if above < base {
            return Some(Event { coef: 0, exp: 0, cut: BELOW });
        }
        let (markers, digits) = self.weights(base, above);
        Some(Event { coef, exp: exp + markers, cut: digits })
    }

    /// For the log: the run `left[at]` held `x` and holds `rest`, so by value `x - rest` went down from it.
    fn change(&self, at: usize, x: u64, rest: u64) -> Option<Event> {
        match i64::try_from(x).ok().zip(i64::try_from(rest).ok()) {
            Some((x, rest)) => self.note(at + 1, x - rest, 0),
            None => Some(Event { coef: 1, exp: 0, cut: UNFIT }),
        }
    }

    fn log_all(&mut self, events: impl IntoIterator<Item = Option<Event>>) {
        let Some(log) = &mut self.log else { return };
        for e in events.into_iter().flatten() {
            if e.cut == BELOW {
                log.low = 0;
            } else if e.coef != 0 {
                log.events.push(e);
            }
        }
    }

    /// For the log: a number has been multiplied by 2^`len` and goes on into the number that `left[..above]` is.
    fn feel(&mut self, len: u64, above: usize) {
        let Some(base) = self.log.as_ref().map(|log| log.base).filter(|&base| above >= base) else { return };
        let under = self.weights(base, above).1;
        self.log.iter_mut().for_each(|log| log.felt.push(Felt { len, under }));
    }

    /// For the log: what was done would have been done otherwise had `len` been longer.
    fn still(&mut self, len: u64) {
        self.log.iter_mut().for_each(|log| log.felt.push(Felt { len, under: STILL }));
    }

    /// For the log: a run or a row of words of `len` is at its end.
    fn last_of(&mut self, len: u64) {
        if len == 1 {
            self.still(len);
        }
    }

    fn settle_lead(&mut self) {
        if let Some(owed) = self.lead_owed.take() {
            self.lead.add(&owed);
            self.lead.keep(self.lead_n);
        }
    }

    /// Add to run `at` what is owed to it, and owe the run below what that passes on.
    fn settle_at(&mut self, at: usize) {
        let Some(mut owed) = self.left[at].owed.take() else { return };
        match self.left[at].run {
            Left::Digits { n, x } => {
                owed.add_small(x);
                let rest = owed.cut(n);
                self.left[at].run = Left::Digits { n, x: rest };
                self.owe(at, *owed);
                if self.log.as_ref().is_some_and(|log| at >= log.base) {
                    let e = self.change(at, x, rest);
                    self.log_all([e]);
                }
            }
            Left::Markers(r) => {
                let p = self.power(r);
                self.feel(r, at);
                self.owe(at, owed.product(&p));
            }
            Left::Cell(_) => unreachable!("nothing is owed to a cell"),
        }
    }

    /// Before the nearest run on the left is read or changed.
    fn settle(&mut self) {
        match self.left.len() {
            0 => self.settle_lead(),
            n => self.settle_at(n - 1),
        }
    }

    pub fn settle_all(&mut self) {
        self.settle_from(0);
        self.settle_lead();
    }

    /// Bring the runs `left[base..]` up to date: what they owed is owed to the run under them.
    pub fn settle_from(&mut self, base: usize) {
        for at in (base..self.left.len()).rev() {
            self.settle_at(at);
        }
    }

    /// Add 2^n - 1 at the end of the number. False, and nothing changed, if it would come to a cell.
    ///
    /// The runs of markers nearest the head only double it, `e` times in all. With no cell on the left it is
    /// then owed to the run it has come to. With one, a number of more than EXACT bits is taken up by no run
    /// short of the leading digits, so it does come to the cell; a smaller one is carried now to see.
    fn add(&mut self, n: u64) -> bool {
        let (mut e, mut above) = (0, self.left.len());
        while let Some(Left::Markers(r)) = above.checked_sub(1).map(|i| self.left[i].run) {
            e += r;
            above -= 1;
        }
        if self.cells > 0 {
            let at_a_cell = matches!(above.checked_sub(1).map(|i| self.left[i].run), Some(Left::Cell(_)));
            return !at_a_cell && n + e <= EXACT && self.add_at_once(n);
        }
        let (mut more, low) = (self.power(n + e), self.power(e));
        more.sub(&low);
        self.owe(above, more);
        if self.log.is_some() {
            let events = [self.note(above, 1, n + e), self.note(above, -1, e)];
            self.log_all(events);
            self.feel(n, above);
            self.feel(e, above);
        }
        true
    }

    /// The same when there is a cell on the left: carried all the way now, as the Python engine does. While
    /// the number is below 2^`bits` and that is at most EXACT it is its own remainder, and it is taken up
    /// where it becomes 0.
    fn add_at_once(&mut self, n: u64) -> bool {
        self.settle_all();
        let mut bits = n;
        let mut more = self.power(n);
        more.sub(&Num::small(1));
        let (mut done, mut doubled) = (Vec::new(), vec![n]);
        let mut events = vec![self.note(self.left.len(), 1, n), self.note(self.left.len(), -1, 0)];
        for at in (0..self.left.len()).rev() {
            match self.left[at].run {
                Left::Markers(r) => {
                    let p = self.power(r);
                    more = more.product(&p);
                    bits = bits.saturating_add(r);
                    doubled.push(r);
                }
                Left::Cell(_) => return false,
                Left::Digits { n: k, x } => {
                    more.add(&Num::small(x));
                    let rest = more.cut(k);
                    done.push((at, k, rest));
                    if self.log.as_ref().is_some_and(|log| at >= log.base) {
                        events.push(self.change(at, x, rest));
                    }
                    if bits <= EXACT && more.is_zero() {
                        break;
                    }
                }
            }
        }
        for (at, n, x) in done {
            self.left[at].run = Left::Digits { n, x };
        }
        self.owe(0, more);
        self.log_all(events);
        doubled.into_iter().for_each(|len| self.still(len));
        true
    }

    // --- one cell on or off a side ---

    fn read(&mut self) -> Step {
        self.untouched = self.untouched.min(self.lead_n);
        if self.lead_n == 0 {
            return Err(Stop::Unknown("the kept digits are used up"));
        }
        Ok(())
    }

    fn pop_lead(&mut self) -> Result<u8, Stop> {
        let d = self.lead.cut(1);
        self.lead_n -= 1;
        if self.state == A {
            self.read()?;
        }
        Ok(SYMBOL[d as usize])
    }

    fn pop_left(&mut self) -> Result<u8, Stop> {
        self.settle();
        let Some(top) = self.left.pop() else { return self.pop_lead() };
        match top.run {
            Left::Digits { n, x } => {
                self.digits -= 1;
                if n > 1 {
                    self.left.push(Run { run: Left::Digits { n: n - 1, x: x / 3 }, owed: None });
                }
                Ok(SYMBOL[(x % 3) as usize])
            }
            Left::Markers(r) => {
                self.last_of(r);
                if r > 1 {
                    self.left.push(Run { run: Left::Markers(r - 1), owed: None });
                }
                self.left.push(Run { run: Left::Cell(2), owed: None });
                self.cells += 1;
                Ok(0)
            }
            Left::Cell(c) => {
                self.cells -= 1;
                Ok(c)
            }
        }
    }

    fn push_digit(&mut self, d: u64) -> Step {
        match self.left.last_mut().map(|top| &mut top.run) {
            None => {
                self.lead.times(3);
                self.lead.add_small(d);
                self.grown(1);
                return Ok(());
            }
            Some(Left::Digits { n, x }) => (*n, *x) = (*n + 1, *x * 3 + d),
            Some(_) => self.left.push(Run { run: Left::Digits { n: 1, x: d }, owed: None }),
        }
        self.digits += 1;
        self.check_digits()
    }

    /// The leading run has `n` more digits at its low end: of more than can be kept, the highest are dropped.
    fn grown(&mut self, n: u32) {
        self.lead_n = (self.lead_n + n).min(self.held - SPARE);
        self.lead.keep(self.lead_n);
    }

    fn check_digits(&mut self) -> Step {
        self.most_digits = self.most_digits.max(self.digits);
        let long = matches!(self.left.last(), Some(Run { run: Left::Digits { n, .. }, .. }) if *n > LONGEST);
        if long || self.digits + RESERVE > SPARE {
            return Err(Stop::Unknown("more digits right of the leading ones than this engine carries"));
        }
        Ok(())
    }

    fn push_left(&mut self, c: u8) -> Step {
        self.settle();
        match c {
            1 | 2 => {
                self.left.push(Run { run: Left::Cell(c), owed: None });
                self.cells += 1;
            }
            0 if matches!(self.left.last(), Some(Run { run: Left::Cell(2), .. })) => {
                self.left.pop();
                self.cells -= 1;
                self.markers(1);
            }
            _ => return self.push_digit(digit(c)),
        }
        Ok(())
    }

    fn pop_right(&mut self) -> u8 {
        match self.right.pop() {
            None => 0,
            Some(Right::Zeros(n)) => {
                if n > 1 {
                    self.right.push(Right::Zeros(n - 1));
                }
                2
            }
            Some(Right::Words { n, first }) => {
                self.last_of(n);
                if n > 1 {
                    self.right.push(Right::Words { n: n - 1, first: true });
                }
                self.push_right(if first { 2 } else { 4 });
                4
            }
            Some(Right::Cell(c)) => c,
        }
    }

    fn push_right(&mut self, c: u8) {
        if c == 2 {
            self.zeros_behind(1);
        } else {
            self.right.push(Right::Cell(c));
        }
    }

    fn zeros_behind(&mut self, n: u64) {
        match self.right.last_mut() {
            Some(Right::Zeros(m)) => *m += n,
            _ => self.right.push(Right::Zeros(n)),
        }
    }

    fn markers(&mut self, r: u64) {
        self.settle();
        match self.left.last_mut().map(|top| &mut top.run) {
            Some(Left::Markers(m)) => *m += r,
            _ => self.left.push(Run { run: Left::Markers(r), owed: None }),
        }
    }

    // --- the machine's own step ---

    fn own(&mut self) -> Step {
        let c = if self.rightward { self.pop_right() } else { self.pop_left()? };
        let Some(ins) = self.machine.ins(self.state, c) else {
            if self.rightward {
                self.push_right(c);
            } else {
                self.push_left(c)?;
            }
            return Err(Stop::Halted);
        };
        self.state = ins.next;
        self.rightward = ins.right;
        if ins.right {
            return self.push_left(ins.write);
        }
        self.push_right(ins.write);
        Ok(())
    }

    // --- many steps at once ---

    /// A going right onto Words.
    fn words(&mut self, n: u64, first: bool) {
        self.right.pop();
        if !first {
            self.markers(1);
            self.last_of(n);
            if n > 1 {
                self.right.push(Right::Words { n: n - 1, first: true });
            }
        } else if self.add(n) {
            self.markers(n);
        } else {
            self.right.push(Right::Words { n, first: false });
            (self.state, self.rightward) = (B, false);
        }
    }

    /// A going right onto Zeros.
    fn zeros(&mut self, n: u64) -> Step {
        self.right.pop();
        self.settle();
        let n = u32::try_from(n).map_err(|_| Stop::Unknown("a run of zeros too long to write"))?;
        match self.left.last_mut().map(|top| &mut top.run) {
            None => {
                self.lead.times_pow3(n.min(DIGITS));
                self.grown(n);
                return Ok(());
            }
            Some(Left::Digits { n: k, x }) if *k + n <= LONGEST => (*k, *x) = (*k + n, *x * pow3(n)),
            Some(Left::Digits { .. }) => return Err(Stop::Unknown("more digits right of the leading ones than this engine carries")),
            Some(_) => self.left.push(Run { run: Left::Digits { n, x: 0 }, owed: None }),
        }
        self.digits += n;
        self.check_digits()
    }

    /// B going left onto the leading digits or a run of digits.
    fn one_more(&mut self) {
        match self.left.last_mut().map(|top| &mut top.run) {
            None => {
                self.lead.add(&Num::small(1));
                self.lead.keep(self.lead_n);
            }
            Some(Left::Digits { n, x }) if *x + 1 < pow3(*n) => *x += 1,
            Some(Left::Digits { n, .. }) => {
                let n = *n;
                self.left.pop();
                self.digits -= n;
                return self.zeros_behind(u64::from(n));
            }
            Some(_) => unreachable!("one more is for digits"),
        }
        (self.state, self.rightward) = (A, true);
    }

    /// A going left onto leading digits that end in a 0.
    fn lead_past_zeros(&mut self) -> Step {
        let mut t = 0;
        while self.lead_n > 0 && self.lead.last_digit() == 0 {
            self.lead.cut(1);
            self.lead_n -= 1;
            t += 1;
        }
        self.zeros_behind(t);
        self.read()
    }

    /// A going left onto a run of digits that ends in a 0.
    fn past_zeros(&mut self, n: u32, x: u64) {
        let (mut left, mut x, mut t) = (n, x, 0);
        while left > 0 && x % 3 == 0 {
            (left, x, t) = (left - 1, x / 3, t + 1);
        }
        self.left.pop();
        self.digits -= t;
        if left > 0 {
            self.left.push(Run { run: Left::Digits { n: left, x }, owed: None });
        }
        self.zeros_behind(u64::from(t));
    }

    /// A going left onto Markers, with a 2 behind it.
    fn past_markers(&mut self, r: u64) {
        self.left.pop();
        self.pop_right();
        self.right.push(Right::Cell(4));
        self.last_of(r);
        if r > 1 {
            self.right.push(Right::Words { n: r - 1, first: true });
        }
        self.right.push(Right::Zeros(2));
    }

    fn go_right(&mut self) -> Step {
        match (self.state, self.right.last().copied()) {
            (A, Some(Right::Zeros(n))) => self.zeros(n),
            (A, Some(Right::Words { n, first })) => {
                self.words(n, first);
                Ok(())
            }
            _ => self.own(),
        }
    }

    fn go_left(&mut self) -> Step {
        self.settle();
        let behind_is_2 = matches!(self.right.last(), Some(Right::Zeros(_)));
        match (self.state, self.left.last().map(|top| top.run)) {
            (B, None | Some(Left::Digits { .. })) => self.one_more(),
            (B, Some(Left::Markers(r))) => {
                self.left.pop();
                self.right.push(Right::Words { n: r, first: true });
            }
            (A, None) if self.lead.last_digit() == 0 => return self.lead_past_zeros(),
            (A, Some(Left::Digits { n, x })) if x % 3 == 0 => self.past_zeros(n, x),
            (A, Some(Left::Markers(r))) if behind_is_2 => self.past_markers(r),
            _ => return self.own(),
        }
        Ok(())
    }

    pub fn step(&mut self) -> Step {
        if self.rightward {
            return self.go_right();
        }
        self.go_left()?;
        if let Some(log) = &mut self.log {
            log.low = log.low.min(self.left.len());
        }
        Ok(())
    }

    /// A on a new blank cell at the right with the whole tape before it a number: a visit begins.
    pub fn at_the_right_end(&self) -> bool {
        self.state == A && self.rightward && self.right.is_empty() && self.cells == 0
    }

    /// Go on to the next visit. Of the one just ended: the leading digits kept when it began, how many of
    /// them A going left read (0: it was no draw), and the runs of markers it began with.
    pub fn visit(&mut self) -> Result<(u32, u32, usize), Stop> {
        let (lead, runs) = self.begin();
        self.go_on(None)?;
        Ok((lead, self.read_of(lead), runs))
    }

    /// A visit begins, or is taken up where nothing of the leading digits has been read: the leading digits
    /// kept, and the runs of markers on the left.
    pub fn begin(&mut self) -> (u32, usize) {
        self.untouched = self.lead_n;
        (self.lead_n, self.left.iter().filter(|a| matches!(a.run, Left::Markers(_))).count())
    }

    /// Go on with the visit to its end; or, with `base`, until no more than `base` runs are on the left, if
    /// that comes first. Whether the visit has ended.
    pub fn go_on(&mut self, base: Option<usize>) -> Result<bool, Stop> {
        for _ in 0..MOVES {
            self.step()?;
            if self.at_the_right_end() {
                return Ok(true);
            }
            if base.is_some_and(|base| self.left.len() <= base) {
                return Ok(false);
            }
        }
        Err(Stop::Unknown("a visit did not end"))
    }

    /// How many of the `lead` leading digits kept when the visit began A going left has read.
    pub fn read_of(&self, lead: u32) -> u32 {
        lead - self.untouched
    }

    /// No cell is on the left that is neither a digit nor a marker.
    pub fn no_cells(&self) -> bool {
        self.cells == 0
    }

    /// Hold fewer digits if the leading run has come to need fewer. Every tape of this thread holds as many
    /// (num.rs), so this is for the one that has the fewest leading digits, when it is the only one in use.
    pub fn slim(&mut self) {
        if self.lead_n + SPARE + 2 * ROOM <= self.held {
            self.held = hold((self.lead_n + SPARE + ROOM).max(LEAST));
        }
    }

    /// Take the runs `left[base..]` off, brought up to date first.
    pub fn take_from(&mut self, base: usize) -> Vec<Left> {
        self.settle_from(base);
        let taken: Vec<Left> = self.left.drain(base..).map(|a| a.run).collect();
        self.digits -= taken.iter().map(|run| if let Left::Digits { n, .. } = run { *n } else { 0 }).sum::<u32>();
        taken
    }

    /// The index in `left` of the `j`-th run of markers counted from the head, if there are as many.
    pub fn run_from_head(&self, j: usize) -> Option<usize> {
        (0..self.left.len()).rev().filter(|&i| matches!(self.left[i].run, Left::Markers(_))).nth(j - 1)
    }

    /// A run for `left`, as a tape is read from a file.
    pub fn place_left(&mut self, run: Left) {
        match run {
            Left::Cell(_) => self.cells += 1,
            Left::Digits { n, .. } => self.digits += n,
            Left::Markers(_) => {}
        }
        self.left.push(Run { run, owed: None });
    }
}
