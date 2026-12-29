//! The Rust side of `beaver.tm`: a concrete machine, its strict bbchallenge text and the plain run, with the
//! conventions of the Python module (`../machine.py`, `../simulate.py`) and compared with it by `tests/tm`.
//!
//! ```
//! let m = beaver_tm::parse("1RB1LB_1LA0LC_---1LD_1RD0RA").unwrap();
//! let r = beaver_tm::run(&m, 1000, false, None);
//! assert!(r.halted && r.steps == 106 && r.score() == 12);
//! ```
//!
//! Reading a pair with no instruction halts the run and is not a step; a halt at exactly `steps` counts as halted.
//! A target past the last row is a state with no row: entering it is a step and the next read halts.
//!
//! One file with no dependencies, so that it is at once a crate for Rust programs (`Cargo.toml` beside it) and,
//! built by `rustc --crate-type cdylib`, the compiled runner that `../fast.py` calls (`bm_run`, `bm_free`).
use std::collections::VecDeque;

pub const MAX_STATES: usize = 26;
pub const MAX_SYMBOLS: usize = 10;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ins {
    pub write: u8,
    pub right: bool,
    /// The state by its letter's number; one with no row when it is `states` or more.
    pub next: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Machine {
    pub states: usize,
    pub symbols: usize,
    /// index = state * symbols + symbol
    pub table: Vec<Option<Ins>>,
}

fn cell(text: &[u8; 3], symbols: usize) -> Result<Option<Ins>, String> {
    if text == b"---" {
        return Ok(None);
    }
    let shown = String::from_utf8_lossy(text);
    let [w, d, n] = *text;
    if !w.is_ascii_digit() || usize::from(w - b'0') >= symbols {
        return Err(format!("bad write symbol in cell {shown:?}"));
    }
    if d != b'L' && d != b'R' {
        return Err(format!("bad direction in cell {shown:?}"));
    }
    if !n.is_ascii_uppercase() {
        return Err(format!("bad next state in cell {shown:?}"));
    }
    Ok(Some(Ins { write: w - b'0', right: d == b'R', next: usize::from(n - b'A') }))
}

/// The machine of a strict bbchallenge text such as `1RB1LB_1LA---`, or what is wrong with the text. Rows A, B, ...
/// joined by `_`, at most 26, all with the same 1 to 10 cells of three characters: `---`, or a digit below the
/// number of symbols, `L` or `R`, and a letter A to Z. No whitespace, no empty text.
pub fn parse(text: &str) -> Result<Machine, String> {
    let rows: Vec<&[u8]> = text.as_bytes().split(|&c| c == b'_').collect();
    if rows.len() > MAX_STATES {
        return Err(format!("too many states: {}", rows.len()));
    }
    let width = rows[0].len();
    if width == 0 || width > 3 * MAX_SYMBOLS || !width.is_multiple_of(3) {
        return Err(format!("row A has {width} characters, not 1 to {MAX_SYMBOLS} cells of 3"));
    }
    let mut table = Vec::with_capacity(rows.len() * width / 3);
    for (s, row) in rows.iter().enumerate() {
        if row.len() != width {
            return Err(format!("row {} has {} characters, expected {width}", s + 1, row.len()));
        }
        for c in row.as_chunks::<3>().0 {
            table.push(cell(c, width / 3)?);
        }
    }
    Ok(Machine { states: rows.len(), symbols: width / 3, table })
}

impl Machine {
    /// The instruction of a state and symbol; none for a state with no row.
    pub fn ins(&self, state: usize, symbol: u8) -> Option<Ins> {
        self.table.get(state * self.symbols + usize::from(symbol)).copied().flatten()
    }

    /// The table as the runner reads it (`Walk`), and the state each of its rows stands for: the machine's own
    /// rows, then one row with every pair undefined for each target that has none.
    fn layout(&self) -> (Vec<i32>, Vec<usize>) {
        let mut names: Vec<usize> = self.table.iter().flatten().map(|i| i.next).filter(|&n| n >= self.states).collect();
        names.sort_unstable();
        names.dedup();
        names.splice(0..0, 0..self.states);
        let row = |state: usize| names.iter().position(|&n| n == state).unwrap_or(0);
        let mut tab = vec![-1; names.len() * self.symbols];
        for (at, i) in self.table.iter().enumerate() {
            if let Some(i) = i {
                tab[at] = ((row(i.next) * self.symbols) << 5 | usize::from(i.write) << 1 | usize::from(i.right)) as i32;
            }
        }
        (tab, names)
    }
}

/// The head reached a cell left (pos < 0) or right (pos > 0) of every cell visited before.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Record {
    /// steps done when the head arrived
    pub step: u64,
    /// the cell, the start cell being 0
    pub pos: i64,
    /// the state that will read it
    pub state: usize,
}

/// Where a run stopped: after `steps` steps, halted when the pair read next has no instruction.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct Run {
    pub halted: bool,
    pub steps: u64,
    pub state: usize,
    /// head position, the start cell being 0
    pub head: i64,
    /// position of `tape[0]`, the leftmost cell visited
    pub left: i64,
    /// every visited cell, leftmost to rightmost
    pub tape: Vec<u8>,
    /// only when asked for
    pub records: Vec<Record>,
}

impl Run {
    /// Non-zero cells on the tape.
    pub fn score(&self) -> usize {
        self.tape.iter().filter(|&&c| c != 0).count()
    }
}

/// A run in progress on a table of `Machine::layout`: `tab[base + symbol]` is -1 for no instruction, else
/// `next_base << 5 | write << 1 | right`. The visited cells are `tape[lo..=hi]` and the start cell is at `origin`.
struct Walk<'a> {
    tab: &'a [i32],
    tape: Vec<u8>,
    origin: usize,
    i: usize,
    lo: usize,
    hi: usize,
    base: usize,
    t: u64,
}

/// A place to go on from: steps done, the row, the head as an index of the cells, the position of the first cell.
type From<'a> = (u64, usize, usize, i64, &'a [u8]);

impl<'a> Walk<'a> {
    fn new(tab: &'a [i32], from: Option<From>) -> Walk<'a> {
        let Some((t, base, head, left, cells)) = from else {
            let n = 1 << 12;
            return Walk { tab, tape: vec![0; n], origin: n / 2, i: n / 2, lo: n / 2, hi: n / 2, base: 0, t: 0 };
        };
        let n = (2 * cells.len()).next_power_of_two().max(1 << 12);
        let lo = (n - cells.len()) / 2;
        let mut tape = vec![0; n];
        tape[lo..lo + cells.len()].copy_from_slice(cells);
        let origin = usize::try_from(lo as i64 - left).expect("the start cell is within the buffer");
        Walk { tab, tape, origin, i: lo + head, lo, hi: lo + cells.len() - 1, base, t }
    }

    /// Twice the buffer, the new half on the left when `left`.
    fn grow(&mut self, left: bool) {
        let n = self.tape.len();
        let shift = if left { n } else { 0 };
        let mut tape = vec![0; 2 * n];
        tape[shift..shift + n].copy_from_slice(&self.tape);
        self.tape = tape;
        (self.i, self.lo, self.hi, self.origin) = (self.i + shift, self.lo + shift, self.hi + shift, self.origin + shift);
    }

    /// Goes on until `steps` steps are done in all or the pair read has no instruction: whether it halted.
    /// `at` is called at every record, the head on the new cell.
    fn go(&mut self, steps: u64, mut at: impl FnMut(&Walk)) -> bool {
        loop {
            let e = self.tab[self.base + usize::from(self.tape[self.i])];
            if e < 0 || self.t == steps {
                return e < 0;
            }
            self.tape[self.i] = (e >> 1 & 15) as u8;
            self.base = (e >> 5) as usize;
            self.t += 1;
            if e & 1 == 1 {
                if self.i + 1 == self.tape.len() {
                    self.grow(false);
                }
                self.i += 1;
            } else {
                if self.i == 0 {
                    self.grow(true);
                }
                self.i -= 1;
            }
            if self.i < self.lo {
                self.lo = self.i;
            } else if self.i > self.hi {
                self.hi = self.i;
            } else {
                continue;
            }
            at(self);
        }
    }

    fn pos(&self) -> i64 {
        self.i as i64 - self.origin as i64
    }

    fn left(&self) -> i64 {
        self.lo as i64 - self.origin as i64
    }

    fn cells(&self) -> &[u8] {
        &self.tape[self.lo..=self.hi]
    }
}

struct Runner<'a> {
    machine: &'a Machine,
    tab: Vec<i32>,
    names: Vec<usize>,
}

impl Runner<'_> {
    fn walk(&self, start: Option<&Run>) -> Walk<'_> {
        let from = start.map(|s| {
            let row = self.names.iter().position(|&n| n == s.state).expect("the start's state is one of the machine's");
            let head = usize::try_from(s.head - s.left).ok().filter(|&h| h < s.tape.len());
            (s.steps, row * self.machine.symbols, head.expect("the head of the start is on its tape"), s.left, &s.tape[..])
        });
        Walk::new(&self.tab, from)
    }

    fn state(&self, w: &Walk) -> usize {
        self.names[w.base / self.machine.symbols]
    }

    fn record(&self, w: &Walk) -> Record {
        Record { step: w.t, pos: w.pos(), state: self.state(w) }
    }

    fn stopped(&self, w: &Walk, halted: bool) -> Run {
        let (steps, state, tape) = (w.t, self.state(w), w.cells().to_vec());
        Run { halted, steps, state, head: w.pos(), left: w.left(), tape, records: Vec::new() }
    }
}

fn runner(machine: &Machine) -> Runner<'_> {
    let (tab, names) = machine.layout();
    Runner { machine, tab, names }
}

/// Runs `m` from the blank tape in state A, or on from `start` (an earlier `Run`, or one made by hand with
/// `steps: 0`), until `steps` steps are done in all. With `records`, every record after the start is kept.
/// `run(m, b, _, Some(&run(m, a, _, None)))` is `run(m, b, _, None)` for a <= b.
///
/// # Panics
/// When the head of `start` is not on its tape or its state is neither a row of `m` nor one of its targets.
pub fn run(m: &Machine, steps: u64, records: bool, start: Option<&Run>) -> Run {
    let r = runner(m);
    let (mut walk, mut kept) = (r.walk(start), Vec::new());
    let halted = walk.go(steps, |w| {
        if records {
            kept.push(r.record(w));
        }
    });
    Run { records: kept, ..r.stopped(&walk, halted) }
}

/// What a run of `steps` steps leaves of one side's records: how many there were, and the run as it stood at each
/// of the latest of them, in order (the head on the new cell, `halted` false, no records inside).
#[derive(Clone, Debug, Default)]
pub struct Side {
    pub count: usize,
    pub latest: VecDeque<Run>,
}

/// The end of the run of `steps` steps and, for the left side and the right, its records with the tape at each of
/// the `latest` last ones. One run: a tape is copied when its record is made and dropped when `latest` newer ones
/// of its side exist.
pub fn run_with_tapes(m: &Machine, steps: u64, latest: usize) -> (Run, [Side; 2]) {
    let r = runner(m);
    let (mut walk, mut sides) = (r.walk(None), [Side::default(), Side::default()]);
    let halted = walk.go(steps, |w| {
        let side = &mut sides[usize::from(w.pos() > 0)];
        side.count += 1;
        side.latest.push_back(r.stopped(w, false));
        if side.latest.len() > latest {
            side.latest.pop_front();
        }
    });
    (r.stopped(&walk, halted), sides)
}

// ---- the runner as a C library, for ../fast.py

/// A place to go on from: `steps` done, the visited cells in `tape[0..len]` with the start cell at `tape[-left]`,
/// the head on `tape[head]`, and the row at `base`.
#[repr(C)]
pub struct BmStart {
    steps: i64,
    head: i64,
    left: i64,
    len: i64,
    base: i64,
    tape: *const u8,
}

/// Where the run stopped. `tape[lo..=hi]` are the visited cells, and `head` and `origin` index `tape` too (the
/// start cell may lie outside it); `rec` holds `nrec` triples (step, cell - origin, base).
#[repr(C)]
pub struct BmOut {
    steps: i64,
    head: i64,
    lo: i64,
    hi: i64,
    origin: i64,
    nrec: i64,
    base: i64,
    halted: i64,
    tape: *mut u8,
    rec: *mut i64,
}

fn leak<T>(items: Vec<T>) -> *mut T {
    Box::into_raw(items.into_boxed_slice()).cast()
}

/// Runs the table `tab[0..n]` until `steps` steps are done in all, from the blank tape or from `from`, and fills
/// `o`, which `bm_free` must be given afterwards. Returns 0.
///
/// # Safety
/// `tab` points to `n` entries of a table whose instructions stay inside it and write symbols below its width;
/// `from` is null or points to a `BmStart` with `len` cells at `tape` and the head on one of them; `o` points to
/// a `BmOut`.
#[no_mangle]
pub unsafe extern "C" fn bm_run(tab: *const i32, n: i64, steps: i64, want_rec: i32, from: *const BmStart, o: *mut BmOut) -> i32 {
    let tab = std::slice::from_raw_parts(tab, n as usize);
    let from = from.as_ref().map(|f| {
        (f.steps as u64, f.base as usize, f.head as usize, f.left, std::slice::from_raw_parts(f.tape, f.len as usize))
    });
    let (mut walk, mut rec) = (Walk::new(tab, from), Vec::new());
    let halted = walk.go(steps as u64, |w| {
        if want_rec != 0 {
            rec.extend([w.t as i64, w.pos(), w.base as i64]);
        }
    });
    let cells = walk.cells().to_vec();
    *o = BmOut {
        steps: walk.t as i64,
        head: (walk.i - walk.lo) as i64,
        lo: 0,
        hi: cells.len() as i64 - 1,
        origin: -walk.left(),
        nrec: rec.len() as i64 / 3,
        base: walk.base as i64,
        halted: i64::from(halted),
        tape: leak(cells),
        rec: leak(rec),
    };
    0
}

/// Frees what `bm_run` put in `o`.
///
/// # Safety
/// `o` points to a `BmOut` that `bm_run` filled and that was not freed since.
#[no_mangle]
pub unsafe extern "C" fn bm_free(o: *mut BmOut) {
    let o = &mut *o;
    drop(Box::from_raw(std::ptr::slice_from_raw_parts_mut(o.tape, (o.hi + 1) as usize)));
    drop(Box::from_raw(std::ptr::slice_from_raw_parts_mut(o.rec, 3 * o.nrec as usize)));
    (o.tape, o.rec) = (std::ptr::null_mut(), std::ptr::null_mut());
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn champions_halt_at_their_step_and_not_before() {
        for (text, steps, score) in [
            ("1RB1LB_1LA---", 5, 4),
            ("1RB---_1LB0RC_1LC1LA", 20, 5),
            ("1RB1LB_1LA0LC_---1LD_1RD0RA", 106, 12),
            ("1RB2LB---_2LA2RB1LB", 37, 9),
            ("1RB1LB_1LA1RZ", 6, 4),
            ("---1RA", 0, 0),
            ("1RB1LC_1RC1RB_1RD0LE_1LA1LD_---0LA", 47_176_869, 4097),
        ] {
            let m = parse(text).unwrap();
            let r = run(&m, steps, false, None);
            assert!(r.halted && r.steps == steps && r.score() == score, "{text}");
            assert!(steps == 0 || !run(&m, steps - 1, false, None).halted, "{text}");
            assert_eq!(run(&m, steps + 1000, false, None), r, "{text}");
        }
    }

    #[test]
    fn a_text_that_is_not_strict_is_refused() {
        for bad in ["", " 1RB1LB_1LA---", "1RB1LB_1LA---\n", "1RB1LB_1LA---_", "1RB1L_1LA---", "1RB1LB_1LA",
                    "1XB1LB_1LA---", "2RB1LB_1LA---", "1Rb1LB_1LA---", "1R-1LB_1LA---", "\u{661}RB1LB_1LA---"] {
            assert!(parse(bad).is_err(), "{bad:?}");
        }
        assert!(parse(&"1RB".repeat(11)).is_err() && parse(&["1RB"; 27].join("_")).is_err());
    }

    #[test]
    fn a_run_in_two_parts_is_the_whole_run_and_the_tapes_are_the_runs_to_the_records() {
        let m = parse("1RB2LA1RA1RA_1LB1LA3RB---").unwrap();
        let whole = run(&m, 50_000, true, None);
        let first = run(&m, 20_000, true, None);
        let second = run(&m, 50_000, true, Some(&first));
        assert_eq!(Run { records: Vec::new(), ..second.clone() }, Run { records: Vec::new(), ..whole.clone() });
        assert_eq!([first.records, second.records].concat(), whole.records);
        let (end, sides) = run_with_tapes(&m, 50_000, 5);
        assert_eq!(end, Run { records: Vec::new(), ..whole.clone() });
        assert_eq!(sides[0].count + sides[1].count, whole.records.len());
        for (side, right) in sides.iter().zip([false, true]) {
            let of: Vec<&Record> = whole.records.iter().filter(|r| (r.pos > 0) == right).collect();
            assert_eq!(side.latest.len(), 5.min(of.len()));
            for (kept, record) in side.latest.iter().zip(&of[of.len() - side.latest.len()..]) {
                assert_eq!(*kept, run(&m, record.step, false, None));
                assert_eq!((kept.steps, kept.head, kept.state), (record.step, record.pos, record.state));
            }
        }
    }
}
