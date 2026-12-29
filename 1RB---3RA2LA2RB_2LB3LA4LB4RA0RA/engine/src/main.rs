//! Follow #07 `1RB---3RA2LA2RB_2LB3LA4LB4RA0RA` from a tape written by experiments/bb2x5/adder_runs.py, keeping
//! only the low leading digits, and list the draws: the visits in which A going left reads leading digits.
//!
//!     adder TAPE LAST [OUT [RUNS]]
//!
//! TAPE is the tape at the start of some visit, which its first line names (`python -m
//! experiments.bb2x5.adder_runs 2999 --keep 280 --dump TAPE` writes the one for visit 3000). The visits from
//! there to LAST are followed. The tape is written to OUT, if given, in the same form after every REPORT visits
//! and at the end, so a run that is cut short goes on from OUT. It stops before LAST if the machine halts or
//! the kept digits are used up, and says which.
//!
//! With RUNS, that many runs of markers nearest the head are taken from a table (clock.rs) once three periods of
//! them agree, and only the visits that get below them are followed one by one. It then goes on to the end of
//! the period LAST lies in, and writes OUT at the end of a period.

mod clock;
mod num;
mod tape;

use num::Num;
use std::fmt::Write as _;
use clock::Clock;
use tape::{Left, Right, Stop, Tape};

const MACHINE: &str = "1RB---3RA2LA2RB_2LB3LA4LB4RA0RA";
const REPORT: u64 = 100_000_000;

fn number(text: &str) -> Result<u64, String> {
    text.parse().map_err(|_| format!("not a number: {text:?}"))
}

fn left_run(kind: &str, a: &str, b: &str) -> Result<Left, String> {
    Ok(match kind {
        "D" => Left::Digits { n: number(a)? as u32, x: u64::from_str_radix(b, 3).map_err(|e| e.to_string())? },
        "M" => Left::Markers(number(a)?),
        _ => Left::Cell(number(a)? as u8),
    })
}

fn right_run(kind: &str, a: &str, b: &str) -> Result<Right, String> {
    Ok(match kind {
        "Z" => Right::Zeros(number(a)?),
        "W" => Right::Words { n: number(a)?, first: b == "1" },
        _ => Right::Cell(number(a)? as u8),
    })
}

/// A tape and the visit about to begin, from its text: `visit V`, `state S`, `rightward 0|1`, `lead N DIGITS`,
/// then a line for each run, `left ...` from the leading digits towards the head and `right ...` from the far
/// end towards the head.
fn load(text: &str) -> Result<(Tape, u64), String> {
    let machine = beaver_tm::parse(MACHINE)?;
    let mut lines = text.lines().map(|l| l.split_whitespace().collect::<Vec<_>>());
    let mut field = |name: &str| match lines.next() {
        Some(w) if w.first() == Some(&name) => Ok(w),
        other => Err(format!("expected a line {name:?}, found {other:?}")),
    };
    let (visit, state, rightward, lead) = (field("visit")?, field("state")?, field("rightward")?, field("lead")?);
    if number(lead[1])? > u64::from(num::DIGITS - tape::SPARE) {
        return Err(format!("{} leading digits: at most {} can be kept", lead[1], num::DIGITS - tape::SPARE));
    }
    let mut tape = Tape::new(machine, Num::from_digits(lead[2]), number(lead[1])? as u32, number(state[1])? as usize, rightward[1] == "1");
    for w in lines {
        let last = w.get(3).copied().unwrap_or("");
        match w[0] {
            "left" => tape.place_left(left_run(w[1], w[2], last)?),
            "right" => tape.right.push(right_run(w[1], w[2], last)?),
            other => return Err(format!("not a line of a tape: {other:?}")),
        }
    }
    Ok((tape, number(visit[1])?))
}

fn dump(tape: &mut Tape, visit: u64) -> String {
    tape.settle_all();
    let mut out = format!("visit {visit}\nstate {}\nrightward {}\nlead {} {}\n", tape.state, u8::from(tape.rightward), tape.lead_n, tape.lead.digits(tape.lead_n));
    for run in &tape.left {
        let _ = match run.run {
            Left::Digits { n, x } => writeln!(out, "left D {n} {}", Num::small(x).digits(n)),
            Left::Markers(r) => writeln!(out, "left M {r}"),
            Left::Cell(c) => writeln!(out, "left C {c}"),
        };
    }
    for run in &tape.right {
        let _ = match run {
            Right::Zeros(n) => writeln!(out, "right Z {n}"),
            Right::Words { n, first } => writeln!(out, "right W {n} {}", u8::from(*first)),
            Right::Cell(c) => writeln!(out, "right C {c}"),
        };
    }
    out
}

/// Write the tape at the start of `visit`: to a file beside `out` first, so that `out` is always whole.
fn save(tape: &mut Tape, visit: u64, out: Option<&String>) -> Result<(), String> {
    let Some(out) = out else { return Ok(()) };
    let beside = format!("{out}.new");
    std::fs::write(&beside, dump(tape, visit)).map_err(|e| format!("{beside}: {e}"))?;
    std::fs::rename(&beside, out).map_err(|e| format!("{out}: {e}"))
}

fn say(visit: u64, (lead, read, runs): (u32, u32, usize)) {
    if read > 0 {
        println!("visit {visit:>12}: {lead} leading digits kept, {read} read, {runs} runs of markers");
    }
}

/// A tape being followed: `visit` is the next visit, and the one it stopped in if it stops.
struct Run<'a> {
    tape: Tape,
    visit: u64,
    last: u64,
    out: Option<&'a String>,
    /// How many times REPORT visits had been done at the last report.
    reported: u64,
}

impl Run<'_> {
    /// Say so, and write the tape, when another REPORT visits are done.
    fn report(&mut self) -> Result<(), String> {
        let done = self.visit - 1;
        if done / REPORT > self.reported {
            self.reported = done / REPORT;
            println!("visit {done:>12} done");
            save(&mut self.tape, self.visit, self.out)?;
        }
        Ok(())
    }

    /// Follow every visit to `last`; why it stopped, if it did.
    fn one_by_one(&mut self) -> Result<Option<Stop>, String> {
        while self.visit <= self.last {
            self.tape.slim();
            match self.tape.visit() {
                Err(why) => return Ok(Some(why)),
                Ok(said) => say(self.visit, said),
            }
            self.visit += 1;
            self.report()?;
        }
        Ok(None)
    }

    /// Follow three periods at a time until a table of the `runs` runs nearest the head can be written.
    fn table(&mut self, runs: usize) -> Result<Result<Clock, Option<Stop>>, String> {
        while self.visit <= self.last {
            self.tape.slim();
            match Clock::build(&mut self.tape, &mut self.visit, runs, &mut say) {
                Err(why) => return Ok(Err(Some(why))),
                Ok(Ok(clock)) => return Ok(Ok(clock)),
                Ok(Err(why)) => println!("no table at visit {}: {why}", self.visit),
            }
            self.report()?;
        }
        Ok(Err(None))
    }

    /// Follow to the end of the period `last` lies in, with the `runs` runs nearest the head from a table.
    fn by_table(&mut self, runs: usize) -> Result<Option<Stop>, String> {
        let mut clock = match self.table(runs)? {
            Ok(clock) => clock,
            Err(end) => return Ok(end),
        };
        println!("{}, from visit {}", clock.told(), self.visit);
        while self.visit <= self.last {
            self.tape.slim();
            let twin = clock.due().then(|| (self.tape.clone(), self.visit));
            if let Err(why) = clock.period(&mut self.tape, &mut self.visit, &mut say) {
                return Ok(Some(why));
            }
            if let Some(end) = twin.and_then(|(twin, from)| self.twin_differs(twin, from)) {
                return Ok(Some(end));
            }
            self.report()?;
        }
        Ok(None)
    }

    /// The period just followed by table, followed one visit at a time on `twin`, the tape as it was at visit
    /// `from`: nothing if the two end the same. A table skips the visits that stay in the clock, so a halt in
    /// one of them, or a clock that stopped keeping time, shows only here.
    fn twin_differs(&mut self, mut twin: Tape, from: u64) -> Option<Stop> {
        for visit in from..self.visit {
            if let Err(why) = twin.visit() {
                self.visit = visit;
                return Some(why);
            }
        }
        let same = dump(&mut twin, self.visit) == dump(&mut self.tape, self.visit);
        println!("visit {:>12} done: the period to it, one visit at a time, ends the same", self.visit - 1);
        (!same).then_some(Stop::Unknown("the table and the visits one by one do not end the same"))
    }
}

fn main() -> Result<(), String> {
    let args: Vec<String> = std::env::args().collect();
    let [_, file, last, rest @ ..] = args.as_slice() else {
        return Err("usage: adder TAPE LAST [OUT [RUNS]]".into());
    };
    let (tape, visit) = load(&std::fs::read_to_string(file).map_err(|e| format!("{file}: {e}"))?)?;
    let mut run = Run { tape, visit, last: number(last)?, out: rest.first(), reported: (visit - 1) / REPORT };
    let end = match rest.get(1) {
        Some(runs) => run.by_table(number(runs)? as usize)?,
        None => run.one_by_one()?,
    };
    match end {
        Some(Stop::Halted) => println!("HALTED in visit {}", run.visit),
        Some(Stop::Unknown(why)) => println!("stopped in visit {}: {why}", run.visit),
        None => {
            println!("followed to visit {}: {} leading digits kept", run.visit - 1, run.tape.lead_n);
            save(&mut run.tape, run.visit, run.out)?;
        }
    }
    println!("the runs right of the leading digits held at most {} digits", run.tape.most_digits);
    Ok(())
}
