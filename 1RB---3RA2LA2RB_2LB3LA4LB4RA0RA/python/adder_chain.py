"""#07's deep run as a chain of tapes: follow each tape of `adder_rs/tapes` to the next, and the last to the halt.

    python -m experiments.bb2x5.adder_chain --jobs 3             every link, with a table of 15 runs
    python -m experiments.bb2x5.adder_chain --runs 0 --jobs 8    one visit at a time: no table, 300,000 visits a second

The run that found the halt in visit 162,377,096,646 wrote its tape now and then, and those tapes are kept. A
link is two of them, one after the other. It holds if the engine, started on the first, comes to the second:
with `--runs 0` it is followed one visit at a time to the second's visit and must write the second's text; with
a table it stops at the end of the period that visit lies in, so the second tape is followed one visit at a time
to the same visit and the two texts must be the same. The last tape is the start of the halting visit: the
link to it holds if the engine halts in that visit from the tape before, and it holds itself if the engine
halts in it. The first tape is not kept: it is the Python engine's at visit 3,000 with 280 leading digits kept,
written afresh here.

Links share nothing, so they go to workers, and the chain can be made again with another table than the one
that found the halt (it used 16 runs). What a chain that holds shows is that this engine, with these settings,
goes from the tape at visit 3,000 to the halt; that its moves are the machine's is held by the tests and by
nothing here.
"""

from __future__ import annotations

import argparse
import subprocess
import tempfile
from pathlib import Path

from beaver.host import jobs, program
from beaver.workers import each
from experiments.bb2x5 import adder_runs as ar

CRATE = Path(__file__).resolve().parent / "adder_rs"
FIRST, KEPT = 3000, 280  # where adder_rs took over from the Python engine, and the leading digits it was given


def first_tape() -> str:
    f = ar.Runs()
    for _ in range(FIRST):
        f.visit()
    f.keep(KEPT)
    return f.dump(FIRST)


def visit_of(tape: str) -> int:
    return int(tape.split(maxsplit=2)[1])


def adder(tape: str, last: int, runs: int, folder: Path) -> tuple[list[str], str]:
    """What `adder` says of `tape` followed to visit `last`, and the tape it wrote, if it wrote one."""
    (folder / "in").write_text(tape, encoding="utf-8")
    (folder / "out").unlink(missing_ok=True)
    table = [str(runs)] if runs else []
    done = subprocess.run([str(CRATE / "target/release" / program("adder")), folder / "in", str(last), folder / "out",
                           *table], capture_output=True, text=True, check=True)  # fmt: skip
    return done.stdout.splitlines(), (folder / "out").read_text(encoding="utf-8") if (folder / "out").exists() else ""


def halt_in(said: list[str]) -> int:
    """The visit `adder` halted in, or 0."""
    halted = [line for line in said if line.startswith("HALTED in visit ")]
    return int(halted[0].split()[-1]) if halted else 0


def link(work: tuple[str, str, int, bool]) -> str:
    """Whether the engine comes from the first tape to the second; `ends` if the second begins the halting visit."""
    a, b, runs, ends = work
    va, vb = visit_of(a), visit_of(b)
    with tempfile.TemporaryDirectory() as tmp:
        said, got = adder(a, vb - 1, runs, Path(tmp))
        if halt_in(said):
            holds, how = ends and halt_in(said) == vb, f"halts in visit {halt_in(said)}"
        elif visit_of(got) == vb:
            holds, how = got == b, "the same tape there"
        else:
            holds = not ends and adder(b, visit_of(got) - 1, 0, Path(tmp))[1] == got
            how = f"the same tape at visit {visit_of(got) - 1}, where the period ends"
        if ends and holds:
            holds, how = halt_in(adder(b, vb, 0, Path(tmp))[0]) == vb, f"halts in visit {vb}"
    return f"visit {va} to visit {vb}: {how if holds else 'DOES NOT HOLD'}"


def chain(tapes: list[str], runs: int, workers: int) -> list[str]:
    """A line for each link of `tapes`, which are in the order of their visits and end with the halting visit's."""
    links = [(a, b, runs, b is tapes[-1]) for a, b in zip(tapes, tapes[1:], strict=False)]
    return [line for _, line in each(link, links, workers)]


def main() -> None:
    ap = argparse.ArgumentParser(description="Follow each kept tape of #07's deep run to the next, and to the halt.")
    ap.add_argument("--runs", type=int, default=15, help="the runs of markers taken from a table; 0 for no table")
    ap.add_argument("--jobs", type=int, default=jobs())
    args = ap.parse_args()
    subprocess.run(["cargo", "build", "--release", "--offline", "--quiet"], cwd=CRATE, check=True)
    kept = sorted((CRATE / "tapes").glob("visit_*.txt"), key=lambda p: int(p.stem.split("_")[1]))
    tapes = [first_tape(), *(p.read_text(encoding="utf-8") for p in kept)]
    for line in chain(tapes, args.runs, args.jobs):
        print(line, flush=True)


if __name__ == "__main__":
    main()
