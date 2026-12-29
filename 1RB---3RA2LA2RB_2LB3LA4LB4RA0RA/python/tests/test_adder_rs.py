"""experiments/bb2x5/adder_rs against experiments/bb2x5/adder_runs.py: the same draws, tapes, halts and stops.

The Rust engine leaves additions owed and carries them late; the Python one carries each at once. Whatever one
says of a tape the other must say, at the same visit. The Rust engine can also take the runs of markers nearest
the head from a table (clock.rs) and follow only the visits that get below them; that too must say the same.
"""

from __future__ import annotations

import shutil
import subprocess
from pathlib import Path

import pytest

from experiments.bb2x5 import adder_bundle as bundle
from experiments.bb2x5 import adder_chain as chain
from experiments.bb2x5 import adder_runs as ar

CRATE = Path(__file__).resolve().parents[2] / "experiments/bb2x5/adder_rs"
pytestmark = pytest.mark.skipif(shutil.which("cargo") is None, reason="needs cargo and rustc")


@pytest.fixture(scope="module")
def adder():
    done = subprocess.run(["cargo", "build", "--release", "--offline", "--quiet"], cwd=CRATE, capture_output=True,
                          text=True, check=False)  # fmt: skip
    assert done.returncode == 0, done.stderr

    def run(*args: object) -> list[str]:
        done = subprocess.run([str(CRATE / "target/release/adder"), *map(str, args)], capture_output=True, text=True,
                              check=False)  # fmt: skip
        assert done.returncode == 0, done.stderr
        return done.stdout.splitlines()

    return run


def kept(visit: int, k: int) -> ar.Runs:
    f = ar.Runs()
    for _ in range(visit):
        f.visit()
    f.keep(k)
    return f


def by_python(f: ar.Runs, first: int, last: int) -> list[str]:
    """What the Rust program prints, said by the Python engine: each draw, then how it ended."""
    out = []
    for v in range(first, last + 1):
        try:
            lead, read, runs = f.visit()
        except ar.Halted:
            return [*out, f"HALTED in visit {v}"]
        except ar.Unknown as why:
            return [*out, f"stopped in visit {v}: {why}"]
        if read:
            out.append(f"visit {v:>12}: {lead} leading digits kept, {read} read, {runs} runs of markers")
    return [*out, f"followed to visit {last}: {f.lead()} leading digits kept"]


def test_the_rust_side_passes_its_own_tests():
    done = subprocess.run(["cargo", "test", "--offline", "--quiet"], cwd=CRATE, capture_output=True, text=True,
                          check=False)  # fmt: skip
    assert done.returncode == 0, done.stdout + done.stderr


def test_the_same_draws_and_the_same_tape_after(adder, tmp_path):
    f = kept(400, 280)
    (tmp_path / "in").write_text(f.dump(400))
    said = adder(tmp_path / "in", 6000, tmp_path / "out")
    assert said[:-1] == by_python(f, 400, 6000)
    assert (tmp_path / "out").read_text() == f.dump(6001)
    assert len(said) == 15 and said[-3] == "visit         5670: 237 leading digits kept, 1 read, 17 runs of markers"


def test_the_deep_run_ends_in_a_halt_by_both_engines(adder):
    """The tape the deep run wrote at the start of visit 162,377,096,646: both engines halt in that visit."""
    halt = 162_377_096_646
    before = CRATE / f"tapes/visit_{halt}.txt"
    f, visit = ar.Runs.load(before.read_text())
    assert visit == halt and by_python(f, halt, halt) == [f"HALTED in visit {halt}"] == adder(before, halt)[:1]


def test_a_run_goes_on_from_the_tape_it_wrote(adder, tmp_path):
    (tmp_path / "in").write_text(kept(400, 280).dump(400))
    whole = adder(tmp_path / "in", 6000, tmp_path / "whole")
    first = adder(tmp_path / "in", 2000, tmp_path / "half")
    second = adder(tmp_path / "half", 6000, tmp_path / "parts")
    assert (tmp_path / "half").read_text().startswith("visit 2001\n")
    assert first[:-2] + second[:-2] == whole[:-2]  # the last two lines say how far it went
    assert (tmp_path / "parts").read_text() == (tmp_path / "whole").read_text()


def test_it_stops_where_the_kept_digits_are_used_up(adder, tmp_path):
    f = kept(300, 40)
    (tmp_path / "in").write_text(f.dump(300))
    want = by_python(f, 300, 3000)
    assert want[-1] == "stopped in visit 2400: the kept digits are used up"
    assert adder(tmp_path / "in", 3000)[:-1] == want


def test_tapes_like_the_true_one_halt_in_the_same_visit(adder, tmp_path):
    """Eighty-one tapes with other digits between the runs of markers (see `siblings`), each to visit 600."""
    ends = []
    for g in ar.sibling_tapes(100, 81):
        g.keep(80)
        (tmp_path / "in").write_text(g.dump(100))
        want = by_python(g, 100, 600)
        assert adder(tmp_path / "in", 600)[:-1] == want
        ends.append(want[-1].split()[0])
    assert (ends.count("HALTED"), ends.count("followed"), ends.count("stopped")) == (11, 70, 0)


def draws(said: list[str]) -> list[str]:
    return [line for line in said if " read, " in line]


def by_table(adder, tmp_path, f: ar.Runs, first: int, last: int, runs: int) -> list[str]:
    """What the Rust program says of its tables, having followed `f` with `runs` runs from a table: its draws and
    its tape at the end are held to the Python engine here."""
    (tmp_path / "in").write_text(f.dump(first))
    said = adder(tmp_path / "in", last, tmp_path / "table", runs)
    told = [line for line in said if " read, " not in line]
    end = int(told[-2].split()[3].rstrip(":"))
    assert [*draws(said), told[-2]] == by_python(f, first, end)
    assert (tmp_path / "table").read_text() == f.dump(end + 1)
    return told[:-2]


def test_with_the_nearest_runs_from_a_table_it_says_the_same(adder, tmp_path):
    told = by_table(adder, tmp_path, kept(400, 280), 400, 6000, 4)
    assert told[0] == "a table of the 4 runs nearest the head: 54 visits, 36 of them below those runs, 3 classes, from visit 562"
    assert told[1] == "visit          615 done: the period to it, one visit at a time, ends the same"
    assert [int(line.split()[1]) for line in told[1:]] == [615, 669, 777, 993, 1425, 2289, 4017]


def test_a_table_is_not_written_where_three_periods_differ(adder, tmp_path):
    """The sixth run is young at visit 400, and three periods on it the first of them still differs."""
    told = by_table(adder, tmp_path, kept(400, 280), 400, 6000, 6)
    assert told[0] == "no table at visit 1375: the visits that go below differ in visit 2 of the period"
    assert told[1] == "a table of the 6 runs nearest the head: 486 visits, 138 of them below those runs, 5 classes, from visit 2833"
    assert len(told) == 5


def test_tapes_like_the_true_one_halt_in_the_same_visit_by_table(adder, tmp_path):
    """The eighty-one tapes again, with four runs from a table: a halt is in the same visit, or after the table's
    last whole period."""
    for g in ar.sibling_tapes(100, 81):
        g.keep(80)
        (tmp_path / "in").write_text(g.dump(100))
        said = adder(tmp_path / "in", 600, tmp_path / "out", 4)
        ended = next(line for line in reversed(said[:-1]) if " read, " not in line and " done" not in line)
        if ended.startswith("followed"):
            end = int(ended.split()[3].rstrip(":"))
            assert [*draws(said), ended] == by_python(g, 100, end)
        else:
            assert [*draws(said), ended] == by_python(g, 100, 10**4)


def test_a_chain_of_tapes_holds_link_by_link(adder):
    """adder_chain.py on tapes the Python engine wrote: a tape like the true one that halts in visit 514, its
    tape at visit 200 and the tape at the start of the halting visit. Every link holds one visit at a time and
    with a table of 4 runs, the last by a halt in that visit; with a marker more on the middle tape the link to
    it does not hold."""
    f = next(g for g in ar.sibling_tapes(100, 81) if by_python(g.copy(), 100, 600)[-1].startswith("HALTED"))
    f.keep(80)
    halt = int(by_python(f.copy(), 100, 600)[-1].split()[-1])
    tapes = [f.dump(100)]
    for visit in (200, halt):
        for _ in range(chain.visit_of(tapes[-1]), visit):
            f.visit()
        tapes.append(f.dump(visit))
    for runs in (0, 4):
        said = chain.chain(tapes, runs, 1)
        assert halt == 514 and [line.split(": ")[0] for line in said] == ["visit 100 to visit 200", "visit 200 to visit 514"]
        assert "the same tape" in said[0] and said[1].endswith(f"halts in visit {halt}")
        spoiled = [tapes[0], tapes[1].replace("left M ", "left M 1", 1), tapes[2]]
        assert chain.chain(spoiled, runs, 1)[0].endswith("DOES NOT HOLD")


def test_the_folder_for_outside_readers_stands_alone(tmp_path):
    """adder_bundle.py: the page for outside readers shows the tape of the halting visit as `configs.txt` has
    it, the engine in the folder builds with nothing of this repository beside it and halts in that visit from
    the folder's tape, and making the folder twice gives the same file."""
    out = tmp_path / "bb25-07-halt"
    bundle.bundle(out)
    last = (out / "configs.txt").read_text().splitlines()[-1]
    assert last.startswith("162377096646\t... 4030") and f"    {last.split(chr(9))[1]}\n" in (out / "README.md").read_text()
    assert len((out / "configs.txt").read_text().splitlines()) == 1 + len(list((out / "tapes").iterdir()))
    first = bundle.packed(out)
    built = subprocess.run(["cargo", "build", "--release", "--offline", "--quiet"], cwd=out / "engine",
                           capture_output=True, text=True, check=False)  # fmt: skip
    assert built.returncode == 0, built.stderr
    said = subprocess.run([str(out / "engine/target/release/adder"), out / "tapes/visit_162377096646.txt", "162377096646"],
                          capture_output=True, text=True, check=True)  # fmt: skip
    assert said.stdout.splitlines()[0] == "HALTED in visit 162377096646"
    shutil.rmtree(out / "engine/target")
    (out / "engine/Cargo.lock").unlink()
    bundle.bundle(out)
    assert bundle.packed(out) == first

