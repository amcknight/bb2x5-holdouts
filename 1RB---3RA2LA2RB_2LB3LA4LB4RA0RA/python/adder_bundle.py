"""#07's halt in one folder that needs nothing else of this repository, and that folder as one file.

    python -m experiments.bb2x5.adder_bundle OUT      writes the folder OUT and the file OUT.tar.gz

For people outside who would check the claim (ADDER_CLAIM.md, which becomes the folder's README): the tapes of
the deep run on one line each in the notation of the bbchallenge thread (`configs.txt`) and as `adder_rs`
reads them, the Rust engine with the one crate of ours it uses beside it so that `cargo build` is all it wants,
the proof in Rocq of the last visit, and the Python engine, the models, the tests and the two pages for
reading. Two runs write the same file: the names are in order and the archive holds no time and no owner.
"""

from __future__ import annotations

import argparse
import gzip
import io
import shutil
import tarfile
from pathlib import Path

from experiments.bb2x5 import adder_chain
from experiments.bb2x5 import adder_runs as ar

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CRATE = HERE / "adder_rs"
PYTHON = ["adder.py", "adder_visits.py", "adder_runs.py", "adder_chain.py", "adder_bundle.py"]
ROCQ = ["Makefile", "_CoqProject"]  # beside the .v files, their page and the script that wrote Tape.v
TESTS = ["test_adder.py", "test_adder_visits.py", "test_adder_runs.py", "test_adder_rs.py"]


def kept_tapes() -> list[Path]:
    return sorted((CRATE / "tapes").glob("visit_*.txt"), key=lambda p: int(p.stem.split("_")[1]))


def configs() -> str:
    """A line for visit 3,000 with the whole tape, then one for each kept tape: the visit, a tab, the tape."""
    f = ar.Runs()
    for _ in range(adder_chain.FIRST):
        f.visit()
    lines = [f"{adder_chain.FIRST}\t{f.shown()}"]
    for path in kept_tapes():
        g, visit = ar.Runs.load(path.read_text(encoding="utf-8"))
        lines.append(f"{visit}\t{g.shown()}")
    return "\n".join(lines) + "\n"


def bundle(out: Path) -> None:
    shutil.rmtree(out, ignore_errors=True)
    for folder in ("tapes", "engine/src", "engine/tm", "python/tests", "rocq"):
        (out / folder).mkdir(parents=True)
    shutil.copy(HERE / "ADDER_CLAIM.md", out / "README.md")
    shutil.copy(HERE / "CLOCK.md", out / "CLOCK.md")
    account = (HERE / "ADDER.md").read_text(encoding="utf-8")
    assert "(ADDER_CLAIM.md)" in account
    (out / "ADDER.md").write_text(account.replace("(ADDER_CLAIM.md)", "(README.md)"), encoding="utf-8")
    (out / "configs.txt").write_text(configs(), encoding="utf-8")
    for path in kept_tapes():
        shutil.copy(path, out / "tapes" / path.name)
    for path in sorted((CRATE / "src").glob("*.rs")):
        shutil.copy(path, out / "engine/src" / path.name)
    shutil.copy(CRATE / "Cargo.lock", out / "engine/Cargo.lock")
    ours = 'path = "../../../beaver/tm/rust"'
    manifest = (CRATE / "Cargo.toml").read_text(encoding="utf-8")
    assert manifest.count(ours) == 1
    (out / "engine/Cargo.toml").write_text(manifest.replace(ours, 'path = "tm"'), encoding="utf-8")
    for name in ("Cargo.toml", "tm.rs"):
        shutil.copy(ROOT / "beaver/tm/rust" / name, out / "engine/tm" / name)
    for path in sorted(p for p in (HERE / "rocq").iterdir() if p.suffix in (".v", ".md", ".py") or p.stem in ROCQ):
        shutil.copy(path, out / "rocq" / path.name)
    for name in PYTHON:
        shutil.copy(HERE / name, out / "python" / name)
    for name in TESTS:
        shutil.copy(ROOT / "tests/bb2x5" / name, out / "python/tests" / name)


def plain(member: tarfile.TarInfo) -> tarfile.TarInfo:
    member.mtime, member.uid, member.gid, member.uname, member.gname = 0, 0, 0, "", ""
    member.mode = 0o755 if member.isdir() else 0o644
    return member


def packed(folder: Path) -> bytes:
    """The folder as a gzipped tar that depends on nothing but the files' names and bytes."""
    tar = io.BytesIO()
    with tarfile.open(fileobj=tar, mode="w", format=tarfile.PAX_FORMAT) as archive:
        for path in [folder, *sorted(folder.rglob("*"))]:
            archive.add(path, arcname=path.relative_to(folder.parent).as_posix(), recursive=False, filter=plain)
    out = io.BytesIO()
    with gzip.GzipFile(fileobj=out, mode="wb", mtime=0) as zipped:
        zipped.write(tar.getvalue())
    return out.getvalue()


def main() -> None:
    ap = argparse.ArgumentParser(description="Write #07's halt as a folder that stands alone, and as one file.")
    ap.add_argument("out", type=Path)
    args = ap.parse_args()
    bundle(args.out)
    args.out.with_name(args.out.name + ".tar.gz").write_bytes(packed(args.out))


if __name__ == "__main__":
    main()
