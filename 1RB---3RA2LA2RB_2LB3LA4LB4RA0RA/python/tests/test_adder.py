"""experiments/bb2x5/adder.py against `beaver.tm`: the number, the program, and the model that follows them."""

from __future__ import annotations

from itertools import product

from beaver.tm import run
from beaver.tm.simulate import Result
from experiments.bb2x5 import adder as od
from experiments.bb2x5.adder import MACHINE

INSTRUCTIONS = (b"\x02", b"\x04\x04", b"\x04\x02")


def words(alphabet, most: int):
    for size in range(most + 1):
        yield from product(alphabet, repeat=size)


def on(tape: bytes, head: int) -> Result:
    return Result(halted=False, steps=0, state=od.A, head=head, left=0, tape=tape)


def test_tokens_and_cells() -> None:
    assert od.cells("10M2") == bytes((4, 3, 2, 0, 0)) and od.tokens(od.cells("10M2")) == "10M2"
    assert od.add_one("") == "1" and od.add_one("2") == "10" and od.add_one("1M") == "10M"
    assert od.add_one("2MM") == "20MM"  # four more, left of two markers


def test_a_program_does_what_it_says() -> None:
    """Every number of up to 4 tokens before every program of up to 3 instructions, run to the first new right cell."""
    cases = grew = 0
    for number in map("".join, words("012M", 4)):
        for program in map(b"".join, words(INSTRUCTIONS, 3)):
            if not program:
                continue
            tape = b"\x01" + od.cells(number)
            start = on(tape + program, len(tape))
            r = run(MACHINE, 10**5, start=start, with_records=True)
            out = next(x for x in r.records if x.pos >= len(start.tape))
            q = run(MACHINE, out.step, start=start)
            assert q.state == od.A and q.tape[:-1] == b"\x01" + od.cells(od.execute(number, program)), (number, program)
            cases, grew = cases + 1, grew + (len(q.tape) > len(start.tape) + 1)
    assert (cases, grew) == (13299, 1785)


def by_runner(start: Result | None, steps: int) -> tuple[list[tuple[str, bytes]], bool]:
    """Every new cell as ("L" or "R", the tape then), and whether the machine halted within `steps`."""
    r = run(MACHINE, steps, start=start, with_records=True)
    edge = 0 if start is None else len(start.tape)
    out = []
    for x in r.records:
        if not 0 <= x.pos < edge:
            out.append(("L" if x.pos < 0 else "R", run(MACHINE, x.step, start=start).tape))
    return out, r.halted


def by_model(f: od.Follow, wanted: int) -> bool:
    """Move `f` until it has `wanted` new cells; True if it halted on the way."""
    f.events = []
    try:
        for _ in range(100000):
            if len(f.events) >= wanted:
                break
            f.move()
    except od.Halted:
        return True
    return False


def same(got: list[tuple[str, bytes]], want: list[tuple[str, bytes]], halted: bool = False) -> bool:
    """The same sides in the same order, and the same tape wherever the model says what the tape is. One
    addition can make several new left cells, so a model that has not halted may be a few cells ahead."""
    enough = len(got) == len(want) if halted else len(got) >= len(want)
    return enough and all(g[0] == w[0] and g[1] in (b"", w[1]) for g, w in zip(got, want))


def test_model_meets_the_runner_from_the_blank_tape() -> None:
    want, halted = by_runner(None, 10**8)
    f = od.Follow()
    assert not halted and not by_model(f, len(want))
    assert same(f.events, want)
    assert (f.lefts, f.rights, sum(1 for _, tape in f.events if tape)) == (25, 55, 55)


def test_model_meets_the_runner_on_small_tapes() -> None:
    """Every number of up to 3 tokens before every program of up to 2 instructions, for 20,000 steps."""
    tapes = halts = 0
    for number in map("".join, words("012M", 3)):
        for program in map(b"".join, words(INSTRUCTIONS, 2)):
            tape = b"\x01" + od.cells(number) + program
            head = len(tape) - len(program)
            want, halted = by_runner(on(tape + b"\x00" * (not program), head), 20000)
            f = od.Follow(bytearray(tape + b"\x00" * (not program)), head)
            stopped = by_model(f, len(want) + halted)
            assert stopped == halted and same(f.events, want, halted), (number, program)
            tapes, halts = tapes + 1, halts + halted
    assert (tapes, halts) == (1105, 654)


def test_followed_through_forty_visits() -> None:
    f = od.Follow()
    rows = od.visits(f, 40)
    assert [lefts for lefts, _, _ in rows[:12]] == [1, 3, 5, 6, 7, 9, 10, 11, 17, 19, 20, 21]
    assert [kept for _, _, kept in rows[:12]] == [0, 0, 3, 3, 7, 4, 12, 0, 19, 15, 24, 15]  # counted on the tape the visit began with
    assert rows[8][1] == "2012M2M021M1M1MMMMM0MMMMMMMM1M"
    assert all(number.endswith("M" * i + "1M") for i, (_, number, _) in enumerate(rows[4:], 4))
    assert (f.lefts, len(f.tape), f.additions) == (66, 227, 1264)
