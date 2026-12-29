"""experiments/bb2x5/adder_visits.py: the table against `beaver.tm`, the visit rule and the value against the model."""

from __future__ import annotations

import re
from itertools import product

from beaver.tm import run
from beaver.tm.simulate import Result
from experiments.bb2x5 import adder
from experiments.bb2x5 import adder_visits as av
from experiments.bb2x5.adder import MACHINE


def leaves(cells: list[int] | bytes, head: int, state: str) -> tuple[str, bytes, str]:
    """Run on these cells alone until the head leaves them: (the cells then, where it left or "halt", the state)."""
    start = Result(halted=False, steps=0, state="AB".index(state), head=head, left=0, tape=bytes(cells))
    r = run(MACHINE, 10**5, start=start, with_records=True)
    if not r.records:
        assert r.halted
        return "halt", r.tape, "AB"[r.state] if r.state < 2 else "A"
    q = run(MACHINE, r.records[0].step, start=start)
    return ("left", q.tape[1:], "AB"[q.state]) if r.records[0].pos < 0 else ("right", q.tape[:-1], "AB"[q.state])


def test_the_table_is_the_machine() -> None:
    for state, read, written, after, where in av.TABLE:
        got = leaves([int(c) for c in read], 0, state)
        assert got[:2] == (where, bytes(int(c) for c in written)), (state, read)
        assert where == "halt" or got[2] == after, (state, read)
    reads = {(s, r) for s, r, *_ in av.TABLE}
    assert {("B", c) for c in "01234"} <= reads and {("A", c) for c in "123"} <= reads
    assert {("A", a + b) for a in "04" for b in "01234"} <= reads and len(av.TABLE) == 18


def test_plus_is_adding_one_many_times() -> None:
    for number in map("".join, (w for n in range(5) for w in product("012M", repeat=n))):
        by_ones = number
        for more in range(1, 10):
            by_ones = adder.add_one(by_ones)
            assert av.plus(number, more) == by_ones, (number, more)
        assert av.value(av.plus(number, 7)) == av.value(number) + 7
        assert av.value(number + "0") == 3 * av.value(number) and av.value(number + "M") == av.value(number) / 2


def test_the_opening() -> None:
    """A on the blank after `1 M`: one is added to the left, and then A sets off left with OPENING behind it."""
    assert leaves([4, 2, 0, 0, 0, 0, 0], 3, "A") == ("left", bytes([4, 4, 2, 4, 4, 3, 2]), "B")
    assert leaves([4, 4, 2, 4, 4, 3, 2], 0, "A") == ("left", bytes(av.OPENING), "A")


def test_a_marker_met_going_left() -> None:
    for j in range(1, 9):
        assert leaves([2, 0] * j + [2], 2 * j - 1, "A") == ("left", bytes([2, 2] + [4, 2] * (j - 1) + [4]), "A")


def test_the_visit_rule_and_the_value_on_the_blank_tape() -> None:
    rows = adder.visits(adder.Follow(), 200)
    by_rule, first_digit = {0: 0, 1: 0}, 0
    for v in range(3, len(rows)):
        number, after = rows[v - 1][1], rows[v][1]
        p, j = av.parts(number)
        assert j == v - 1 and p[-1] == "01"[v % 2 == 0]
        told = av.visit(number)
        assert told in (None, after), v
        by_rule[v % 2] += told is not None
        k = av.correction(number, after, v)
        if v % 2:
            assert k == 0
        elif re.fullmatch(r".*1M+0", av.plus(p, 2**j)):  # it stops at the first digit left of the second run
            assert k == 2
            first_digit += 1
    assert (by_rule, first_digit) == ({1: 99, 0: 46}, 33)


def test_it_can_halt_on_a_1_in_the_middle() -> None:
    """Fourteen digits 1 guard the left end, and the machine still halts: on a 1 that A wrote on a 0 (the rows
    0 3 and 0 4) and came back to. Six digits right of the guard decide it."""
    guard, halts = "1" * 14, []
    for low in map("".join, product("012", repeat=6)):
        tape = b"\x01" + adder.cells(guard + low + "MM0MMM1M") + b"\x00"
        r = run(MACHINE, 300000, start=Result(halted=False, steps=0, state=adder.A, head=len(tape) - 1, left=0, tape=tape))
        if r.halted:
            assert r.left == 0 and r.tape[r.head] == 1 and r.head > 0, low  # no new left cell, and not the left end's 1
            halts.append((low, r.steps, r.head))
    quick = [h for h in halts if h[1] < 1000]
    assert (len(halts), len(quick), quick[0]) == (22, 6, ("021210", 227, 16))
