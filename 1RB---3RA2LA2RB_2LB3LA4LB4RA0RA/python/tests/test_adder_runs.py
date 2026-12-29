"""experiments/bb2x5/adder_runs.py against `beaver.tm` and against adder.py: it is the same machine, in runs."""

from __future__ import annotations

from itertools import product
from pathlib import Path

from beaver.tm import run
from beaver.tm.simulate import Result
from experiments.bb2x5 import adder
from experiments.bb2x5 import adder_runs as ar
from experiments.bb2x5.adder import MACHINE
from tests.bb2x5.test_adder import INSTRUCTIONS, by_runner, words


def placed(tape: bytes, head: int, state: int = ar.A) -> ar.Runs:
    f = ar.Runs()
    for c in tape[:head]:
        f._push_left(c)
    for c in reversed(tape[head:]):
        f._push_right(c)
    f.state = state
    return f


def followed(f: ar.Runs, wanted: int, moves: int = 20000) -> tuple[list[bytes], bool]:
    """The tape at each of the first `wanted` new right cells, and whether the machine halted before them."""
    out: list[bytes] = []
    try:
        for _ in range(moves):
            if f.rightward and not f.right:
                out.append(f.cells()[0] + b"\x00")
            if len(out) == wanted:
                return out, False
            f.move()
    except ar.Halted:
        return out, True
    raise AssertionError("neither halted nor at the right end")


def agrees(tape: bytes, head: int, state: int, steps: int) -> int:
    """Run `steps` steps by the runner; the engine must halt on the same tape, or show the same tapes at the right.
    0 if it does not agree, 2 if they agree on a halt, 1 if on the tapes."""
    start = Result(halted=False, steps=0, state=state, head=head, left=0, tape=tape)
    events, halted = by_runner(start, steps)
    want = [t for side, t in events if side == "R"]
    f = placed(tape, head, state)
    got, stopped = followed(f, len(want) + halted)
    if not halted:
        return int(got == want)
    r = run(MACHINE, steps, start=start)
    left, right = f.cells()
    same = stopped and got == want and left + right == r.tape and len(left) - (not f.rightward) == r.head - r.left
    return 2 * same


def test_from_the_blank_tape() -> None:
    events, halted = by_runner(None, 10**8)
    want = [t for side, t in events if side == "R"]
    f = placed(b"\x00", 0)
    got, stopped = followed(f, len(want))
    assert not halted and not stopped and got == want and (len(want), f.lefts) == (55, 24)


def test_numbers_before_programs() -> None:
    """Every number of up to 3 tokens before every program of up to 2 instructions, for 20,000 steps."""
    tapes = 0
    for number in map("".join, words("012M", 3)):
        for program in map(b"".join, words(INSTRUCTIONS, 2)):
            tape = b"\x01" + adder.cells(number) + program
            assert agrees(tape + b"\x00" * (not program), len(tape) - len(program), ar.A, 20000), (number, program)
            tapes += 1
    assert tapes == 1105


def test_any_cells() -> None:
    """Every tape of four cells, the head on each of them, in both states, for 2,000 steps: no shape assumed."""
    halts = 0
    for cells in product(range(5), repeat=4):
        for head in range(4):
            for state in (ar.A, ar.B):
                how = agrees(bytes(cells), head, state, 2000)
                assert how, (cells, head, state)
                halts += how == 2
    assert halts == 2751


def test_the_same_numbers_as_the_model_that_walks() -> None:
    """adder.py and this engine, visit by visit: the same number, the same new left cells, the same reach."""
    rows = adder.visits(adder.Follow(), 151)
    f = ar.Runs()
    f.visit()
    draws = []
    for v, (lefts, number, kept) in enumerate(rows[:150], 1):
        assert (f.number(), f.lefts) == (number, lefts), v
        lead, read, runs = f.visit()
        assert read == (lead - min(kept, lead) if kept else lead + 1), v
        assert runs == sum(1 for a, b in zip("0" + number, number) if b == "M" and a != "M"), v
        if read:
            draws.append((v, lead, read))
    assert draws == [(1, 2, 3), (2, 1, 2), (6, 5, 1), (8, 6, 7), (16, 14, 2), (24, 27, 5), (30, 32, 1)]


def test_three_thousand_visits() -> None:
    f = ar.Runs()
    f.visit()
    draws = [(v, read) for v in range(1, 3001) for lead, read, _ in [f.visit()] if read and v > 30]
    assert draws == [(196, 4), (270, 2), (312, 5), (444, 1), (460, 3), (474, 5), (624, 5), (678, 1), (736, 2),
                     (756, 1), (898, 4), (1632, 2), (1678, 2), (1728, 5), (2400, 12)]  # fmt: skip
    assert (f.lefts, f.lead()) == (3854, 3779)


def test_a_visit_depends_only_on_the_leading_digits_it_reads() -> None:
    """Cut the leading digits down to their last 30 at visit 300 and follow both tapes to visit 1,000: the same
    draws, the same tape right of the leading digits, and the two agree on 30 digits less what the draws read."""
    f = ar.Runs()
    for _ in range(300):
        f.visit()
    g = f.copy()
    g.left[1][1:] = [30, g.left[1][2] % 3**30, 3**30]
    read = []
    for _ in range(300, 1000):
        a, b = f.visit(), g.visit()
        assert a[1:] == b[1:] and f.left[2:] == g.left[2:] and f.right == g.right
        read.append(a[1])
        whole, cut, same = f.left[1][2], g.left[1][2], 0
        while same < g.left[1][1] and whole % 3 == cut % 3:
            whole, cut, same = whole // 3, cut // 3, same + 1
        assert same == 30 - sum(read)
    assert [d for d in read if d] == [5, 1, 3, 5, 5, 1, 2, 1, 4]


def test_keeping_the_low_digits_is_exact_until_they_are_used_up() -> None:
    """Keep 40 leading digits from visit 300, with numbers of more than 256 bits carried as remainders, beside
    the engine that keeps everything: the same tape right of the leading digits and the same kept digits, visit
    by visit to 2,000. The draws read 36 of the 40; the draw at visit 2,400 wants 12 and gets `Unknown`."""
    f = ar.Runs()
    for _ in range(300):
        f.visit()
    g = f.copy()
    g.keep(40, spare=60, exact=256)
    read = 0
    for _ in range(300, 2000):
        a, b = f.visit(), g.visit()
        kept = g.left[1]
        assert a[1:] == b[1:] and f.left[2:] == g.left[2:] and f.right == g.right
        assert kept[2] == f.left[1][2] % kept[3]
        read += a[1]
    assert (read, g.lead()) == (36, 4)
    try:
        for _ in range(2000, 2401):
            g.visit()
    except ar.Unknown:
        return
    raise AssertionError("it went on with no digits left")


def test_a_tape_written_down_is_read_back_the_same() -> None:
    """`load` is `dump` backwards: the tape at visit 501 with 60 digits kept, written and read, is written the
    same again and makes the same 300 visits as the one it was written from."""
    f = ar.Runs()
    for _ in range(500):
        f.visit()
    f.keep(60)
    g, visit = ar.Runs.load(f.dump(501))
    assert (visit, g.dump(501), g.modulus) == (501, f.dump(501), f.modulus)
    assert [f.visit() for _ in range(300)] == [g.visit() for _ in range(300)]
    assert f.dump(801) == g.dump(801)


def cells_of(shown: str) -> tuple[bytes, bytes, str]:
    """The cells left and right of the head and the head itself, from a tape written on one line."""
    sides: list[bytearray] = [bytearray()]
    head = ""
    for word in shown.split():
        if word in ("0^inf", "..."):
            continue
        if "<" in word or ">" in word:
            head = word
            sides.append(bytearray())
            continue
        block, _, times = word.partition("^")
        sides[-1] += bytes(int(c) for c in block.strip("()")) * int(times or 1)
    return bytes(sides[0]), bytes(sides[1]), head


def test_a_tape_on_one_line_is_the_same_cells() -> None:
    """`shown` against `cells`, at every move of visits 300 to 330: the same cells on each side of the head, the
    state, and the way it faces. With digits kept, `...` stands where the 1 of the left end and the rest were."""
    f = ar.Runs()
    for _ in range(300):
        f.visit()
    seen: list[str] = []
    for _ in range(30):
        while True:
            f.move()
            left, right = f.cells()
            seen.append(head := f"{'AB'[f.state]}>" if f.rightward else f"<{'AB'[f.state]}")
            assert cells_of(f.shown()) == (left, right, head) and f.shown().startswith("0^inf 1 ")
            if f.at_the_right_end():
                break
    assert sorted(set(seen)) == ["<A", "<B", "A>", "B>"]
    f.keep(40)
    assert cells_of(f.shown()) == (f.cells()[0][1:], b"", "A>")
    assert f.shown().startswith("... ") and f.shown().endswith(" A> 0^inf")


HALT = 162_377_096_646  # the visit in which the deep run of adder_rs halts
BEFORE = Path(__file__).resolve().parents[2] / f"experiments/bb2x5/adder_rs/tapes/visit_{HALT}.txt"


def test_the_deep_run_ends_in_a_halt() -> None:
    """The tape adder_rs wrote at the start of visit 162,377,096,646, with 56 leading digits kept. This engine
    halts in that visit after 768 moves: A going left reads ten leading digits and then a 1. And the machine
    itself, by the runner, from the engine's tape after 500 of those moves (the 21,453 cells left of the head
    and 1,000 from it on): it halts 64,355 steps later on the same cell without leaving those cells, and they
    are the cells the engine halts with."""
    f, visit = ar.Runs.load(BEFORE.read_text(encoding="utf-8"))
    assert visit == HALT and f.lead() == 56
    moves, late = 0, None
    try:
        while moves < 10**4:
            if moves == 500:
                late = f.copy()
            f.move()
            moves += 1
    except ar.Halted:
        pass
    assert late is not None and moves == 768
    assert (f.state, f.rightward, f.left[0], f.left[1][:2], f.left[2:]) == (ar.A, False, ar.END, [ar.DIGITS, 46], [[ar.CELL, 1]])
    left, right = late.near(1000)
    start = Result(halted=False, steps=0, state=late.state, head=len(left) - (not late.rightward), left=0, tape=left + right)
    r = run(MACHINE, 10**6, start=start)
    ended, beyond = f.near(len(left) + 1000)
    assert (r.halted, r.steps, r.left, r.head, r.state) == (True, 64355, 0, len(ended) - 1, ar.A)
    assert r.tape == (ended + beyond)[: len(start.tape)]


def test_tapes_like_the_true_one_do_halt() -> None:
    """81 tapes that differ from the true one in four digits at visit 100: by visit 600, 11 have halted."""
    assert ar.siblings(100, 600, 81) == (81, 11, 395)


def at_visit(v: int) -> ar.Runs:
    f = ar.Runs()
    for _ in range(v):
        f.visit()
    return f


def test_the_runs_nearest_the_head_repeat():
    """The first j runs of markers and the digits under them, visit after visit, have period 2 * 3^(j-1) from
    j = 4 on (the first three: 1, 2 and 6), but for the runs growing by the same amounts each time round."""
    f, seen = at_visit(3000), []
    for _ in range(1200):
        seen.append(f.levels(6))
        f.visit()
    assert all(len(row) == 6 and all(d >= 0 for _, d in row[1:]) for row in seen)

    def period(column: list) -> int:
        return next(p for p in range(1, len(column)) if column[p:] == column[:-p])

    digits = [period([row[j][1] for row in seen]) for j in range(1, 6)]
    growth = [period([b[j][0] - a[j][0] for a, b in zip(seen, seen[1:])]) for j in range(1, 6)]
    assert digits == [2, 6, 54, 162, 486] and growth == [1, 6, 54, 162, 486]
    assert [seen[486][j][0] - seen[0][j][0] for j in range(6)] == [0, 486, 324, 72, 36, 2]


def test_what_is_under_a_run_never_changes_what_is_nearer_the_head():
    """Another digit under the j-th run of markers: the j - 1 runs nearer the head, and the digits under all
    but the last of them, go on as they did, through visits that get below that run and come back. What is
    further from the head does not: the two tapes are still different 1,500 visits on."""
    f = at_visit(3000)
    for j in (3, 5, 8):
        g, h = f.copy(), f.copy()
        where = [i for i in range(len(h.left) - 1, 1, -1) if h.left[i][0] == ar.MARKERS][j - 1] - 1
        assert h.left[where][:2] == [ar.DIGITS, 1]
        h.left[where][2] = (h.left[where][2] + 1) % 3
        for _ in range(1500):
            g.visit()
            h.visit()
            assert g.levels(j - 1) == h.levels(j - 1)
        assert g.left != h.left


def lowest(f: ar.Runs, j: int) -> int:
    """Where in `left` the j-th run of markers from the head is: the lowest run of the clock of j runs."""
    return [i for i in range(len(f.left) - 1, 1, -1) if f.left[i][0] == ar.MARKERS][j - 1]


def lengthened(f: ar.Runs, more: list[int]) -> ar.Runs:
    """`f` with the k-th run of markers from the head longer by more[k - 1]."""
    g = f.copy()
    for k, m in enumerate(more, 1):
        g.left[lowest(g, k)][1] += m
    return g


def but_for_lengths(f: ar.Runs, base: int) -> tuple[tuple, list[int]]:
    """The clock and what is right of the head with the lengths left out, and the lengths."""
    left = [a[:1] if a[0] == ar.MARKERS else a for a in f.left[base:]]
    right = [[a[0], a[2]] if a[0] == ar.WORDS else a for a in f.right]
    lengths = [a[1] for a in f.left[base:] if a[0] == ar.MARKERS] + [a[1] for a in f.right if a[0] == ar.WORDS]
    return (f.state, f.rightward, left, right), lengths


def does_the_same(f: ar.Runs, g: ar.Runs, base: int) -> bool:
    """Follow both, move by move, until nothing of the clock `f.left[base:]` is left of f's head: whether g was
    the same throughout but for lengths, and those no shorter."""
    for _ in range(100000):
        (a, short), (b, long) = but_for_lengths(f, base), but_for_lengths(g, base)
        if a != b or len(short) != len(long) or any(y < x for x, y in zip(short, long)):
            return False
        if len(f.left) <= base:
            return True
        f.move()
        g.move()
    raise AssertionError("the clock stayed left of the head")


def test_the_clock_feels_the_length_of_a_run_only_as_a_power_of_2():
    """CLOCK.md, lemma 2, tried from both sides. A run with u digits of the clock under it may be longer by the
    order of 2 modulo 3^u, 2 * 3^(u-1), or by any multiple of it, and the clock does the same moves until the
    head gets below it, through several visits. Longer by a third of that (half, for one digit) it does not,
    for every run; nor with the run nearest the head longer at all, which a visit uses up."""
    f = at_visit(3000)
    f.keep(200)
    for visits in (0, 7):
        for _ in range(visits):
            f.visit()
        for j in (4, 6, 8):
            base = lowest(f, j)
            under = [sum(a[1] for a in f.left[base : lowest(f, k)] if a[0] == ar.DIGITS) for k in range(2, j + 1)]
            assert under == list(range(j - 2, -1, -1))
            order = [1 if u == 0 else 2 * 3 ** (u - 1) for u in under]
            assert does_the_same(f.copy(), lengthened(f, [0, *order]), base)
            assert does_the_same(f.copy(), lengthened(f, [0, *(m * (k + 5) for k, m in enumerate(order))]), base)
            assert not does_the_same(f.copy(), lengthened(f, [order[0]]), base)
            for k, u in enumerate(under[:-1], 2):
                less = order[k - 2] // (3 if u > 1 else 2)
                assert not does_the_same(f.copy(), lengthened(f, [0] * (k - 1) + [less]), base)
