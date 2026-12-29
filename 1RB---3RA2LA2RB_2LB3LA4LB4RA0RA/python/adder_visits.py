"""#07 at its right end: the table of every move, what a visit does to the number, and how its value changes.

Read experiments/bb2x5/adder.py first. This file adds what that one left to the runner.

**The table.** Every move of the machine is one of these rows (`TABLE`, each held to the runner by
tests/bb2x5/test_adder_visits.py), read as tokens: 3, 4, 0 are the digits 0, 1, 2 and 20 is a marker.

    A reads        writes   and then                    said in tokens
    2              3        A goes on right             put a digit 0
    4 4            2 0      A goes on right             put a marker
    4 2            4 4      B adds one to the left      add one; A then finds 4 4 and puts the marker
    4 0            4 2      B adds one to the left      add one; A then finds 4 2: one more, and a marker
    4 3            2 4      A goes on right             a marker one short: the next addition makes it 2 0
    4 1            2 2      A goes left
    3              2        A goes left                 a digit 0 becomes the instruction for one
    0 2            3 4      A goes left                 a digit 2, or the end of a marker, before a 2
    0 0            3 2      A goes left                 the blank at the right end
    0 3            1 4      A goes on right             a wall: a 1 inside the tape
    0 4            1 0      A goes on right             a wall
    0 1, and 1     halt

    B reads 0 or 2: writes 2 or 4 and goes on left (the addition is carried)
    B reads 3 or 4: writes 4 or 0, and A goes on right from the next cell (the addition is done)
    B reads 1:      writes 3, and A goes left (the carry came out at the left end, or at a wall)

A going left does not care that it is going left: it reads a cell and the row for that cell applies. So the
right end needs no rule of its own, only the rows for 3 and for 0, which a program never contains.

**A visit.** The number at a visit is P M^j 1 M: some number P ending in a digit, j markers, a digit 1, a
marker (visit v has j = v - 1, from the third on). Three lemmas, each a few rows of the table in a row:

    opening   whatever P is, the visit adds one left of the M^j (P becomes P' = P + 2^j) and then A goes left
              from the end of P' M^j with the cells 2 2 4 2 2 4 2 right of it
    marker    A going left over a marker with a 2 right of it: 2 0 2 becomes 2 2 4, and A goes on left
    digit 1   A reading a digit 1 with a 2 right of it is the row 4 2: one is added left of it and the program
              right of it runs, to the right end, where the next visit begins

`visit` puts them together for every visit whose way left meets only digits 0 and markers before a digit 1. The
last digit of P is 1 at an even visit and 0 at an odd one, and 2^j is 2 or 1 mod 3, so P' ends in 0 at an even
visit and in 1 at an odd one: **an odd visit stops at once**, at the digit left of its own run of markers, and
only an even visit goes further left.

**The value.** Write V for the value of a number: V(N d) = 3 V(N) + d for a digit, V(N M) = V(N) / 2 for a
marker. Adding one adds 1, so the three instructions are V -> 3V, V -> V/2 and V -> (V + 1)/2. With x the value
of P at visit v,

    x' = x/2 + 5 * 2^(v-2) + k        k = 0 at an odd visit, 2 at an even visit that stops at the first digit
                                       left of the second run of markers, something else when it goes further

So x / 2^v returns to 5/6 after every disturbance and forgets where it came from: the value says how large
the number is and not which digits it has.

A halt is one of the two rows that read a 1. The row `1` is the left end of the tape. The row `01` is a 1 that
the rows `03` and `04` wrote in the middle and A came back to, and a handful of digits bring that about.

    python -m experiments.bb2x5.adder_visits 300      check these on the first 300 visits of the blank tape
"""

from __future__ import annotations

import re
import sys
from collections import Counter
from fractions import Fraction

# (state, the cells read, the cells written, the state after, where the head is then)
TABLE = (
    ("A", "2", "3", "A", "right"),
    ("A", "44", "20", "A", "right"),
    ("A", "42", "44", "B", "left"),
    ("A", "40", "42", "B", "left"),
    ("A", "43", "24", "A", "right"),
    ("A", "41", "22", "A", "left"),
    ("A", "3", "2", "A", "left"),
    ("A", "02", "34", "A", "left"),
    ("A", "00", "32", "A", "left"),
    ("A", "03", "14", "A", "right"),
    ("A", "04", "10", "A", "right"),
    ("A", "01", "13", "A", "halt"),
    ("A", "1", "1", "A", "halt"),
    ("B", "0", "2", "B", "left"),
    ("B", "2", "4", "B", "left"),
    ("B", "3", "4", "A", "right"),
    ("B", "4", "0", "A", "right"),
    ("B", "1", "3", "A", "left"),
)
OPENING = [2, 2, 4, 2, 2, 4, 2]  # the cells right of A when it sets off left from the end of P' M^j


def plus(number: str, more: int) -> str:
    """`more` added at the right end of a number written as '0', '1', '2' and 'M'."""
    out, i = list(number), len(number) - 1
    while more and i >= 0:
        if out[i] == "M":
            more *= 2
        else:
            more, d = divmod(int(out[i]) + more, 3)
            out[i] = str(d)
        i -= 1
    lead = ""
    while more:
        more, d = divmod(more, 3)
        lead = str(d) + lead
    return lead + "".join(out)


def value(number: str) -> Fraction:
    v = Fraction(0)
    for t in number:
        v = v / 2 if t == "M" else 3 * v + int(t)
    return v


def parts(number: str) -> tuple[str, int] | None:
    """(P, j) of a number P M^j 1 M with P ending in a digit; None for any other number."""
    found = re.fullmatch(r"(.*[012])(M*)1M", number)
    return (found.group(1), len(found.group(2))) if found else None


def carried_out(number: str, program: list[int]) -> str | None:
    """The number after a program of the instructions 2, 44 and 42; None if the cells are no such program."""
    i = 0
    while i < len(program):
        if program[i] == 2:
            number, i = number + "0", i + 1
            continue
        adds = 0  # 42 r times in a row: one more, then a marker, r times, which is 2^r - 1 more and r markers
        while program[i : i + 2] == [4, 2]:
            adds, i = adds + 1, i + 2
        if adds:
            number = plus(number, 2**adds - 1) + "M" * adds
        elif program[i : i + 2] == [4, 4]:
            number, i = number + "M", i + 2
        else:
            return None
    return number


def visit(number: str) -> str | None:
    """The number at the next visit, when the way left meets only digits 0 and markers and then a digit 1.

    None when it meets a digit 2 first, or the left end: those visits are not covered here."""
    split = parts(number)
    if split is None or split[1] == 0:
        return None
    p, j = split
    met = plus(p, 2**j) + "M" * j
    right = OPENING[::-1]  # right[-1] is the cell next to the head
    for at in range(len(met) - 1, -1, -1):
        if met[at] == "0":
            right.append(2)
        elif met[at] == "M":
            right[-1] = 4
            right += [2, 2]
        else:
            break
    else:
        return None
    if met[at] != "1":
        return None
    right[-1] = 4  # the row 4 2: one more left of the digit 1, and A finds 4 4
    return carried_out(plus(met[:at], 1), [4] + right[::-1])


def correction(number: str, after: str, v: int) -> Fraction | None:
    """k in x' = x/2 + 5 * 2^(v-2) + k, for the numbers at visit v and at the next."""
    a, b = parts(number), parts(after)
    if a is None or b is None:
        return None
    return value(b[0]) - value(a[0]) / 2 - Fraction(5 * 2**v, 4)


def main() -> None:
    from experiments.bb2x5 import adder  # the model, for the numbers to check against

    rows = adder.visits(adder.Follow(), int(sys.argv[1]))
    covered, k = Counter(), Counter()
    for v in range(3, len(rows)):
        number, after = rows[v - 1][1], rows[v][1]
        by_rule = visit(number)
        assert by_rule in (None, after), v
        covered[(v % 2, by_rule is not None)] += 1
        kv = correction(number, after, v)
        k[(v % 2, str(kv) if kv in (0, 2) else "other")] += 1
    print(f"visits 3 to {len(rows) - 1}")
    print(f"  odd:  {covered[(1, True)]} by the rule, {covered[(1, False)]} not")
    print(f"  even: {covered[(0, True)]} by the rule, {covered[(0, False)]} not")
    print("  k by (v mod 2, k):", sorted(k.items()))
    into = [len(re.match("[012]*", number).group()) - kept for i, (_, number, kept) in enumerate(rows, 1)
            if i >= 20 and i % 2 == 0]  # fmt: skip
    lead = len(re.match("[012]*", rows[-1][1]).group())
    print(f"  of {len(into)} even visits from the 20th on, {sum(1 for d in into if d > 0)} reached the digits before "
          f"the first marker; the furthest went {max(into)} digits into them, and there are {lead} at the end")  # fmt: skip


if __name__ == "__main__":
    main()
