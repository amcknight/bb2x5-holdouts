"""`1RB---3RA2LA2RB_2LB3LA4LB4RA0RA` (#07): a number, a program that works on it, and a model to follow both.

**The shape.** Left of the head stands a number and right of it a program:

    number    1, then tokens:  3, 4, 0 are the digits 0, 1, 2 in base 3, and the pair 20 is a marker M
    program   2      put a digit 0 at the end of the number
              44     put a marker at the end
              42     add one to the number, then put a marker at the end

    add one   to a number ending in digit 0 or 1: the digit goes up
              to one ending in digit 2:  add one to what is left of it, and the digit is 0
              to one ending in a marker: add one twice to what is left of it
              to the empty number: it becomes the digit 1 (the 1 at the left end turns 4, a new 1 left of it)

So a marker doubles whatever is added from its right, and r markers in a row multiply it by 2^r. State A going
right is the program running: A2 is 3RA, and A4 is 2RB with B4 0RA or B2 4LB. State B going left is the adding:
it turns a digit 2 into the instruction 2 and a marker into 42, which A carries out again on its way back.
`add_one` and `execute` say this in a few lines and tests/bb2x5/test_adder.py holds them to the runner.

**The right end.** A on the blank writes 3 2 there and goes left *in state A* through the end of the number,
turning it back into program: over a digit 0 always, over a digit 2 or a marker when the cell right of it is a
2, and never over a digit 1 (A4 is 2RB: it turns round). Then the program runs again. Each such visit leaves the
number two markers longer at its end. experiments/bb2x5/adder_visits.py has the table of every move, the rule
for the visits that stop at a digit 1, and what a visit does to the number's value.

**Where it can halt.** Only where A reads a 1, and there are two kinds. One 1 stands at the left end of the
tape, and A meets it only by going left through the whole number. The other kind A makes itself: going left
onto a digit 2 it writes a 1 there when the cell to its right is a 3 or a 4, and it halts if it comes back onto
that 1. A few digits decide this, anywhere in the number, so the left end is no protection
(tests/bb2x5/test_adder_visits.py has the halts behind a guard of fourteen digits 1).

`Follow` keeps the tape with an edge `b`: the cells before it are a number. It does additions by arithmetic and
plain instructions by the three lines above, and hands every other move to `beaver.tm` on the cells from the
edge on. Each of those is a row of the table in adder_visits.py or a few rows in a row; the model keeps to the
one runner all the same, as this repository asks.

    python -m experiments.bb2x5.adder 700      follow 700 visits to the right end from the blank tape
"""

from __future__ import annotations

import sys
from dataclasses import dataclass, field

from beaver.tm import parse, run
from beaver.tm.simulate import Result

MACHINE = parse("1RB---3RA2LA2RB_2LB3LA4LB4RA0RA")
A, B = 0, 1
DIGIT = {3: 0, 4: 1, 0: 2}
CELL = (3, 4, 0)
FIRST_TRY = 64  # steps the runner gets on the cells from the edge on; four times more each time nothing comes of it
LIMIT = 10**7


def cells(number: str) -> bytes:
    """A number written as '0', '1', '2' and 'M', as tape cells."""
    return b"".join(b"\x02\x00" if t == "M" else bytes((CELL[int(t)],)) for t in number)


def tokens(tape: bytes) -> str:
    """The cells of a number as '0', '1', '2' and 'M'; '?' for a cell that is no token."""
    out, i = [], 0
    while i < len(tape):
        marker = tape[i : i + 2] == b"\x02\x00"
        out.append("M" if marker else str(DIGIT.get(tape[i], "?")))
        i += 2 if marker else 1
    return "".join(out)


def add_one(number: str) -> str:
    if not number:
        return "1"
    rest, last = number[:-1], number[-1]
    if last == "M":
        return add_one(add_one(rest)) + "M"
    return add_one(rest) + "0" if last == "2" else rest + str(int(last) + 1)


def execute(number: str, program: bytes) -> str:
    """The number after A has gone right through a program of the instructions 2, 44 and 42."""
    i = 0
    while i < len(program):
        if program[i] == 2:
            number, i = number + "0", i + 1
        else:
            number = (add_one(number) if program[i + 1] == 2 else number) + "M"
            i += 2
    return number


class Halted(Exception):
    """The machine halted."""


class Unknown(Exception):
    """LIMIT steps of the runner brought the head neither to an end of its cells nor to more number."""


@dataclass
class Follow:
    """The machine, with the cells before `b` kept as a number (cell 0 is then the 1 at the left end)."""

    tape: bytearray = field(default_factory=lambda: bytearray(1))
    head: int = 0
    state: int = A
    b: int = 0
    lefts: int = 0  # new cells on the left
    rights: int = 0
    additions: int = 0
    lowest: int = 0  # the lowest edge since the caller last set this
    events: list[tuple[str, bytes]] | None = None  # if a list: ("L" or "R", the tape or b"") at every new cell
    tries: int = FIRST_TRY

    def _event(self, side: str, tape: bytes = b"") -> None:
        self.lefts += side == "L"
        self.rights += side == "R"
        if self.events is not None:
            self.events.append((side, tape))

    def absorb(self) -> None:
        """Move the edge right over every whole token that stands before the head."""
        t, b = self.tape, self.b
        if b == 0 and self.head >= 1 and t[0] == 1:
            b = 1
        while 1 <= b < self.head and t[b] != 1:
            if t[b] != 2:
                b += 1
            elif b + 1 < self.head and t[b + 1] == 0:
                b += 2
            else:
                break
        if b != self.b:
            self.b, self.tries = b, FIRST_TRY

    def add(self) -> None:
        """One more in the number before the edge. What is carried doubles at a marker and is cut in three at a
        digit, and what comes out at the left end makes new digits there."""
        t, i, carry = self.tape, self.b - 1, 1
        self.additions += 1
        while carry and i >= 1:
            if t[i] == 0 and t[i - 1] == 2:
                carry, i = 2 * carry, i - 2
            else:
                carry, d = divmod(DIGIT[t[i]] + carry, 3)
                t[i], i = CELL[d], i - 1
        while carry:
            carry, d = divmod(carry, 3)
            t[0] = CELL[d]
            t.insert(0, 1)
            self.b, self.head, self.lowest = self.b + 1, self.head + 1, self.lowest + 1
            self._event("L")

    def instruct(self) -> bool:
        """A at the edge on a whole instruction: carry it out. False if that is not how things stand."""
        t, b = self.tape, self.b
        if self.state != A or self.head != b or b < 1 or b >= len(t):
            return False
        if t[b] == 2:
            t[b], size = 3, 1
        elif t[b] == 4 and t[b + 1 : b + 2] in (b"\x02", b"\x04"):
            if t[b + 1] == 2:
                self.add()
                b = self.b
            t[b : b + 2], size = b"\x02\x00", 2
        else:
            return False
        self.b = self.head = b + size
        if self.head == len(t):
            t.append(0)
            self._event("R", bytes(t))
        return True

    def window(self) -> None:
        """Let the runner have the cells from the edge on, until the head leaves them or the try is used up."""
        b = self.b
        start = Result(halted=False, steps=0, state=self.state, head=self.head - b, left=0, tape=bytes(self.tape[b:]))
        r = run(MACHINE, self.tries, start=start, with_records=True)
        if not r.records:
            if r.halted:
                raise Halted
            if self.tries >= LIMIT:
                raise Unknown(bytes(self.tape), self.head, self.state, b)
            self.tape[b:], self.head, self.state = r.tape, b + r.head - r.left, r.state
            self.tries *= 4
            return
        out = r.records[0]
        q = run(MACHINE, out.step, start=start)
        self.state, self.tries = q.state, FIRST_TRY
        if out.pos >= 0:
            self.tape[b:], self.head = q.tape, b + len(q.tape) - 1
            self._event("R", bytes(self.tape))
        elif b == 0:  # a true new cell on the left
            self.tape, self.head = bytearray(q.tape), 0
            self._event("L", q.tape)
        else:
            self.tape[b:], self.head = q.tape[1:], b - 1

    def move(self) -> None:
        self.absorb()
        if self.head >= self.b:
            if not self.instruct():
                self.window()
        elif self.state == B:  # B going left into the number adds one, and A comes back to the edge
            self.add()
            self.head, self.state = self.b, A
        else:  # A going left into the number: its last token is no longer number
            i = self.b - 1
            i -= self.tape[i] == 0 and i >= 2 and self.tape[i - 1] == 2
            self.b = i if i > 1 else 0
        self.lowest = min(self.lowest, self.b)

    def at_the_right_end(self) -> bool:
        """A on a new blank cell at the right with the whole tape before it a number: a visit begins."""
        self.absorb()
        return self.state == A and 0 < self.b == self.head == len(self.tape) - 1 and self.tape[self.head] == 0


def visits(f: Follow, wanted: int) -> list[tuple[int, str, int]]:
    """Follow `f` through `wanted` visits to the right end: for each, the new left cells so far, the number it
    began with, and how many tokens at the number's left end the visit never reached."""
    out: list[tuple[int, str, int]] = []
    begun: tuple[int, bytes] | None = None
    while len(out) < wanted:
        f.move()
        if f.at_the_right_end():
            if begun is not None:
                lefts, tape = begun  # `lowest` counts cells of the tape as it is now: take off what it has grown
                out.append((lefts, tokens(tape[1:-1]), len(tokens(tape[1 : max(f.lowest - (f.lefts - lefts), 1)]))))
            begun, f.lowest = (f.lefts, bytes(f.tape)), f.b
    return out


def main() -> None:
    f = Follow()
    try:
        rows = visits(f, int(sys.argv[1]))
    except Halted:
        print("HALTED after", f.lefts, "new left cells and", f.rights, "new right cells")
        return
    print("visit  new left cells  tokens  of them markers  digit 1s  tokens never reached  digit 1s among those")
    for i, (lefts, number, kept) in enumerate(rows, 1):
        if i <= 12 or i % (len(rows) // 12 or 1) == 0:
            print(f"{i:>5} {lefts:>15} {len(number):>7} {number.count('M'):>16} {number.count('1'):>9} {kept:>21} "
                  f"{number[:kept].count('1'):>21}")  # fmt: skip
    late = rows[len(rows) // 2 :]
    print(f"{len(rows)} visits, {f.additions} additions, {len(f.tape)} cells of tape; in the second half the fewest "
          f"tokens never reached were {min(k for _, _, k in late)}")  # fmt: skip


if __name__ == "__main__":
    main()
