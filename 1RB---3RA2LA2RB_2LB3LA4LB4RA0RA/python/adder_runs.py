"""#07 `1RB---3RA2LA2RB_2LB3LA4LB4RA0RA` on a tape of runs: far more visits than adder.py can follow.

This is a second simulator, and on purpose. `beaver.tm` goes cell by cell and step by step, and this machine
spends about 4^v steps on its v-th visit to the right end; adder.py takes whole additions at once and still
walks the number token by token. Here the tape is two stacks of runs with the head between them, and a run
moves in one piece. What it is good for is the one thing the others cannot reach: how often a visit gets as far
left as the leading digits (a draw, note 6 of docs/research/probvious/2026-12-28-holdout-status.md). It reads
the machine from `beaver.tm.parse` and is held to `beaver.tm.run` and to adder.py by tests/bb2x5.

    left of the head, nearest last          right of the head, nearest last
    DIGITS n x   n digits in base 3,        ZEROS n     n cells 2: put a digit 0, n times
                 value x (cells 3 4 0)      WORDS n w   n words `42`; if w is 0 the first of them is `44`
    MARKERS r    r pairs `2 0`              CELL c      any other cell
    CELL c       a 1, or a 2 with no 0

Every move is one of the machine's own steps on the cell before or behind the head, or one of these, each of
which is many such steps and nothing else:

    A going right  ZEROS n          n digits 0 at the end of the number
                   WORDS n          2^n - 1 is added to the number and n markers put after it. What is added
                                    doubles at each marker and is cut in three by each run of digits; at the
                                    1 of the left end it makes new digits. If it would come to any other
                                    cell, one word is done by the machine's own steps and the rest tried again.
    B going left   DIGITS           one more, and A goes right; or all twos: they become ZEROS and B goes on
                   MARKERS r        they become WORDS r of all `42`, and B goes on
    A going left   DIGITS ..0       the zeros at its end become ZEROS
                   MARKERS r, a 2   they become `2 2`, WORDS r-1 of all `42`, and a 4

**Keeping only the low digits.** A visit depends on the leading digits only as far as it reads them, and what
is carried into them comes from the right (tests/bb2x5/test_adder_runs.py). So `keep(k)` throws away all but
the last k leading digits, and from then on a number too large to write is carried as its remainder by a power
of 3: nothing on the tape then grows with the visit number but the counts of markers. It is exact until the
draws have read the kept digits, and then it stops and says so.

    python -m experiments.bb2x5.adder_runs 100000                follow 100,000 visits and list the draws
    python -m experiments.bb2x5.adder_runs 10000000 --keep 600   the same, keeping 600 leading digits from visit 3,000
    python -m experiments.bb2x5.adder_runs 2999 --keep 280 --dump TAPE   write the tape at the start of visit 3,000
    python -m experiments.bb2x5.adder_runs 5000 --load TAPE      go on from a tape written so, or by adder_rs
    python -m experiments.bb2x5.adder_runs 0 --load TAPE --show  that tape on one line, in the thread's notation

**The runs nearest the head keep time.** Count the runs of markers from the head. Nothing under the j-th
ever changes what is nearer the head (`levels`, and the tests), and the first j runs with the digits under them
do the same thing again every 2 * 3^(j-1) visits, each run only longer by a fixed amount: found for j from 4 to
10 by following it, and not proved. What is proved (CLOCK.md) is that a clock which has come back so once does
it again, because it can feel the length of a run only as a power of 2, by the digits under the run. A visit gets into at least 4, 5, 6, ... 11 runs in 4 of every 6 visits, 21
of 54, 46 of 162, 101 of 486, 220 of 1,458, 482 of 4,374, 1,012 of 13,122 and 2,118 of 39,366, and from 7 runs
on only in even visits.

About 1,400 visits a second with the low digits kept. `adder_rs` beside this file is the same engine in Rust with
one idea more, at about 300,000 visits a second, and with the runs nearest the head taken from a table of one
period (its clock.rs, built on the two facts above and checking them as it goes) at two to four million; it
starts from a tape written here with `--dump`, and tests/bb2x5/test_adder_rs.py holds it to this one.
"""

from __future__ import annotations

import argparse
import itertools
from collections.abc import Iterator

from beaver.tm import parse

MACHINE = parse("1RB---3RA2LA2RB_2LB3LA4LB4RA0RA")
A, B = 0, 1
DIGITS, MARKERS, CELL = 0, 1, 2  # runs left of the head
ZEROS, WORDS = 0, 1  # runs right of it; CELL is shared
DIGIT = {3: 0, 4: 1, 0: 2}
SYMBOL = (3, 4, 0)
END = [CELL, 1]
MOVES = 10**8  # per call of `visit`: far more than any visit seen


class Halted(Exception):
    """The machine halted."""


class Unknown(Exception):
    """A visit did not end within MOVES moves, or the kept digits are used up."""


class Runs:
    """The machine's tape as runs, the head between `left` and `right`."""

    def __init__(self) -> None:
        self.left: list[list[int]] = []
        self.right: list[list[int]] = []
        self.state, self.rightward = A, True
        self.lefts = self.rights = 0  # new cells at each end
        self.grown = 0  # digits the leading run has gained at its left end since `untouched` was set
        self.untouched = 0  # the fewest leading digits, counted from the left end, that A going left has not read
        self.end_read = False  # A or B read the 1 of the left end since `untouched` was set
        self.modulus = 0  # if not 0: only the low leading digits are kept, and large numbers are remainders by this
        self.exact = 0  # the bits a number may have before it is carried as a remainder
        self.powers: dict[int, int] = {}  # 2^r by the modulus, for the r met lately

    # --- one cell on or off a stack ---

    def _lead(self) -> list[int] | None:
        """The run of digits that stands on the 1 of the left end, if that is all there is."""
        if len(self.left) == 2 and self.left[0] == END and self.left[1][0] == DIGITS:
            return self.left[1]
        return None

    def _read(self, a: list[int]) -> None:
        """A going left has taken digits off `a`: if it is the leading run, note how few are left unread."""
        if self.modulus and a is self.left[1] and not a[1]:
            raise Unknown("the kept digits are used up")
        if len(self.left) <= 2 and self.left[:1] == [END]:
            self.untouched = min(self.untouched, (a[1] if a[0] == DIGITS else 0) - self.grown)

    def _pop_left(self) -> int:
        if not self.left:
            self.lefts += 1
            return 0
        a = self.left[-1]
        if a[0] == DIGITS:
            a[2], d = divmod(a[2], 3)
            a[1], a[3] = a[1] - 1, a[3] // 3
            if self.state == A:
                self._read(a)
            if not a[1]:
                self.left.pop()
            return SYMBOL[d]
        if a[0] == MARKERS:
            a[1] -= 1
            if not a[1]:
                self.left.pop()
            self.left.append([CELL, 2])
            return 0
        self.left.pop()
        self.end_read |= not self.left and a == END
        return a[1]

    def _push_left(self, c: int) -> None:
        left = self.left
        if c in (1, 2):
            left.append([CELL, c])
        elif c == 0 and left and left[-1] == [CELL, 2]:
            left.pop()
            self._markers(1)
        elif left and left[-1][0] == DIGITS:
            a = left[-1]
            a[1], a[2], a[3] = a[1] + 1, 3 * a[2] + DIGIT[c], 3 * a[3]
        else:
            left.append([DIGITS, 1, DIGIT[c], 3])

    def _pop_right(self) -> int:
        if not self.right:
            self.rights += 1
            return 0
        a = self.right[-1]
        if a[0] == ZEROS:
            a[1] -= 1
            if not a[1]:
                self.right.pop()
            return 2
        if a[0] == WORDS:
            second = 2 if a[2] else 4
            a[1], a[2] = a[1] - 1, 1
            if not a[1]:
                self.right.pop()
            self._push_right(second)
            return 4
        self.right.pop()
        return a[1]

    def _push_right(self, c: int) -> None:
        if c != 2:
            self.right.append([CELL, c])
        else:
            self._zeros_behind(1)

    def _zeros_behind(self, n: int) -> None:
        if self.right and self.right[-1][0] == ZEROS:
            self.right[-1][1] += n
        else:
            self.right.append([ZEROS, n])

    def _markers(self, r: int) -> None:
        if self.left and self.left[-1][0] == MARKERS:
            self.left[-1][1] += r
        else:
            self.left.append([MARKERS, r])

    # --- the machine's own step ---

    def _own(self) -> None:
        c = self._pop_right() if self.rightward else self._pop_left()
        t = MACHINE.cell(self.state, c)
        if t is None:
            (self._push_right if self.rightward else self._push_left)(c)
            raise Halted
        self.state = t.next
        (self._push_left if t.move > 0 else self._push_right)(t.write)
        self.rightward = t.move > 0

    # --- many steps at once ---

    def _grow(self, a: list[int]) -> None:
        """The leading run holds more than its digits can: it gets new digits at the left end, or, when only
        the low digits are kept, what does not fit is dropped."""
        if self.modulus:
            a[2] %= a[3]
        while a[2] >= a[3]:
            a[1], a[3] = a[1] + 1, 3 * a[3]
            self.lefts, self.grown = self.lefts + 1, self.grown + 1

    def _power(self, r: int) -> int:
        """2^r by the modulus. The runs of markers grow by one or two a visit, so the last answers are near."""
        known = self.powers
        if r not in known:
            if len(known) > 100000:
                known.clear()
            near = next((d for d in (1, 2, 3, 4) if r - d in known), 0)
            known[r] = (known[r - near] << near) % self.modulus if near else pow(2, r, self.modulus)
        return known[r]

    def _add(self, n: int) -> bool:
        """Add 2^n - 1 at the end of the number. False, and nothing changed, if it would come to a cell that is
        no digit, no marker and not the 1 of the left end.

        `more` is what is carried, exactly; or, once it has more than `exact` bits, its remainder by a power of
        3 that falls by n at each run of n digits it is cut by. Such a number is never taken up by a run of
        digits short of the leading one, and the leading one keeps fewer digits than that power."""
        left, done, m = self.left, [], self.modulus
        large = bool(m) and n > self.exact
        more = self._power(n) - 1 if large else (1 << n) - 1
        for i in range(len(left) - 1, -1, -1):
            a = left[i]
            if a[0] == MARKERS:
                large = large or bool(m) and more.bit_length() + a[1] > self.exact
                more = more * self._power(a[1]) % m if large else more << a[1]
                continue
            if a[0] == CELL:
                if i or a != END or m:
                    return False
                left.insert(1, [DIGITS, 0, more, 1])
                self._grow(left[1])
                break
            total = a[2] + more
            if i == 1 and left[0] == END or not large and total < a[3]:
                if large and m < a[3]:
                    raise Unknown("more digits are kept than a remainder can say")
                done.append((a, total))
                break
            more, rest = divmod(total, a[3])
            m //= a[3] if large else 1
            done.append((a, rest))
        else:
            return False
        for a, x in done:
            a[2] = x
        if done:
            self._grow(done[-1][0])
        return True

    def _words(self, a: list[int]) -> None:
        """A going right onto WORDS."""
        if not a[2]:  # `44`: a marker, and the rest are all `42`
            self._markers(1)
            a[1], a[2] = a[1] - 1, 1
            if not a[1]:
                self.right.pop()
        elif self._add(a[1]):
            self.right.pop()
            self._markers(a[1])
        else:  # the first `42` becomes `44` and B goes left
            a[2], self.state, self.rightward = 0, B, False

    def _zeros(self, n: int) -> None:
        """A going right onto ZEROS."""
        self.right.pop()
        if self.left and self.left[-1][0] == DIGITS:
            a, p = self.left[-1], 3**n
            a[1], a[2], a[3] = a[1] + n, a[2] * p, a[3] * p
        else:
            self.left.append([DIGITS, n, 0, 3**n])

    def _one_more(self, a: list[int]) -> None:
        """B going left onto DIGITS."""
        if a[2] + 1 < a[3] or self._lead() is a:
            a[2] += 1
            self._grow(a)
            self.state, self.rightward = A, True
        else:
            self.left.pop()
            self._zeros_behind(a[1])

    def _past_zeros(self, a: list[int]) -> None:
        """A going left onto DIGITS that end in a 0."""
        t = 0
        if a[2] == 0:
            t, a[1], a[3] = a[1], 0, 1
        while a[1] and a[2] % 3 == 0:
            a[1], a[2], a[3], t = a[1] - 1, a[2] // 3, a[3] // 3, t + 1
        self._read(a)
        if not a[1]:
            self.left.pop()
        self._zeros_behind(t)

    def _past_markers(self, a: list[int]) -> None:
        """A going left onto MARKERS, with a 2 behind it."""
        r = a[1]
        self.left.pop()
        self._pop_right()
        self.right.append([CELL, 4])
        if r > 1:
            self.right.append([WORDS, r - 1, 1])
        self.right.append([ZEROS, 2])

    def move(self) -> None:
        if self.rightward:
            top = self.right[-1] if self.right and self.state == A else END
            if top[0] == ZEROS:
                self._zeros(top[1])
            elif top[0] == WORDS:
                self._words(top)
            else:
                self._own()
            return
        top = self.left[-1] if self.left else END
        if self.state == B and top[0] == DIGITS:
            self._one_more(top)
        elif self.state == B and top[0] == MARKERS:
            self.left.pop()
            self.right.append([WORDS, top[1], 1])
        elif self.state == A and top[0] == DIGITS and top[2] % 3 == 0:
            self._past_zeros(top)
        elif self.state == A and top[0] == MARKERS and self.right and self.right[-1][0] == ZEROS:
            self._past_markers(top)
        else:
            self._own()

    # --- what is on the tape ---

    def at_the_right_end(self) -> bool:
        """A on a new blank cell at the right with the whole tape before it a number: a visit begins."""
        return (self.state == A and self.rightward and not self.right and self.left[:1] == [END]
                and all(a[0] != CELL for a in self.left[1:]))  # fmt: skip

    def lead(self) -> int:
        """How many digits stand before the first marker."""
        return self.left[1][1] if len(self.left) > 1 and self.left[1][0] == DIGITS else 0

    def number(self) -> str:
        """The number as '0', '1', '2' and 'M', as adder.py writes it: for a tape that is one."""
        out = []
        for a in self.left[1:]:
            if a[0] == MARKERS:
                out.append("M" * a[1])
            else:
                x, digits = a[2], []
                for _ in range(a[1]):
                    x, d = divmod(x, 3)
                    digits.append(str(d))
                out.append("".join(reversed(digits)))
        return "".join(out)

    def cells(self) -> tuple[bytes, bytes]:
        """The cells left of the head and the cells from the head on (or the other way when it faces left)."""
        left = bytearray()
        for a in self.left:
            if a[0] == CELL:
                left.append(a[1])
            elif a[0] == MARKERS:
                left += b"\x02\x00" * a[1]
            else:
                x, digits = a[2], []
                for _ in range(a[1]):
                    x, d = divmod(x, 3)
                    digits.append(SYMBOL[d])
                left += bytes(reversed(digits))
        right = bytearray()
        for a in reversed(self.right):
            if a[0] == CELL:
                right.append(a[1])
            elif a[0] == ZEROS:
                right += b"\x02" * a[1]
            else:
                right += (b"\x04\x02" if a[2] else b"\x04\x04") + b"\x04\x02" * (a[1] - 1)
        return bytes(left), bytes(right)

    def near(self, most: int) -> tuple[bytes, bytes]:
        """The cells left of the head and at most `most` cells from the head on: `cells`, without writing out
        the far runs on the right, which can be longer than any memory."""
        g, cells = self.copy(), 0
        for i in range(len(self.right) - 1, -1, -1):
            cells += 1 if self.right[i][0] == CELL else self.right[i][1] * (1 + (self.right[i][0] == WORDS))
            if cells > most:
                g.right = g.right[i:]
                break
        left, right = g.cells()
        return left, right[:most]

    def visit(self) -> tuple[int, int, int]:
        """Go on to the next visit. Of the one just ended: the leading digits it began with, how many of them A
        going left read (0: it was no draw; one more than there were: it read the 1 of the left end too), and
        the runs of markers it began with."""
        lead = self.lead()
        runs = sum(a[0] == MARKERS for a in self.left)
        self.grown, self.untouched, self.end_read = 0, lead, False
        for _ in range(MOVES):
            self.move()
            if self.at_the_right_end():
                return lead, lead + 1 if self.end_read else lead - self.untouched, runs
        raise Unknown

    def levels(self, most: int) -> list[tuple[int, int]]:
        """The runs of markers nearest the head, the nearest first, at most `most` of them: the length of each
        and the digit under it (-1 if what is under it is not a single digit)."""
        out: list[tuple[int, int]] = []
        for i in range(len(self.left) - 1, 1, -1):
            if self.left[i][0] == MARKERS and len(out) < most:
                under = self.left[i - 1]
                out.append((self.left[i][1], under[2] if under[0] == DIGITS and under[1] == 1 and i > 2 else -1))
        return out

    def copy(self) -> Runs:
        g = Runs()
        g.left, g.right = [a[:] for a in self.left], [a[:] for a in self.right]
        g.state, g.rightward, g.modulus, g.exact = self.state, self.rightward, self.modulus, self.exact
        g.powers = self.powers  # shared: they depend on the modulus alone
        return g

    def dump(self, visit: int) -> str:
        """The tape as text, for experiments/bb2x5/adder_rs: the visit about to begin, the state, the way the
        head faces, the leading digits, then a line for each run, `left` from the leading digits towards the
        head and `right` from the far end towards the head."""

        def digits(n: int, x: int) -> str:
            return "".join(str(x // 3**i % 3) for i in reversed(range(n)))

        lead = self.left[1]
        out = [f"visit {visit}", f"state {self.state}", f"rightward {int(self.rightward)}"]
        out.append(f"lead {lead[1]} {digits(lead[1], lead[2])}")
        for a in self.left[2:]:
            out.append(f"left D {a[1]} {digits(a[1], a[2])}" if a[0] == DIGITS else f"left {'MC'[a[0] - 1]} {a[1]}")
        for a in self.right:
            out.append(f"right W {a[1]} {a[2]}" if a[0] == WORDS else f"right {'Z?C'[a[0]]} {a[1]}")
        return "\n".join(out) + "\n"

    def shown(self) -> str:
        """The tape on one line, as the bbchallenge thread on this machine writes one: the cells from left to
        right, `(20)^r` for a run of r markers, `(42)^n` for words, `A>` or `<B` for the state and the way the
        head faces, between the cell it has left and the cell it will read. With only the low leading digits
        kept, `...` stands for the leading digits that are not."""
        out = ["..." if self.modulus else "0^inf"]
        for a in self.left[bool(self.modulus) :]:
            if a[0] == DIGITS:
                out.append("".join(str(SYMBOL[a[2] // 3**i % 3]) for i in reversed(range(a[1]))))
            else:
                out.append(f"(20)^{a[1]}" if a[0] == MARKERS else str(a[1]))
        out.append(f"{'AB'[self.state]}>" if self.rightward else f"<{'AB'[self.state]}")
        for a in reversed(self.right):
            if a[0] == WORDS:
                out += ["42" if a[2] else "44"] + [f"(42)^{a[1] - 1}"] * (a[1] > 1)
            else:
                out.append(f"2^{a[1]}" if a[0] == ZEROS else str(a[1]))
        return " ".join([*out, "0^inf"])

    @staticmethod
    def load(text: str) -> tuple[Runs, int]:
        """A tape that `dump` wrote, its leading digits taken as the low ones kept, and the visit about to begin.
        adder_rs writes the same text, so this follows any tape of that run."""
        (_, visit), (_, state), (_, rightward), (_, k, lead), *runs = (line.split() for line in text.splitlines())
        f = Runs()
        f.state, f.rightward = int(state), rightward == "1"
        f.left = [END[:], [DIGITS, int(k), int(lead, 3), 3 ** int(k)]]
        for side, kind, n, *more in runs:
            if side == "left":
                run = [DIGITS, int(n), int(more[0], 3), 3 ** int(n)] if kind == "D" else ["?MC".index(kind), int(n)]
                f.left.append(run)
            else:
                f.right.append([WORDS, int(n), int(more[0])] if kind == "W" else ["Z?C".index(kind), int(n)])
        f.keep(int(k))
        return f, int(visit)

    def keep(self, k: int, spare: int = 200, exact: int = 4096) -> None:
        """From now on keep only the last `k` leading digits. `spare` is how many digits a large number may be
        cut by on its way to them; `exact` is how many bits a number may have and still be carried exactly."""
        a = self.left[1]
        assert self.left[0] == END and a[0] == DIGITS and a[1] >= k and 2**exact > 3 ** (k + spare)
        a[1], a[2], a[3] = k, a[2] % 3**k, 3**k
        self.modulus, self.exact = 3 ** (k + spare), exact

    def chances(self, k: int) -> tuple[int, int]:
        """At the start of a visit: put each of the 3^k values in place of the last k leading digits and let the
        visit run. How many of them halt, and how many end neither way within 100,000 moves."""
        halts = unknown = 0
        for value in range(3**k):
            g = self.copy()
            g.left[1][2] += value - g.left[1][2] % 3**k
            try:
                for _ in range(100000):
                    g.move()
                    if g.at_the_right_end():
                        break
                else:
                    unknown += 1
            except Halted:
                halts += 1
        return halts, unknown


def sibling_tapes(start: int, most: int) -> Iterator[Runs]:
    """Tapes like the true one: the tape at visit `start` with other digits in place of the first six single
    digits that stand between its runs of markers, `most` of the 729 in counting order."""
    f = Runs()
    for _ in range(start):
        f.visit()
    where = [i for i, a in enumerate(f.left) if i >= 2 and a[0] == DIGITS and a[1] == 1][:6]
    for digits in itertools.islice(itertools.product(range(3), repeat=len(where)), most):
        g = f.copy()
        for i, d in zip(where, digits):
            g.left[i][2] = d
        yield g


def siblings(start: int, end: int, most: int) -> tuple[int, int, int]:
    """Each of `sibling_tapes(start, most)` followed to visit `end`. How many there were, how many halted, and
    how many draws they had before that or before `end`. These have their draws at other visits than the true
    tape and make their own leading digits on the way."""
    tried = halted = draws = 0
    for g in sibling_tapes(start, most):
        tried += 1
        try:
            for _ in range(start, end):
                draws += bool(g.visit()[1])
        except Halted:
            halted += 1
    return tried, halted, draws


K = 6  # the leading digits tried at a draw
KEEP_FROM = 3000  # the visit from which `--keep` keeps only the low leading digits


def begun(load: str | None) -> tuple[Runs, int]:
    """The tape to begin from and the visit about to begin: the one written in `load`, or the blank tape
    followed to its first visit."""
    if load:
        with open(load, encoding="utf-8") as tape:
            return Runs.load(tape.read())
    f = Runs()
    f.visit()
    return f, 1


def main() -> None:
    ap = argparse.ArgumentParser(description="Follow #07 through visits to the right end and list the draws.")
    ap.add_argument("visits", type=int)
    ap.add_argument("--keep", type=int, default=0, help=f"keep this many leading digits from visit {KEEP_FROM} on")
    ap.add_argument("--dump", help="write the tape after the last visit here, for experiments/bb2x5/adder_rs")
    ap.add_argument("--load", help="begin from the tape written here, by --dump or by adder_rs, and not the blank one")
    ap.add_argument("--show", action="store_true", help="print the tape to begin from on one line, and stop")
    args = ap.parse_args()
    f, first = begun(args.load)
    if args.show:
        print(f.shown())
        return
    draws = halts = read_in_all = 0
    try:
        for v in range(first, args.visits + 1):
            if args.keep and v == KEEP_FROM:
                f.keep(args.keep)
            before = f.copy()
            lead, read, runs = f.visit()
            if read and lead >= K:
                h, unknown = before.chances(K)
                draws, halts, read_in_all = draws + 1, halts + h, read_in_all + read
                print(f"visit {v:>10}: {lead} leading digits{' kept' * bool(f.modulus)}, {read} read, {runs} runs of "
                      f"markers; {h} of {3**K} values of the last {K} would have halted"
                      + f", {unknown} unknown" * bool(unknown), flush=True)  # fmt: skip
            if v % 10**6 == 0:
                print(f"visit {v:>10} done", flush=True)
    except Halted:
        print(f"HALTED in visit {v}", flush=True)
        return
    except Unknown as why:
        print(f"stopped in visit {v}: {why}", flush=True)
        return
    print(f"{args.visits} visits, {draws} draws with {K} leading digits or more that read {read_in_all} digits in "
          f"all; over the draws, {halts} of {draws * 3**K} values would have halted")  # fmt: skip
    if args.dump:
        if args.keep and not f.modulus:
            f.keep(args.keep)
        with open(args.dump, "w", encoding="utf-8") as out:
            out.write(f.dump(args.visits + 1))


if __name__ == "__main__":
    main()
