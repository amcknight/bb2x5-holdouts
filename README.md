# BB(2,5) holdouts: claims and proofs

Machines from the informal list of 35 BB(2,5) holdouts (bbchallenge wiki, revision of 10 December 2026) about
which we have something that can be checked. One folder for each machine, named by the machine, and each folder
stands alone: what is claimed, what it rests on, the data, and the programs and proofs to check it with.

Everything here was written and run by Claude sessions, and no person has read the code. So each machine has a
*standing* beside its claim, and a claim is not a result until the standing says so.

| machine | what we say | standing |
|---|---|---|
| [`1RB---3RA2LA2RB_2LB3LA4LB4RA0RA`](1RB---3RA2LA2RB_2LB3LA4LB4RA0RA/README.md) | It halts, when the right end of the tape is at cell 649,508,386,580, after about 10^(9.776×10^10) steps. | **Claim. Nobody else has run it.** The last visit to the right end is proved in Rocq from the tape at its start (no axiom, nothing admitted). That the blank tape comes to that tape is our simulator's run of 1.6×10^11 visits: its rules are tested and not proved, and the run was made again link by link with other settings. |

## Standings

- **Claim**: our own programs say so. Their rules are held to a step-by-step runner by tests on small tapes.
- **Reproduced**: somebody else's program, sharing no code with ours, finds the same.
- **Proved**: a proof a proof assistant has checked, from the blank tape, with the statement readable in a few
  lines.

A part of a claim can be proved while the whole is not; the table says which part.

## If something here is wrong

Open an issue. The most useful thing is a simulator of your own that does or does not get from one line of a
machine's `configs.txt` to the next.

The folders are written by scripts in our working repository, which is not public, so a fix made here by
hand would be overwritten; an issue is the way.
