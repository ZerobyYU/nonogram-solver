[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/ZerobyYU/nonogram-solver/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/ZerobyYU/nonogram-solver/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

# Nonogram solver

A solver for the make.fun nonogram bounty:
https://make.fun/bounty/nonogram-solver-01-run-20261202

One file, Node built-ins only. It reads the 10 puzzles of a set from
`/input/<id>/puzzle.txt` and writes each answer to
`/output/<id>/solution.txt`.

How it solves a puzzle:

- Every row and column is treated as a small graph whose states count
  placed blocks and spent spare blanks. A forward and a backward sweep
  over that graph find the cells that are filled (or blank) in every
  placement consistent with what is already known. Repeating that over
  all rows and columns until nothing moves is exact propagation.
- On boards wider than 30 cells, the solver also runs sum-product
  message passing around the board: each line turns the other axis's
  beliefs into a log-odds score per cell, and the most confident cells
  are fixed in batches before exact solving resumes.
- Whatever is left is finished by probing (try a cell both ways and keep
  what both tries agree on) and by depth-first search that branches on
  the placements of the most pinned-down line.
- Every finished board is checked against every clue before it is
  accepted. If the guided tries fail, the solver starts over from a
  blank board with plain probing and search. All limits are counted in
  work, never in wall-clock time, so two runs write the same bytes.

On the kit practice set this solver scores **1,000,000 / 1,000,000** —
all 10 puzzles solved, the whole set in about 2 seconds. The house
baseline (line-guess) scores 200,000 on the same set.

Run the practice set on Node 22, pointing at the kit's practice input:

```sh
MAKEFUN_INPUT_DIR=<kit>/practice/input MAKEFUN_OUTPUT_DIR=./out node main.ts
```

Score the answers with the kit checker in `program/scorer/` against
`practice/reference/`; the checker is the only judge of the format, so
an answer that passes it here is an answer in the right shape.
