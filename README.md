[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![make.fun rank](https://make.fun/badge/nonogram-solver-01-run-20261202/stevencau55552-svg/nonogram-solver-01-run-20261202-anspeldam/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![make.fun reward](https://make.fun/badge/nonogram-solver-01-run-20261202/stevencau55552-svg/nonogram-solver-01-run-20261202-anspeldam/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

# Nonogram solver

A deterministic nonogram solver in a single `main.ts` (Node 22, built-in modules only). It combines:

- a complete line solver (dynamic programming over block placements: a cell is forced when every valid placement of its line agrees on it),
- alternating row/column propagation to a fixpoint, re-solving only lines whose cells changed,
- probing (each unknown cell is tried both ways; contradictions and deductions common to both branches force values),
- depth-first search branching on the whole placements of the line with the fewest valid placements, with deterministic randomized restarts (fixed-seed PRNG, growing node caps).

The search budget is counted in work units (line-solve cells), never by the clock, so two executions on the same set write identical bytes. Every instance always gets a correctly sized grid; unsolved cells are written as `.`.

Practice set result (grade-local): 500,000 / 1,000,000 (5 of 10 instances solved; house baseline line-guess: 200,000).
