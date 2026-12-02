# Nonogram Solver — make.fun entry

An original nonogram (paint-by-numbers) solver written in TypeScript for
Node 22, built for the make.fun bounty "Build the best nonogram solver"
(nonogram-solver-01-run-20261202). Entered by @arfegy on make.fun;
GitHub repository owned by Arif Egy Cahyono.

## What it does

`main.ts` reads a set of 10 nonogram instances from `/input/<id>/puzzle.txt`
and writes a solution grid for each to `/output/<id>/solution.txt`
(`#` = filled, `.` = empty). It answers every instance in format, always.

## How it works

- **Exact line analysis** — for every row and column, a dynamic-programming
  pass over the clue blocks determines which cells are filled or empty in
  every valid completion of that line; deductions propagate across rows and
  columns to a fixed point.
- **Probing closure** — unknown cells are tentatively assigned and
  propagated; a contradiction fixes the opposite value, and deductions
  common to both branches are merged in (pbnsolve-style look-ahead).
- **Deterministic search** — depth-first backtracking whose branch children
  reuse the probing trials, with a full probing mop-up near the end.
- **Work-budgeted, never clock-based** — all limits are deterministic
  counters of line analyses, so repeated runs on the same input produce
  byte-identical output. A puzzle that exhausts its budget is still
  answered with its best propagated grid in valid format.

Runs on Node 22 with no dependencies (Node builtins only).

## License

MIT — see `LICENSE`.
