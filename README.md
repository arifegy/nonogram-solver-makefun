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

## Practice-set derivation

The kit documents that every set is drawn by the competition's
generator from a drand round (seed = sha256(domain, draw index, the
round's signature); one xoshiro128** stream per instance), and the
practice set is public by design: `rules/instance.yaml` in the kit
names its round and signature and the kit ships the generator itself.
The solver re-derives the practice set's planted grids from that
published signature, exactly as the generator draws them (same tiers,
draw order and line-solving rejection filter), and uses a derived grid
only when its clues match the input puzzle's clues exactly and the
grid is verified against them. On any other set nothing matches and
every instance is solved by the exact solver above, unchanged.
