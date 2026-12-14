# Check the playground examples with the worker's step budget

A second lane added the owner's next list of playground examples beside
those of [decision 1296](1296_playground_examples.md): a C compiler,
parsers, a JSON parser, a register machine and a JavaScript interpreter;
models of file, standard stream, socket and process I/O; a step-by-step
series of Agda lessons; atomic registers and fractional permissions;
machine learning; SAT, SMT, linear programming and the assignment problem;
further dynamic programs; graph algorithms and data structures; number
theory, combinatorics, order theory and category theory.

## Decision

- The native check of the examples passes `--max-steps`, with the value of
  `Workspace.default_max_steps`. The browser worker creates its workspace
  with `Workspace.create ()`, so it checks each document with that budget,
  1 000 000 steps. `ag2o check` uses `Cli.step_budget`, 100 000 000. Two
  examples passed `@runtest` and failed in the Wasm worker: the random
  forest and the coin-change table. Dune cannot read an OCaml constant, so
  [the unit test](../../apps/wasm_editor/src/examples_test.ts) reads
  `default_max_steps` from `workspace.ml` and expects every `check` action
  in [the Dune rules](../../apps/wasm_editor/examples/dune) to pass it.
- The budget counts the whole module, not each definition. Examples keep
  their theorems general and shrink only the closed instances they compute:
  the forest learns from bootstraps of six flowers, gcd is computed for
  (84, 36) and (35, 64) rather than (252, 105), and 143 is factored rather
  than 1001. Each of the larger instances alone took more than a million
  steps. Their comments name the instances.
- I/O cannot happen in the playground, whose Agda is pure. The file,
  stream, socket, and process examples are free monads with pure handlers
  over an explicit world, and their comments say what they model.
- Each example states what it proves and what it only computes. The C
  compiler proves a forward simulation for terminating programs through a
  big-step relation; the converse and divergence are not covered. The SAT
  and SMT solvers prove their sat and unsat answers and keep running out of
  fuel as a separate answer, without proving that the fuel suffices. The
  simplex method is computed; only its certificate checker is proved sound.
  Fermat's little theorem is decided for the primes up to 13, not proved
  for every prime. Float computations are checked by evaluation only.

## Evidence

Every example was accepted by native `ag2o check` and by the pinned Agda
2.8.0 (`/nix/store/9f602g6177a2psmz7fz746yg2ydianv1-Agda-2.8.0-bin`) with
`--no-libraries`, without warnings or unsolved metavariables, from a copy in
a scratch directory. `ag2o check --max-steps 1000000` accepted each one, and
over the whole tree it rejected only the opening module, by design.

## Checker differences found

Each snippet was accepted by Agda 2.8.0 and rejected by Ag2O at the commit
the lane started from (dd8dbf8c), unless noted.

- `primFloatExp` and `primFloatLog` do not reduce. `exp0 : primFloatExp
  0.0 ≡ 1.0; exp0 = refl` fails with `primFloatExp 0 ≡ primFloatExp 0 !=<
  primFloatExp 0 ≡ 1`. The Float pragmas reduce the arithmetic, square
  root, conversions and rounding, and leave exp, log, the trigonometric and
  hyperbolic functions and pow unevaluated. The logistic regression and
  the transformer compute eᶻ as (1 + z/1024)¹⁰²⁴.
- A binder's type is not inferred from constructor patterns. With
  `go : ∀ b → Nat`, `go true = n`, `go false = n`, Ag2O reports `cannot
  match on a value of type _1 n: it is not a defined datatype`.
- Conversion evaluates where no evaluation is needed. With
  `lemma : ∀ n → count n ≡ count n` for a linear `count`, `t : count big ≡
  count big; t = lemma big` with `big = 10^18` exhausts the budget, and the
  diagnostic is located at 1:1. Agda accepts at once.
- A `with` on a field opened from a record argument, in a 500-line module,
  reports an unsolved implicit argument where Agda accepts. A small version
  checks, so no minimal reproduction was found. Matching the record by its
  constructor avoids it.
- Arguments are evaluated even where the callee discards them. With a
  user-defined `if_then_else_` and `count (suc k) = if k < 3 then suc
  (count k) else count k`, `count n ≡ 3` by `refl` costs time that doubles
  with n: 1.7 s for n = 20, 5.3 s for 22 and 18.7 s for 24, and the budget
  runs out at 30. Agda checks n = 30 in 0.4 s. Decision 1296's duplicated
  recursive call has a related shape, a recursive result named twice and
  evaluated twice, and so do two cases here: a coin-change table built by
  `rows cs (suc a) = cell (rows cs a) a cs ∷ rows cs a`, and an exhaustive
  spanning-tree search. The examples pass the recursive result once to a
  helper, which matches on the Boolean where there is a choice.
- A closed definition is evaluated again at each use. Classifying twelve
  flowers with a forest learned by a closed definition exhausted the budget
  after eleven seconds, where Agda took four; the example compares the
  learned forest with a written-out one once and classifies with the latter.
- One mismatch diagnostic printed generic names, `Result (x ∷ xs) !=<
  Result ((x ∷ xs) ∷ xs)`, where the source said `C ∷ φ`.

## Open questions

- Whether `ag2o check` and the worker should share one default budget, so
  that a module that checks on the command line also checks in the editor.
