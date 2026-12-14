# Keep the playground examples as checked Agda files

The owner asked for many more playground examples, one per topic, from data
structures and algorithms to Cubical Agda and homotopy type theory. The
playground held five modules as template strings in
[`examples.ts`](../../apps/wasm_editor/src/examples.ts). Only the browser test
checked them with Ag2O, and the upstream checks were done by hand.

## Decision

- Each example is one module,
  `apps/wasm_editor/examples/NN_field/NN_topic/NN_id/Example.agda`. The worker
  opens the document as `file:///Example.agda`, so every module is named
  `Example`. Agda requires that name for the file as well, so each example has
  its own directory and the file keeps the tool-required name.
- The owner asked for numbered examples classified by directory. The
  directories are the single source of order: two-digit numbers count from 01
  within each directory, and the path gives each example its dotted number,
  such as 2.3.3, shown in the menu with "2 Data structures" and "2.3 Search
  structures" above it. [The labels](../../apps/wasm_editor/src/example_labels.ts)
  name fields, topics, and examples by their directory names without the
  numbers, so ids stay stable when examples are renumbered, and name the
  module the page opens on. [The catalog](../../apps/wasm_editor/src/example_catalog.ts)
  derives the menu from the paths and rejects skipped or repeated numbers,
  malformed names, and unlabelled directories. `examples.ts` bundles the
  sources with Vite's `import.meta.glob` and a `?raw` query. The Playwright
  test runs in Node without Vite's loaders, so it lists `examples/` with the
  file system and calls the same catalog function.
- [A Dune rule](../../apps/wasm_editor/examples/dune) checks every complete
  example with the native `ag2o check` in one run under `@runtest`, and a
  second rule expects the opening module's deliberate mistake to fail. Dune
  globs cannot name a file in every subdirectory, so the rule lists each file.
  [The unit test](../../apps/wasm_editor/src/examples_test.ts) keeps that list,
  the labels, and the directories in step and checks the numbering rules. It also checks that each module is
  named `Example`, imports only `Agda.Builtin.*` and `Agda.Primitive*`, and
  gives every `open import` a `using` list.
- The browser test still opens every example from the menu and expects a clean
  check in the Wasm worker. That test now allows ten minutes, since it checks
  every module in turn.
- The menu classifies the examples in two levels, a field and a topic within
  it, and closes with the blank module. The fields are foundations, data
  structures, algorithms, logic and proof, mathematics, languages and
  automata, type theory and λ-calculus, semantics and compilers, Cubical Agda
  and HoTT, and cryptography. A filter narrows the list by number, title,
  description, field, topic, or identifier, and hides a heading with its last
  shown example. The arrow keys, Home, and End move
  between the shown examples, Up from the first returns to the filter, and
  Enter in the filter opens the first match. Escape and a click elsewhere
  still close the menu. Each button is labelled by its number and title and
  described by its description, so tests and assistive technology can name it exactly.

The pinned upstream Agda is not part of the default Dune graph, so the
upstream check of the examples stays a manual step. Each example was checked
with `agda --no-libraries Example.agda` from a copy in a scratch directory,
which keeps Agda's interface files out of the tree.

## Evidence

Agda 2.8.0 (`/nix/store/9f602g6177a2psmz7fz746yg2ydianv1-Agda-2.8.0-bin`)
accepted every complete example without warnings or unsolved metavariables,
and rejected the opening module at 15.18–20 as before. The native release
`ag2o check` accepted the same modules, each in well under a second on a loaded
machine, and reported `Vec A n !=< Vec A (n + 0)` at 15:18 for the opening
module. `pnpm check` and `pnpm unit` passed.

The examples prove what their comments say and no more. Some state limits
explicitly: the ε–N limits over the naturals are eventual equality, greedy
change-making is proved optimal only for the coins 1, 2, and 5, and the
Hindley–Milner example proves that a returned unifier unifies and that the
inferred types are derivable, not that the unifier is most general. The
longest increasing subsequence is proved increasing and a subsequence for
every input, and optimal only for two inputs, by comparison with an
exhaustive search. The circle example proves that ℤ is a retract of the loop
space, `winding (loop^ n) ≡ n`, but not the other half of ΩS¹ ≃ ℤ.

## Checker differences found

No example needed a rewrite because Ag2O rejected a correct construction.
One clause cost Ag2O more than Agda. In the longest increasing subsequence,

```agda
longest (s ∷ ss) = select (increasing 0 s) (longer s (longest ss)) (longest ss)
```

names the recursive call twice. Agda accepted it. Ag2O reported "checking
resource budget exhausted" after about eleven seconds on the closed eight-
and twelve-element inputs, which suggests that the two occurrences of
`longest ss` are evaluated separately. Passing the recursive result to a
helper, `consider s rest = select … (longer s rest) rest`, checks in 0.04
seconds. A minimal reproduction was not found.

## Open questions

- Whether to run the upstream Agda check of the examples in CI, as the proof
  inventory does for colocated specifications.
