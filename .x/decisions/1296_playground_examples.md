# Keep the playground examples as checked Agda files

The owner asked for many more playground examples, one per topic, from data
structures and algorithms to Cubical Agda and homotopy type theory. The
playground held five modules as template strings in
[`examples.ts`](../../apps/wasm_editor/src/examples.ts). Only the browser test
checked them with Ag2O, and the upstream checks were done by hand.

## Decision

- Each example is the module `apps/wasm_editor/examples/NN_field/<name>.agda`,
  named `<name>` after its file in lowercase snake case. Earlier versions
  kept every example in `…/Example.agda` and named every module `Example`; the
  owner asked for descriptive file names and a flatter tree. Agda 2.8.0 and
  Ag2O both reject a module name that starts with a digit, such as
  `01_red_black_trees`, and reject names with a keyword part, such as
  `data_and_functions` or `with_and_rewrite`, which became
  `datatypes_and_functions` and `abstraction_and_rewriting`. The numbers
  therefore live in the field directories and the label table.
- The field directories' two-digit numbers order the fields. Within a field,
  examples follow the order of [the labels](../../apps/wasm_editor/src/example_labels.ts),
  which also give each one's topic, title, and description and name the module
  the page opens on. The menu shows "02. Data structures" above "03. Red–black
  trees", numbering examples from 01 within their field, with unnumbered topic
  subheadings. Module names are the ids, so they stay stable when examples are
  renumbered. [The catalog](../../apps/wasm_editor/src/example_catalog.ts)
  derives the menu from the paths and the labels and rejects misnumbered
  fields, malformed or repeated names, and unlabelled fields or modules.
  `examples.ts` bundles the sources with Vite's `import.meta.glob` and a `?raw`
  query. The Playwright test runs in Node without Vite's loaders, so it lists
  `examples/` with the file system and calls the same catalog function.
- The worker opens the document as the file named after its top-level module
  ([the rule](../../apps/wasm_editor/src/document_file.ts)), so diagnostics
  and navigation see the example's real file name, and reopens it when the
  module is renamed. It reports locations in the editor's own URI for the
  document, so navigation compares them as before. The running head and the
  diagnostics show the file name.
- [Dune rules](../../apps/wasm_editor/examples/dune) check each complete
  example with the native `ag2o check` under `@runtest`, with `--max-steps
  1000000`, the browser language server's default budget from
  `Workspace.create`, one rule per module so that each gets the budget it gets
  in the browser. Another rule compares the opening module's deliberate
  mistake with a snapshot. Dune globs cannot name a file in every
  subdirectory, so the rules list each file.
  [The unit test](../../apps/wasm_editor/src/examples_test.ts) keeps that list,
  the labels, and the directories in step and checks the numbering rules. It also checks that each module is
  named after its file, imports only `Agda.Builtin.*` and `Agda.Primitive*`, and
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
with `agda --no-libraries <name>.agda` from a copy in a scratch directory,
which keeps Agda's interface files out of the tree.

## Evidence

Agda 2.8.0 (`/nix/store/9f602g6177a2psmz7fz746yg2ydianv1-Agda-2.8.0-bin`)
accepted every complete example without warnings or unsolved metavariables,
and rejected the opening module at 15.18–20 as before. The native release
`ag2o check` accepted the same modules, each in well under a second on a loaded
machine, and reported `Vec A n !=< Vec A (n + 0)` at 15:18 for the opening
module. `pnpm check` and `pnpm unit` passed.

The owner then asked for full developments rather than toy examples. Each
example now covers the main operations of its topic and their theorems, in
commented sections, from 200 to 700 lines. Red-black, AVL, and search trees
are ordered and balanced by their types, with insertion and deletion proved
against sorted lists; merge sort and quicksort are proved to return the unique
sorted permutation; the longest increasing subsequence is proved optimal for
every input; Hindley–Milner unification is proved most general; the
λ-calculus and combinatory logic are proved Church–Rosser; the simply typed
λ-calculus is normalised by evaluation; and the loop space of the circle is
proved equivalent to the integers. Each native check stays below 0.2 seconds.

The examples prove what their comments say and no more. Some state limits
explicitly: the ε–N limits over the naturals are eventual equality, greedy
change-making is proved optimal only for the coins 1, 2, and 5, the counting
step of Lagrange's theorem is not formalised, finite unions of closed sets
need excluded middle and are not proved, completeness of Hindley–Milner
constraint generation against the declarative rules is not proved, the loops
of the imperative language are bounded, and nothing in the cryptography
example concerns computational security.

## Checker differences found

No example needed to give up a theorem because Ag2O rejected it. These
differences from Agda 2.8.0 were found, each with a workaround in the file:

1. Ag2O evaluates an argument that is never used. Agda checks this in 0.12
   seconds; Ag2O reports "checking resource budget exhausted" after about
   eight seconds. Passing `z` for the unused `(g n)` makes Ag2O finish at
   once. A clause that names a recursive call twice and uses one copy is
   therefore exponential under Ag2O.

   ```agda
   data N : Set where
     z : N
     s : N → N
   select : Bool → N → N → N
   select true  a b = a
   select false a b = b
   g : N → N
   g z     = z
   g (s n) = select true (s (g n)) (g n)
   test : g (s (s … thirty times … z)) ≡ s (s … thirty times … z)
   test = refl
   ```

2. An underscore in a `where` helper's signature is left unsolved. Ag2O
   reports `cannot decide whether the constructor here applies: y occurs in
   _17 A x y m` at `there`; Agda accepts it.

   ```agda
   first : {A : Set} {x y : A} → x ∈ y ∷ [] → x ∈ y ∷ []
   first {y = y} m = go m
     where
       go : _ ∈ y ∷ [] → _ ∈ y ∷ []
       go here = here
       go (there ())
   ```

3. When a type only becomes an implicit function type after a definition
   unfolds, Ag2O does not insert the implicit application. Ag2O reports
   `{n₁ : Nat} → n₁ ≡ n₁ → Nat !=< n ≡ n → Nat` at `use (ev k)`; Agda
   accepts it.

   ```agda
   Sem : Ty → Set
   Sem nat = Nat
   Sem fun = ∀ {n : Nat} → n ≡ n → Nat
   ev : ∀ {t} → Code t → Sem t
   ev {nat} c = 0
   ev {fun} c = λ _ → 0
   use : Sem fun → Nat
   use f = 0
   test : Code fun → Nat
   test k = use (ev k)
   ```

4. Ag2O accepts some clauses that Agda rejects, because it checks a later
   clause knowing that earlier clauses did not match. Agda checks the clause as
   written and reports `f x y != y of type Bool`. The equation is still true,
   and Ag2O rejects it when no earlier clause fixes the variable.

   ```agda
   f : Bool → Bool → Bool
   f true y = true
   f x    y = y
   g : ∀ x y → f x y ≡ f x y
   g true y = refl
   g x    y = h
     where
       h : f x y ≡ y
       h = refl
   ```

   The same refinement made Ag2O accept an AVL rebalancing proof whose
   clauses were ordered as in the standard library, where Agda's case tree
   splits on a nested pattern first and gets stuck. No minimal reproduction
   was found for that instance.

5. Diagnostics: a mismatch between two different variables both named `ys`
   printed as `A !=< A`, pattern variables `a` and `b` printed as `x` and
   `xs`, the section `([] •_)` printed as `λ •_ → [] • •_`, and an
   unparseable section `(n *ℕ p +_)` was reported as a typing error rather
   than `NoParseForApplication`.

## Open questions

- Whether to run the upstream Agda check of the examples in CI, as the proof
  inventory does for colocated specifications.

## Later note: the site moved to apps/website

The site moved from `apps/wasm_editor/` to `apps/website/`, because it holds
the landing page and the documentation as well as the playground. The
playground's sources, examples, Wasm worker, and browser tests are now in
`apps/website/playground/`, and the workflow that builds and deploys the site
is `.github/workflows/website.yml`, named Website. The page URLs did not
change. Paths above name the directory as it was when this record was written.
