# 2311. Deepen the `ag2o/` server: linked names, Agda's case split, exploring terms

Owner goal, 2026-12-16: editor integration far beyond Lean's, in every
editor. Decision [2285](2285_editor_interaction_protocol.md) fixed the
protocol and served goals and Agda's commands. This record covers the
server features that lane E1b added on top of it, in the order they
landed.

## Printed names carry spans

- `Print.print` reports each printed atom (a global, a variable, a
  metavariable, a literal, a sort) with its byte range through an optional
  `mark` callback. Printing without it is unchanged.
- `Print.print ~arguments` chooses how applications show their arguments:
  `All` (the previous behaviour, kept for every existing caller), `Visible`
  (Agda's default: the hidden and instance arguments the head's type
  declares are omitted) or `Braced` (Agda's `--show-implicit`). Goals use
  `Visible`, so a context entry reads `P n` and `x ≡ fz`, as in Agda,
  instead of `P Nat n` and `x ≡ fz n`. `ag2o.elaborateAndGive` gives the
  same text, which no longer fails on an explicit copy of a hidden
  argument.
- The editor check records navigation (`Check.from_syntax ~navigate`), and
  `Check.navigation_global` gives each global's kind and declaration site,
  the same ones hover and go to definition use. `Goals.display` keeps the
  spans with byte offsets; the server converts them to UTF-16 offsets and
  LSP locations once per request and site.
- `Core` includes `Print`, so its new constructors live in the submodules
  `Print.Atom` and `Print.Arguments` rather than beside `Term`'s.

Evidence: `goals_test.ml` (kinds, sites, hidden arguments, joined
displays), `interaction_test.ml` and `commands_test.ml` (the JSON of
goals, the goal buffer's spans, the builtin `Nat` location), and the
stdio replay in `agx_protocol_test.ml`. `print.agda` models which
arguments each mode shows; `goals.agda` models span moves in a join.

## Case split as Agda writes it

`ag2o.caseSplit` follows `Agda.Interaction.MakeCase.makeCase` of Agda
2.8.0 (`.x/fixtures/git/agda/src/full/Agda/Interaction/MakeCase.hs`):

- The clause is found in the document's syntax: the innermost clause whose
  right-hand side holds the goal. Its left-hand side, with-patterns and
  right-hand side come from token ranges, so a goal inside a larger
  right-hand side, a multi-line clause, a `where` clause, a with-clause and
  an operator clause all split. An ellipsis expands to the left-hand side of
  the nearest earlier clause with a `with` when a split variable is bound
  only there, as Agda's `anyEllipsisVar`.
- Agda drops a generated clause whose telescope `isEmptyTel` shows empty,
  unless every clause is (step 2 and 3 of makeCase's clean-up). The server
  has no telescope, so it asks the checker: a variable of the clause whose
  type may be empty (an indexed datatype or one without constructors, after
  the datatype's parameters are applied) is replaced by `()`, and the clause
  is dropped when that absurd clause checks. Agda's emptiness check also
  splits once, so both decide the same one-level emptiness.
- Agda names a field of the split variable's datatype after the variable
  and freshens names against the context and the names in scope. Forms
  classifies each field (recursive, may be empty, shadows a name in scope)
  from the constructor type applied to the parameters; `Scope.find` on the
  goal's scope tells which names are taken.
- An inserted hidden variable shows its binder's name (`n`, not `_`), as
  Agda's goal buffer does, so splitting it can name it; Agda then brings it
  into scope as `{n}` without splitting.

Evidence: `case_split_test.ml` asserts the clauses pinned Agda 2.8.0
(`--interaction-json`, `Cmd_make_case`) gave for the same sources:
`m fz = ?` (without `m (fs x)`), `t fz j = ?`, `t fz fz = ?`,
`h {suc n} i = ?`, `h {n} fz = ?`/`h {n} (fs i) = ?`, `h {n} i = ?`,
`e x zero = ?`/`e x (suc n) = ?` (every case empty), `f zero = suc ?`,
`d (suc n) = λ x → ?`, `a (suc (suc n)) = ?`, `... | suc k = ?`,
`w (suc n) | k = ?`, `g (x₁ ∷ ys) = ?`, `f (node t x₁ t₁) = ?`,
`p (fst₁ , snd₁) = ?`, `u (mk a b) = ?`, `v record { c = c ; d = d } = ?`,
`q (suc z) = ?` in a `where` block, `suc n +' m = ?`, and
`Cannot split on module parameter m`. Two differences remain: Agda
reprints a multi-line right-hand side on one line while the server keeps
its layout, and for `b {m = k} i` Agda names the new field `m` (the
binder's name) where the server writes `k`.

## Selective inlay hints

Owner feedback, 2026-12-16: inlay hints were emitted for every binder and
cluttered the code. A hint now shows only a type the reader cannot see:
variables inside constructor patterns, with-patterns and extended lambdas,
unannotated lambda binders, and `let`/`where` definitions without a
signature. A clause's top-level variable patterns are typed by the
signature right above them and get none; nothing inside a signature does.
The binder sites come from the document's syntax, the types from the
navigation index. A binder group gets one hint, a line two, and a name and
type already shown in the same top-level declaration none. Labels are cut
at `maxLength` with the full type as the tooltip. Categories are client
options (`initializationOptions` and `workspace/didChangeConfiguration`);
implicit-argument hints are not served yet and will be off by default.
The navigation source is compared by length, not bytes, because error
recovery checks a copy with failed declarations blanked.

Evidence: `hints_test.ml` (no hints for signature-typed patterns or
annotated lambdas; one hint per declaration for `f (suc n)`; with-pattern,
lambda group and `let`; range requests; options and the configuration
notification; the cut label and its tooltip). `hints.agda` models the label
bound.

## Cubical goals as Agda shows them

On real Cubical files a goal under a path lambda stopped the editor check:
the boundary equations `g i0 = y` and `g i1 = x` of the goal's frozen
metavariable can never be solved, so the declaration failed with
`unsolved constraint` and every later goal was unreached. In an editor
check such an equation now waits (`Metas.waits_on_goal`) and is reported
through the interaction hook `waiting`; the goal list prints it as Agda's
boundary, `i = i0 ⊢ y`. An ordinary check is unchanged: it still fails at
the goal. Hidden variables the clause does not bind are shown by their
binder's names, and `PathP {ℓ} (λ i → A) x y` with a constant line is
printed `x ≡ y`, the equality it unfolds from, as Agda prints it.

Evidence: `goals_test.ml` asserts, for `sym'`, `cong'` and a dependent
path, the goal types, contexts and boundaries that pinned Agda 2.8.0's
`Cmd_goal_type_context Simplified` gave on the same source (`A`, `i = i0
⊢ y`/`i = i1 ⊢ x`, `f x ≡ f y`, `PathP (λ i → B (p i)) (f x) (f y)`).

## Rich hovers

Owner feedback, 2026-12-16: hovers were plain text. The navigation index now
keeps, per global, its relation: a datatype's constructors and a record's
fields with printed types (16 at most), and the datatype or record of a
constructor or field (`Session.fields`). The hover is Markdown: the
signature in Agda's telescope notation, merged from the printer's
`{A : Set} → {m : Nat} →` form at the text level and wrapped past 72
characters, a bold kind caption, members, the doc comment, the input keys
from `agda-oxide/input/` (a reverse search of Agda's table, shortest key),
the definition as a `file:line` link, and opt-in `command:` links.
`ag2o/hoverInfo` returns the same content as values. Printed navigation
types omit declared hidden arguments, as goal types do. Unicode character
names are not shown: the repository owns no Unicode name table.

Evidence: `navigation_test.ml` (exact Markdown for a constructor, a variable
and a datatype; signature wrapping and telescopes) and `navigate_test.ml`
(the exact hover of `ℕ` with constructors, input keys, definition and
command links, and the exact `ag2o/hoverInfo` JSON).

## Exploring printed terms

`ag2o/explore` adopts the shape the shared infoview proposed
(`agda-oxide/editors/infoview/`, commit 1caf66c61): handles on displays and
spans, actions `implicit`, `normalise`, `unfold` and `type`, results that
carry handles again. A handle names the document by a session number, its
version, the goal, the part (type, a context entry's type or value) and
the steps: a span index or an action. The server replays the steps on the
editor check of the current goal list (`Goals.explore`), which keeps the
recorded goals and the check's state. Only the current version keeps it;
the previous goal list, kept for goal diffs, drops it, so at most one
editor check per open document stays alive. Printing and evaluation run
with their own step allowance, as goal printing does.

A span stands for an atom, not for the application around it: the
infoview replaces the clicked token with the result, so the sub-term must
be the token's own. Applications are explored through their whole display
(`implicit`, `normalise`).

`Goal_display` now owns printing with spans and `Goal_explore` the
exploring; `goals.ml` re-exports their types.

Evidence: `goal_explore_test.ml` and `interaction_test.ml` (`P {Nat} n`,
the type of `P` and of `n`, nested exploring of a braced display, refusals
and a stale version), `goal_display_test.ml`; `goal_explore.agda` models
that a result's handle replays to the result, so exploring nests.

## Open questions

- The infoview's `term` type comes from the navigation index, which keeps
  printed strings only, so it has no spans yet.
- Variables have no `definition`: the printer knows a variable's index,
  not the token that bound it.
