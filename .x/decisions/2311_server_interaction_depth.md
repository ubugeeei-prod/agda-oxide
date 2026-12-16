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

## Open questions

- The infoview's `term` type comes from the navigation index, which keeps
  printed strings only, so it has no spans yet.
- Variables have no `definition`: the printer knows a variable's index,
  not the token that bound it.
