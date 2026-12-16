# 2318. Keep the interactive proving examples as editor fixtures driven by one suite

Owner feedback, 2026-12-16: "the examples around automatic proving are far
too few". The server answers goals, give, refine, case split and auto
([2285](2285_editor_interaction_protocol.md), [2291](2291_checked_hole_synthesis.md)),
but the playground, the tutorial and the editor clients had almost no module
with holes to try them on, and nothing caught a regression in what an editor
shows at a hole.

## Decision

- The examples are 17 Agda modules with holes in `agda-oxide/editors/examples/`,
  each with a short narrative in comments: holes and give, case splits on
  numbers, booleans and lists, absurd patterns, records and copatterns,
  dependent pairs, vectors and `Fin`, equality proofs, list induction,
  decidable equality and `with`. Six more show proof search: programs,
  propositional logic, lemmas in scope, functor laws, Cubical paths and the
  goals where search stops. They import only builtin modules with explicit names, as the
  playground's examples do.
- They live with the editor clients, not under `web/playground/examples/`.
  Every playground example must check completely, natively, in the
  JavaScript backend's conformance run and in the browser. A module with holes
  never checks. The playground lists these modules as the virtual field
  `15_interactive_proving`, read from the editors' directory, and its catalogue
  test excludes that field from the native check rules. No directory holds
  implementation modules beside the `.agda` files, so the verifier does not
  read them as specifications.
- `examples_test.ml` drives every hole through `Lsp`, the session the
  playground's Wasm worker runs, with the same step budget. For each hole it
  records the goal and context of `ag2o/goals`, the result of the command the
  narrative asks for (`ag2o.give`, `ag2o.refine`, `ag2o.caseSplit` or
  `ag2o.auto`) and the first fills of `ag2o/fills`. These go into one snapshot
  per module, beside Agda 2.8.0's goal, context and auto result for the same
  hole. A summary snapshot counts the holes whose display matches Agda's and
  the holes each auto fills, and names the holes only one of them fills.
- `examples.json` holds the hand-written side: the command, the documented
  solution (a replacement for the hole, or clauses for the hole's line),
  whether auto must keep filling the hole, and the commands ag2o cannot run
  yet where Agda can (`gap`). A claim names no fill text: rendering changes,
  such as `snd p , fst p` for `_,_ (snd p) (fst p)`, show up only in the
  snapshots. The suite fails when a solved module does not check, when a
  narrated command fails without a gap or succeeds despite one, or when auto
  loses a claimed fill. Improvements show up as snapshot changes, which the
  search lane accepts with `./x snap`. The search lane uses this file as its
  benchmark against Agda's auto.
- Agda's side was recorded with `agda --interaction-json` (pinned 2.8.0):
  `Cmd_load`, then `Cmd_goal_type_context Simplified` and `Cmd_autoOne AsIs`
  for each interaction point. Every solved module was also checked by that
  Agda. With `AGX_EXAMPLES_SOLVED` the suite writes the solved modules for
  that check.

## Fixes made while writing them

- An editor check eta-expanded a goal of an eta record type (`Σ`, a pair, a
  record), whose metavariable is frozen. The field metavariables stayed
  unsolved and stopped the check before every later goal. `expand_eta` now
  leaves frozen metavariables alone.
- A goal under a with-clause listed the with-function's unnamed parameters
  beside the clause's named copies of them. Now each copy is listed once, by
  its written name, and an unnamed slot that a pattern defined is omitted, as
  in Agda's goal buffer.
- Give put a second pair of parentheses around an expression already in one
  pair.

## Evidence

The baseline, on top of `7b9650d05` with the lemma example added later,
covers 98 holes. In 75 of them the goal and context match Agda's display
exactly. ag2o's auto fills 64 holes and Agda's fills 56. ag2o alone fills
`2 , refl` for `Σ Nat (λ n → n + n ≡ 4)`, `different (suc-injective p)`
under a `with`, and all six goals of `auto_lemmas`, where Agda's auto uses
no definitions without hints. Agda alone fills none. Every documented
solution checks with ag2o and with Agda 2.8.0.

## Open questions

- Remaining display differences, recorded in the snapshots: definitions such
  as `¬ A` and `mapSnd id p` are printed in normal form, operators with
  fixities are parenthesized (`(n + n) ≡ 4`), and `0` is shown where Agda
  shows `zero` in an index.
- Fills project fields in prefix form (`snd p , fst p`); Agda writes
  `p .snd , p .fst`.
- A case split of two indexed variables at once (`zipWith` on two vectors of
  the same length) keeps a combination the checker rejects. It is recorded
  as a gap.
- ag2o accepted `¬ A × ¬ B` with prefix `¬_` and infix `_×_` of the same
  default precedence. Agda rejects that application as ambiguous. The example
  declares fixities, but the parser difference is open.
- Neither search writes path abstractions, so the Cubical goals are given by
  hand.
