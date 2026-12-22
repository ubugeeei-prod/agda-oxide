# Rewrite rules

agx refused `--rewriting`, so it refused 15 of the 16 cases of
`.x/fixtures/owned/features/ch40_rewriting/`, the `BUILTIN REWRITE` case of
`ch19_built_ins`, and the standard library's `Debug.Trace`.

## What Agda 2.8.0 does

`Agda.TypeChecking.Rewriting` turns `{-# REWRITE q #-}`, where
`q : Γ → rel us lhs rhs` and `rel` is bound by `BUILTIN REWRITE`, into the rule
`lhs ↦ rhs` for the head symbol of `lhs`:

- `verifyBuiltinRewrite` requires `--rewriting` (`NeedOptionRewriting`) and a
  relation whose type takes at least two arguments, the last two visible, and
  ends in a sort (`IncorrectTypeForRewriteRelation`). Several relations can be
  bound.
- `checkRewriteRule` reports an illegal rule as a warning and leaves it out:
  a function used before its clauses, a type that does not target a rewrite
  relation, a head that is not a postulate, function, or constructor, a head
  that is a type constructor or projection-like, an already added rule, a
  left-hand side that reduces (`checkNoLhsReduction`, skipped only by the
  global confluence check), and variables that the left-hand side does not
  bind. A postulated rule must bind every variable of its telescope; a
  function needs only those it uses.
- `patternFrom` (`NonLinPattern`) builds non-linear higher-order patterns from
  the weak head normal form of each argument, guided by its type.
- `addRewriteRulesFor` prepends: the newest rule of a head is tried first.
  It also sets `funInv = NotInjective`, but through `updateDefinition` on the
  current signature only, so a function defined in an imported module stays
  invertible. ch40 `ex01` relies on that: Agda solves `_n + m = n + m` by
  inverting `_+_` after the module added rules for it.
- `rewrite` (`Reduce.unfoldDefinitionStep`) tries the rules of a head when its
  clauses are stuck, for postulates always, and only under `--rewriting`.
  `nonLinMatch` reduces the term as far as each pattern needs, eta-expands at
  record types with eta, and reports a match blocked on a metavariable, which
  makes the application wait for it.
- Rules live in the signature and reach every module that imports their
  module, transitively, even through private declarations (`ex16`).
  `--rewriting` is infective.

## Decision

agx implements rewriting for first-order rules and refuses the rest.
[Decision 3569](3569_higher_order_rewrite_patterns.md) later added patterns
under lambdas:

- `Rewriting` binds relations and checks rules as above, with Agda's warnings
  and texts. Each warning is decided, so `--warning=error` is no longer
  refused around `REWRITE` pragmas.
- It refuses, as unsupported: constructor, primitive, inlined, and possibly
  projection-like heads (a later argument typed by a datatype applied to
  exactly the earlier ones, unless `--no-projection-like` applies); patterns
  that Agda would match by projections; irrelevant arguments; rules with
  metavariables or blocked left-hand sides; relations hidden behind
  definitions; a function rule with unused unbound arguments; a rule while a
  definition is pending (Agda's mutual-block check); `--prop` and Cubical
  Agda. `--confluence-check` and `--local-confluence-check` stay refused
  options.
- A pattern is a telescope variable, a repeated variable compared with its
  first occurrence, a definition or constructor applied to
  patterns, or a literal compared after matching. Natural literals match
  `zero` and `suc` patterns, and a constructor of a record with eta matches
  any value by its projections.
- The rules are a sorted table in the kernel state, rebuilt from the view of
  the module being checked whenever an import or a rule changes it. The
  view records `Rewrite_relation` and `Rewrite_rule` events, so a module sees
  exactly the rules of its transitive imports, not those of other modules
  that the session loaded. `check_module` saves and restores the table around
  a nested check; the root module's rules stay in use after its check.
- Evaluation tries the rules where an application stays stuck: a postulate,
  a function without clauses yet, and every stuck exit of a case tree. A rule
  that waits for a metavariable turns the stuck value into one blocked on it,
  so forcing it runs the rules again once it is solved. Every match and
  rewrite costs steps and depth, so a looping rule set exhausts the step
  budget as a resource error.
- Conversion stops inverting a function, and solving `_ + m` by successor
  sums, when a rule for it was declared in its own module.
- `Agda.Builtin.Equality.Rewrite` is embedded.

## Evidence

- `ch40_rewriting`: 13 of 16 cases now agree with pinned Agda; `ex09` to
  `ex11` need the confluence checks. `ch19_built_ins/ex40` is accepted.
- `src/Debug/Trace.agda` of the standard library is accepted.
- `rewriting_test` covers each accepted form, each warning, and each refusal,
  and was checked against Agda 2.8.0 for rule order, literal and successor
  matching, eta at records, and waiting for metavariables.
- The CLI test checks a rewrite rule enabled by the owning `.agda-lib` file.
  Agda 2.8.0 also accepts the equality computed by the rule and reports
  `NeedOptionRewriting` when run with `--no-libraries`.

- [`rewriting.agda`](../../agda-oxide/semantics/elab/declarations/rewriting.agda)
  ([decision 0552](0552_rewrite_rule_soundness.md)) proves that legal
  first-order rules preserve types and that linear matching is sound. It is a
  specification proof of the model, not a refinement proof of
  `rewriting.ml` or the matcher in `eval.ml`.

## Open questions

- Rules added after a value was built do not rewrite it, so a postulate's
  application computed before its rule stays stuck. This can only reject.
- Agda's order between rules of one head from different imported modules
  follows its signature union; agx uses the order in which the module saw
  them.
- Confluence checking, constructor heads and projection patterns remain
  refused.
