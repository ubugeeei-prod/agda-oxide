# Rewriting differential

A wrong acceptance under `--rewriting` can prove anything a rule's proof
can, so this record compares generated rules and uses with pinned Agda
2.8.0, as decisions 0573 and 0598 do for termination and pattern lambdas.
It also records which refused options and pragmas stay refused, and why.

## What is tested

The "rewriting differential" case in
[`rewriting_test.ml`](../../agda-oxide/semantics/elab/declarations/rewriting_test.ml)
generates 2,000 modules from seed 1. Each declares postulates `f`, `h`,
and `c`, functions `g` and `k` that split their first argument, and uses
the builtin `_+_`. Each module then adds one to three postulated rules and
checks one equation by `refl`:

- a rule's head is a postulate, a defined function, `_+_`, `suc`, or (rarely)
  a variable;
- its arguments are variables, often repeated, `zero`, literals,
  successors, and applications of the symbols;
- its telescope sometimes has a variable that neither side uses or that only
  the right-hand side uses;
- one time in eight a rule sits in a module with a parameter `p`, which the
  left-hand side may or may not bind;
- one time in three all the rules share one `REWRITE` pragma;
- the equation's right-hand side is the left-hand side reduced by a
  reference reducer in the test, its successor, or a random term.

The test pins Agda's verdict for every case: rejected, looping past ten
seconds, or accepted with its set of rule warnings
(`RewriteLHSNotDefinitionOrConstructor`, `RewriteLHSReduces`,
`RewriteVariablesNotBoundByLHS`). It also pins the MD5 digest of the
sources and the cases where agx differs. `AGX_REWRITING_DUMP`,
`AGX_REWRITING_SEED`, and `AGX_REWRITING_COUNT` write the cases as files
for the oracle.

## Findings

Two classes of wrong acceptance, both fixed:

- **A left-hand side that reduces to its own head.** Agda's
  `checkNoLhsReduction` also compares the reduct's arguments with the
  written ones by conversion. For `g zero (g x zero) ≡ x`, where
  `g zero y = y`, the reduct is `g x zero`. Agda warns `RewriteLHSReduces`
  and leaves the rule out. agx compared only the heads, installed
  `g x zero ↦ x`, and accepted `g a zero ≡ a` by `refl`.
- **Rules of one pragma.** `addRewriteRules` checks every rule of a
  pragma before adding any. agx added each rule as soon as it was checked,
  so in `{-# REWRITE f-1 f-0 #-}` the rule `f n ↦ 1` rewrote the
  left-hand side `f zero` of `f-0`. agx then warned and dropped `f-0`, and
  accepted `f zero ≡ 1`, which Agda rejects. Agda keeps both rules and
  tries `f-0` first.

Seed 1 now agrees on 1,886 of 2,000 cases: Agda accepts 976 and rejects
910 with `UnequalTerms`. Seeds 2 and 3, run as files through the oracle
binary, agree on 1,889 and 1,897. No seed shows a wrong acceptance.

The remaining differences are rejections:

- agx refuses a rule whose head is a constructor (90, 84, and 89 cases for
  seeds 1 to 3);
- a rule whose right-hand side applies its own head, such as `c ↦ h c`,
  makes agx exhaust its depth bound. Agda's lazy reduction never forces
  that term, but agx evaluates arguments eagerly. Agda accepts 2, 2, and 3
  of these cases; on 22, 26, and 13 more, Agda itself runs past ten
  seconds. Before this record such
  a rule overflowed the native stack. Evaluating a rule's right-hand side
  now counts towards the depth bound, so it ends as a resource error.

## Non-linear left-hand sides

agx refused them before; the generator makes them common. Agda's
`nonLinMatch` binds a variable at its first occurrence and compares each
later one by typed conversion (`tellSub`, `equal`). The evaluator has no
types and cannot call conversion. So the pattern `Rewrite_repeat` carries
whether the variable's type is a datatype without eta, and the comparison
returns one of four answers:

- identical values, equal literals, and the same constructor or neutral
  head with equal arguments are convertible;
- distinct constructors and distinct literals are not. At a datatype
  without eta, distinct variables and postulates without rules are not
  either, nor are applications of one such head to arguments that differ;
- a metavariable makes the rule wait, as other patterns do;
- anything else is undecided. A record value with eta is compared with the
  other side's projections first. An undecided comparison leaves the
  application stuck and tries no further rule.

An undecided comparison can reject where Agda accepts: `pf p q` for record
variables `p` and `q`, `af a b` for postulates of a postulated type,
`f (j n) (j m)` for distinct variables below a postulate, or `j 2` against
`j 3` at a type that is a variable. Agda tells these apart by type and
rewrites by the next rule. A mismatch is reported only where it is
certain, so agx never applies a rule that Agda would not apply.

## Options and pragmas the corpus refuses

A corpus collection from shortly before this change shows these refusals as
a module's first unsupported construct, outside Agda's own test suite:

| Construct | Modules | Decision |
| --- | ---: | --- |
| `--lossy-unification` | 173 cubical, 2 categories | refused |
| `NON_TERMINATING` | 21 standard library | refused, pending the owner |
| `--allow-unsolved-metas` | 1 agda2hs | refused |
| `--rewriting` | 1 standard library | implemented (0567) |

The cubical `ISONE` builtin, which the cubical lane has since bound, was
the first refusal in 911 cubical modules.

- `--lossy-unification` makes Agda compare `f us` with `f vs` by their
  arguments before unfolding `f` (`compareTerm'`, `optFirstOrder`), and
  promote a metavariable in a flexible position (`Occurs`). agx unifies
  evaluated values. A defined function's application has already reduced
  when it reaches conversion, so the unreduced `f vs` that Agda compares
  is gone. Shortcutting only where both sides stay stuck would solve
  metavariables differently from Agda, and could accept a module that Agda
  rejects. A faithful version needs glued values, so the option stays
  refused.
- `--allow-unsolved-metas` would accept modules with unsolved goals, which
  `AGENTS.md` rules out.
- `--confluence-check` and `--local-confluence-check` stay refused. Their
  warnings are errors, so they decide acceptance. Agda unifies the two
  left-hand sides with metavariables (`checkConfluenceTop`,
  `checkConfluenceSub`), treats each function's clauses as rules
  (`getClausesAsRewriteRules`), and, for the global check, enumerates
  parallel reductions to test the triangle property. agx has neither
  clauses as rules nor meta-based unification of patterns. A partial check
  would accept non-confluent rules that Agda rejects.

## Cost without rules

The new code runs only when a rule exists. Cachegrind instruction counts of
release builds on a 32-vCPU Blacksmith testbox, two runs each with
identical output and no `--rewriting` in use, compare `4565142d` with
these changes:

| Workload | Before | After |
| --- | ---: | ---: |
| `Data/Nat/Properties` | 2,605,690,516 | 2,605,710,583 (+0.0008%) |
| `Data/Nat/Properties`, `Function/Bundles`, `Algebra/Bundles` | 3,623,057,942 | 3,623,079,241 (+0.0006%) |

The corpus pair on the same base keeps every outcome of the standard
library, cubical, agda2hs, and Agda's primitives. Three categories modules
timed out under the 30-way load in the new run; alone, each gives the same
outcome in the same time with both builds.

## Scope

This is executable conformance evidence on generated first-order rules over
`ℕ`. It does not cover rules on dependent types, records, higher-order
patterns, or imported rules. It is neither a specification proof nor a
refinement proof; decision 0552's model is unchanged.
