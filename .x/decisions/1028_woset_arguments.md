# Keep the checked domain and share its arguments during comparison

Investigate the origin of the type before extending the
[compact solution experiment](1004_woset_solution_demand.md). Keep
production evaluation and assignment unchanged. The
[argument measurements](../bench/history/2026_12_13_woset_arguments/README.md)
suggest two different lifetimes for the same dependent type.

At Simulation.agda:694 the checker must establish
`WosetPath M N : WosetEquiv M N ≃ (M ≡ N)` for the argument of
`equivFun`. Here M is B ↓ q and N is B ↓ p. The elaborator has the
application and the declared type
when [checking the argument](../../agda-oxide/semantics/elab/expressions/head_elimination.ml#L278).
By [assignment](../../agda-oxide/semantics/core/unify/unify_metavariables.ml#L95) the
domain is already a semantic Σ headed by VDef. The existing
[constructor readback](1025_constructor_solutions.md) handles VCon.
The general renamer opens lambda and Pi bodies even for a full inverse.

## What to keep for each use

* For the next head or projection, force the application only far
  enough to answer that request. Keep the rest as a term and its
  substitution. Preserve a neutral or blocked result if it cannot
  reduce. A blocked query still needs the original equation.
* For comparison, share the argument values of the same application
  within the attempt. If both sides are delayed, instantiate both over
  one set of inputs when their origin and substitution justify it.
  Comparing two fresh instantiations is cheap in the control, but
  says nothing about their relation to an independently supplied value.
* For later use, keep a scoped substitution into the ambient context.
  Store indices or references to the necessary argument terms. Avoid
  retaining the entire context through a captured environment. If
  composing substitutions would exceed the bound, use ordinary
  construction. Only materialize the full syntax for a consumer that
  needs it or when a more limited check proves inconclusive.

## First experiment

1. Track the origin of one domain from a checked signature through
   argument substitution and the actual reduction that selected it.
   Begin with plain application and a full, ordered variable spine.
   Keep references to the small domain subterm and the four actual
   arguments (two levels, M and N) with their binding context.
   A defined type family may ignore its arguments. Matching head
   names alone cannot justify inversion.
   If the origin cannot be followed, use ordinary renaming.
2. Within this operand check, borrow the evaluated arguments already
   present at the application site. Use them in a fresh instantiation
   of the domain and run the ordinary comparison. Establish the same
   substitution, environment, visible definitions and solution state.
   Discard this temporary view on exit, failure, solve or rollback.
   The diagnostic recovers arguments from a particular closure for
   measurement. A general implementation should carry them from the
   producer. Never infer a substitution from an arbitrary closure.
3. For a solution that escapes the comparison, first test a small
   ordinary lambda term over the original application syntax. Share
   repeated arguments and bound both new nodes and reachable storage.
   A later use with different arguments must apply its own substitution.
   Retain the current semantic value only while an identity use is
   valid. Record hits, misses and retained bytes. A pointer to M can
   reach most of the original graph even though its slot is small.
4. Measure complete obligations. Check the first identity use, a
   changed substitution, pending-meta and erasure queries, and the
   later comparison in [Iso.sec](1006_woset_conversion.md). Derive a
   conservative absence result directly from the checked input only
   where all dependencies are accounted for. Unknown means use the
   existing operation. Compare Iso.ret and the complete file as well.

## What must be established

The Dependent JIT Language Specification v0.1 §§4.3–4.4, 6.2, 6.4,
9.4–9.5 and 14.7 motivate keeping this work in ordinary evaluation.
Full variable coverage establishes one substitution shape. Before
publishing a compact solution, establish scope, occurrence through
substitutions and reachable definitions, the expected type and
universe, and the current validity of the evidence. Include terms on
binders, hidden or frozen names, tactics and open transport levels.
Keep the original read and solve distinction and the order of dependent
fields. The elaborator records [typed obligations](../../agda-oxide/semantics/elab/constraints/metas_checks.ml#L18)
separately. A proposal with outstanding typing obligations must remain
private. Retry triggers, typing evidence and reuse checks serve different
purposes. Never turn a limit, cancellation or an unknown dependency into
success.

An unresolved case occurs in this input. The local q uses the fun and
inv projections of an Iso while sec and ret are being defined. A
whole-definition scan can encounter unfinished clauses. What evidence
justifies following only the selected clauses for an occurrence check?
Until that question is settled, fall back on uncertain dependencies.
Do not enable the diagnostic as a solver.
