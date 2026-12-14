# 1259. Stop polarity analysis once every eligible argument is used

## Evidence

The default step budget stopped `Definition.LogicalRelation.Fundamental`
in the pinned logrel-mltt package. A diagnostic build sampled the call
stack when a step started with remaining fuel divisible by 131,071.
Of 759 samples, 664 had `Unify.alias_arguments.collect` immediately
above the step counter. Polarity analysis kept walking branches after
earlier clauses had already used every eligible argument.

## Decision

Keep the existing rule inspired by Agda's
`Agda.TypeChecking.Polarity.computePolarity`. The reachable clause
of smallest arity bounds the argument prefix that can be nonvariant.
Every new reachable clause intersects that prefix with its own.
Argument uses accumulate by union. A bit outside the prefix or marked
used therefore stays ineligible through the rest of the walk.

After a body, report completion when no unused bit remains in the
current prefix, capped at the existing mask width. A copattern uses
every argument. Missing and unreachable branches provide no completion
evidence. Short-circuit sibling traversal for both constructor and
literal splits, including the literal fallback. Retain the existing
type-dependency pass when an unused bit survives.

The change skips work with a determined result. It keeps all limits
and charges on visited bodies and aliases. Exhaustion before saturation
still propagates. No additional cache or persistent state is required.

## Checks and limits

The adjacent Agda proof establishes the absorbing state for one bit
of the prefix and use masks. This is a specification proof. The native
regression checks both split forms with one and two steps and covers
a missing use, a late use and an unreachable alternative. See
[paired checks and mutations](../bench/history/2026_12_14_polarity_saturation/README.md).

Some downstream roots now reach a different type error in
`Definition.Conversion.Symmetry`. A check of
`Definition.Conversion.FullReduction` was stopped after high memory
use. Neither outcome counts as acceptance.
