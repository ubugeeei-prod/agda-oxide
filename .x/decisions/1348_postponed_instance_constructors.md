# Postpone overloaded constructors whose candidates take instances

The library lane found that Ag2O rejected `cong (λ v → c v) refl` with
"ambiguous constructor: the expected type is not yet known"
([decision 1332](1332_typed_declarative_ui.md)). Here `c` belongs to two
datatypes and one of the two takes an instance argument. Agda 2.8.0
postpones the constructor until the goal `c x ≡ c x` gives the lambda its
type, then chooses the candidate.

Ag2O postpones an overloaded constructor in the same way
([decision 0211](0211_deferred_constructor_resolution.md)), except when a
candidate takes an instance argument. Decision 0211 excluded those because
instance search would need the declaration's original scope, which the
postponed obligation did not keep.

## Decision

A postponed constructor with written operands already restores the scope,
fixities and notations of its use when it is resolved. It now also keeps
and restores the instances in scope. When a candidate takes an instance
argument, the bare constructor is kept in that written form with no
operands, so instance search runs in the scope where the constructor was
written. The other conditions of decision 0211 are unchanged. An
outstanding choice is still reported as ambiguous when the declaration
finishes.

## Evidence

[`heads_test`](../../agda-oxide/semantics/elab/expressions/heads_test.ml) accepts the
example for both datatypes, the one with the instance argument included,
and rejects `λ v → c (c v)` for each, as pinned Agda 2.8.0 does. The elab
and check suites and the owned fixtures pass. On the 150-file Cubical
sample and the 15 passing files that use `--lossy-unification`, the
output is identical.
