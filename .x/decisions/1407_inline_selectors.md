# Recognize auto-inlined selectors in copattern definitions

In agda-unimath, the second field of `eq-descent-data-circle-function-type`
uses the first field through `map-equiv-descent-data-circle`. It composes
several projections through earlier functions. Termination checking treated
the use of the record as a call to all fields, including the field being
defined. Agda 2.8.0 accepts it with the project's `--auto-inline` option.

Agda's [Inlining.shouldInline'](https://github.com/agda/agda/blob/v2.8.0/src/full/Agda/TypeChecking/Inlining.hs)
counts free variables of the compiled body. A field access on a variable
uses its receiver once. In our representation, a field application still
has record parameters and inferred arguments that mention the entire
context. The usual linearity check conservatively stops on a metavariable.

Keep that check first. On a miss under `--auto-inline`, follow at most 64
binder, body and application nodes to recognize one specific shape.
A direct projection selects its record argument. An earlier inline
selector can expose another such projection. The receiver must be the
last binder, a chain of selectors of that binder, or the single missing
argument. At least one binder must be unused. Read only earlier definition
identifiers, charge each visit and fall back on any unrecognized body.
Leave the original clause intact, so inlining still checks calls in
discarded arguments. No call matrix, recursive edge criterion or resource
limit changes.

The [replay and controls](../bench/history/2026_12_15_inline_selectors/README.md)
include a recursive selector cycle, a monomorphic helper with no dropped
parameter and both ways of disabling inlining. The selector-heavy
allocation increase is a cost of this compatibility change. The small
nested copattern reduction test described there remains open.
