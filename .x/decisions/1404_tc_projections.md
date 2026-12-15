# Run reflection solvers that exclude proper projections

Cubical's category and functor solvers exclude record fields while
reducing a goal. [Decision 1273](1273_tc_reduction.md) supported the
empty exclusion list. Extend the interpreter in three places.

- Accept original, relevant proper projections with no rewrite rules.
  Verify each name against its record's projection table, charging a step
  per list cell. In Agda 2.8.0, suppressing [definition unfolding](https://github.com/agda/agda/blob/v2.8.0/src/full/Agda/TypeChecking/Reduce/Fast.hs#L124-L147)
  still permits [record beta](https://github.com/agda/agda/blob/v2.8.0/src/full/Agda/TypeChecking/Reduce/Fast.hs#L924-L937).
  The checked fields already use projection eliminations. Keep the
  exclusion setting local to the action. Deduplicate a repeated name
  and refuse to enumerate multiple distinct names because their Agda
  set order is unavailable. Ordinary definitions, imported aliases
  represented by copied names and whitelists remain unsupported.
- For weak head reduction of a fully applied builtin `PathP`, expose the
  head and the argument binders from its checked telescope. Keep each
  argument as a typed, withheld reflection. An explicit normalisation
  can reveal an endpoint. The tactic cannot inspect its unreduced syntax
  through this operation.
- Implement [noConstraints](https://github.com/agda/agda/blob/v2.8.0/src/full/Agda/TypeChecking/Constraints.hs#L150-L166)
  for unification, bind, return and error handling. Save the enclosing
  equation queue, run the action against a separate queue, settle the
  new obligations and retry its equations. Require every fresh meta
  solved and all tracked obligation queues back at their prior tails.
  Restore the outer queue even on failure. Leave unsupported constraints
  outside the failures a tactic may catch.

The [colocated proof](../../agda-oxide/semantics/elab/reflection/metaprograms.agda)
checks one reflected observation of the excluded field and its numeral.
The [tests](../../agda-oxide/semantics/elab/reflection/metaprograms_test.ml) exercise
scope restoration, wrong names, mismatched endpoints and a blocked
obligation based on Agda's
[NoConstraints example](https://github.com/agda/agda/blob/v2.8.0/test/Succeed/NoConstraints.agda).
[Results and costs](../bench/history/2026_12_15_tc_projections/README.md)
include checks of both original example modules.
