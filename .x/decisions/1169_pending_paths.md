# Keep the substitutions of pending Cubical comparisons small

The [previous inspection](../bench/history/2026_12_13_lambda_inspection/README.md)
found nine path equations retaining gigabytes together. The shared blocker
tells us when retry can help. Each equation still needs its own two operands,
context, source location and inversion state.

## Keep checked operations until their results matter

* For an interior point of a path built with homogeneous composition,
  keep the ordinary path application and its eliminations. Endpoint
  selection still runs first. Conversion can apply the original path
  to the point and replay the remaining eliminations in source order.
* Suspend a direct projection of a checked transported function field.
  The value stores the existing transport spine with the projection and
  later applications. Readback of the function uses the transport
  syntax. Readback of its projected result must expose the selected
  field, as [decision 1158](1158_project_transport_results.md) found.
  The whole spine is a conservative bound on free variables.
  On demand, run the existing field rule with deferral disabled for
  that projection. The ordinary
  rule still handles dependent fields, call inference, operand capture
  and rewriting.
* Try read-only congruence for two such suspended values before forcing
  either. Failure falls through to conversion. An equality between
  results gives no permission to assign the transport arguments by
  inversion.

A projection of the returned record may itself be expensive. In the
ordinary evaluator, look through at most eight direct transports of
the last argument. If a constructor is visible, project now so the
reduced field can be shared. This mattered for FinSet.Base. Otherwise
retain the elimination in the same spine. In particular, keep successive
projections together. Forcing or quoting the projected result replays
the spine even when further applications follow. No constructor rule
is applied to a transported value merely because its base was a
constructor. The bounded lookahead only changes evaluation order.

## Restrict a shared wall once per endpoint

In a face comparison, substituting by quoting and evaluating a lambda
can open the same dependent body through many incoming edges. For one
interval assignment, carry the substitution through the checked closure
environments, domains and neutral spines. Preserve the binder and body,
the original levels, and physically unchanged subtrees. Replay changed
interval operations, partial unions, path applications and transports
through the evaluator. This also preserves priority on overlapping faces
and leaves an unmapped interval variable neutral. There is no rule
reducing a free `i ∨ ~ i` to an endpoint.

The traversal uses the existing limits of 48 initial lambda captures,
256 levels of recursion (also bounded by available depth), and 32,768
steps before falling back. List tails consume depth too. After 64 steps
the local memo has 512 buckets of at most eight physical input/output
pairs. It expires at the end of this restriction. Collisions can cause
extra work. Unsupported heads, changing level expressions, multiple
assignments and exhausted local bounds go through ordinary readback.
Evaluator resource errors propagate. Standalone substitution keeps its
direct-slot rule. The [experiments](../bench/history/2026_12_14_pending_paths/README.md)
show why changing the representation there too can be expensive.

## Leave sleeping equations in order

Only skip a new trial for a blocked path opposite a neutral application
of the same primitive, outside rewriting and operand capture. Check the
actual solution cell on every pass. In the supported cases either the
spine has a suffix beyond the six arguments, or the path meta cannot be
applied to just bare variables. The latter check examines at most eight
eliminations for a permanent witness. A flexible argument by itself
does not qualify. A rollback restores eligibility for the same guard.
The queue scan remains linear and charged. Waking an equation permits
the original comparison, with all of its assignment and endpoint checks.

This follows the separation of retry conditions, evidence and reuse in
*Dependent JIT Language Specification v0.1*, sections 6.2–6.4 and 9.3–9.5.
All inputs here are available to the ordinary evaluator. Section 14.7's
native evaluation and trust choices are unchanged. No completed result
is cached across attempts.

## Open questions

How much of the later level-11 comparison is the same conversion under
different environments? Can a smaller checked substitution preserve
sharing when quoted values escape into later comparisons? A global
watch list would need to account for trial rollback, ordering, multiple
blockers and newly postponed work. The current guard needs no such state.
