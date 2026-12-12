# Separate the cost of a solution from the cost of reading it again

Follow the [assignment plan](0998_woset_assignment.md) through the
[staged experiment](../bench/history/2026_12_13_woset_solution/README.md).
The first large allocation belongs mainly to previously constructed
fields retained while processing another field. Discarding syntax
eliminates that retention but still opens the same closures. Do not
add a mandatory second walk. Sharing repeated values at the same
depth reduces the retained heap at equal fuel. It does not finish
the assignment at the tested cuts.

The expensive lambda bodies also have compact syntax. A diagnostic
build closed them over required captures and followed dependencies
of the resulting terms. Both implicit types could then be represented.
Applying the generated syntax immediately rebuilt a large result.
Reusing the original value on an identity application moved the
request to a projected equation. The independent
[pruning rule](1002_projected_pruning.md) is the only production change.
Extending the diagnostic to subsequent assignments exposed a conversion
on line 697 with 16 pending equations at 100M steps. Neither section
nor retraction completed.

## Conditions for a general implementation

The Dependent JIT Language Specification v0.1 §§4.3–4.4, 6.4, 9.4,
14.7 and 22.2 motivate separating a requested observation from the
checking and validity of the evidence behind it. The experiment has
no general certificate for frozen or hidden definitions, the effects
of later solutions or independence of extra binders. Its occurrence
scan is a diagnostic. A completed scan of the observed graph cannot
license arbitrary substitutions. Never publish the experimental
shortcut as a checked solution.

For a future compact solution, establish which term and environment
are already checked. Prove or check scope, capture order, occurrence
under delayed substitution and stability of the dependency set.
Protect the lifetime across retries and rollback. Preserve the
difference between mismatch, retry, unsupported syntax and exhaustion.
An unavailable certificate must take the ordinary path. Compare the
cost of this check, installation and the first nonidentity application
together.

## Next measurement

Trace the first costly same_spine at the argument of ↓Decreasing
on line 697. Separate the read-only comparison from the solving
pass that can recover erased evidence. Count repeated completed
comparisons by operand identities, depth and solution state, and
freshly opened closures by body and live captures. Record nested
inclusive and exclusive work and the first differing argument.
Retain the original equation when a read-only comparison cannot
decide it. A hit under a different type or a stale solution state is
insufficient. Check both directions of the isomorphism and the
complete file before drawing an end-to-end performance conclusion.
