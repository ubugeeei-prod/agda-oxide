# 1068. Bound inversion inside argument problems

The [inversion limit](0587_inversion_depth_limit.md) protects against
recursive inversion. Agda 2.8.0 also measures the number of active
problems. See [useInjectivity](https://github.com/agda/agda/blob/v2.8.0/src/full/Agda/TypeChecking/Injectivity.hs#L333-L345)
and the new problem opened by compareElims in Conversion.hs.

Track nesting of compared application arguments below the enclosing
constraint. Check that depth independently of nested inversion.
Restore both counters on retry, return and failure. A sibling argument
starts at its parent's depth. For a partially applied family, open
the missing relevant binders up to the minimum clause arity before
trying inversion. Charge work per binder.

Counting eta expansion as a recursive inversion instead made a
successor-indexed pair fail at depth two. The new test checks that
case, together with the limits for a fully applied family and one
missing two arguments. In 32 local comparisons with Agda 2.8.0,
three extra acceptances at depth one disappeared. Two rejections
remain for an erased or irrelevant binder. Keep the relevance guard.
Other sources of active problems in Agda remain to be compared.

## Shared delimiters

In agda-unimath, a tighter one-part infix inside the operand of
a prefix can consume the first part of a reasoning step and leave
the proof delimiter unparsed. Backtrack only if the next part
cannot begin another operator, is not an awaited delimiter and
belongs to a looser or equal candidate with the same first part.
Charge each candidate to the parser budget. Ordinary infixes with
one candidate bypass the search.

Agda 2.8.0 and agx both accepted the unmodified
elementary-number-theory.addition-natural-numbers module and four
reduced cases including a chain of 90 steps. Both rejected a step
with no proof and a proof of a wrong result. See the
[timing comparison](../bench/history/2026_12_13_truncated_types/README.md#argument-problems-and-shared-delimiters).
