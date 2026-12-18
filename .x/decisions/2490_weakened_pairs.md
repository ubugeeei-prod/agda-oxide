# Reuse one comparison outside an unused binder

## Why this comparison

[Decision 2487](2487_transport_windows.md) left 363 unprojected transport
base inspections with at least 100,000 exclusive steps in Cubical Woset.
Two fields often compare the same function against readbacks of a
dependent pair. The first comparison occurs under an additional point.
Comparing the two captured graphs directly misses this relationship.
Opening both closures separately constructs the pair and rechecks all
its fields. The [measurements](../bench/history/2026_12_18_weakened_pairs/README.md)
separate the cost of opening the closures from subsequent conversion.

This is a sufficient condition for shared conversion. The owner's
*Dependent JIT Language Specification v0.1*, sections 9.4, 14.7 and
22.4, distinguishes a previous observation from an executable plan.
There is no generated code or change to EvalJIT or RuntimeJIT.

## Admit one result

[Unify_spines](../../agda-oxide/semantics/core/unify/unify_spines.ml)
recognizes a lambda returning a two-field constructor opposite a call
whose final argument is a lambda. Either side may hold the pair. No
global name or source position selects the optimization. Try it only
in a read-only inspection in unique inference with no replay request.
Keep the usual opening guards and exclude endpoints and flexible
scrutinees. Solving, plain reads and other shapes open both lambdas.

[Unify_weakening](../../agda-oxide/semantics/core/unify/unify_weakening.ml)
keeps one completed comparison per inspection. Require 65,536 steps
after lookup, no change to the meta frontier, pending list or retraction
epoch and no observation of absolute argument depth. The inspection
must still permit reuse. A failure or exhaustion publishes nothing.
The pair's environment must start with the newest bare rigid variable.
Allow up to 64 cells in each of its tail and the partner's environment.

The next candidate must be exactly one level shallower. Require the
same orientation and binder objects, the same tail by identity, and
identical code and environment on the partner. Recheck the original
source, inversion depth, solve count, epoch, meta frontier, pending list
and argument-read counter. Require the previous relative stack bound
and 256 additional frames of room. Propagate the translated bound on
success. Consume the entry before the first nontrivial probe. A failed
probe can only lead to a new entry by paying for ordinary conversion.

## Check weakening before opening

The lambda binds slot zero. Under `d` binders a local index stays
unchanged and a free index in the smaller body increases by one in
the larger body. No position can refer to the removed point. Check
the index against the smaller environment too. The syntax probe
compares projection identifiers and fields, the Pi binder properties,
its domain and both open levels outside the binder, and the codomain
inside it. A lambda carries its original binder through
[quotation](../../agda-oxide/semantics/core/eval/eval_quotation.ml).
Require that same binder. Decline tactics and unsupported syntax.

A shared node can be local at one occurrence and free at another.
Check both node identities and binder depth on every syntax table hit.
There is no identity shortcut on an unchecked pair. Keep four entries
per bucket in 256 buckets. Stop after 128 recursive levels, grouping
up to four consecutive applications. The capture walk checks both
environments against the smaller context, including spines and
available meta solutions. It peeks at cells and declines pending
values and retained calls. Its 256 slots hold only completed visits
at this level. Both scratch tables die with the probe.

One eighth of the saved cost, clamped to 16,384 through 32,768 steps,
funds the two walks. Reserve 8,192 steps for captures and let them use
any spare syntax budget. A hit costs one further step. A local cutoff
takes the ordinary path. Global exhaustion propagates. The polynomial
control needs more than 19,000 syntax steps. Giving every probe 65,536
syntax steps recovered additional Woset comparisons at a net step loss
against the small fixed allowance.

## Evidence and open question

The [Agda model](../../agda-oxide/semantics/core/unify/unify_weakening.agda)
proves that extending a symbolic environment and shifting a body
commute with opening the lambda. It assumes a successful weakening
check and a fixed observation independent of the point. It does not
prove implementation refinement. [Native tests](../../agda-oxide/semantics/core/unify/unify_weakening_test.ml)
exercise both orders, binder depth, changes to inputs and state,
scope, probe consumption, failure and exhaustion.

Can the remaining large comparisons share more of their syntax walk
without raising the budget? Measure repeated visits at different
binder depths and collisions on long common application prefixes.
