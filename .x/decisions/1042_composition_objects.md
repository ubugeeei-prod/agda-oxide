# Recover composition objects and index repeated dependency checks

Extend the [declared carrier rule](1037_dependent_carriers.md) in ordinary
elaboration. All four evaluators see the same evidence and have the same
obligations. The [measurements](../bench/history/2026_12_13_composition_objects/README.md)
separate repetitions, the size of a constructed term, live heap, and the
next declaration retry. No runtime profile, source position or CPU feature
decides these rules.

## Resolve the objects before creating holes

In a checked application of equivFun, the first carrier may have the
syntax `R x z`. A composition consuming `R x y` and `R y z` and returning
`R x z` can use the checked terms for x and z. Require these exact
positions and the same global relation in all three applications. Accept
zero, one or two leading parameters per object. Check that the hidden
telescope, ordinary visible arguments and all de Bruijn indices follow
this pattern. Respect explicit hidden arguments, local shadowing,
quantities, tactics and the original exclusions on the carrier rule.

For y, check the first projected proof. Its principal pair must be an
actual builtin Sigma whose second field has the given relation as its
declared head. The final argument must refer to the very same captured
value just checked in the equivalence producer. Reject index zero, which
would name the pair's first component. Reuse the producer argument's
syntax and its domain. Reuse the first object's levels only if the
corresponding parameters in the projection agree by read-only conversion
under a fresh binder. No variable from this comparison escapes.

A section can take the two carrier types interleaved with their levels.
Check the inverse function shape and compare its domain with the actual
builtin equivalence at fresh rigid variables. The section's name has no
role. Move the arguments in the required order and check each domain
before instantiating the next binder. Each local telescope is matched to
the context in a single forward traversal. A refined or reordered
environment still uses ordinary checking.

The recovered terms are candidate arguments of an ordinary application.
This reasoning does not require injectivity of R. Check the projected
proof, the second proof, the result and the original Kan conditions.
On missing evidence let implicit insertion run and retain a checked
operand for its usual domain check. No meta solution is manufactured.
Explicit holes still carry their original obligations. This follows the
distinction between head observation and typed assignment in Dependent
JIT Language Specification v0.1 §§4.4, 6.2 and 6.4.

## Avoid rescanning prefixes and suffixes

For a rigid application, test the head once and inspect its arguments
without traversing each intervening prefix again. A projection ends the
spine. For at least eight written arguments and eight consecutive Pi
binders, index each slot as absent, mentioned only under metas, or rigid.
Visit domains and the terms on Pi binders at their original levels.
A nested domain cannot mark a future slot. Match each body by identity
while advancing a cursor. Hidden arguments can skip entries. Discard the
index after this application. Keep the live solution query for a family
that can become constant after checking its operand.

Bound the scratch index to 32,768 slots and the auxiliary traversal to
262,144 nodes. Falling back on the ordinary occurrence queries preserves
the result on larger input. In a face environment with at least eight
assignments and at most 65,536 variables, a byte per level replaces one
association-list search per variable. Keep the first assignment and
ignore out-of-scope keys as before.

## Restrict a selected face without expanding its body

A saturated partial union whose left extent is a negated variable can
select the opposite branch when the map fixes that variable. Check the
primitive and its endpoint names. Keep left priority on overlaps.
Do not apply this rule during rewriting or operand capture.

Inside an expensive conversion, a single assigned variable may occur
only as direct slots of a lambda environment. Substitute those slots
and reuse every independent value. Check the entire captured graph,
including nested closures, projections, level atoms, blockers and
meta arguments. Open variables in a contextual meta occur in the
arguments supplied to its closed solution. No syntax under a binder
needs to be opened. Still apply both restricted operands to the proof
and compare them under every map.

Allow at most 48 direct captures, 256 nested values within the remaining
depth, and 32,768 charged visits. After 64 visits a local table of 512
buckets with eight entries each remembers completed independent values
by identity. It cannot outlive this one substitution. Any indirect use
or local limit requires ordinary readback. Exhaustion of the actual
checker budget remains a resource error. Delay this additional inspection
until 8,192 steps beyond the existing capture threshold.

## Remaining work

The Woset example still exhausts the full budget retrying the outer
conversion. A temporary cache of completed comparisons at the entry
solution state did not remove that retry. Investigate how many distinct
substitutions reach the transport and Glue operands. Keep separate
evidence for a successful read, a solving comparison and a wake condition
as required by §§9.4–9.5 and [the comparison experiment](1006_woset_conversion.md).
The telescope and face indexes address specific quadratic scans.
Distribution of compound interval formulae and subset tests between
their clauses can still repeat work.
