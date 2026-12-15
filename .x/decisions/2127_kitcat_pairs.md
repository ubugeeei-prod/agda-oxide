# Check acyclic application displays and named record inlining

## Display dependencies

Accept a display of a datatype or a defined function that replaces a
wildcard and a variable with a local function applied to the same
variable. Resolve ordinary names and require distinct identities. A
function may only display through an earlier function. This excludes
cycles through the supported application forms without retaining a
graph. A display of a unary alias through prefix notation also requires
a unique prefix interpretation and a direct body forwarding to the
same definition.

Keep the conservative refusal for forms outside these restrictions.
For example, the checker need not print an upstream warning at its
exact position when the source is refused as undecided.

## Constructor marks

Resolve an unambiguous, named eta record constructor under INLINE.
Keep its mark to inspect nested fields when a non-eta record constructor
is also marked. Maintain the number of non-eta marks along with their
identities across session forks. Repeated marking and clearing must be
idempotent. Skip the extra clause traversal entirely at count zero.

Even with non-eta marks present, solved type parameters whose solutions
are datatype heads, products or sorts cannot yield an inlined constructor.
The checker used to refuse a box inferred from its Boolean field because
the hidden type argument remained a solved meta in the clause.

## Evidence and remaining work

The [controls and measurements](../bench/history/2026_12_16_kitcat_pairs/README.md)
cover ordinary and prefix displays, solved parameters, repeated
marking and nested constructor results. Future work could retain a
bounded graph of display dependencies to admit more forward references.
