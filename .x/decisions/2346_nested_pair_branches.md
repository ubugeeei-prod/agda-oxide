# Check nested copatterns in the branch that supplies the pair

The two clauses of the first projection of isContr-↓∙ in Cubical's
ZCohomology.Properties interleave with the second projection. Grouping
all clauses by field hides the first projection while checking the
second. In the successor case that leaves the centre of contraction
opaque at the left endpoint, even though this branch has supplied it.

Extend the existing branch-first check to eta pairs with nested
projections after field arguments. Each run starts with a distinct,
unambiguous constructor of a non-eta type
and gives both fields in declaration order. Require identical written
arguments within a run. Preserve arguments between projections and
check for shadowed field names before lowering. The normal branch
checker still verifies both endpoints and coverage. This leaves the
visibility rule for overlapping and unordered fields intact.

Grouping every nested projection this way changed termination of a
recursive sibling and broke Univalence. Delaying only the endpoint
check left the zero case unsolved. The [reduced cases and controls](../bench/history/2026_12_17_nested_pair_branches/README.md)
cover the narrower rule. A later first projection appearing after its
entire dependent second projection remains outside this case.
