# 2819. Infer a membership predicate before a transport tactic

In `subst (_∈ I) (solve! R') ...`, delaying the predicate until
the domain is known leaves a path endpoint unavailable to reflection.
A leading section checked as a predicate can instead determine that
domain. Inspect the codomain at a fresh rigid level only when the
original section check would postpone it. If it is a sort, check the
section now. Preserve the delay for an unknown expected function type.

The test tactic inspects the right endpoint and supplies an explicit
proof. Agda 2.8.0 and the checker both reject a different endpoint.
No reflection operation gains access to a withheld value. See the
[control](../bench/history/2026_12_20_ideal_membership/README.md).
