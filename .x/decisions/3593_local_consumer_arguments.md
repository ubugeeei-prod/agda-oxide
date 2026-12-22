# Inspect inferred arguments of local consumers

In TypeTopology's Circle induction proof, termination analysis
instantiated the entire body of a clause before identifying its
group references. A local variable consumed two inferred applications
and two more arguments. The inferred solutions duplicated large proofs.

Use the existing bounded clause scan on this shape in ordinary unique
inference without retained calls. The head variable cannot name a
member of the group. Still inspect all arguments, including solved
applications, falling back to the full walk for uncertain references.
Keep the completed prefix, capture and rewriting restrictions.

The depth-17 Grove case exhausts 5,000 steps on both revisions.
At 5,700 steps all four release modes exhausted their budgets before
the change and checked seven definitions afterwards. Reject recursion
in the last argument even after inspecting the two inferred indices.

The pinned Circle module still exhausts the default budget. Can
branch refinement avoid reconstructing the full equality proof?

See the [control measurements](../bench/history/2026_12_22_local_consumer_arguments/README.md).
