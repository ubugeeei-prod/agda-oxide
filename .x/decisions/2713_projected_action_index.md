# 2713. A common action index after a generalized projection

A local's type can use an earlier projection with written levels.
The action goal need not mention those levels until the projection
reduces. Look for this dependency before freezing the written levels.
If resolving the projection made progress, retry the shared constructor
check with those levels rigid. Keep the witness pending. Every surviving
candidate must expose the same constructor before checking the argument.

Agda 2.8.0 and the release select the Bool and Nat actions in the
paired tests and reject a type as the argument. A broader retry changed
the failure for two identical actions, so require progress and keep that
ambiguity regression intact. Cubical Mini Cat.NT reaches line 130 from
line 65. How should the later untyped objects acquire their domains? See the
[control](../bench/history/2026_12_19_projected_action_index/README.md).
