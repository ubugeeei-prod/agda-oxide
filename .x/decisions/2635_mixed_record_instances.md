# Keep instance goals in the context of untyped record parameters

In Mint.Soundness.LogRel, a field of ΠRel instantiates a parameter
whose type uses an overloaded action. Instance search must wait for an
earlier unannotated parameter because it might supply instance fields.
Wrapping and reopening the mixed telescope with its generalized names
left the action in the type as a metavariable applied to the old inputs.
The kernel correctly refused that type.

With [mixed parameter inference](2567_mixed_record_parameters.md)
disabled, LogRel checks again but a variable whose carrier is itself
generalizable can no longer determine that carrier. Use direct binding
for mixed record telescopes when every generalizable variable has a
named type with no generalizable dependencies. Keep joint inference
for dependent carriers and compound domains. Leave the kernel check,
instance candidate collection and termination checks unchanged.

Agda 2.8.0 and the release checker accept the projection at zero and
reject its type at one. Record, telescope, generalization, instance
and datatype suites passed. [Four-mode checks](../bench/history/2026_12_19_mixed_record_instances/README.md)
recover the 160 definitions of LogRel and retain the 630 definitions
of Equality's Container.Indexed. Neither is a new inventory path.

How can a still-open instance obligation be transported through the
inferred telescope when its domain also needs joint inference?
