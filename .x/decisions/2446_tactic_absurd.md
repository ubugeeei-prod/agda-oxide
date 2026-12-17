# Resolving tactic instances before an absurd split

An unquoted absurd lambda can require an instance to reduce a
function inside its domain. Splitting first leaves the equality
constructor blocked even though the preceding arguments already
determine the instance.

Share the [tactic-local instance pass](2411_mixed_tactic_instances.md)
with the reflected absurd pattern branch. Leave other tactics' goals
alone, skip enclosing trials and require the ordinary split to prove
emptiness. No instance is selected by the reflection code itself.

Agda 2.8.0 and all four release modes accept the example with distinct
natural endpoints, reject an instance that makes refl applicable and
reject the missing instance. The metaprogram, reflection differential,
quotation, expression and unification suites passed 553 cases. This
step alone adds no checked package roots.

See the [control measurements](../bench/history/2026_12_18_tactic_absurd/README.md).
