# Check record instances in the context where they are used

Classify ordinary record module definitions after opening their parameter
prefix. An explicit receiver belongs to that prefix. Treating it as a
user argument would diagnose every such definition under `-Werror`.
Keep the conservative warning for instance directives without that
registration path.

A field written in an `instance` block exports a candidate when the
record module is applied. Check its result class under the receiver
before publishing this flag. In particular a universe and a field
returning a parameter have no class. An explicit argument also prevents
registration. Preserve the binder visibility separately, since an
explicit field can export a candidate even when the constructor expects
a caller-supplied value.

Carry registration with the checked field, using the name already in its
binder. This preserves the declaration token for warnings and avoids a
second index by name. Each projection needs one case analysis. The former
linear scan through every overlapping field per projection could be
quadratic.

Follow Agda 2.8.0's `instanceFields` and `etaExpand` in
`Agda/TypeChecking/InstanceArguments.hs` (issue 2320). Allow a direct
non-eta projection only for the active record identity during instance
search. Recursive field traversal still requires eta. The search retains
its tick checks and depth bound. The colocated `projects-receiver` proof
checks the selected dictionary by definitional equality in Agda.
Implementation behavior is exercised separately by native tests.

Kitcat also uses a qualified operator on the left of `DISPLAY` and an
unqualified field copy on the right. Check both names, the resolved
source and projection identities, and the matching spelling. The
combined display graph checks whether this would add a cycle.

[Measurements and controls](../bench/history/2026_12_16_record_instances/README.md)
include a remaining warning limitation and the exact scope of the reduced
Kitcat check.
