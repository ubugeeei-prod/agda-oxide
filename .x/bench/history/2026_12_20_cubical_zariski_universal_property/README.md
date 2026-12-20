# Check the universal property of the Zariski lattice

The [new file](additions.txt) raises upstream Cubical at
f92da774dd687f717fd0db4e095768e1b73c7a8f from
[1,046](../2026_12_20_cubical_zariski_base/checked.txt) to
[1,047 of 1,257](checked.txt) (83.29%). It does not change the pinned
inventory. The earlier entries retain their original evidence.

With the [retry and signature changes](../../../decisions/2878_zariski_universal_property.md), all [four modes](integration.tsv)
check 734 definitions in fresh release processes using pinned OxCaml,
one job, compact diagnostics and the default 100 million steps per module.
Agda 2.8.0 accepted the [same source](sources.sha256) in a separate
export with `--no-default-libraries -i .`. Reference evaluation on
d9fb53548 exhausted its budget.

Minimum passing budgets from binary searches on the reference
checker fell from 32,982 to 1,532 steps for the box builder in
metas_test.ml and from 155,846 to 540 for the local field in
applied_modules_test.ml. Agda with double checking and all four
modes accept the corresponding examples and reject an unconstrained
argument and an incompatible index. Local lint and 1,633 named cases
passed. PinSn still exhausted its step budget, peaking at 1543159808
bytes.

[Alternating reference checks](controls.tsv) covered 34 definitions
of Cubical/HITs/KleinBottle/Properties.agda. Mean user time increased
from 3.2425 seconds on d9fb53548 (A) to 3.245 seconds (B). Peak RSS
went from 317538304 to 316407808 bytes. Other checks ran concurrently.
