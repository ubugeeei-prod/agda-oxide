# Cubical direct sum equivalence and further constructions

The [seven additions](additions.txt) extend the [previous 850](../2026_12_16_ring_instances/checked.txt)
to [857 of 1,257](checked.txt) (68.18%) across builds. They include
the equivalence between two constructions of direct sums, morphisms of
ordered rings, symmetric groups and two homotopy modules. Agda 2.8.0
accepted the [same inputs](sources.sha256) in a separate copy of Cubical
f92da774dd687f717fd0db4e095768e1b73c7a8f with `--no-default-libraries`.

The [28 measurements](integration.tsv) follow the
[fresh process protocol](../2026_12_16_stuck_spines/README.md) with
default limits. The two DirectSumHIT modules used the release checker
from [2282](../../../decisions/2282_macro_heads.md). The other five
used 89dea23af. All four modes agreed on the declaration count for
each root. Wall times include concurrent work.
