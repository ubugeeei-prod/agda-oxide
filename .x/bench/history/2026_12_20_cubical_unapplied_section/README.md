# Compare function sections before application

The [function comparison](../../../decisions/2861_unapplied_section.md) accepts the
seven-definition unapplied section and rejects a constant replacement
in Agda 2.8.0 and all four release modes. The previous build rejected
the positive case. The applied positive and negative controls still
agree. Reference mode checked all 55 definitions of EPA2020 at
f92da774dd687f717fd0db4e095768e1b73c7a8f. No ledger change.

[Alternating controls](controls.tsv) checked the same 34 definitions of
Cubical/HITs/KleinBottle/Properties.agda with pinned OxCaml, release,
reference mode, compact diagnostics and one job. Mean user time rose
from 2.4475 seconds on 0ed31d7da to 2.4700 on B. Peak RSS rose from
315768832 to 317947904 bytes. Other checks ran concurrently.
