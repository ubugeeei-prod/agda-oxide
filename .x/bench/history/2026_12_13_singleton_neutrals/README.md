# Singleton neutrals in conversion

Compare dcfffd00 and [the singleton change](../../../decisions/0881_singleton_neutrals.md)
on Darwin arm64, OxCaml 5.4.0+ox, Dune development profile. From Cubical
f92da774 run `/usr/bin/time -lp agx check --include . Cubical/Data/Nat/Order/Inductive.agda`
in fresh processes. Discard one warm-up pair and alternate the order.
All [nine output pairs](samples.csv) matched at 84 definitions.

Median wall time increased from 0.44 s to 0.45 s, user time from 0.42 s to
0.43 s, peak RSS from 73,908,224 to 73,990,144 bytes and retired instructions
from 3,902,908,456 to 3,903,486,179. Other jobs ran concurrently.
