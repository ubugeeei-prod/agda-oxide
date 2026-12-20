# Transport between partial and total universe faces

Agda 2.8.0 and the [new rule](../../../decisions/2851_partial_universe.md)
in all four release modes agree on a literal wall, transport to
a total face, transport from a total face observed by unglueU
and both transports in sequence. They reject replacing the
expected zero by one in each case. PinSn still stops at 271.
The cumulative inventory is unchanged.

Eight [single-job reference runs](controls.tsv) on the pinned
OxCaml compiler checked 86 definitions in Cubical/HITs/S1/Base.agda
from f92da774dd687f717fd0db4e095768e1b73c7a8f. Each used a fresh
process with compact diagnostics, the export root as the include
path and the default 100 million steps per module.

Mean user CPU was 2.3775 seconds on 58d665e71 (A) and 2.4000
seconds on B. Peak RSS was 315031552 and 308592640 bytes.
Retired instructions rose from about 31.56 to 31.85 billion.
An [earlier attempt](earlier.tsv) without the single total endpoint
restriction took 2.7550 seconds against 2.3875 and reached
366329856 bytes against 314048512. Checks ran concurrently.
