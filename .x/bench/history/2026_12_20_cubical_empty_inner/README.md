# Compute adjacent Glue transports with empty inner extent

[Adjacent Glue transport](../../../decisions/2863_empty_inner.md) checks four definitions
with an empty inner extent and eight with an arbitrary equivalence.
The earlier build failed both. The four release modes now agree
with Agda 2.8.0 on the two examples and rejection of the changed
numeral and constructor. No ledger change.

[Alternating controls](controls.tsv) checked the same 34 definitions
of Cubical/HITs/KleinBottle/Properties.agda at
f92da774dd687f717fd0db4e095768e1b73c7a8f using pinned OxCaml,
release, reference mode, compact diagnostics and one job. Mean user
time was 2.4175 seconds on 499eaeacd and 2.4050 on B. Peak RSS rose
from 316637184 to 317833216 bytes. Other checks ran concurrently.
