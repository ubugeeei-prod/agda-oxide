# Compute the winding number in the PinSn section

The [winding rule](../../../decisions/2866_winding_section.md) checks a 32-definition prefix of
Cubical/Homotopy/Group/PinSn.agda at
f92da774dd687f717fd0db4e095768e1b73c7a8f. Use lines 1 through
271 inclusive with the module renamed to PinPrefix in the same
library. Agda 2.8.0 and the reference release checker accepted
it. The previous full check failed on the final refl of this prefix.
A diagnostic build reached the next proof with 35578585 steps
remaining and its second lemma with 6536317. The file as a whole
still exhausts 100 million steps. A diagnostic 200 million step
trial was stopped above 3 GB RSS. No ledger change.

[Alternating controls](controls.tsv) checked the same 34 definitions
of Cubical/HITs/KleinBottle/Properties.agda with pinned OxCaml,
release, reference mode, one job and compact diagnostics. Mean user
time was 7.8125 seconds on 95e70434b and 7.7900 on B. Peak RSS was
315506688 and 315064320 bytes. Host load was high and other checks
ran concurrently.
