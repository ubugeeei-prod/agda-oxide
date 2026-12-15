# Typed arguments

Compared fea02b88f and the split with OxCaml 5.4.0+ox in the dev profile
on macOS arm64. Both executables ran the same 252 cases in registration
order. The [case samples](allocation.csv) use the position in that trace.
A temporary driver ran each case after a full major collection and measured
the change in Gc.allocated_bytes. All positions matched across two runs in
each order, 178,421,344 bytes per run.

The [suite samples](suite.csv) use the original driver and /usr/bin/time
with -lp in 16 alternating pairs. Median elapsed time was 0.21 seconds for
each variant. Seven pairs retired more instructions after the split, with
a median paired change of −0.004%. Median peak footprint increased by
16,384 bytes, from 37,126,552 to 37,142,936. The machine was shared.
