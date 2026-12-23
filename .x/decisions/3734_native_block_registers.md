# Exercise the native block across a batch

After 63beaff31 keep the nested case and error recovery case
beside nat_jit_block. Run it in the existing position, both with
native lowering and with the alternative evaluator. It checks the
entire register batch, input ownership and reuse after invalid
lengths, a negative input and a failing multiplication.

The release suite passed all 23 nat_jit cases and the six related
suites. No package count changes.
