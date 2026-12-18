# Use the free projection after a rigid call fixes the first field

In Mint.Soundness.Realizability an equality fixes the head of the
context to an append blocked on a list variable. Passing the whole
reconstructed record to a fresh meta prevents solving the source
context of the following length rewrite.

Extend the [local call case](1378_application_refinement.md) to a
definition blocked on a rigid variable. Require a defined two-field
eta record with relevant fields and a surviving second projection
of this exact slot. Do not use this case for a call waiting on a meta.
Only change the spine when allocating a fresh meta.

The previous checker left the type of the projected witness unsolved.
Agda 2.8.0 with double checking and the new checker accept the reduced
case and reject replacing the witness by an arbitrary inhabitant.
Context, index, elaboration and interval differential tests passed.
The original module advances from line 66 to a separate implicit
argument at line 197.

See the [control measurements](../bench/history/2026_12_18_blocked_first_field/README.md).
