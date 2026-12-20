# Stage a direct signature until catchTC commits

[Eight alternating reference runs](controls.tsv) of the release builds
checked the pinned Cubical Mini `Meta/Record.agda` with 222 definitions
each time. A is 332be063c and B includes the staged declaration.
Mean user time increased from 2.5675 to 2.6600 s (+3.6%) and peak RSS
increased from 159,989,760 to 160,235,520 bytes. These runs were
concurrent with other package checks.

The three successful declaration probes each check five definitions.
Agda 2.8.0 with double checking also accepts them and rejects a missing
declaration, a failed duplicate handler and an incorrect equality.
See [decision 2955](../../../decisions/2955_trial_declarations.md).
The cumulative inventory is unchanged.
