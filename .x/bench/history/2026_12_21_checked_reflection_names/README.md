# Retain a checked global name in reflection

The [Agda witness](../../../../agda-oxide/semantics/elab/reflection/reflection_checks.agda)
asks for the same checked bundle twice. The first pattern requires a
definition named sample. With normalisation the constructor must have
the field 7. Agda 2.8.0 with double checking accepts the witness.
The release at `1c8ea9378` reported a withheld reflection at 32:10.
With this change all nine definitions check. Checking the bundle as a
natural number still fails. Equating the result to 8 also fails.

In [two ABBA rounds](controls.tsv) the reference evaluator checked all
76 definitions of the pinned Tactic/Try.agda each time. A is the release
at `1c8ea9378` and B adds the checkType change. Mean user CPU increased
from 5.7175 to 5.8575 s. Peak RSS changed from 389,529,600 to
388,759,552 bytes. The machine was shared. This is a correctness change.

On top of `65e758d5e`, the lint audit and 1,229 cases across the kernel,
elaboration and metaprograms pass. This does not add a package path.
The combined release still checks all 76 Tactic/Try definitions.
Tactic/Solver/Ring.lagda.md still reports a withheld reflection at
43:17 and remains outside the success list.
