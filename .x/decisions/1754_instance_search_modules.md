# 1754. Split instance candidate collection from trials

Keep the `Instances` entry points. The candidate module owns
scope visibility, class lookup, registration, and collection.
The trial module owns checking candidates, rolling back
trial assignments, and applying overlap rules. The original
`Instances` module owns recursive search and obligation handling.
The split retains the candidate order, work charges, and public
types and functions.

Move the candidate-choice and incremental-overlap models to their
colocated Agda modules. The original module re-exports their public
module names. Agda 2.8.0 accepts all three files with `--double-check`.
Agda Oxide checks 127, 154, and 72 definitions, preserving the
353 definitions of the original proof file. These proofs specify
the candidate-choice and overlap models.

The OxCaml sources range from 246 to 532 lines and the Agda files
from 182 to 505. The instance, expression, and elaboration
executables retain identical output for 331 named cases, including
the exhaustive overlap case and the interval differential.
The pinned native build, `@fmt`, and `@lint` pass.

The [package replay and same-base measurements](../bench/history/2026_12_15_instance_search_modules/README.md)
record the four-mode PS-Lenses verdicts and the cost of checking
the same source with each build.
