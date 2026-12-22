# Erase the parameters introduced by a record constructor

In Equality's Erased.Stability the composition at 307:30 instantiates
a double negation constructor with an erased type. Its inferred argument
was left unsolved because the constructor inherited the record telescope
verbatim. Follow Agda 2.8.0's [record rule](https://github.com/agda/agda/blob/3d04bacca842729f9c0869b9287256321b5f450f/src/full/Agda/TypeChecking/Rules/Record.hs#L240-L242)
under `--erasure`. Erase the record's own parameters when closing the
constructor. Leave the enclosing module and the field types alone.

Eleven reduced examples agreed with Agda with double checking in all
four modes. They include partial constructors and composition, an
ordinary function requiring a runtime argument, erased enclosing
parameters and erased values used in runtime fields. The record tests,
incremental workspace check and both Equality tactic controls passed.
User CPU rose in both control rounds, up to 6.9% for Function-universe
in the second round. The corresponding mean instruction count changed
by less than 0.1%.

The pinned reference check now reaches a nested pattern at 380:108.
How should the inner constructor be checked while the domain is open?
Keep the file outside coverage until it passes all modes.

See the [control measurements](../bench/history/2026_12_23_record_constructor_quantities/README.md).
