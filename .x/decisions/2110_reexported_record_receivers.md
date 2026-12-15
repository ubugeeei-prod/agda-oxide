# Recover the receiver when applying a re-exported record

Agda Core exports Globals through Syntax.Term. Its original module
also exports the projections separately. Opening that module publicly
inside a parameterized wrapper clears foreign parameter counts so
applying the wrapper cannot consume the projections' own arguments.
A later application of Globals then has no parameter witness.

Keep the ordinary module telescope and parameter lookup first. If
neither gives a witness, recover one receiver only for a direct
member of the original closed record module. Require the checked
first domain to be the record itself, the defining module identity
and qualified name to agree and the original record to have no
parameters. Restore the same information in the selected view
without introducing names removed by its directive. The ordinary
argument checker enforces arity and type.

The [replays and measurements](../bench/history/2026_12_16_record_receivers/README.md)
cover projection and method access, a wrong type, an extra argument
and a hidden method. Extending this to parameterized records would
require reconstructing their parameter telescope.
