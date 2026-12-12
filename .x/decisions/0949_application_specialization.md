# Keep the existing entry for non-field named applications

After [the demand change](0948_solved_family_demand.md), a native check of
Data.Rational.Solver still encounters 1,072,867 exact named bodies after
the consecutive variable path misses. The same count for Cubical's
Cubes.Subtypes is 768,410. The variables form the binder environment in
the right order. A computed body still needs fresh binding cells so a
returned closure cannot inherit the caller's operand provenance.

We tested scanning the binder prefix at that miss and replacing the field
plan check with the scan. Both reduce allocation by 99,722,392 bytes on
Subtypes. Both increase CPU and elapsed time there. Two more trials
batched construction of constructor fields, with and without batching
neutral spines. Neither made both reduction-heavy roots faster. Leave the
existing collector in production. A future experiment could use a binder
count already available at dispatch to avoid scanning the tree twice.

These are small paired samples. Differences below one percent do not
establish a speedup. [Trials and replay](../bench/history/2026_12_13_evaluator_demand/README.md#application-specialization)
