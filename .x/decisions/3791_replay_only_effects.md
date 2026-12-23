# Replay only imports with effects

Importing a module replays what it and its imports did to builtins, instances
and rewrite rules. The walk followed every import edge below the module, for
each module of a project.

An interface now also has the part of its events that matters to an importer.
It leaves out imports without effects and imports that an earlier one brings
along, and replaces an import that only passes one other on by that one. The
order of the remaining events is unchanged, so instances, rewrite rules and
the first conflicting builtin are the same. A randomized test compares them
with replaying all events.

The full list of events stays the record of the check.
[Measurements](../bench/history/2026_12_23_clause_and_import_growth/README.md).
