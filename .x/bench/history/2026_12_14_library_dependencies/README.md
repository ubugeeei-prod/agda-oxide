# More checked dependencies

The [previous 1,430 paths](../2026_12_14_integer_alias/current.txt) and
[20 new checks](additions.tsv) bring the cumulative lower bound to
[1,450 of 9,424](current.txt) across the 47 additional projects
(15.39%). Nineteen additions are agda-unimath modules and one is
TypeTopology's Field.DedekindReals. That file checks imports and
a parameterized module with zero active definitions. Its example
field structures are commented out.

For the 18 rows labeled `ag2o677`, use the [same build and procedure](../2026_12_14_library_frontier/README.md)
as the first search. Run each path independently with the original
manifest's include directories, default limits and one worker.
Modules whose local imports had already passed took priority.
Only a successful check of the original root counts. The selection
heuristic itself does not establish acceptance.

Two further checks labeled `instance_lambda` use the
[iterated function change](../2026_12_14_instance_lambda/README.md).
They cover composition operations on binary families of sets
(17 definitions) and function classes (43 definitions).
The cumulative list contains each path once.
