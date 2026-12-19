# Recognize repeated hidden patterns after base clauses

The [warning change](../../../decisions/2815_repeated_hidden_patterns.md) moves Cubical Mini Order.Constructions.Lex
from line 113 to restricted reduction at 249. No file enters coverage here.

The [ABBA ABBA control](controls.tsv) used fresh release checks of
Order.Constructions.Char, one job, reference mode, default limits and
compact diagnostics. All runs checked 37 definitions. From 7a8b2b7b5 (A)
to this change (B), mean user time rose from 8.795 to 8.8525 seconds
and peak RSS fell from 423,723,008 to 420,528,128 bytes. The warning,
declaration warning and copattern tests passed.
