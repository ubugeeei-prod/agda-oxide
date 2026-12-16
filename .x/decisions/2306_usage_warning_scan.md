# 2306. Scan for imported usage warnings once per import

Each import asks whether the importing source mentions any name that
carries a `WARNING_ON_USAGE` pragma in the imported interface. The
answer only decides whether the import may report such a warning, so a
mention anywhere in the source counts. The old test scanned the whole
source once per name and charged each scan. A step sample of a process
checking Cubical GroupPath with all its imports placed 88 of 2,438
samples in these scans.

Scan once per import for every listed name. Index the names by their
first byte and compare at each matching position, charging the scan
once and each comparison. The answer is the same substring test. When
no name occurs, the old scans made the same comparisons plus one scan
charge per further name. A list with an empty name keeps the old
per-name scan and its failure.

A check test imports two warned names into a source padded with 4,096
bytes. The old scans charge 512 more steps for the second name, and the
new pass less than 256. The test also checks that a later mention of
the second name still reports its warning.

On the Testbox, GroupPath alone needs 32,438,650 instead of 32,458,489
steps and IsomorphismTheorems 30,152,892 instead of 30,172,717. Most of
the saving falls on the imported modules, which matters again when a
module and its imports share one budget.
