# Link the package table to the reports it summarizes

The documentation displayed the README counts but discarded the report
links. Visitors could not tell which inputs contributed to a lower bound
without finding the corresponding row again on GitHub.

Keep the README as the only source of package rows. At build time, retain
each local benchmark path and its section fragment. Use the revision of
the site build so that a later update to main cannot change the evidence
for a published count. A build without Git metadata falls back to main.
The older Cubical release stays in a separate, collapsed comparison.

The [landing test](../../apps/wasm_editor/landing_test.js) checks for a
report link on every row at 320 CSS pixels with JavaScript disabled.
All 11 landing tests passed in Chromium. The table still measures modules
which check with their imports. It does not estimate the fraction of
Agda language features supported.
