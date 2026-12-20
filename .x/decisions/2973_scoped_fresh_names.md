# 2973. Preserve the section of freshly declared names

A name created inside a section already carries its section
arguments. Reflect that name in the same way as a declared local
member. Keep the direct section prefix in scope when checking a
reference and reject attempts to apply the prefix explicitly twice.

This complements the change in 2bdb8452e, which scopes shared
constructor index obligations to a speculative rollback. Can a
reduction also keep its checked datatype head under that prefix? See the
[measurements](../bench/history/2026_12_21_scoped_fresh_names/README.md).
