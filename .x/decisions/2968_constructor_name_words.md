# 2968. Compare the first name word of sibling constructors

For two constructors of the same datatype, Agda assigns distinct
module-local name counters. Require different ordinals and check
both entries against the completed constructor table. Answer false
only when comparing the first components of the same primitive with
the same projection. Preserve the identical-name case.

Do not expose a word value. A printed module path does not establish
shared counters. Can additional relationships be established for
names in distinct declarations without reconstructing their names? See the
[measurements](../bench/history/2026_12_21_constructor_name_words/README.md).
