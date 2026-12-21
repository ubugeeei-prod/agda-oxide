# 3109. Preserve layout after explicit import separators

A semicolon after a leading import or open separates items at the
original layout column. Keep that column for the following inline
declarations, even when a headerless file switches from imports to
a signature. Reset it before reading an explicit module telescope.
Reject a trailing or doubled separator and an offside continuation.
Which remaining Club files use other forms of leading declarations? See the
[measurements](../bench/history/2026_12_21_leading_declaration_separators/README.md).
