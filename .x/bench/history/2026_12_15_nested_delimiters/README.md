# Nested comparison syntax

Both [original roots](additions.txt) from agda_prelude at 4230566d first
failed at Tactic/Nat/NF.agda line 74. After
[1909](../../../decisions/1909_forced_operator_delimiters.md), the reference,
cached, native and projection evaluators reported 49 and 15 definitions
respectively with check --jobs 1 --diagnostics compact and the Prelude src
include directory. Agda 2.8.0 accepted both using --no-libraries
--ignore-interfaces --double-check -i src.

For a common accepted workload, replace the nested selection in the
regression by 4. Repeat nest and proof with distinct names 120 times.
Both OxCaml 5.4.0+ox binaries reported 245 definitions with identical output.
[Eight alternating pairs](samples.csv) use /usr/bin/time -lp on macOS and
the same serial check options. The former checker (fpost) and the new
checker (npost) averaged 0.01750 and 0.01625 seconds wall time, 0.01 seconds
user time each. Mean peak RSS increased 12,288 bytes (0.06%) and instructions
fell 0.32%. At this timer resolution no speed conclusion follows.
