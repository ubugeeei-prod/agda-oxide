# Applying projected carriers

Compare 05f66123 (A) and 234386f4 (B) using pinned OxCaml on arm64 macOS.
For each fixture, launch fresh processes in ABBA order with
`check --jobs 1 --diagnostics compact --eval-mode reference` and the
manifest include root. Both checked the same 85 definitions per pass.

[Samples](samples.tsv) from `/usr/bin/time -lp` total 1,418,014,862
retired instructions for A and 1,412,108,266 for B (−0.42%). Peak RSS
was 24,428,544 and 24,379,392 bytes. Wall time on one Sub run rose
from 0.01 to 0.02 seconds. Two short runs per binary give no reliable
speed estimate. Core.Kan changes failure position and is excluded.
[Decision 2153](../../../decisions/2153_projected_carriers.md) describes
the separate new behavior.
