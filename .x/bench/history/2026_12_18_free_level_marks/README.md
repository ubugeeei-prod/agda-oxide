# Mark free levels while collecting abstraction dependencies

Release A (dd2173e54) and B (the [change](../../../decisions/2523_free_level_marks.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.7950 and 0.7925 seconds
of user CPU. Maximum resident sizes were 198393856 and 198377472
bytes respectively. Other checks ran concurrently.

## MLTT.Completeness

With the same builds and flags, check the pinned mech-type-theories
source `src/MLTT/Completeness.agda` including that package's source
root and the standard library source root. All [eight runs](mltt.tsv)
checked 237 definitions with identical output. Mean user CPU fell
from 21.1300 s to 3.7875 s (5.58× speedup). Mean retired instructions
fell from 413.34 to 49.12 billion. Peak RSS went from 497123328 to
496025600 bytes. Wall times ranged from 20.96–22.11 s and 3.84–4.62 s.
