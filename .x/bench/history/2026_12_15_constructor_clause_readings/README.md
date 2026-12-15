# Constructor readings in clause arguments

At `525ce8cc0` the original PS-Lenses `Domain/QList.agda` fails at
215:48 when the ordinary bracket operator `[_,_]` is selected in
a pattern. This change reaches 215:54 in the constructor reading
and reports an attempted match on erased evidence. The original
module checks with pinned Agda 2.8.0. The
[PS-Lenses replay](../2026_12_15_operator_copattern_operands/README.md)
continues to check 20 of 23 modules. The
[decision](../../../decisions/1555_constructor_reading_in_clause_arguments.md)
describes the pattern fallback.

Across reference, cached, projection, and native evaluation, the
other 22 PS-Lenses modules match their previous output, as do all
26 modules in the [PLFA replay](../2026_12_15_empty_implicit_witnesses/README.md).

## Common checks

Run the reference-mode replay commands at `525ce8cc0` and with this
change using pinned OxCaml on Apple silicon. Warm both executables,
then use `/usr/bin/time -lp` in before, after, after, before order.
Both builds report byte-for-byte identical results for 1,581
definitions in PS-Lenses `Domain.agda` and 118 in
`plfa/part3/Denotational.lagda.md`.

| Workload | Build | Elapsed s | User s | Maximum RSS bytes | Retired instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| Domain | Before | 0.52 | 0.36 | 76562432 | 2576472161 |
| Domain | After | 0.61 | 0.36 | 76038144 | 2570342318 |
| Domain | After | 0.56 | 0.36 | 76038144 | 2572008093 |
| Domain | Before | 0.60 | 0.37 | 76300288 | 2565951010 |
| Denotational | Before | 0.65 | 0.52 | 104759296 | 3835586638 |
| Denotational | After | 0.56 | 0.50 | 104824832 | 3859141698 |
| Denotational | After | 0.63 | 0.53 | 104628224 | 3852136459 |
| Denotational | Before | 0.63 | 0.53 | 105152512 | 3847773332 |

Mean retired instructions stayed within 0.01% for Domain and
increased 0.36% for Denotational. Peak RSS fell on both workloads.
Elapsed samples include concurrent verification.
