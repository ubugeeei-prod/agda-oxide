# Kitcat display forms and path boundaries

[Helper displays](../../../decisions/2145_nested_display_helpers.md) · [Path boundaries](../../../decisions/2146_refined_path_boundaries.md)

Agda 2.8.0 accepted the original pinned `Core/Kan.lagda.md` with
`--no-default-libraries` in an isolated copy. The four Ag2O modes
agreed at each stage. Helper displays moved the failure from line 62
to 94. Typed endpoint conversion moved it from line 94 to 134,
where the path in `TotalP` is applied. Closing the literate fence in
private prefixes through lines 72 and 131 verified 10 and 21 definitions
respectively. Neither prefix counts as a full module.

## Equivalent control

Time the pinned Kitcat `Core/Base.lagda.md`, which contains both
display pragmas and path clauses, on macOS arm64 with the pinned
development compiler. Run `/usr/bin/time -lp` on
`check --jobs 1 --diagnostics compact --eval-mode reference` with
Kitcat's `src` include. Each pair produced byte-identical output at
53 definitions. A is e70e455d, B also includes qualified operators
and helper displays, C adds typed path boundary conversion.

Every elapsed and user measurement was 0.01 s at the timer's precision.
For A to B median RSS was unchanged and median instructions rose
0.11%. For B to C median RSS rose by 16 KiB (0.08%) and median
instructions rose 0.04%. These measurements do not establish a speedup.

| Series | Build | Peak RSS bytes | Instructions |
| ---: | --- | ---: | ---: |
| 1 | A | 19382272 | 108887233 |
| 1 | B | 19382272 | 109124647 |
| 1 | B | 19382272 | 109020704 |
| 1 | A | 19398656 | 108963557 |
| 1 | B | 19382272 | 109067380 |
| 1 | A | 19382272 | 108998271 |
| 1 | A | 19382272 | 108787137 |
| 1 | B | 19382272 | 108752269 |
| 2 | B | 19382272 | 109034907 |
| 2 | C | 19398656 | 108994820 |
| 2 | C | 19398656 | 108948349 |
| 2 | B | 19382272 | 108993009 |
| 2 | C | 19415040 | 109111546 |
| 2 | B | 19382272 | 109057433 |
| 2 | B | 19398656 | 108862759 |
| 2 | C | 19398656 | 109186344 |
