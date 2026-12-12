# Avoid reading a result that cannot affect pruning

The [projection rule](../../../decisions/1002_projected_pruning.md)
is independent of the experimental representation of solutions. Compare
db30e29e (main) with that rule alone (guard), using release builds on
Darwin arm64, the pinned OxCaml and one native worker. Include imports
in every fresh process. The CLI meter reports work and allocated bytes.
Alternate order within pairs. Other development ran concurrently.

## Completed controls

[projected_hole](control.patch) supplies an argument whose type constrains
the field of an implicit record. A later argument determines the record.
Reading the first argument's type under its binders expands a binary
tree of depth 15. Both executables checked the same 16 definitions.
Agda 2.9.0 also checked the input with --double-check.

| Metric | Before | After |
| --- | ---: | ---: |
| Steps | 327,825 | 262,291 |
| Allocated bytes | 124,154,856 | 109,450,384 |
| Median CPU, ms | 36.88 | 28.68 |
| Median wall, ms | 37.89 | 29.68 |

The [12 pairs](synthetic.csv) saved 65,534 steps and 11.84% of
allocated bytes. Timings in this small example include process startup.
The [other four-pair controls](safe.csv) show little timing movement.
Median paired CPU changes ranged from −0.65% on Cubes to +1.41% on
the separate second projection. Subtypes rose 0.96%. Nat allocated
eight more bytes. These changes do not establish a general speedup.

All [167 accepted roots](inventory.csv) in the
[01e4d24d inventory](../2026_12_13_package_coverage_01e4d24d/README.md)
kept their exact summaries. Native steps fell on 11 and stayed equal
on 156, summing to 58,179,238 before and 58,179,065 after. Allocations
summed to 41,185,904,000 and 41,184,724,624 bytes. Some inputs allocated
eight bytes more. Shared imports count repeatedly. Cached and native
step counts agreed. The reference run also checked every input.
The two nonvariant meta rejections, AbGroup.Base and Equiv.Properties
in the pinned fixture retained the baseline diagnostics in all four
modes.

## Interrupted checks

Use the [assignment observer and controls](../2026_12_13_woset_assignment/README.md)
at the same revision with and without the projection rule. On the
unmodified upstream file the first assignment at 694:48 began after
5,269,225 steps before and 5,250,441 after. Both runs exhausted 8M
and 20M steps at that assignment. On the direct projection control
the limit moved from neutral pruning at 695:40 to full renaming at
696:52, with ten more solutions in the counter. At 20M steps live
memory also increased from 338.2 to 595.5 MB as a different partial
solution accumulated. Every interrupted run returned resource status 3.

## Integration check

Repeat against 32e84090 after the concurrent eta and transport changes.
The production sources of e04b0b29 include the projection guard.
The two added roots were checked separately against the same binaries
and joined to the preceding 168. All [170 summaries](integrated.csv)
matched the [updated inventory](../2026_12_13_package_coverage_32e84090/README.md).
Cached and native steps agreed. Native work fell on 12 roots and stayed
equal on 158, from 60,301,494 to 60,301,288 steps in total. Allocation
went from 42,397,464,504 to 42,396,235,504 bytes. No root allocated
more. All four negative cases retained the baseline diagnostics in
all four modes. The small projected-hole control still took 327,825
and 262,291 steps.

The [peak samples](rss.csv) use one fresh parent and merged process
per input under /usr/bin/time -lp, with the CLI meter but no observer.
The second projection, Cubes, Slice, Subtypes and the 172-definition
AbGroup prefix all finished with identical summaries. All five peak
RSS samples increased, by 0.10–10.16 MB. Full upstream Woset and
AbGroup still stopped at 100M steps with matching resource diagnostics.
Woset peak RSS was 3.263 and 3.261 GB. CPU was 12.13 and 12.54 seconds.
AbGroup peak RSS was 2.017 and 1.830 GB. CPU was 12.70 and 12.72
seconds. These single runs include concurrent work and are unsuitable
for inferring a timing improvement. In separate 8M observations on the
merged source, Woset still stopped at 694:48 and the direct projection
control at 696:52. The stage experiments use the earlier pinned revision.

## Replay

Use only the agda-oxide/bin hunks of the earlier
[CLI meter](../2026_12_13_evaluator_demand/measurement.patch) in both
builds. Put the executables at D/main.exe and D/guard.exe. Apply
[control.patch](control.patch) at the repository root and copy
.tools/projected_hole.agda into D. Prepare the second projection and
the upstream checkout as in the [sharing runs](../2026_12_13_cubical_sharing/README.md).
Use the [inventory drivers](../2026_12_13_cubical_sharing/inventory.patch)
with the above JSON input and expected count 167.

```sh
ocaml -I +unix unix.cma .tools/compare.ml "$D" "$UPSTREAM" 12 native main guard projected_hole
ocaml -I +unix unix.cma .tools/compare.ml "$D" "$UPSTREAM" 4 native main guard cubes subtypes slice iso nat second
ocaml -I +unix unix.cma .tools/inventory.ml "$D/inventory" "$D/main.exe" "$D/guard.exe"
ocaml -I +unix unix.cma .tools/negative.ml "$D/negative" "$D/main.exe" "$D/guard.exe"
```
