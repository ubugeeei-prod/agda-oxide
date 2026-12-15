# Projected partial elements and rigid parameters

[Decision](../../../decisions/1248_projected_faces.md) · [Counts](counts.csv) · [Checkpoints](checkpoints.csv) · [Pairs](later.csv)

Build on Darwin arm64 with the pinned OxCaml 5.4.0+ox release
profile. Start at `d6767656`. Change only
[unify.ml](../../../../agda-oxide/semantics/core/unify/unify.ml) through
`9a7ffd2e` for the comparison. Use Cubical
`f92da774dd687f717fd0db4e095768e1b73c7a8f` and one worker in
reference mode for `Cubical/Relation/Binary/Order/Woset/Simulation.agda`.

## Trace the construction of dependent arguments

At the [first guard](../2026_12_14_glue_opening/README.md),
`Eval.eval_application_from` has produced 4,275,281 applications of
the dependent sum head (29). This counts applications on one route,
including partial ones. The conversion argument walk sees 1,278,473
inspected pairs of distinct objects with this head. Within each
inspection, retain the last sixteen distinct such pairs by identity.
The left object recurs 372,656 times, the right 566,190 times, but
only 1,818 pairs recur together (0.14%). These counts measure opportunities for reuse.

Sample one in 8,192 case bodies of the lifted relation shape with
head 4891. At origin 11452, the nearest conversion frame for 93 of
99 samples is `Unify.substitute_faces.read` under `unify_glue`.
Five reach `force_record` first and one reaches `assign`. At this
origin all 69,944 reads with more than 40 quotation steps take 55
quotation steps and zero evaluation steps. Each uses a singleton
map. Half fetch the first field, half the second. In each case a
lambda with five captures projects from a six-argument union in
the first slot. Reading both sides of the union constructs values
that the subsequent projection and face decision discard.

## Vary the work performed

Starting the quotation table at 64 nodes in eligible reads and
reducing its initial capacity to 128 slots saves only 662,896 steps
at the guard. The next three experiments instead select a branch
in the closure before readback. They are exploratory variants that
retain the original proof wrapper. A neutral selected branch exposes
the extra application of erased evidence. Use the canonical proof
in the implementation and in the threshold comparisons below.

* Reading the entire selected function before projection reaches the
  later return in 209,733,541 steps and allocates 61.99 GB.
* Restricting the selected closure environment directly takes
  272,719,300 steps at the guard and 528,966,189 at the early
  assignment. The later assignment is beyond the 650 million budget.
* Reading just the projected function after selection reaches the
  later return in 205,447,169 steps and allocates 59.22 GB.

## Compare equivalent retry returns

The observer records counts immediately after each return. At the
guard (origin 11452, level 11), pending equations rise from 11 to 12.
At the early assignment (11452, level 10), two more metas are solved
with 32 pending on entry. At the later assignment (11577, level 9),
one more is solved with 65 pending on entry. All reported checkpoints
match in origin, solved and total meta counts and pending count. This
compares progress without testing every individual solution.

| Build | Guard steps | Early steps | Later steps | Later allocated GB |
| --- | ---: | ---: | ---: | ---: |
| Base | 51,184,514 | 87,509,669 | 224,310,758 | 69.790 |
| Canonical projected branch | 48,054,955 | 81,178,365 | 205,447,169 | 59.214 |
| Also compare rigid parameters, 256 | 44,057,057 | 73,228,382 | 182,599,455 | 60.647 |
| Combined, 192 | 43,233,521 | 71,560,850 | 177,616,321 | 59.032 |

Combining the parameter check with the old 256-step threshold costs
1.43 GB more than the face rule alone. Shorter inspections can lose
reuse. Of the thresholds tried, 192 minimizes both first-guard steps
and allocation, keeping the 4,096-step delay and existing capacity.
The threshold run reads an environment variable once. Timed builds
use a constant.

For [three alternating pairs](later.csv) from process start to the
later assignment, median process CPU time falls from 23.781365 to
21.161453 seconds (11.0%). Steps fall 20.8% and cumulative allocated
bytes 15.4%. Live bytes after a major collection are identical at
762,161,832. This is a reduction in temporary work. It does not
show a smaller retained graph. The observer intentionally exits with
status 3, separate from the unmarked checks.

## Completed checks

After warming up, alternate both input and executable order for
[seven rounds](pairs.csv). Require an exact summary for each input.
Take the median of the six-file sums for each metric.

| Build | Wall seconds | CPU seconds | Allocated bytes | Steps |
| --- | ---: | ---: | ---: | ---: |
| Base | 1.450005 | 1.434993 | 3,694,374,968 | 7,041,722 |
| Combined | 1.442448 | 1.427792 | 3,694,384,976 | 7,041,722 |

There is no consistent speedup on these smaller checks. Each step
count stays fixed. Individual median wall times rise on Subtypes
(1.268 ms), Slice (0.798 ms) and Isomorphism (0.535 ms). Cubes
allocates 5,040 more bytes and Subtypes 4,968 more. The
[single pass across modes](modes.csv) reproduces the same totals
for steps in each mode and the same allocation increase. Cached mode
takes 20.332 ms longer in that pass. Native retains 427 family hits
and 365 native hits in both builds.

## Integrated checker

With the observer disabled, the [60 roots](../2026_12_13_lambda_inspection/checked.csv)
plus Categories.Instances.Sets and Data.FinSet.Base give byte-identical
output for 62 roots and 3,247 definitions in isolated reference and
integrated native (`9a7ffd2e`) runs. Both unmarked Woset checks still
exhaust the full 650 million steps with status 3. No time to successful
completion is available.

On the integrated revision the [tick sampler](../2026_12_14_constant_paths/sample.patch)
records the same three solver counts at 43,233,560, 71,560,889 and
177,616,360 steps, 39 more at each return than the isolated revision.
The observer continues through the budget. Sample on single ticks at
multiples of 131,072 remaining steps including zero. Bulk charges can
skip points. The sample counts describe steps. CPU costs can differ.

* [Origins](origins.csv) split the 1,354 samples through the later
  assignment from 3,603 afterwards. The last 3,309 observations all
  show origin 11452 with 64,894 metas solved. This subset starts with
  433,848,320 steps left. An unchanged count does not imply that the
  solver state or the equation is identical throughout.
* Of those [last observations](samples.csv), 919 fall in conversion,
  625 in face restriction and 614 in case bodies. Among the [parent
  frames](callers.csv), 529 conversion samples come from comparing
  arguments and 560 restriction samples from visiting a value. The
  `last_state` rows are a subset of `after_later`.

At that origin and solved count a [separate counter run](restriction.csv)
records 1,316,456 completed restriction attempts costing 81,294,676
steps including descendants. Of these, 1,311,050 come from standalone
face substitution on lambdas. Every one produces a different closure
object. They cost 72,196,596 steps, about 55 per call. None reaches
4,096 steps. The 1,686 failed lambda restrictions during comparisons
cost 5,728,554 steps. These counts omit an attempt interrupted by
exhaustion, if any. The largest cost here is repeated successful
substitution. Whether each changed slot is used by the body remains
open.

## Reproduction

Use the [previous release procedure](../2026_12_14_projected_relations/README.md#reproduction)
in two disposable trees at `d6767656`. Set `HERE` to the absolute path
of this directory. In the second tree replace the first command with

```sh
git diff d6767656 9a7ffd2e -- agda-oxide/semantics/core/unify.ml | git apply -
```

Keep the driver patches, paths, compiler, checker arguments and retry
observer identical between trees. Run the completed comparisons and
full files before applying the observer. The 62-root driver uses a
three-worker check and compares exact summaries. For its second
invocation use the integrated native checker.

For each diagnostic start from the marked base. Apply one of
[observe](observe.patch), [deep](deep.patch), [faceinfo](faceinfo.patch)
or [early](early.patch), rebuild and set `CUT=guard`. Read the
`REPEAT` counters in [CSV order](counts.csv). For `REL 11452` take
the first conversion frame, and group `READ` rows by the field in
the closure body. Global numbers in the probes are specific to this
fixture and revision.

Apply [selected](selected.patch) to the marked base for the branch
trial. For the other two variants, additionally apply one of
[restricted](restricted.patch) or [field](field.patch). Rebuild
each time and set `CUT=later`. To reproduce the shipped face change
alone, use `dad3b454` in place of `9a7ffd2e` in the command above.
For the threshold trials only, apply [admission](admission.patch) to
the marked combined implementation. Use `ADMIT=256` with `CUT=later`,
then `ADMIT` values 192, 160, 128, 96, 64 and 32 with `CUT=guard`.
The environment read is confined to the disposable measurement tree.

For the final profile, use a tree at `9a7ffd2e` with the CLI, exit
and retry patches. Leave `CUT` unset, apply the tick sampler linked
above, rebuild and check the same Woset file with the same budget.
Count the first frame above `Term.tick` and its caller for the three
leading categories in each interval. In a separate run replace the
sampler with [restriction counters](restriction.patch). The index is
six for nested calls plus three for a non-lambda, plus zero on fallback,
one on an identical result or two on a changed result.
