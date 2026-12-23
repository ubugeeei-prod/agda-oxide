# Open function parameters directly under the identity substitution

After [pruning the mapped inputs](3758_mapped_pruning_inputs.md),
agda-unimath reached the naturality proof for the unit of
abelianization. Expanding its function parameters during termination
checking read back a dependent function type and evaluated it in
the same environment. Readback alone exhausted the module budget.

For ordinary lossy inference, use the existing function type if
every slot is a bare variable at its original level and the exact
length matches. Charge the scan and fall back on any other slot,
including a refined pattern or a substituted module parameter.
Exclude sized types, cubical checking, operand capture and rewriting.
Both paths still open each remaining binder, shift and apply the
clause body, and inspect its calls for a decrease.

The release termination suite passed 106 cases. In four standalone
examples Agda 2.8.0 with `--double-check` and all four Ag2O modes
agreed on two decreasing and two nondecreasing cycles. The first
pair used a function type hidden by an alias. The other pair
split the first argument before returning a partial application.

Compare 08a02bb59 with this change on that revision. Use the
default limits with `OCAMLRUNPARAM=o=25`.

```sh
src=.x/fixtures/git/agda_unimath/src
rtk proxy ag2o check --jobs 1 --eval-mode reference --diagnostics compact \
  --include "$src" "$src/group-theory/abelianization-groups.lagda.md"
```

The original stopped at 304:3 in 43.19 seconds of user CPU with
1,273,724,928 bytes peak RSS. The candidate checked 46 definitions
in 33.18 seconds with 841,416,704 bytes peak RSS. The outcomes
differ, so the timings measure work to each outcome. Whether other
inference modes benefit from the same check remains open.

See the [control measurements](../bench/history/2026_12_23_termination_identity_environment/README.md).
