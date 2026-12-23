# Retry repeated universe joins before expanding the proof fields

In agda-unimath, the carrier and the predicate of a metric space
both take the same join twice. Comparing a quotient with another
quotient leaves `?a ⊔ ?b = i ⊔ j` pending, then opens both definitions
and their proof fields before the two unknowns have inputs. An
instrumented run spent 41,903,930 steps in one unsuccessful argument
trial for `type-Prop`.

After a failed call comparison in lossy mode, wait if both arguments
repeat exactly the two sides of an existing unguarded level equation.
Match only calls to the same completed definition, outside a trial,
rewriting, operand capture or cubical checking. Require an unshifted
join of two unsolved metas against a join of two bare variables.
Check the same binder level and order in at most four pending entries
with at most 64 graph steps per comparison. A miss continues conversion.

Retain the original applications for retry. This rule chooses no
solution for either unknown and does not assume injectivity. In all
four evaluators the new test retains the applications, checks a
successful retry and rejects a conflicting assignment. It excludes
a different second argument, a guarded equation and a different
binder level. The release tests passed 442 unification and 231
evaluation cases.

Run the two release builds with `OCAMLRUNPARAM=o=25` and the default
module budgets.

```sh
src=.x/fixtures/git/agda_unimath/src
rtk proxy ag2o check --jobs 1 --eval-mode reference --diagnostics compact \
  --include "$src" "$src/metric-spaces/metric-quotients-of-metric-spaces.lagda.md"
```

At d40ec1a07 the check stopped at 178:5 after 42.75 seconds of
user CPU with peak RSS of 822837248 bytes. With this change
the check passed all 11 definitions in 33.59 seconds of user CPU
with peak RSS of 823164928 bytes. The outputs differ, so the timings
describe work to each outcome. Whether other repeated level
expressions warrant a wider search remains open.

See the [control measurements](../bench/history/2026_12_23_pending_level_arguments/README.md).
