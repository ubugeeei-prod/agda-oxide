# Infix constructors inside hidden patterns

[Decision 1413](../../../decisions/1413_pattern_operator.md) · [Baseline](previous.tsv) · [Checks](probe.tsv) · [Modes](modes.tsv) · [Controls](cases.tsv) · [Prefix timing](samples.tsv) · [Library timing](library.tsv)

## Additional projects

Graded Type Theory reaches **138 of 472** modules. These [four files](additions.txt)
bring the [previous 3,230](../2026_12_15_qualified_sections/current.txt) to
[3,234 of 9,424](current.txt) (34.32%), including 87
[explicit-root checks](../2026_12_15_explicit_roots/README.md). The four are
independent of Cubical. Totals for a single version are 3,181 with
v0.9, 3,184 with 2d159b4d and 3,232 with f92da774.

The combined checker with [qualified sections](../2026_12_15_qualified_sections/README.md)
checked the four paths in list order in a single invocation per evaluator.
All four modes returned identical output for 1,865 definitions with
empty stderr. The upstream comparison uses ordinary library flags.
See below for the separate outcome with Agda's extra verification pass.

## Original sources

The baseline was `418e1e02` with the preliminary qualified opening change.
The comparison relinked only `patterns.ml` on those native objects.
Both runs used Graded Type Theory fbe73619 and standard library 2a5a0dec
with the original library options and default budgets. Repeat for each
relative path `FILE` in [probe.tsv](probe.tsv).

```sh
G=.x/fixtures/git/graded_type_theory
S=.x/fixtures/git/standard_library/src
ag2o check --jobs 1 --diagnostics compact --include "$G" --include "$S" "$G/$FILE"
```

Each baseline failed at 235:19 of `Definition/Untyped/Names-below.agda`.
The candidate checked all four roots with empty stderr and 1,865
definitions in total. Adding `--eval-mode MODE` for the shared
dependency returned exactly 135 definitions with each evaluator.
Timing in [modes.tsv](modes.tsv) used `/usr/bin/time -lp`.
Upstream Agda 2.8.0 accepted `Definition/Untyped/Names-below.agda` with
`--double-check` in an isolated copy. In a separate copy with the ordinary
library flags it accepted all four files, using cached imports where
available. The copies of all four files matched the original bytes.
Enabling `--double-check` on
`Graded/Heap/Untyped.agda` or `Graded/Heap/Reduction.agda` instead
reports `InstanceNoCandidate` for `Is-factoring-nr` at 162:23 in
`Graded/Heap/Untyped.agda`. The extra `--double-check` run on
`Graded/Heap/Reduction/Inversion.agda` was stopped during an import
as its memory use grew. It has no verdict under the stronger flag.

For the ordinary check, use
`agda --library-file=../libraries --no-default-libraries "$FILE"`
inside the Graded Type Theory copy. The two lines of `libraries` name
the absolute paths of `graded-type-theory.agda-lib` and
`standard-library.agda-lib`. Add `--double-check` for the stronger check.

## Reduced cases

Each row of [cases.tsv](cases.tsv) appends a final clause to a fresh
module. For the first row only, insert the additional constructor
`_op_op_ : T → T → T → T` before `z`. The module name follows its file.
Agda 2.8.0 with `--no-libraries --double-check --ignore-interfaces` and
the candidate agree on seven acceptances and eight rejections. Error
messages can differ. Separately, five occurrences of `op` between
wildcards in the hidden argument produce a resource diagnostic with
exit 3 in the candidate.

```agda
{-# OPTIONS --safe --without-K #-}
module source where
data T : Set where
  _op_ : T → T → T
  z : T
data P : T → Set where
  op : ∀ {x y} → P (x op y)
f : {t : T} → P t → T
f {t = z} ()
```

## Equal-output costs

With pinned OxCaml, relink the same objects and an identical allocation
reporter in both builds. Record the change in `Gc.allocated_bytes ()`
from before CLI entry to exit. Use `/usr/bin/time -lp` in the order
before, after, after, before, twice on `Definition/Untyped.agda`
(219 definitions) and four times on eight copies of `control.agda`
in a single invocation (165 definitions per copy). Use the command
above for the library. Pass the eight filenames in place of the include
options and file for the control. Median allocation remained identical
on each workload. The small timing differences include process startup
and concurrent machine load.

| Input | Build | Wall s | User s | Peak RSS bytes | Instructions | Allocated bytes |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Definition.Untyped | Before | 1.22 | 1.16 | 197,492,736 | 9,868,624,566.5 | 1,867,462,888 |
| Definition.Untyped | After | 1.21 | 1.15 | 197,722,112 | 9,867,549,810.5 | 1,867,462,888 |
| Prefix patterns | Before | 0.11 | 0.05 | 21,905,408 | 1,127,106,759 | 100,892,072 |
| Prefix patterns | After | 0.11 | 0.05 | 21,749,760 | 1,127,115,902.5 | 100,892,072 |

For `control.agda`, use the reduced source through the definition of
`op`, rename the module to `control` and append the following lines for
each decimal N from 0 through 159. Agda 2.8.0 also checked this input.

```agda
fN : {t : T} → P t → T
fN {t = z} ()
fN {t = _op_ x y} op = x
```
