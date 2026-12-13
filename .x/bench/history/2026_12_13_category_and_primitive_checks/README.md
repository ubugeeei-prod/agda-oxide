# Categories and primitive modules

At [4adc75f8](https://github.com/ubugeeei-prod/agda-oxide/commit/4adc75f8f9490eb0a31fdf307342b7c2420ee486),
the [two-package run](results.json) checked 538 files on Darwin arm64
with a fresh development process per file, including imports. The
30-second deadline and 65,536-byte stream limits match the
[earlier five-package run](../2026_12_12_fixture_compatibility_c4bb382e/README.md).
Other builds and checks ran concurrently. The collector exited 1 for
52 incomplete checks. There were no process, internal, I/O or output
limit failures.

```sh
./x corpus --fixture agda_categories --fixture agda --jobs 8 --output .tools/more
```

| Pinned sources | Accepted | Rejected | Resource limit | Timeout |
| --- | ---: | ---: | ---: | ---: |
| [agda-categories v0.3.0](agda_categories.json) | 436 / 502 | 14 | 32 | 20 |
| [Agda v2.8.0 primitives](agda.json) | 10 / 36 | 26 | 0 | 0 |

## agda-categories

The [comparison with c4bb382e](compare_agda_categories.json) retains
428 of 430 successes under the deadline. The two exceptions,
Category.Monoidal.Instance.Sets and Category.Monoidal.Instance.Setoids,
timed out. Category.Construction.MonoidalFunctors progressed from a
projection error to checking all 96 definitions. Seven earlier timeouts
passed. Of the 32 resource failures, 26 previously timed out and six
already reached the checker limit.

### Deadline retries

The [20 retries](retries.tsv) cover exactly the timeouts. Keep the same
executable and arguments, with a 90-second alarm per process and at
most five retries in parallel. Elapsed time and maximum resident set
size are from `/usr/bin/time -lp`. Other checks were running. The two
previous successes checked in 20.43 and 19.32 seconds respectively.
Across the 20 retries, 12 passed, 2 reached a typing diagnostic,
3 hit the checker limit and 3 timed out again. Together with the
436 initial successes, 448 distinct roots passed in at least one run.
The original 30-second results remain unchanged.

### Upstream source check

The manifest supplies the v2.4 standard library, while
`agda-categories.agda-lib` declares standard-library-2.3. Compare the
same source paths under Agda 2.8.0. Export both pinned src directories.
Write `module CheckCategories where` then one plain import per path
in agda_categories.json order, stripping the path through src and
the .agda suffix and replacing slashes with dots. Use LF terminators
and UTF-8 (SHA-256
`1f4712ef168189b4b6ab01a455a591c375fdfe15155c295cccc0059a180b8755`).

```sh
agda --no-libraries --warning=noUnsupportedIndexedMatch \
  -i src -i ../standard_library/src -i . CheckCategories.agda
```

An initial importer with `--safe --without-K` failed at
Categories.Adjoint.Parametric, which does not use those flags.
Leave those flags off the importer. Keep each input's own OPTIONS.
Agda 2.8.0 accepted the importer and wrote interfaces for all 502
sources. The 54 roots without an agx success comprise 16 typing
diagnostics, 35 checker resource limits and three elapsed timeouts.
These counts include the retries. A limit gives no typing verdict.

## Primitive files and imports

The [direct verdicts](compare_agda.json) match c4bb382e. The first
diagnostics comprise 19 COMPILE pragmas in safe mode, six postulates
in safe mode and one duplicate PROP binding in Agda.Primitive.

For [separate import checks](primitive_imports.tsv), compare the 36
sources to the corresponding installed Agda 2.8.0 files under
`lib/prim`. All were byte-identical. In a separate directory with no
fixture include paths, create one client per module. Use the indicated
flag in a file-local OPTIONS pragma when present. Prefix the imported
module name with Local and remove the dots to name the client.
For example, use the following file for the rewriting module.

```agda
{-# OPTIONS --rewriting #-}
module LocalAgdaBuiltinEqualityRewrite where
import Agda.Builtin.Equality.Rewrite
```

Both `agda --no-libraries <client>` and `agx check --diagnostics compact <client>`
at 14b8bc83 accepted all 36 clients. A global `--rewriting` in place
of the local pragma gave SafeFlagPragma under Agda. These clients
test import availability only. See the [source and import distinction](../../../decisions/1007_primitive_sources_and_imports.md).
