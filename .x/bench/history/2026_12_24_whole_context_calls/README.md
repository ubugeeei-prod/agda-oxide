# Calls over the whole context

[Decision 3856](../../../decisions/3856_whole_context_calls.md) restores one
guard that `17cefacfb` had relaxed. A check of all 502 agda-categories modules
with the final build accepts [**499**](categories.txt) (99.40%). The
[recheck before it](../2026_12_24_categories_recheck/README.md) accepted 492. The
[seven additions](additions.txt) had all been recorded before, and no module was
lost.

| Remaining module | Stops at | State |
| --- | --- | --- |
| `Bicategory/Construction/Spans/Properties` | 30:5 | Passes at `d067b9588`, fails from `17cefacfb` |
| `Adjoint/Monadic/Crude` | 106:47 | Already failed at `41710fbec` |
| `Diagram/End/Fubini` | 100:16 | Has never passed |

`Spans/Properties` also passes on the current code when the trials that keep the
names of wide calls are turned off in both `Sparse` and `Identity`. `SolutionSet`
needed the identity trial, so this change leaves both alone.

The 13 modules of agda-categories and graded-type-theory that were counted after
`17cefacfb` still pass with the strict guard.

Each module ran in its own process on a 32-vCPU testbox, 24 at a time, in the
default evaluation mode with a limit of 1,200 s:

```sh
OCAMLRUNPARAM=b,o=25 ag2o check --jobs 1 --diagnostics compact \
  --include .x/fixtures/git/agda_categories/src \
  --include .x/fixtures/git/standard_library/src "$FILE"
```
