# Checking bicategories

The [previous 461](../2026_12_15_projected_equalities/categories.txt)
plus [these 3 modules](additions.txt) bring agda-categories to
[**464 of 502**](categories.txt) (92.43%).

With [compact field indices](../../../decisions/1429_compact_fields.md)
at 169ab595 all four modes gave identical output and empty stderr on the
three unmodified sources. Bicategory, Construction.Spans and Instance.Cats
reported 167, 342 and 371 definitions respectively. Supply the three
paths in additions.txt order as positional arguments.

```sh
ag2o check --jobs 1 --diagnostics compact --eval-mode "$MODE" \
  --include .x/fixtures/git/agda_categories/src \
  --include .x/fixtures/git/standard_library/src "$@"
```

Agda 2.8.0 accepted these imports in a driver with 25 related modules.
Use clean exports of the manifest pins as c and s, including the pinned
standard library v2.4. As in the [earlier upstream check](../2026_12_13_category_and_primitive_checks/README.md#upstream-source-check),
run `agda --no-libraries --warning=noUnsupportedIndexedMatch -i c/src -i s/src -i . check_categories.agda`.
