# 1260. Pass the rewriting default through a whole check

[cart-cube](https://github.com/dlicata335/cart-cube/tree/f80af5cf6638c85ffda2397a8e097b3e9decac1b)
relies on the invocation flag `--rewriting`. A directory supplied
through `--include` only supplies an import root. Editing each fixture
or enabling rewriting for unrelated packages would change what we test.

Give `ag2o check` an opt-in default. Initialize every module from the
same command-line options before reading its library and source options.
Keep these defaults on each batch cache so hits and misses agree,
including the first uncached import. A local `--no-rewriting` still
disables the feature. A safe check cannot enable rewriting. Preserve
the existing rule checker and the restriction on imports into modules
that have disabled rewriting.

[CLI tests](../../agda-oxide/bin/agx_test.ml) exercise a rule required
for conversion across an import, repeated roots with one or two workers,
incompatible safe settings, and local overrides in either module.
[Project checks and costs](../bench/history/2026_12_14_cart_cube/README.md)
include an Agda comparison. The open question is which upstream settings
are needed to check the rest of the project, starting at `Kan.agda`.
