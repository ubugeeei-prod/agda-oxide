# 1802. Match filenames across OxCaml and Agda

Keep directories and colocated source stems in snake_case. The files
[int_option.ml](../../lib/int_option/int_option.ml),
[int_option.mli](../../lib/int_option/int_option.mli) and
[int_option.agda](../../lib/int_option/int_option.agda) are one example.
The unit is Int_option. Its [incremental client](../../lib/incremental/incremental.ml)
binds IntOption. Use a short role such as Spines when the enclosing
domain already establishes that this is unification. Qualify the original
unit at the binding so the source remains easy to find.

## Evidence

The [compiler manual](https://ocaml.org/manual/5.4/comp.html) explains
the mapping from a filename to its compilation unit. Compiling three
probes directly with the pinned compiler mapped int_option.ml to
Int_option, intOption.ml to IntOption, and intoption.ml to Intoption.
An isolated Dune build accepted IntOption.ml and IntOption.mli as well.

I counted tracked implementation files and distinct ancestor directory
paths from Git trees, including middle_end for Flambda 2. Lowercase
includes digits and underscores. Each .ml file counts once regardless
of whether it has an interface. These counts describe the sampled trees.

| Source | Lowercase files | Lowercase directories |
| --- | ---: | ---: |
| [Pinned OxCaml backend](https://github.com/oxcaml/oxcaml/tree/5b5f19c242ee617ba50e88a43d89fb45afb744bd/backend) | 253 / 256 | 21 / 21 |
| [Pinned Flambda 2](https://github.com/oxcaml/oxcaml/tree/5b5f19c242ee617ba50e88a43d89fb45afb744bd/middle_end/flambda2) | 383 / 383 | 45 / 45 |
| [Jane Street Parallel](https://github.com/janestreet/parallel/tree/550bb00ac87f232d67d5849fdb2582fa843cf5ed) | 49 / 49 | 12 / 12 |

Of the 639 compiler files in these two areas, 517 use underscores.
The exceptions to lowercase are two CSE.ml files and instructionId.ml.
[Flambda](https://github.com/oxcaml/oxcaml/blob/5b5f19c242ee617ba50e88a43d89fb45afb744bd/middle_end/flambda2/terms/flambda.ml#L17-L20)
binds short aliases for Apply_expr and Switch_expr in the caller.

All 1,187 .agda files under [Agda standard library 2.4 src](https://github.com/agda/agda-stdlib/tree/2a5a0dec0a3cb5c87468ce101388a513d39dbf10/src)
begin with an uppercase letter, as do the 475 module directories below
src. The [Agda module system](https://agda.readthedocs.io/en/v2.8.0/language/module-system.html)
matches a top-level name to a path relative to an include root. It allows
our lowercase names. At ddc23efa1, all 349 colocated implementation and
proof pairs already shared a lowercase stem. We keep those matches and
the published Agda module paths.

The scoped WordSelect binding in select_family retained all 140 evaluator
case traces on aff2071f5. Before and after, the ARM64 object text from
`otool -t` on eval__Eval_sealed.o (excluding its path line) had SHA-256
`d07653370e3c26bdabea39fbf7ac6196b4b60ba9e0651422d70a25a5b58873ae`.
This convention concerns readability. It makes no build speed claim.
