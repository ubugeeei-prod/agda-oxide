# Nested record receivers

Compare `dd2d1c5d` plus the changes from `af307c41` and `356fe3d5`
with [decision 0856](../../../decisions/0856_nested_record_receivers.md)
on Darwin arm64 using OxCaml 5.4.0+ox in the Dune development profile.

In module lem_bench import the builtin Nat module renaming Nat to ℕ,
Bool and Equality. Copy the Ops record from the nested Offset case in
`applied_modules_test.ml` and define ops with seed 3. Repeat these lines
with suffixes 0 through 63. Using the copied member directly lets both
revisions finish the same work. Agda 2.8.0 accepted the control.

```agda
module X0 = Ops ops
law0 : X0.Offset.value 2 ≡ 5
law0 = refl
```

Run fresh `agx check --jobs 1` processes with 16 copies of the path.
Both builds reported 197 definitions per copy. Alternate order, discard
one warm-up pair and collect nine pairs with `/usr/bin/time -lp`.
Median wall and user times stayed at 0.05 s and 0.03 s. Specializing
the nested telescopes increased median peak RSS from 21,053,440 to
21,413,888 bytes and retired instructions from 444,299,636 to
446,494,941 (+0.49%). Other jobs ran concurrently. [Raw pairs](samples.csv)
