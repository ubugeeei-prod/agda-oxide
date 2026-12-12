# Inferring overloaded constructors in local bindings

Compare `0f4954c2` with [decision 0840](../../../decisions/0840_local_constructor_inference.md)
on Darwin arm64 using OxCaml 5.4.0+ox in the Dune development profile.
Both builds can infer this local constructor from its operands.

In module `avl_bench`, import Agda.Builtin.Nat renaming Nat to ℕ,
Agda.Builtin.Bool and Agda.Builtin.Equality. Use the two records and
fixity from the new local constructor case in `heads_test.ml` with Bool
for the fields of B. Postulate `use : A → ℕ` and repeat the following
definition as f0 through f63. Agda 2.8.0 accepted the control.

```agda
f0 : ℕ → ℕ
f0 n = use p
  where
  p = n , n
```

Run fresh `agx check --jobs 1` processes with 16 copies of the path.
Both builds reported 137 definitions per copy. Alternate order, discard
one warm-up pair and measure nine pairs with `/usr/bin/time -lp`.
The wall, user and peak RSS medians were unchanged at 0.05 s, 0.03 s
and 20,676,608 bytes. Median retired instructions changed from
428,635,530 to 428,500,147 (−0.03%). Other jobs ran concurrently.
[Raw pairs](samples.csv)
