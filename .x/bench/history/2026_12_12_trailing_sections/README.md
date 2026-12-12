# Dependent composition with the last hole open

Compare `0fd54d9f` and [decision 0823](../../../decisions/0823_trailing_sections.md)
on Darwin arm64 using the Dune development profile and OxCaml 5.4.0+ox.
Use the definition of `_∘_` in the trailing section case in
`operators_test.ml`. Import builtin naturals renaming Nat to ℕ,
booleans and equality in module `section_bench`. Append the following,
repeating the last two lines for suffixes 0 through 79.

```agda
step : ℕ → ℕ
step = suc
after0 : (ℕ → ℕ) → ℕ → ℕ
after0 = step ∘_
```

Agda 2.8.0 accepted the module with double checking. Run each fresh
`agx check --jobs 1` process on the same path 16 times. Each copy
reported 82 definitions on both builds. Alternate order, discard one
warm-up pair and collect nine pairs with `/usr/bin/time -lp`.

Median wall and user times stayed at 0.05 s and 0.03 s. Median peak
RSS fell from 21,200,896 to 21,020,672 bytes. Checking the extra
operand raised median retired instructions from 457,875,059 to
470,687,603 (+2.8%) on this section-heavy input. Other checks ran
concurrently. [Raw pairs](samples.csv)
