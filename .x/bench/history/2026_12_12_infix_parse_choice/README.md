# Conflicting infix levels in scope

Compare `99c1d8d6` and [decision 0867](../../../decisions/0867_infix_parse_choice.md)
on Darwin arm64 using OxCaml 5.4.0+ox in the Dune development profile.
In module fix_bench import builtin naturals renaming Nat to ℕ, booleans
and equality. Use the two definitions of `_⇔_` and the definition of
`_≈_` in the new operator test. Open A and B in that order. Repeat
the definition below as t0 through t63. The explicit qualifier keeps
the same answer on the baseline. This measures the cost of tracking
the conflicting declarations and handling ordinary operator uses.

```agda
t0 : (0 ≈ 1 B.⇔ (2 ≈ 3)) ≡ 1
t0 = refl
```

Agda 2.8.0 accepted this control. Run fresh `agx check --jobs 1`
processes with 16 copies of the path. Both builds checked 67 definitions
per copy. Alternate order, discard one warm-up pair and collect nine
pairs with `/usr/bin/time -lp`. Median wall and user times stayed at
0.05 s and 0.03 s. Median peak RSS grew from 20,905,984 to 20,955,136
bytes and retired instructions grew from 453,058,410 to 453,541,194
(+0.11%). Other jobs ran concurrently. [Raw pairs](samples.csv)
