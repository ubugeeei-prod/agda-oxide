# A shared signature in Text.Parse

[Decision 1258](../../../decisions/1258_shared_signature.md) · [Addition](additions.txt) · [Differential results](cases.tsv) · [Control measurements](samples.tsv)

[Agda-prelude](https://github.com/UlfNorell/agda-prelude/tree/4230566d3ae229b6a00258587651ac7bfd38d088)
gains one original file over the [previous inventory](../2026_12_14_old_builtins/current.txt),
bringing it to **77 of 139 files**. The previous checker stopped at
`Text/Parse.agda:92:1`. The new one checks 37 definitions in all four
evaluation modes with no diagnostics. In the dependent Club project,
`Term.Parse` reaches a pattern with an unknown type in `Text/Lex.agda:37`.

Use `ROOT=.x/fixtures/git/agda_prelude/src` and run
`ag2o check --jobs 1 --diagnostics compact --eval-mode MODE --include "$ROOT" "$ROOT/Text/Parse.agda"`
for reference, cached, native and projection, each with the default
budgets. Agda 2.8.0 accepted a fresh copy of the source tree with
`agda --no-libraries --double-check --ignore-interfaces -i ROOT ROOT/Text/Parse.agda`.
The file SHA-256 was
`a09b861dd68b38baab0e1b4f9dd8966bbe3bbfcecc3a9f7e1a64db27cf888505`.

## Negative checks and execution

Run small modules with `agda --no-libraries --double-check -i . FILE`
and `ag2o check --jobs 1 --diagnostics compact --eval-mode MODE --include . FILE`.
The table records exit statuses and the new diagnostic where present.
On 52 modules, Agda accepted 25. The checker at `01b64aca` accepted two.
The change accepted 15, preserving all 27 Agda rejections. All four
modes produced identical output for each case. The ten remaining
differences include separate signatures, explicit mutual blocks,
helpers, duplicate pragmas and `TERMINATING`.

The [pragma tests](../../../../agda-oxide/semantics/elab/declarations/pragmas_test.ml)
exercise both clause orders, an unmarked cycle, a subsequent unmarked
loop, a missing definition, an incomplete split, an ill-typed sibling,
a hole and safe mode. Both marked constant functions stay stuck, remain
distinct and admit reflexivity at identical applications. Conversion
also rejects unfolding the second one after import.

The [execution test](../../../../agda-oxide/bin/agx_test.ml) calls the
second function, which calls the first on the false branch. Running
`ag2o run --arg false -` and `ag2o run --arg true -` on the test input
returned `true` and `false`. No divergent function was executed.

## Equal-output control

Compare paired OxCaml 5.4.0+ox builds on Apple M2 Max. Both used
`f982c694` with the same concurrent unifier change for decision 1259
and the [allocation probe](../2026_12_14_distinct_heads/README.md#equal-output-measurements).
Compile `declarations.ml` and `definitions.ml` with
`-O3 -opaque -zero-alloc-check all`. Only these two modules differ
between builds. Start `control.agda` with `module control where` and
`open import Agda.Builtin.Nat` on separate lines. Append the following
group for each suffix `N` from 0 through 399.

```agda
{-# NON_TERMINATING #-}
heldN : Nat → Nat
heldN x = x
fN gN : Nat → Nat
fN x = heldN x
gN x = fN x
```

Agda double checked this control. Run each fresh process with
`/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact` followed
by eight copies of `control.agda`. Every run reported 1,200 definitions
eight times with identical stdout. Warm up both binaries and repeat
the order before, after, after, before four times.

| Median of eight | Before | After |
| --- | ---: | ---: |
| Wall seconds | 0.25 | 0.26 |
| User seconds | 0.15 | 0.16 |
| Allocated bytes | 193,901,072 | 193,926,224 |
| Peak RSS bytes | 28,442,624 | 28,000,256 |
| Retired instructions | 1,806,852,432 | 1,807,790,258 |

The additional checks cost 0.013% more allocation and 0.052% more
instructions. Median wall and user time each rose by 0.01 seconds.

| Input | SHA-256 |
| --- | --- |
| Paired baseline | `3dcfaa739fe2296422de882053f1a38801564441f23f2a9f1881ade0cd3e4fb0` |
| Paired change | `b92c579aca09145003789ef19bfe07e10f41aabcef1a570a7714063cbc3583ac` |
| Control | `6500892cade5cee19d8b82342b42433e1fd67b92e29a29f1d2bf33d176c6dd44` |
| Differential baseline | `170bf4629c5341b4b9c7e9519906a5ef20958f4b7eb4462924851cfa92ed57ad` |
| Differential change | `d8961b231b1e88295cc16b8e7ba50e49ddceb9e436df28c581210b61a8fe31d2` |
