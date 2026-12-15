# Keep fixed index applications intact

The free functor maps a node `x` to `ϕ x`. Its identity and
composition paths have indices of that form. Neither the graph map
nor the node depends on the interval coordinate.

Extend the [indexed path rule](1123_indexed_paths.md) to admit a
rigid parameter applied once to a bare field bound before the first
interval. Pass the complete index to telescope unification. There
is no assumption that the parameter is injective. Keep rejecting
moving arguments until the checker can transport the branch.

Agda 2.8.0 and Ag2O accept the [copy test](../../agda-oxide/semantics/elab/datatypes/datatypes_test.ml)
and reject the wrong argument and either constant face. Agda accepts
the moving control `f (p i)` that Ag2O still leaves unsupported.

For Cubical f92da774, take the first 87 lines of
`Cubical/Categories/Instances/Free/Functor.agda`, naming the module
and file stem `FreePrefix530`. Agda and all four Ag2O modes accept
those 44 definitions. Agda accepts the whole file. Ag2O advances
from the identity path at line 55 to a missing implicit argument at
`Square→compPath` on line 290. Which of the four edges can be inferred
from the square before checking path composition? The prefix adds no
coverage.

## Control

Use the copy test with the body `line x i`. Remove the function
parameter, replace both occurrences of `T (f x)` by `T x` and
repeat the inner module as Control0 through Control255. Run
`/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact Demo.agda`
on Apple Silicon with the pinned compiler. Warm both versions once
and alternate order for [eight pairs](../bench/history/2026_12_13_fixed_parameter_indices/pairs.csv).
All outputs agreed on 1,280 definitions. Other checks ran concurrently.
Median instructions changed by less than 0.1% and peak RSS rose
by 57,344 bytes. CPU time is close to timer resolution.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| a8088604 | 0.04 | 0.03 | 22,446,080 | 302,491,389.5 |
| Fixed applications | 0.04 | 0.02 | 22,503,424 | 302,223,311.5 |
