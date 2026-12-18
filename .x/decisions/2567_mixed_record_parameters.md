# Infer levels before generalizing mixed record parameters

With `variable i : A`, a record parameter `(I : Set i)` determines that
`A` is `Level`. A later unannotated parameter used to force direct
binding, which made `A` rigid before checking the use of `i`.

Let the record parameter list and its sort feed the same inference scope
when a parameter has no annotation. The sort can itself constrain such
a parameter. The existing exclusions for patterns and local declarations
remain, as do the separate module and datatype paths.

Agda 2.8.0 and the release build accept a use with one hidden level
and reject a declared `i : Set`. The pinned `Container.Indexed` module
checks in all four modes. Control mean user CPU changed from 0.7950
to 0.7975 seconds.

See the [control measurements](../bench/history/2026_12_19_mixed_record_parameters/README.md).
