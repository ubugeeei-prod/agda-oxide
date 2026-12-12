# Keep nested projections lazy inside a path

Cubical f92da774 reached the evaluation depth limit in
`Cubical.HITs.SetQuotients.EqClass` after the macro changes exposed more
of the import graph. In the proof of `∥Rx∥Path`, the second component of
the image at `a` uses the first component at the same argument. The path
already selected its outer field lazily. Applying that field built the inner
pair eagerly, re-entering the second component while selecting the first.

Carry the enclosing path context down the recursive field definitions.
Use the existing lazy copattern representation even when a function argument
separates two projections. Keep endpoint checks at the path that introduced
them. Ordinary records keep their existing evaluation strategy. The depth
and step budgets are unchanged.

Agda 2.8.0 and all four agx evaluators check the 46 definitions of EqClass
and the smaller example in the copattern tests. They reject a changed first
component at the endpoint and a direct recursive second projection.
The dependent FinSet quotient check now reaches the unsupported
`quoteωTC` operation in Displayed.Record. The
[control](../bench/history/2026_12_13_nested_path_fields/README.md) uses
SetQuotients.Properties, which both versions can check.
