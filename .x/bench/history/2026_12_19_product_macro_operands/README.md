# Product goals for proof macros

The [operand order change](../../../decisions/2759_product_macro_operands.md) keeps the output of Logic.Omniscience
at 61 definitions. The [ABBA ABBA runs](controls.tsv) use fresh release
reference processes, one job and the manifest include root. Mean user
time rose from 3.7475 s at bed7e9031 to 3.775 s. Peak RSS rose from
171,540,480 to 171,638,784 bytes.

For the umbrella module, complete the [export preparation](../2026_12_19_cubical_mini_binary_tree/README.md)
by running the upstream Everythings.hs commands `gen-except System Unsafe`,
`gen-unsafe System Unsafe` and `check-README`. Agda 2.8.0 accepted
`src/README.agda` with `--no-default-libraries -i src`. On the same
export bed7e9031 stopped at Meta.Copattern line 201 on a withheld
reflection. Generated imports and the umbrella module add no successes.
